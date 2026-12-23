"""Run reproducibility checks offline. Python 3.10+ and, optionally, Lean."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent.parent
TRACKS = ['tourism', 'proofs', 'fairness', 'disclosure', 'evidence']
FORMAL = {
    'tourism': ['tourism/Saarland.lean', 'tourism/Certificates.lean', 'tourism/WorstCase.lean',
                'tourism/portfolio/Ardennes.lean', 'tourism/portfolio/AdaptiveBelgium.lean'],
    'proofs': [
        'tourism/adaptivity/'+name+'.lean' for name in (
            'Transfers Adaptive TreeFacts Peaks Selection Witness '
            'ScheduleTools Schedule PairTools Joint SoloFork Solo Bound '
            'SevenMonths Sharpness').split()],
    'fairness': ['fairness/FairDraft.lean'],
    'disclosure': ['disclosure/Disclosure.lean', 'disclosure/Minimum.lean', 'disclosure/hotel/Hilton.lean']
}
# Import the common modules only once, preserving the order of dependencies.
ADAPT = ROOT/'tourism/adaptivity'
for listing in ['general/MODULES.txt', 'batches/formal/MODULES.txt', 'batches/formal/MODULES_SHARP.txt',
                'batches/compact/MODULES.txt', 'batches/compact/small/MODULES.txt',
                'batches/triple/MODULES.txt', 'batches/triple/lower/MODULES.txt',
                'batches/triple/nine/MODULES.txt', 'batches/gap/gates/MODULES.txt',
                'batches/dimension/formal/MODULES.txt', 'batches/dimension/prefix/MODULES.txt',
                'batches/ordered/MODULES.txt', 'batches/exact/formal/MODULES.txt',
                'batches/extensions/formal/MODULES.txt', 'batches/higher/formal/MODULES.txt',
                'batches/higher/formal/community/ALLOCATION_MODULES.txt',
                'batches/higher/formal/community/MODULES.txt', 'batches/higher/inn/MODULES.txt']:
    for module in (ADAPT/listing).read_text(encoding='utf8').splitlines():
        rel = 'tourism/adaptivity/'+module
        if rel not in FORMAL['proofs']:
            FORMAL['proofs'].append(rel)
ENV = dict(os.environ, PYTHONUTF8='1', PYTHONDONTWRITEBYTECODE='1')
ENV.pop('PYTHONOPTIMIZE', None)


def require(ok, error):
    if not ok:
        raise SystemExit(error)


def run(cmd, cwd=ROOT, env=ENV, show=False):
    started = time.monotonic()
    result = subprocess.run(cmd, cwd=cwd, capture_output=True, encoding='utf-8',
                            errors='replace', env=env)
    output = (result.stdout + '\n' + result.stderr).strip()
    if show or result.returncode:
        print(output, flush=True)
    require(result.returncode == 0, f'Failed in {cwd.name}: {cmd[1:]}')
    return output, time.monotonic()-started


def python(folder, file, *args, show=False):
    cmd = [sys.executable, '-B', '-X', 'utf8', file, *args]
    out, sec = run(cmd, ROOT/folder, show=show)
    print(f'  OK   {folder}/{file} {" ".join(args)}  ({sec:.2f} s)', flush=True)
    return out


def check_source(rel):
    """Screen the entire module, including comments, without running Lean."""
    file = ROOT/rel
    require(file.suffix == '.lean' and file.resolve().is_relative_to(ROOT),
            f'Unexpected module path: {rel}')
    src = file.read_text(encoding='utf8')
    require(not re.search(r'\b(?:sorry|admit|native_decide|sorryAx)\b|^\s*axiom\s', src, re.M),
            f'Unexpected proof escape or axiom declaration in {rel}')


def preflight(tracks):
    """Report manifest or source errors before the long enumerations."""
    if 'proofs' in tracks:
        expected = {file.relative_to(ROOT).as_posix() for file in ADAPT.rglob('*.lean')}
        require(expected == set(FORMAL['proofs']), 'Check decision tree module manifests')
    for track in tracks:
        for rel in FORMAL.get(track, []):
            check_source(rel)


def proofs(binary, tracks):
    """Build each source with the pinned toolchain, outside the working tree."""
    lean = str(Path(binary).resolve()) if Path(binary).is_file() else binary
    version = (ROOT/'lean-toolchain').read_text(encoding='utf8').strip().split(':v')[-1]
    try:
        status, _ = run([lean, '--version'])
    except FileNotFoundError:
        raise SystemExit('Lean not found. Use --lean PATH_TO_LEAN or run without --lean.')
    print(status, flush=True)
    require(f'version {version},' in status, f'Expected Lean {version} from lean-toolchain')
    with tempfile.TemporaryDirectory(prefix='wf-check-') as tmp:
        env = dict(ENV, LEAN_PATH=tmp)
        names = set()
        for track in tracks:
            for rel in FORMAL.get(track, []):
                file = ROOT/rel
                require(file.suffix == '.lean' and file.resolve().is_relative_to(ROOT)
                        and file.stem not in names, f'Module name or path: {rel}')
                names.add(file.stem)
                check_source(rel)
                cmd = [lean, '-j1', '-t0', '-DwarningAsError=true', '-o', str(Path(tmp)/(file.stem+'.olean')), file.name]
                out, sec = run(cmd, file.parent, env=env)
                if out:
                    print(out)
                for axiom_list in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', out):
                    unknown = {a.strip() for a in axiom_list.split(',')} - {'propext', 'Classical.choice', 'Quot.sound'}
                    require(not unknown, f'Check axioms in {rel}: {unknown}')
                require("uses 'sorry'" not in out, f'Incomplete proof in {rel}')
                print(f'  OK   Lean {rel}  ({sec:.2f} s)', flush=True)


def tourism(full):
    root = ROOT/'tourism'
    digest = hashlib.sha256((root/'eu27.csv').read_bytes()).hexdigest()
    require(digest == 'e87aac0a85436e2e1eaee8b8c7f0843c30cbc882a399df4b1bd6ac0c31627712',
            'The frozen Eurostat CSV differs. Check the file and LF line endings.')
    for file, result in [('series.py', 'screen.json'), ('one_cell.py', 'saarland.json')]:
        raw = python('tourism',file)
        require(json.loads(raw) == json.loads((root/result).read_bytes()), 'Snapshot differs: '+result)
    report = json.loads(python('tourism','questions.py'))
    require(len(report)==6 and sum(len(r['all_shortest_sets']) for r in report)==11,
            'Recheck the shortest sets')
    python('tourism','test_questions.py')
    python('tourism','worst_case.py')
    python('tourism','sensitivity/check.py','--check')
    python('tourism','calendar/windows.py','--check')
    require(hashlib.sha256((root/'portfolio/portfolio.csv').read_bytes()).hexdigest() ==
            '44ecb33b83d8573401c622b221c90b91e3fc20ad7b2e8f1aa9513a9d59dfad70',
            'Check the 1,136 retrospective evidence counts and line endings.')
    if full:
        python('tourism/portfolio','portfolio.py','--check',show=True)
        python('tourism/portfolio','check.py',show=True)
        python('tourism/portfolio','check_fixed.py',show=True)
        python('tourism/portfolio/review','audit_series.py','../..',show=True)
        python('tourism/portfolio','check_ranks.py',show=True)
    python('notes/records','check_records.py',show=True)
    python('notes/peak','check_peak.py','--snapshot','../../tourism/eu27.csv')
    python('notes/peak','check_discrete.py',*([] if full else ['--quick']),show=full)


def questions(full):
    folder = 'tourism/adaptivity'
    python(folder+'/batches/higher/inn','check_inn.py',*(['--full'] if full else []),show=True)
    python('tests','relay.py')
    draft = ROOT/folder/'batches'
    for name, digest in [
        ('BATCH_PROOF.md','4f8603ec30e6fe6bd420d55ddab8e5c511c6263992fff9fb19c0b380df720521'),
        ('review/BATCH_PROOF.received.md','dc808e9add000ad8468fe8b847071dac834661bdaca033699ef00e9c3b7dfd7b'),
        ('extensions/RANK_THREE.md','46087680d7278f9696b7f84d4a1df0683027161cb7efe1857533414d3274ea72'),
        ('extensions/review/RANK_THREE.md','1cefaf29b594dd178cc824b07e7646b221259cc05f76c844b9ce89a8903c8fa7')
    ]:
        require(hashlib.sha256((draft/name).read_bytes()).hexdigest()==digest, 'Check proof revision: '+name)
    first = json.loads(python(folder,'frontier.py'))
    require((first['F'],first['D'],first['C'],first['optimal_first_months']) == (5,3,2,[1]),
            'Seven-month costs')
    saar = json.loads(python(folder,'frontier.py','--saarland','../saarland.json'))
    require((saar['F'],saar['shortest_certificates']) == (11,[[6,7,8]]), 'Saarland costs')
    small = json.loads(python(folder,'frontier.py','--input','five.json','--two-rounds','--depth'))
    require((small['F'],small['B2'],small['D']) == (4,4,3), 'Five-month batches')
    compact = json.loads(python(folder,'frontier.py','--input','compact.json','--two-rounds','--depth'))
    require([compact[k] for k in ('C','D','B2','F','P')] == [2,2,2,4,4]
            and compact['optimal_first_months']==[1], 'Two-stamp ledger')
    python(folder,'test_frontier.py')
    python(folder+'/batches','test_batch_plan.py')
    python(folder+'/batches/gap','check_gap.py',show=True)
    ext = folder+'/batches/extensions'
    python(ext+'/review','five.py')
    python(ext,'check_nine.py',show=True)
    python(ext,'check_eight.py',show=True)
    python(ext,'strict_rows.py',show=True)
    python(ext,'strict_material.py',show=True)
    python(ext,'strict_family.py',*(['--full'] if full else []),show=True)
    if not full:
        python(folder+'/batches/exact','check_family.py','--smoke',show=True)
    python(ext,'check_capacity.py',show=True)
    python(ext,'check_round_data.py',show=True)
    python(ext,'check_round_vectors.py',show=True)
    python(ext,'check_ladder.py',show=True)
    python(ext,'ladder_intervals.py',*(['--full'] if full else []),show=True)
    python(ext,'ladder_counts.py',show=True)
    for script in ('check_four.py','check_rounds.py','check_balance.py','check_release.py'):
        python(ext,script,*(['--full'] if full else []),show=True)
    if full:
        python(ext,'check_decisions.py','--full',show=True)
        python(ext,'check_graph_scores.py',show=True)
        python(ext,'check_shift_scores.py',show=True)
        python(ext,'check_repeat.py',show=True)
        python(ext,'round_export.py',show=True)
        python(ext,'check_jump.py','5',show=True)
        python(ext,'verify_exact.py','8',show=True)
        python(ext,'check_supports.py',show=True)
        python(ext,'replay_supports.py',show=True)
        python(ext,'check_total_grid.py',show=True)
        python(ext,'check_leader_grid.py',show=True)
        python('notes/queries','check_queries.py',show=True)
        python(folder,'verify_queries.py',show=True)
        python(folder,'verify_replies.py',show=True)
        python(folder,'verify_sharp_replies.py',show=True)
        batches = folder+'/batches'
        python(batches,'check_all_prefix_plan.py',show=True)
        python(batches,'check_replies.py',show=True)
        for args in ((6,7,5), (7,6,5), (7,5,6), (8,5,6)):
            python(batches,'check_structural.py',*map(str, args),show=True)
        python(batches+'/review','check_orders.py',show=True)
        python(batches+'/review','check_timing.py',show=True)
        python(ext,'check_small_sharpness.py',show=True)
        python(ext,'check_depth_two.py',show=True)
        python(batches+'/gap','check_equal.py',show=True)
        python(batches+'/gap','check_two_gates.py',show=True)
        python(batches+'/gap','count_transcripts.py',show=True)
        python(batches+'/gap','check_unequal.py',show=True)
        python('notes/sharp','check_sharp.py',show=True)
        python(batches+'/exact','check_exact.py',show=True)
        python(batches+'/exact','review_exact.py',show=True)
        python(batches+'/exact','check_family.py',show=True)
        python(batches+'/higher_review','check_long.py',show=True)
        python(batches+'/short_review','check_short.py',show=True)
        python(batches+'/dimension','check_dimension.py',show=True)
        for args in ((7,5,6), (8,4,6), (8,4,7), ('examples',)):
            python(ext,'check_rank_three.py',*map(str,args),show=True)
        for args in ((6,7), (7,5)):
            python(ext,'search_two.py',*map(str,args),show=True)
        python(ext,'search_deletions.py',show=True)
        python(ext,'check_partitions.py',show=True)
        for name in ('check_timing.py','check_review.py'):
            python(ext+'/review',name,show=True)


def fairness(full):
    files = ['test_rank_drafts.py','checks/check.py']
    if full:
        files += ['checks/'+s+'.py' for s in ['heterogeneous','recount','verify_reduction',
                                                'independent_checks','two_types']]
    for file in files:
        python('fairness',file,show=full)


def disclosure(full):
    for file in ['verify.py','minimal_disclosure.py','cut_plans.py','hotel/verify.py','hotel/review/check.py']:
        python('disclosure',file,show=full)


def evidence(full):
    python('evidence','scan.py')
    python('evidence','audit/sample.py',show=full)
    python('evidence','audit/test_compare.py',show=full)
    python('evidence/claims','check.py',show=full)
    data = json.loads((ROOT/'evidence/review.json').read_bytes())
    require(len(data)==20 and len({r['id'] for r in data})==20, 'Review IDs')
    require(sum(r['level']=='full' for r in data)==17, 'Review counts')
    for r in data:
        require(r['url'].startswith('https://') and r['level'] in ('abstract','full') and
                all(r[f].strip() for f in ('locator','title','zh','en','question_zh','question_en')),
                'Missing note fields: '+r['id'])


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--track',choices=TRACKS,action='append',help='restrict to this track, repeatable')
    cli.add_argument('--full',action='store_true',help='include slow enumerations and show more results')
    cli.add_argument('--lean',nargs='?',const='lean',metavar='BINARY',help='also run Lean from PATH or at BINARY')
    cli.add_argument('--proofs-only',action='store_true',help='skip the Python checks and run Lean only')
    args = cli.parse_args()
    tracks = args.track or TRACKS
    preflight(tracks)
    checks = {'tourism':tourism,'proofs':questions,'fairness':fairness,'disclosure':disclosure,'evidence':evidence}
    if not args.proofs_only:
        for name in tracks:
            print(name.upper(),flush=True)
            checks[name](args.full)
        if not args.track:
            print('INTEGRATION',flush=True)
            python('tools','export.py','--check')
            python('tests','site.py')
    if args.lean or args.proofs_only:
        require(any(t in FORMAL for t in tracks), 'No Lean modules in the selected tracks.')
        proofs(args.lean or 'lean',tracks)
        if 'proofs' in tracks:
            binary = args.lean or 'lean'
            binary = str(Path(binary).resolve()) if Path(binary).is_file() else binary
            python('tests','relay.py','--lean',binary,show=True)
    print('All selected checks passed.')


if __name__ == '__main__':
    main()
