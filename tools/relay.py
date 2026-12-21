"""Work on one shared Lean statement. See PROOFS.md for the handover rules."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
ADAPT = ROOT / 'tourism' / 'adaptivity'
TARGETS = ADAPT / 'batches' / 'higher' / 'formal' / 'community'
NS = 'Transfers.Higher.Community'
TASKS = {
    'P01': ('CommonAllocation', 'common_allocation'),
    'P02A': ('ExactBudget', 'exact_budget'),
    'P02B': ('FromBoundary', 'from_boundary'),
    'P02C': ('OneOmission', 'one_omission'),
    'P02D': ('TwoBatchBound', 'two_batch_bound'),
}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def require(test, error):
    if not test:
        raise SystemExit(error)


def manifest(task):
    listing = 'ALLOCATION_MODULES.txt' if task == 'P01' else 'MODULES.txt'
    paths = [(ADAPT / rel).resolve() for rel in (TARGETS / listing).read_text(encoding='utf8').splitlines()]
    module = 'AllocationTarget' if task == 'P01' else 'LongTargets'
    require(paths and paths[-1] == TARGETS / (module + '.lean'), 'Wrong target in ' + listing)
    seen = set()
    for p in paths:
        require(p.is_relative_to(ADAPT) and p.is_file() and p.suffix == '.lean'
                and p.stem not in seen, 'Bad module in ' + listing)
        seen.add(p.stem)
    return paths


def scaffold(task):
    statement, proof = TASKS[task]
    return f"""import {manifest(task)[-1].stem}

namespace {NS}

-- This is your local draft. Fill in the proof before submitting.
theorem {proof} : {statement} := by
  unfold {statement}

#print axioms {proof}

end {NS}
"""


def run(args, directory, env=None):
    p = subprocess.run(args, cwd=directory, env=env, capture_output=True,
                       encoding='utf8', errors='replace')
    out = (p.stdout + '\n' + p.stderr).strip()
    if p.returncode:
        print(out, file=sys.stderr)
        raise SystemExit(f'Lean failed in {Path(directory).name}.')
    return out


def check_report(report, name):
    """Read only the report issued by the separate confirmation module."""
    start = re.escape("'" + name + "'")
    if re.fullmatch(start + r'\s+does not depend on any axioms', report):
        return
    ax = re.fullmatch(start + r'\s+depends on axioms:\s*\[([^\]]+)\]', report)
    require(ax, 'Could not read the axiom report for ' + name)
    uses = {a.strip() for a in ax.group(1).split(',')}
    require(not uses - ALLOWED, 'Unexpected axioms. Check the report.')


def build(task, binary, solution, fresh):
    binary = str(Path(binary).resolve()) if Path(binary).is_file() else shutil.which(binary)
    require(binary, 'Install Lean 4.37.1 first or give --lean PATH_TO_LEAN.')
    version = run([binary, '--version'], ROOT)
    wanted = (ROOT / 'lean-toolchain').read_text(encoding='utf8').strip().split(':v')[-1]
    require(f'version {wanted},' in version, 'Expected Lean ' + wanted)
    files = manifest(task)
    statement, proof = TASKS[task]
    digest = hashlib.sha256(version.encode())
    for path in files:
        digest.update(path.name.encode())
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    print(version, flush=True)
    print(f'{task}  {NS}.{statement}  ({len(files)} files)', flush=True)
    flags = [binary, '-j1', '-t0', '-DwarningAsError=true']
    with TemporaryDirectory(prefix='wf-proof-') as tmp:
        work = Path(tmp)
        cache = work if fresh else ROOT / 'scratch' / 'lean' / digest.hexdigest()[:24]
        cache.mkdir(parents=True, exist_ok=True)
        env = dict(os.environ, LEAN_PATH=str(cache))
        # One marker represents one complete build. A failed build is never reused.
        ready = cache / 'complete'
        reuse = not fresh and ready.is_file() and ready.read_bytes() == digest.hexdigest().encode() and all(
            (cache / (p.stem + '.olean')).is_file() for p in files)
        if reuse:
            print('Using local dependency build. Add --fresh for a clean run.')
        else:
            ready.unlink(missing_ok=True)
            for i, path in enumerate(files, start=1):
                dst = cache / (path.stem + '.olean')
                run(flags + ['-o', str(dst), path.name], path.parent, env)
                print(f'  {i:3}/{len(files)}  {path.name}', flush=True)
            ready.write_text(digest.hexdigest(), encoding='ascii')
        if solution is None:
            print('Statement checked. No proof was submitted or verified.')
            if not fresh:
                print('Local build under ' + cache.relative_to(ROOT).as_posix())
            return

        # Run only local Lean sources you trust. Lean sources can execute code.
        src = solution.read_text(encoding='utf-8-sig')
        require(not re.search(r'\b(?:sorry|admit|native_decide|sorryAx)\b|^\s*axiom\s', src, re.M),
                'Remove unfinished proofs, axiom declarations and proof escapes, including in comments.')
        (work / 'Proposal.lean').write_text(src, encoding='utf8')
        check = f"""import Proposal
import {files[-1].stem}

example : {NS}.{statement} := {NS}.{proof}
#print axioms {NS}.{proof}
"""
        (work / 'Confirm.lean').write_text(check, encoding='utf8')
        env['LEAN_PATH'] = os.pathsep.join(dict.fromkeys([str(work), str(cache)]))
        run(flags + ['-o', 'Proposal.olean', 'Proposal.lean'], work, env)
        report = run(flags + ['Confirm.lean'], work, env)
        print(report)
        check_report(report, NS + '.' + proof)
        print('Lean accepted the proposed proof against the target. Review the model separately.')


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('task', type=str.upper, choices=TASKS, nargs='?')
    cli.add_argument('--list', action='store_true', help='show the five targets without running Lean')
    cli.add_argument('--lean', default='lean', help='Lean executable')
    cli.add_argument('--fresh', action='store_true', help='build dependencies in a new temporary directory')
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument('--init', action='store_true', help='write a new local draft without running Lean')
    mode.add_argument('--check', type=Path, metavar='FILE', help='check a trusted single-file Lean solution')
    args = cli.parse_args()
    if args.list:
        require(not (args.init or args.check or args.fresh or args.task), 'Use --list alone.')
        for task, (statement, proof) in TASKS.items():
            print(f'{task:4}  {statement:18}  {proof:18}  {len(manifest(task))} modules')
        return
    if not args.task:
        cli.error('choose one task or use --list')
    if args.init:
        dest = ROOT / 'scratch' / f'{args.task}.lean'
        dest.parent.mkdir(parents=True, exist_ok=True)
        require(not args.fresh, 'Use --fresh with a check, not --init.')
        try:
            with dest.open('x', encoding='utf8', newline='\n') as out:
                out.write(scaffold(args.task))
        except FileExistsError:
            raise SystemExit(f'Kept the existing draft at {dest.relative_to(ROOT)}')
        print(f'Created {dest.relative_to(ROOT)}. This draft intentionally needs a proof.')
        return
    if args.check:
        require(args.check.is_file() and args.check.suffix == '.lean', 'Provide a local .lean file.')
    build(args.task, args.lean, args.check, args.fresh)


if __name__ == '__main__':
    main()
