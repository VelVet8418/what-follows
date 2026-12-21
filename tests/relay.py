"""Check CLI handovers. The optional Lean test uses only disposable toy targets."""
import argparse
import importlib.util
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / 'tools' / 'relay.py'
spec = importlib.util.spec_from_file_location('proof_relay', SCRIPT)
relay = importlib.util.module_from_spec(spec)
spec.loader.exec_module(relay)


def need(test, detail):
    if not test:
        raise AssertionError(detail)


def basic():
    names = {'P01': 7, 'P02A': 116, 'P02B': 116, 'P02C': 116, 'P02D': 116}
    need(set(names) == set(relay.TASKS), 'Unexpected proof task')
    guide = (ROOT / 'PROOFS.md').read_text(encoding='utf8')
    for task, length in names.items():
        modules = relay.manifest(task)
        need(len(modules) == length, task)
        definition, proof = relay.TASKS[task]
        code = modules[-1].read_text(encoding='utf8')
        draft = relay.scaffold(task)
        need('def ' + definition + ' : Prop' in code and '#check ' + definition in code, task)
        need(f'theorem {proof} : {definition} := by' in draft and '#print axioms ' + proof in draft, task)
        need(all(s in guide for s in (task, definition, proof)), task)
    name = 'Transfers.Higher.Community.common_allocation'
    prefix = "'" + name + "' depends on axioms: "
    relay.check_report(prefix + '[propext, Classical.choice,\n Quot.sound]', name)
    relay.check_report("'" + name + "' does not depend on any axioms", name)
    for bad in ('', prefix + '[unexpected]', prefix + '[sorryAx]', prefix + '[propext]\nnoise',
                prefix.replace('allocation', 'other') + '[propext]'):
        try:
            relay.check_report(bad, name)
        except SystemExit:
            continue
        raise AssertionError('Invalid report accepted')
    print('Five targets, manifests, draft declarations and axiom reports checked.')


def exercise(binary):
    binary = str(Path(binary).resolve()) if Path(binary).is_file() else binary
    with TemporaryDirectory(prefix='relay-test-') as td:
        root = Path(td)
        cli = root / 'tools' / 'relay.py'
        cli.parent.mkdir()
        shutil.copyfile(SCRIPT, cli)
        shutil.copyfile(ROOT / 'lean-toolchain', root / 'lean-toolchain')
        target = root / relay.TARGETS.relative_to(ROOT)
        target.mkdir(parents=True)
        (target / 'ALLOCATION_MODULES.txt').write_text(
            'batches/higher/formal/community/AllocationTarget.lean\n', encoding='utf8')
        base = target / 'AllocationTarget.lean'
        base.write_text('import Init\nnamespace ' + relay.NS +
                        '\ndef CommonAllocation : Prop := True\nend ' + relay.NS + '\n', encoding='utf8')

        def invoke(*args, ok=True):
            result = subprocess.run([sys.executable, '-B', '-X', 'utf8', str(cli), 'P01',
                                     '--lean', binary, *args], cwd=root, capture_output=True,
                                    encoding='utf8', errors='replace')
            message = result.stdout + result.stderr
            need((result.returncode == 0) == ok, message)
            return message

        draft = root / 'scratch' / 'P01.lean'
        invoke('--init')
        need('No proof was submitted' in invoke(), 'Statement-only output')
        need('Using local dependency build' in invoke(), 'Cache reuse')
        invoke('--check', draft, ok=False)
        code = draft.read_text(encoding='utf8')
        solved = code.replace('unfold CommonAllocation', 'exact True.intro')
        draft.write_text(solved, encoding='utf8')
        invoke('--init', ok=False)
        need(draft.read_text(encoding='utf8') == solved, 'Overwrote a draft')
        need('Lean accepted' in invoke('--check', draft, '--fresh'), 'Toy proof')
        draft.write_text(solved.replace(': CommonAllocation', ': 2 = 2').replace('True.intro', 'rfl'),
                         encoding='utf8')
        invoke('--check', draft, ok=False)
        draft.write_text(solved.replace('exact True.intro', 'sorry'), encoding='utf8')
        need('Remove unfinished proofs' in invoke('--check', draft, ok=False), 'Unfinished proof')
        # A changed dependency invalidates the cache. The target now means False.
        base.write_text(base.read_text(encoding='utf8').replace(':= True', ':= False'), encoding='utf8')
        need('Using local dependency build' not in invoke(), 'Stale build')
        draft.write_text(solved, encoding='utf8')
        invoke('--check', draft, ok=False)
        print('Disposable toy target only. CLI acceptance, rejection, cache and draft preservation checked.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', help='also test the CLI on local toy statements with this executable')
    args = parser.parse_args()
    basic()
    if args.lean:
        exercise(args.lean)
