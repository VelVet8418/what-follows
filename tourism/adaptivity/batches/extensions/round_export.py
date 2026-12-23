"""Export five synthetic Lean plans and adversaries to the bilingual mail page.

Run with --write to regenerate the tracked files. The default compares bytes.
Use Python 3.10+ without -O. See ROUNDS.md and tests/rounds.js.
SPDX-License-Identifier: MIT
"""
import argparse
import csv
from io import StringIO
from itertools import combinations
import json
from pathlib import Path
import re

from check_rounds import EXAMPLES, accepts, tables

HERE = Path(__file__).resolve().parent
WEB = HERE.parents[3] / 'docs'


def digits(mark, n):
    assert 0 <= mark < 32**n
    return tuple(mark // 32**j % 32 for j in range(n))


def earlier(source, prefix, bound):
    parts = source.split(', ') if source else []
    assert all(re.fullmatch(prefix+r'[1-9]\d*', p) for p in parts)
    refs = [int(p[1:]) for p in parts]
    assert all(0 < k < bound for k in refs)
    return refs


def upper(n, c, r, u, v):
    src = (HERE / 'formal' / f'RoundUpper{n}.lean').read_text(encoding='utf8')
    assert f'def game : Game {n} := ⟨(fun i => {list(c)}[i.val]?.getD 0), {r}, {u}, {v}⟩' in src
    plan = [None]
    for line in src.splitlines():
        if not line.startswith('private def p'):
            continue
        match = re.fullmatch(r'private def p(\d+) : Plan (\d+) := \.ask (\d+) \[(.*)\]', line)
        idx, m, j = map(int, match.groups()[:3])
        assert idx == len(plan) and m == n and j < n
        row = [j]
        for item in match[4].split(', ') if match[4] else []:
            if item.startswith('.stop '):
                row.append({'.stop true': -1, '.stop false': 0}[item])
            else:
                row.extend(earlier(item, 'p', idx))
        assert len(row) <= c[j]+2
        plan.append(row)
    assert f'game.verify_ok (by decide) p{len(plan)-1} (by decide +kernel)' in src
    return plan


def lower(n, c, r, u, v):
    src = (HERE / 'formal' / f'RoundCase{n}.lean').read_text(encoding='utf8')
    # Internal nodes store signed child references in free-column order.
    # Negative means the child is a one-round obstruction. Positive means
    # even a fully sequential subtree cannot meet the remaining budget.
    nodes, marks, weak = [None], [None], [None]
    ends = set()
    singles = pairs = 0
    for line in src.splitlines():
        if not line.startswith('private def h'):
            continue
        hit = re.fullmatch(r'private def h(\d+) := game\.(\w+) (.*?) \(by decide \+kernel\)', line)
        idx, kind, body = int(hit[1]), hit[2], hit[3]
        assert idx == len(nodes)
        if kind == 'leaf':
            mode, a, b, e = body.split()
            z = int(a)
            isweak = {'true': True, 'false': False}[mode]
            item = [0, int(b), int(e)]
        else:
            assert kind in ('weak', 'strong')
            isweak = kind == 'weak'
            m = re.fullmatch(r'(\d+) \[(.*?)\](?: \[(.*?)\])?', body)
            z = int(m[1])
            assert (m[3] is not None) == isweak
            refs = earlier(m[2], 'h', idx)
            extra = earlier(m[3], 'h', idx)
        mark = tuple(a-1 for a in digits(z, n))
        free = [i for i, a in enumerate(mark) if a == -1]
        assert all(-1 <= a <= cap for a, cap in zip(mark, c))
        if kind == 'leaf':
            assert len(free) == 2+isweak
            for code, answer in zip(item[1:], (True, False)):
                x = digits(code, n)
                assert sum(x) == r and all(a <= b for a, b in zip(x, c))
                assert all(a == -1 or a == b for a, b in zip(mark, x))
                assert accepts(c, x, u, v) == answer
                ends.add(x)
        else:
            waiting = []
            item = [z]
            assert len(refs) == len(free) and len(free) >= 3+isweak
            for i, child in zip(free, refs):
                sub = marks[child]
                assert [j for j in range(n) if mark[j] != sub[j]] == [i]
                assert not weak[child] or isweak
                if weak[child]:
                    waiting.append(i)
                item.append(-child if weak[child] else child)
            duos = list(combinations(waiting, 2))
            assert len(duos) == len(extra)
            for (i, j), child in zip(duos, extra):
                sub = marks[child]
                assert [k for k in range(n) if mark[k] != sub[k]] == [i, j]
                assert not weak[child]
                item.append(child)
            singles += len(refs)
            pairs += len(extra)
        # A leaf is identified by its two or three remaining columns and
        # type. Its mark is retained to extract the final reply.
        if kind == 'leaf':
            item = [z, 0, item[1], item[2]]
        nodes.append(item)
        marks.append(mark)
        weak.append(isweak)
    assert f'Game.from_node h{len(nodes)-1}' in src
    assert marks[-1] == (-1,)*n and weak[-1]
    print(n, 'nodes', len(nodes)-1, 'witness rows', len(ends), 'singles', singles, 'pairs', pairs)
    return nodes


def export():
    ledgers = {}
    out = StringIO(newline='')
    writer = csv.writer(out, lineterminator='\n')
    writer.writerow(['columns', 'capacities', 'first_total', 'second_total', 'first_cutoff',
                     'second_cutoff', 'feasible', 'pass', 'depth', 'optimal_starts',
                     'round_limit', 'minimum_cost', 'questions_in_plan', 'adversary_nodes'])
    for c, r, u, v, count, passed, starts in EXAMPLES:
        n = len(c)
        plan = upper(n, c, r, u, v)
        cert = lower(n, c, r, u, v)
        totals = [0, 0]
        reached = set()
        examples = [None, None]
        for serial, x in enumerate(tables(c, r), 1):
            yes = accepts(c, x, u, v)
            totals[yes] += 1
            at, seen = len(plan)-1, set()
            while at > 0:
                reached.add(at)
                step = plan[at]
                i = step[0]
                assert i not in seen
                seen.add(i)
                at = step[x[i]+1] if x[i]+1 < len(step) else 0
            assert (at == -1) == yes and len(seen) <= n-2
            if len(seen) == n-2 and examples[yes] is None:
                examples[yes] = serial
        assert sum(totals) == count and totals[1] == passed
        assert len(reached) == len(plan)-1 and all(examples)
        ledgers[n] = dict(c=c, r=r, u=u, v=v, count=count, passed=passed,
                          starts=starts, examples=examples, plan=plan, cert=cert)
        for rounds in range(1, n-1):
            writer.writerow([n, ' '.join(map(str, c)), r, sum(c)-r, u, v, count, passed, n-2,
                             starts, rounds, n-2 if rounds == n-2 else n-1, len(plan)-1, len(cert)-1])
    data = json.dumps(ledgers, separators=(',', ':'))
    script = ('// Generated from the synthetic RoundUpper and RoundCase proofs by round_export.py.\n'
              "'use strict';\nconst roundBooks = "+data+";\n"
              "if (typeof module !== 'undefined') module.exports = roundBooks;\n")
    return {'rounds-data.js': script, 'rounds.csv': out.getvalue()}


def main():
    if not __debug__:
        raise SystemExit('Use Python without -O.')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write', action='store_true')
    args = ap.parse_args()
    for name, body in export().items():
        path = WEB / name
        if args.write:
            path.write_bytes(body.encode())
        assert path.read_bytes() == body.encode(), path
        print(path.name, path.stat().st_size, 'bytes')
    print('PASS')


if __name__ == '__main__':
    main()
