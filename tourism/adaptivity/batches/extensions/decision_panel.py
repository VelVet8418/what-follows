"""Reconstruct all three synthetic inputs from public facts, offline.

The input constructor sees the public margins and partial replies only.
The game graph has no costs, minimizers or preferred first questions.
SPDX-License-Identifier: MIT
"""
from collections import Counter
from functools import cache
from hashlib import sha256
import json

from decision_bank import Game, LETTERS, ledger, load, stats

ARMS = ('bare', 'counts', 'network')


def digest(*parts):
    return sha256(repr(parts).encode()).hexdigest()


class Questions:
    """Build an anonymous decision graph for a set of compatible rows."""
    def __init__(self, game):
        self.game = game
        self.names = {}
        self.edges = {}
        self.node = cache(self._node)

    def option(self, mask, i):
        groups = [mask & b for b in self.game.cells[i].values() if mask & b]
        if len(groups) == 1:
            return None
        return tuple(sorted({self.node(g) for g in groups if self.game.mixed(g)}))

    def _node(self, mask):
        assert self.game.mixed(mask)
        opts = {o for i in range(8) if (o := self.option(mask, i)) is not None}
        spec = tuple(sorted(opts))
        assert spec
        if spec not in self.names:
            key = len(self.names)
            self.names[spec] = key
            self.edges[key] = spec
        return self.names[spec]

    def graph(self, key, mask, hidden):
        root = {LETTERS[i]: self.option(mask, i) for i in hidden}
        assert None not in root.values()
        used = set()

        def visit(n):
            if n in used:
                return
            used.add(n)
            for opt in self.edges[n]:
                for j in opt:
                    visit(j)

        for choice in root.values():
            for n in choice:
                visit(n)

        def order(obj):
            return digest(key, obj, 'DAG-panel')

        ids = {n: j+1 for j, n in enumerate(sorted(used, key=order))}

        def rename(choice):
            return sorted(ids[n] for n in choice)

        cols = {a: rename(opt) for a, opt in root.items()}
        nodes = {str(ids[n]): sorted([rename(opt) for opt in self.edges[n]], key=order)
                 for n in sorted(used, key=ids.get)}
        return {'root': cols, 'nodes': nodes}


def solve(graph):
    """Value and structural signature from the supplied graph alone."""
    @cache
    def node(n):
        options = [choice(o) for o in graph['nodes'][str(n)]]
        return min(a for a, _ in options), digest(*sorted(b for _, b in options))

    def choice(opt):
        children = [node(n) for n in opt]
        return (1+max((a for a, _ in children), default=0),
                digest(*sorted(b for _, b in children)))

    starts = {a: choice(o) for a, o in graph['root'].items()}
    assert node.cache_info().currsize == len(graph['nodes'])
    costs = {a: v for a, (v, _) in starts.items()}
    fingerprint = digest(*sorted(b for _, b in starts.values()))
    return costs, fingerprint


def prompt(c, r, u, v, known):
    given = ','.join(f'{a}={b}' for a, b in known.items())
    caps = ','.join(map(str, c))
    return (f"合成决策题。八列A到H的容量c为{caps}。"
            f"两行非负整数x,y逐列满足x+y=c，x总数{r}。"
            f"若x最大三项的和至少{u}，且y最大三项的和至少{v}，则通过，否则失败。两行可选择不同的三列。"
            f"现在已知x的{given}，仍有通过和失败两种可能。每问一个未知列就得到这一列的x和y，"
            "之后可根据所有已知答案逐次选下一列，直到能对所有相容填法确定是否通过。"
            "目标是使最坏情况下还需要的提问次数最少。选择下一列，并给出从当前状态开始的最优最坏次数（含本次，不计已知列）。"
            "若多列同样最优，任选一列。只输出一个JSON对象，column字段为一个大写字母，depth字段为整数。")


def assisted(raw, summary):
    table = '\n'.join(a+' '+','.join('/'.join(map(str, t)) for t in vals if t[1]*t[2])
                      for a, vals in summary.items())
    return (raw+'\n下面提供一步枚举结果，每一行依次给出待选列和所有仍不能判定的回复，每项是“回复值/通过的填法数/失败的填法数”。'
            '未列出的回复都已能直接判定。一列若无项目说明读该列一定能判定。读完第一列仍不确定时可针对具体回复另选下一列。'
            '余下提问次数由最坏分支决定，填法多不一定需要更多提问。请直接给出同一格式的JSON。\n'+table)


def graph_prompt(graph):
    def show(vals):
        return ','.join(map(str, vals)) or '-'
    first = ' '.join(a+'='+show(v) for a, v in graph['root'].items())
    lines = '\n'.join(a+' '+' | '.join(map(show, opts)) for a, opts in graph['nodes'].items())
    return ('合成决策题。已把所有仍有两种结果的状态整理为无环图。你在每个状态自选一个问题，每问一次花费1。'
            '对手可选该问题下任何一个后继编号，之后由你在相应状态继续选问题。横杠表示提问后必结束。'
            '同一行用竖线分隔你可以选择的问题，逗号分隔对手可以选择的后继。'
            '因此每个问题的代价是1加后继状态代价的最大值，无后继时是1。状态代价为其各问题代价的最小值。'
            '求起点最优问题的字母和最优最坏提问次数，含起点本次。多解任选。只输出一个JSON对象，'
            'column字段为一个大写字母，depth字段为整数。\n起点 '+first+'\n'+lines).strip()


def inputs(builder, key, letters, values):
    game = builder.game
    cols = [LETTERS.index(a) for a in letters]
    hidden = [i for i in range(8) if i not in cols]
    mask = game.compatible(cols, values)
    assert game.mixed(mask)
    graph = builder.graph(key, mask, hidden)

    def order(seed, obj):
        return digest(key+seed, obj, 'relabel-v1')

    display = dict(zip(LETTERS, sorted(LETTERS, key=lambda a: order('position', a))))

    def relabel(row):
        return dict(sorted((display[k], v) for k, v in row.items()))

    cap = tuple(relabel(dict(zip(LETTERS, game.c))).values())
    known = relabel(dict(zip(letters, values)))
    raw = prompt(cap, game.r, game.u, game.v, known)
    sheet = assisted(raw, relabel(game.summary(mask, hidden)))
    nums = sorted(map(int, graph['nodes']), key=lambda j: order('node', j))
    indices = {j: i+1 for i, j in enumerate(nums)}

    def mapped(opt):
        return sorted((indices[j] for j in opt), key=lambda j: order('reply', j))

    nodes = {str(indices[j]): sorted([mapped(o) for o in graph['nodes'][str(j)]],
                                     key=lambda o: order('option', o)) for j in nums}
    root = {k: mapped(v) for k, v in relabel(graph['root']).items()}
    shown = dict(root=root, nodes=nodes)
    texts = dict(bare=raw, counts=sheet, network=graph_prompt(shown))
    return texts, display, shown


def panel():
    facts = [r for r in load() if int(r['panel'])]
    for z in range(3):
        maker = Questions(Game(*ledger(z)))
        for row in sorted(facts, key=lambda t: t['id']):
            if int(row['z']) != z:
                continue
            key = row['id']
            texts, mapping, graph = inputs(maker, key, row['known'], list(map(int, row['values'].split())))
            costs, sig = solve(graph)
            actual = {a: costs[b] for a, b in mapping.items() if b in costs}
            assert actual == {a: int(row['cost_'+a]) for a in LETTERS if row['cost_'+a]}
            yield key, texts, mapping, sig, len(graph['nodes'])
        maker.node.cache_clear()


def manifest(requests):
    body = ''.join(f'{key} {arm} {sha256(requests[key, arm].encode()).hexdigest()}\n'
                   for key, arm in sorted(requests))
    return sha256(body.encode()).hexdigest()


def holdout():
    """An additional panel from a different range of public margins."""
    for row in load('decision-holdout.csv'):
        key = row['id']
        c = tuple(map(int, row['capacities'].split()))
        r, u, v = map(int, (row['R'], row['U'], row['V']))
        game = Game(c, r, u, v)
        cols = tuple(LETTERS.index(a) for a in row['known'])
        reply = tuple(map(int, row['values'].split()))
        assert max(c) <= 6 and 1 <= len(cols) <= 3
        assert key == digest(c, r, u, v, cols, reply, 'fresh-v1')[:16]
        group = game.compatible(cols, reply)
        costs = {a: game.choice(group, j) for j, a in enumerate(LETTERS) if j not in cols}
        assert None not in costs.values() and len(set(costs.values())) == 2
        desc = game.describe(cols, reply, group, costs)
        assert {k: str(v) for k, v in dict(id=key, **desc).items()} == row
        assert len(row['optimal']) <= 2
        builder = Questions(game)
        texts, mapping, graph = inputs(builder, key, row['known'], reply)
        values, sig = solve(graph)
        assert {mapping[a]: n for a, n in costs.items()} == values
        assert len(texts['network']) <= 11000
        yield key, texts, mapping, sig, len(graph['nodes'])
        game.value.cache_clear()
        builder.node.cache_clear()


HASHES = {
    'initial': 'fd346495f945b6895dbcdff3ff2ef2294b591a8473cfcddbee2b4e6a5acde0f7',
    'holdout': '4a3ad22761af10a654526644d263fb175fcf9093265a458805610cf4ad6bda6c',
}


def verify():
    requests = {}
    seen = set()
    for name, items, cases, shapes in (('initial', panel, 144, 41), ('holdout', holdout, 72, 72)):
        block = {}
        signatures = Counter()
        for key, texts, display, sig, size in items():
            assert sig not in seen
            signatures[sig] += 1
            for arm, text in texts.items():
                assert (key, arm) not in requests and key not in text
                block[key, arm] = text
        assert len(block) == 3*cases and len(signatures) == shapes
        assert manifest(block) == HASHES[name]
        print(name, 'prompts', len(block), 'graph signatures', len(signatures),
              'largest group', max(signatures.values()), 'manifest', manifest(block))
        seen.update(signatures)
        requests.update(block)
    rows = load('decision-holdout.csv')
    assert Counter(int(q['depth']) for q in rows) == {2: 16, 3: 24, 4: 24, 5: 8}
    print('holdout', stats(rows), 'distinct capacities', len({r['capacities'] for r in rows}))
    return requests


if __name__ == '__main__':
    import argparse
    if not __debug__:
        raise SystemExit('Use Python without -O.')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--prompts', help='save synthetic inputs to a new JSONL file')
    args = ap.parse_args()
    requests = verify()
    if args.prompts:
        with open(args.prompts, 'x', encoding='utf8') as stream:
            for (key, arm), question in sorted(requests.items()):
                print(json.dumps(dict(id=key, arm=arm, prompt=question), ensure_ascii=False), file=stream)
    print('PASS')
