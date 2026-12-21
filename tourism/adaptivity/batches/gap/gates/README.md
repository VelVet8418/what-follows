# 十三列，三种代价 · Thirteen columns, three penalties

**合成账本。** 店主只回两封信，问一列花一枚邮票。桌上有三本账，都有十三列。每本账的第一组总数都是 19，两组各取最旺四列，门槛分别是 19 和 20，含等号。前七列合计始终为 `7 7 6 6 6 3 3`。把末尾一列的容量从 2 改成 1，第二组总数也随之减少一。三本账分两批问，每本都要十枚邮票。能根据每次回答再问下一列时，最低预算却从九枚降到七枚。

| Last six column totals · 最后六列 | Second total · 第二组总数 | Feasible | Pass | Sequential $D$ | Two lists $B_2$ | Fixed $F$ | Prefix $P$ | Loss $B_2-D$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `2 2 2 2 2 1` | 30 | 7,621,525 | 41 | 9 | 10 | 12 | 12 | 1 |
| `2 2 2 2 1 1` | 29 | 5,547,784 | 36 | 8 | 10 | 11 | 11 | 2 |
| `2 2 2 1 1 1` | 28 | 4,011,983 | 31 | 7 | 10 | 10 | 10 | 3 |

[Lean 4.37.1](GatesExamples.lean) 核验四项最优成本。[计数程序](../count_transcripts.py)算出可行表和达标表总数。这些是同一列数下的不同问题。若保持容量为 2 的列数不变、依次增加容量为 1 的列，得到[另一组比较](../TWO_GATES.md)。其中逐问和固定成本不变，两批成本逐次增加。

[寄出第二封信](https://velvet8418.github.io/what-follows/six.html#thirteen) · [Try the second letter](https://velvet8418.github.io/what-follows/six.html?lang=en#thirteen). In this game the first letter asks F and G and the home counts are both zero. Every choice of seven more columns leaves a passing and a failing ledger with identical replies. [Replay a pair](https://velvet8418.github.io/what-follows/six.html?units=3&letter=ABCDEHI&sent=1&lang=en#thirteen) or run `node tests/thirteen.js --full` from the repository root. The proof below covers every possible first list.

## What the proof covers

Fix a common peak length $r\ge3$ and put $n=r-1$. Use $n-1$ columns of capacity $n+4$, then $n$ of capacity $n+3$, two of capacity 3, $q\ge n$ of capacity 2 and $t\ge1$ of capacity 1. The [written proof](../TWO_GATES.md) calls the five blocks $B,A,G,O,L$. The two members of $G$ are the gates.

For $s=n(n+3)$ the first row totals $s+1$. Both rows have nonnegative integer entries. Their largest $r$ entries must sum to at least $s+1$ and $s+2$, respectively, with potentially different witnessing sets. The shared [voteN](../../../general/Top.lean) uses strict caps $s$ and $s+1$. One first-row reply reveals the whole column because the column total is public. These are deterministic worst-case costs over feasible rows. Repeats count. Computation on replies is free.

The results in [GatesExact.lean](GatesExact.lean) are in the namespace `Transfers.Gates`.

| Theorem | Scope |
|---|---|
| `equal_rank_gap` | For every allowed order of the blocks, $D=q+r$, $B_2=D+\min(r-1,t)$ and $F=P=D+r-1$. The prefix follows this order. |
| `every_loss` | Fix $1\le e\le r-1$. At every $m\ge 3r-2+e$, set $t=e$, $q=m-2r+1-e$. This realizes $D=m-r+1-e$, $B_2=m-r+1$, $F=P=m-e$. |
| `every_dimension` | For $m\ge4r-3$, a positive-capacity example attains $B_2-D=r-1$. |
| [`Examples.nine_columns`](GatesExamples.lean) | The nine-column ledger is also obtained by substituting $r=3,q=t=2$. The [earlier proof](../../triple/nine/) uses a finite coverage argument. |
| [`Examples.thirteen_columns`](GatesExamples.lean) | The four optima in each row of the table above follow by substitution. |

The construction gives a **lower bound** for any allowance meant to cover all tables. For common rank three the [uniform upper bound](../../triple/FORMAL.md) also has a Lean proof. For larger common ranks the matching general upper bound still uses the [written long-prefix argument](../../higher/LONG_PREFIX.md). The smallest dimension for a given loss remains a separate problem.

## Where to check the argument

1. [Board](GatesBoard.lean) sets up the blocks. [Mass](GatesMass.lean) bounds the capacity of a list using the excess over two. The two witnesses must be disjoint and the first support has exactly $r$ members.
2. [Inner](GatesInner.lean) and [Outer](GatesOuter.lean) prove the distinctions needed by the strategies. On a passing row the sum at the gates is zero, three or at least four. [Cover](GatesCover.lean) shows when a transcript certifies success, including the one free unit outside the core.
3. [Route](GatesRoute.lean) and [Tree](GatesTree.lean) build the sequential strategy. The tree may read an extra block on an impossible reply. It always stays within budget. [Letters](GatesLetters.lean) chooses the second list by the sum at the gates. For a passing row this agrees with the three cases in the written plan. The Lean strategy can choose differently on replies that already force failure.
4. [Rows](GatesRows.lean) and [Cells](GatesCells.lean) construct enough passing inputs to force questions. [Fixed](GatesFixed.lean) separates pairs of hidden columns. [Reserve](GatesReserve.lean) realizes the sequential adversary on a feasible row, even when questions repeat.
5. [Force](GatesForce.lean) handles the tight boundary in Section 4. Suppose a short transcript misses a value of at least two. Any hidden zero would allow a change of verdict by moving one unit. Thus only positive positions are hidden. There are at least $r$ hidden positions and exactly $r$ positive ones, so **every positive is hidden**. A known positive reply rules this out. A second passing row with the same replies can also rule it out by putting a large value and a zero on two of those positions.
6. [Branch](GatesBranch.lean) fixes one continuation for all rows giving the same first reply. [Whole](GatesWhole.lean), [Sparse](GatesSparse.lean) and [Batch](GatesBatch.lean) handle cases A, B–C and D, respectively. In case D, placing the last outside unit in a side column would give a value of one where every passing positive must be at least two.

## Reproduce

Run at the repository root with Python 3.10+ and Lean 4.37.1.

```sh
python -B tourism/adaptivity/batches/gap/check_two_gates.py
python -B tourism/adaptivity/batches/gap/count_transcripts.py
python -B tools/check.py --track proofs --proofs-only
```

The third command also checks the other decision-tree modules. To review a smaller build, [MODULES.txt](MODULES.txt) lists just the dependencies for these examples, relative to `tourism/adaptivity/`. Compile in order with an empty directory for the compiled modules and that directory on `LEAN_PATH`. The final theorem reports use only the standard principles `propext`, `Classical.choice` and `Quot.sound`.

The general cost proofs use no search over input tables. The five-pattern counts in the written argument and all table counts above have separate computational checks. This is AI-assisted work. The two programs were developed inside the project. Independent human review is open, especially for the [matching of observations to the formal model](https://github.com/VelVet8418/what-follows/discussions/7).
