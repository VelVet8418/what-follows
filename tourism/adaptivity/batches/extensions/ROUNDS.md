# 少寄一封，多问一次 · One letter less costs one extra query

[互动题](https://velvet8418.github.io/what-follows/rounds.html) · [Play in English](https://velvet8418.github.io/what-follows/rounds.html?lang=en) · [25 costs in CSV](../../../../docs/rounds.csv) · [Lean theorem](formal/RoundSharp.lean) · [Other search results](data/)

**五个最小规模。** 已知每月合计与两组全年总数。每组独立选最忙的三个月，判断二者能否同时过线。每问一个月花一枚邮票，一封信可以问多个月。后面的信可以根据回信改写。对于 $d=3,4,5,6,7$，恰好 $d+2$ 个月就能出现如下现象。逐次只需 $d$ 问，但想在最坏情形保证不超过 $d$ 问，就必须允许 $d$ 轮。少一轮要多问一次，再少几轮也只多问一次。这里所有账都是合成例子。

## Five witnesses

Column totals $c$ and first-row total $R$ are public. The unknown first row $x$ ranges over all integer vectors $0\le x\le c$ of sum $R$. Set $y=c-x$. A pass requires $T_3(x)\ge U$ and $T_3(y)\ge V$, where $T_3$ sums the largest three entries. The two triples need not agree. The underlying `voteN` uses strict caps $U-1,V-1$. A query discloses both entries of a column. Costs are worst-case numbers of queries for deterministic exact decisions.

| $c$ | $R$ | $U$ | $V$ | Pass / feasible | First query | Optimal costs for 1, 2, …, $d$ rounds |
|---|---:|---:|---:|---:|---|---|
| 4 3 3 2 1 | 4 | 4 | 8 | 26 / 48 | B or C | 4, 4, **3** |
| 5 4 3 3 2 1 | 9 | 8 | 9 | 25 / 382 | C or D | 5, 5, 5, **4** |
| 6 5 4 4 3 2 2 | 12 | 10 | 12 | 202 / 3,845 | C or D | 6, 6, 6, 6, **5** |
| 6 6 6 5 5 4 3 2 | 16 | 14 | 16 | 450 / 54,260 | A, B or C | 7, 7, 7, 7, 7, **6** |
| 8 8 7 6 5 5 4 3 2 | 15 | 14 | 21 | 862 / 206,032 | G only | 8, 8, 8, 8, 8, 8, **7** |

A is the first displayed column. More rounds cannot improve the last entry. Row counts and the complete first-query sets come from [enumeration](check_rounds.py). The cost vectors and minimum dimensions are proved in Lean. Only 6,036 of the 206,032 feasible rows take all seven questions in the supplied nine-column plan. This frequency describes that plan, without assigning a probability law to the input.

### A short check by hand

[Ask about A through G together](https://velvet8418.github.io/what-follows/rounds.html?lang=en&n=9&mail=ABCDEFG#play). The keeper can return $0,0,7,0,0,5,1$. This leaves two nights for H and I. Splits $(0,2)$ and $(1,1)$ give first peaks 14 and 13. The other peak is 22 in both. Seven stamps are gone. This one reply defeats this letter. The certificate below handles every letter and every continuation.

## Why an entire round can be essential

Let $B_a$ be the minimum cost using at most $a$ rounds. One round is a fixed list. Two rounds coincide with the two-batch definition. At cost $d$, allowing $d$ rounds is equivalent to ordinary adaptive questioning. The [model](formal/RoundModel.lean) and [tree conversion](formal/RoundTree.lean) allow empty lists, repetitions, arbitrary answer-dependent lengths and early stopping.

Write $N(q)$ for impossibility with $q$ questions in $q-1$ rounds, and $S(q)$ for impossibility even with fully sequential access. In a mixed state with $q\ge2$, certify $N(q)$ as follows.

1. For every single first query exhibit a reply giving $N(q-1)$, or the stronger $S(q-1)$.
2. For every distinct first pair exhibit a joint reply giving $S(q-2)$. A strong single already handles all pairs containing it. When both singles use only the round obstruction the pair may require a different reply.

These conditions are also necessary. Starting with the pair leaves enough rounds to ask every remaining question separately. Conversely any longer first list can be simulated by asking its first pair together and all its remaining questions individually. Questions whose answers are already known may be deleted. The [general reduction](formal/RoundDelay.lean) and [local rule](formal/RoundBarrier.lean) justify these steps. Leaves have two feasible rows with identical observed entries and opposite decisions.

For the upper bound a [checked tree](formal/RoundUpper.lean) asks one question at a time. The kernel checks bounds on the two peaks at the stops. For the lower bound the [certificate verifier](formal/RoundLower.lean) applies the local rules. The [five proofs](formal/RoundSharp.lean) combine the two. The $d-1$ round obstruction rules out depth $d-1$ and hence proves the full sequential minimum $D=d$. A single fixed list containing all but one column always works by subtraction, in any order. Therefore each $1\le a<d$ costs exactly $d+1$, including fixed and two-batch strategies. A smaller instance would have at most $d+1$ columns and fit that single list in $d$ queries.

The adjacent case is different. With four columns and these two top-three tests, [a depth-two tree can always be replaced by a fixed pair](formal/FourDepth.lean). That theorem allows zero capacities. It makes no claim about depth two on larger slices.

## Independent checks

Run from the repository root with Python 3.10+ and Node.js. The Lean command uses the pinned Lean 4.37.1.

~~~sh
node tests/rounds.js
python -B tourism/adaptivity/batches/extensions/round_export.py
python -B tourism/adaptivity/batches/extensions/check_rounds.py --full --detail
python -B tools/check.py --track proofs --proofs-only --lean lean
~~~

* [The exporter](round_export.py) reads the five `RoundUpper` and five `RoundCase` sources, checks each branch and replays every numbered row. By default it compares the generated bytes with the committed data. Use `--write` to regenerate them.
* [The browser test in Node](../../../../tests/rounds.js) visits all 264,567 rows, computes both peaks by explicit triples, and checks all 46,984 legal nonempty batches at 5,616 distinct certificate nodes. It also checks both terminal witnesses, unranking and the CSV. No network or packages are needed.
* [The Python search](check_rounds.py) independently partitions passing rows by their replies. Bounded composition counts distinguish pure from mixed groups. It reads neither the browser data nor a preselected strategy.
* The arithmetic and decision model are mathematical assumptions. No demand estimates, novelty claim or independent human validation follow from the formal results.

**How large must the capacities be?** [Two finite searches](ROUND_GRIDS.md) find minimum largest capacities 5, 6, 6 and 8 for six through nine columns with $A=D=m-2$. The [individual results](data/round-witnesses.csv) include all four seven-round examples through capacity 8 on nine columns.

**Open challenge.** Can ten positive columns with two top-three tests require all eight rounds at cost eight? An instance, a proof excluding a class, a shorter proof for one of the five witnesses or an independent implementation would all help. [Join the discussion](https://github.com/VelVet8418/what-follows/discussions/11).
