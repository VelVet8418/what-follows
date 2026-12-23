# 八列，五问，两封信 · Eight columns suffice

**合成账本。** 八列 A 到 H 的合计依次是 **9、7、7、6、3、2、2、1**。两组的全年总数是 13 和 24。第一组最旺三列合计要达到 13，第二组最旺三列合计要达到 19，两条都满足才通过。两组选的三列可以不同。每问一列，就知道该列的两组数。所有符合合计的非负整数填法都可能出现。

逐列问，最坏 **五问** 就够。若只能发两封信，第二封可以根据第一封的全部回信来写，最坏仍要 **七问**。提前固定名单或只许从最大容量往下问，也都要七问。[Lean 证明](formal/EightExact.lean)把两问差距可达到的范围推进到每个 $m\ge8$。[六列最多多问一次](SIX.md)，七列仍待解决。

**关键是等号。** 前五列的容量和恰好是 $32=13+19$。当两组使用的三列有交集时，它们能把前五列用满。换成严格大于，即两道门槛的和超过前五列容量，这条路就断了。[严格情形](SUPPORTS.md)下九列才首次出现两问差距。

**试一封信。** 若先问 A 到 E，回信是 $0,0,5,6,0$，剩下两单位要放在 F、G、H。六问预算只剩一问。问 F，回零，G、H 既可以是 $(2,0)$，也可以是 $(1,1)$。前者通过，后者第一组有四个正数。问 G 同理。问 H，回零，F、G 也有这两种可能。难点在于对每一种首批名单都找到一封这样的回信。

## What is proved

For each feasible first row $x$, the second is $y=c-x$. Write $T_j$ for the sum of the $j$ largest values. The decision is $T_3(x)\ge13$ and $T_3(y)\ge19$. In [the shared model](../formal/TwoBatch.lean), thresholds are strict integer caps 12 and 18. A whole column costs one, repeated visits count, and either list may be empty. All costs are deterministic worst-case optima. The following ledgers are synthetic.

| Capacities | First total and threshold | Second threshold | Sequential $D$ | Two lists $B_2$ | Fixed $F$ | Prefix $P$ | Passing / feasible |
|---|---:|---:|---:|---:|---:|---:|---:|
| [9 7 7 6 3 2 2 1](formal/EightExact.lean) | 13 | 19 | 5 | 7 | 7 | 7 | 46 / 14,536 |
| [6 5 5 3 3 2 2 1](../gap/TWO_GATES.md) | 11 | 12 | 5 | 6 | 7 | 7 | 16 / 6,160 |
| [6 5 5 3 3 2 2 1 1](../triple/nine/) | 11 | 12 | 5 | 7 | 7 | 7 | 17 / 11,234 |

The second row is also checked directly by [the deletion checker](check_nine.py). It deletes a unit column from the third. The first uses different capacities and different margins. At equality the same positive positions can behave differently. For example, compare the first rows $(3,7,0,0,3,0,0,0)$ and $(4,6,0,0,3,0,0,0)$. Both have peak 13. The second peaks are 19 and 18.

## Recognizing the 46 passing rows

Since the first threshold is the entire first total, at most three entries of $x$ can be positive in a passing row. Let $I$ cover them with three positions, and let $J$ be a second-row triple reaching 19. The capacity of $I\cup J$ must be at least 32.

* **A positive among F, G, H.** A union of five or fewer positions containing any of these columns falls short of 32. Thus $I$ and $J$ are disjoint. Test whether the three capacities in $I$ reach 13 and the largest three outside $I$ reach 19. The ten possibilities are AEF, AEG, AEH, AFG, BDF, BDG, BDH, CDF, CDG, CDH. Every feasible allocation on one of them passes. With a positive outside A–E they give 32 rows.
* **Only A through E used.** If the triples meet, their union must be exactly A through E. Equality forces both positions of $I\setminus J$ to be full. If the triples are disjoint, the previous list still applies, leaving only BD and CD, both full. Conversely, two full positions among A through E leave all 19 units of the second row on these five positions concentrated on at most three. This suffices provided $x$ has at most three positives. There are the two full pairs and two rows each on ABE, ACE, ADE, BCE, BDE and CDE. This gives 14 further rows.

[EightSupports](formal/EightSupports.lean) proves the equivalent test using ten unrestricted triples and eighteen alternatives with a specified full pair. Alternatives can overlap. The counts above group rows by their actual nonzero positions.

## A depth-five strategy

Letters in a test denote *first-row answers*. Read D. Write $d$ for the reply at D to distinguish it from the optimal cost. For $d\le2$ read A and E. Otherwise read B and C. Each path lists the questions in order. For the last two paths put $z=(B=0\text{ or }C=0)$ and $s=d+B+C$.

| Condition | Path | Pass | Fail |
|---|---|---:|---:|
| $d\le2$, $A\in\{0,3\}$ | DAEBC | 4 | 2,602 |
| $d\le2$, $A\notin\{0,3\}$ | DAEFG | 11 | 6,254 |
| $d\ge3$, $z$ and $s=11$ | DBCFG | 12 | 72 |
| Remaining cases | DBCAE | 19 | 5,562 |

The acceptance rules on these paths use only what has been read.

1. **DAEBC.** Require $d=0$, $E=3$, $\max(B,C)=7$ and $A+B+C=10$.
2. **DAEFG.** Accept if $d\le1$, $A=9$ and $E=3$. Also accept at $d=0$ if either $A+E=11$ and $\max(F,G)=2$, or $A=9$, $E=0$ and $F+G=4$.
3. **DBCFG.** Require $\max(F,G)=2$.
4. **DBCAE.** Require $z$ and at least one of the following conditions.
   * $s\ge12$ and $A=E=0$.
   * $s=10$, $E=3$ and $d\in\{3,6\}$.
   * $d=6$, $A=4$ and $E=3$.

[EightPlan](formal/EightPlan.lean) proves both implications between these tests and the peak decision, and constructs the tree. Its paths never ask H, so the first seven positions also suffice as a fixed prefix.

## Why no two lists of total length six work

The [nineteen sample rows](formal/EightReplies.lean) give a small certificate. All pass. For each first set $Q$ of at most six columns, choose one attainable answer vector $r$. To defeat **every** second list, it suffices to verify

$$
\forall\{i,j\}\subseteq [8]\setminus Q,\quad
\exists x\text{ in the sample with } x_Q=r
\text{ admitting a decision-changing unit transfer between }i,j.
$$

The reply $r$ stays fixed across all pairs. The row $x$ can depend on the pair. For the example with $Q=$ ABCDE, $r=(0,0,5,6,0)$, the three pairs FG, FH, GH are covered by two passing rows with final triples $(2,0,0)$ and $(0,2,0)$.

The Lean kernel checks all $1+8+28+56+70+56+28=247$ first sets, including the empty one. [EightExact](formal/EightExact.lean) passes from sets to lists with possible repetitions. At least two columns remain unread under budget six. On their pair the two feasible rows give identical answers to both lists and opposite decisions. Seven queries suffice by the fixed prefix above. The [rank-three upper bound](../triple/FORMAL.md) turns $B_2\ge7$ into $D\ge5$. Together with the tree this proves all four costs.

The theorem `Transfers.Eight.sharp_from_eight` uses the [nine-column proof](../triple/nine/NineExact.lean) and the [family from ten on](../triple/lower/FORMAL.md). For every $m\ge8$ the smallest uniform allowance in $B_2\le D+\text{allowance}$ is two. For $m\le5$, depth at most two fits in two batches, and at greater depths asking $m-1$ columns costs at most $D+1$.

## Reproduce

From the repository root, with Python 3.10 or later and assertions enabled, run

~~~sh
python -B tourism/adaptivity/batches/extensions/check_eight.py
python -B tourism/adaptivity/batches/extensions/check_nine.py
python -B tools/check.py --track proofs --proofs-only --lean lean
~~~

The [first checker](check_eight.py) reads each of the 14,536 feasible rows along its actual path. It checks the nineteen-row certificate directly and compares [projections](../../../../notes/sharp/check_sharp.py), [reply partitions](check_partitions.py) and [unit transfers](search_two.py). The largest shortest certificate costs three. Every one of the 255 proper first sets has optimal worst-case total cost seven if that first set is prescribed. The full set costs eight. Row counts, path frequencies and the first-set distribution are Python results. The [certificate cost](formal/EightCert.lean), four strategy optima and uniform sharpness are Lean results.

The pinned toolchain is Lean 4.37.1. [Module order](formal/MODULES.txt) includes the dependencies. No server, API or C compiler is needed for these checks. The search that found this example is documented [separately](LEADER.md). See also a [sufficient condition for a one-question bound](THIRD.md) for an arbitrary second rank. This work was AI-assisted. Independent human replication is welcome.
