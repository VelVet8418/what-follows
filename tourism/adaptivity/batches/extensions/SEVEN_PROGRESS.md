# Seven columns · 还差哪一步？

**若两批比逐次多问两次，只可能是逐次四问、两批六问。** 七列须全部为正，两行的门槛都须严格低于各自总数。这个必要条件不限制容量大小、列序或门槛的整数取值。是否存在这样的反例仍然开放。

## What has been proved

Take any seven public capacities $c_i\ge 0$ and complementary nonnegative integer rows $x+y=c$. Write $R=\sum x_i$, $S=\sum y_i$. Each query discloses one full column. Pass if the largest three entries in each row sum to at least $U$ and $V$ respectively. The rows may use different triples. Every feasible table must be classified correctly. $D$ and $B_2$ are the minimum worst-case costs with sequential queries and with two lists. Lean's `voteN` uses strict comparisons with $U-1,V-1$.

| Assumption | Conclusion | Lean entry point |
|---|---|---|
| A zero capacity | $B_2\le D+1$ | [Seven.zero](formal/SevenSort.lean) |
| $U\ge R$ or $V\ge S$ | $B_2\le D+1$ | [Seven.tight_gap](formal/SevenSort.lean) |
| $D\ne4$ | $B_2\le D+1$ | [Seven.gap_except_four](formal/SevenGeneral.lean) |
| $B_2\ge D+2$ | After sorting, all capacities are positive, $U<R$, $V<S$, $(D,B_2)=(4,6)$ | [Seven.remaining](formal/SevenGeneral.lean) |

**Why four?** Two questions already fit in two lists. At depth at least five, knowing six columns determines the seventh by subtraction. At depth three, the new step is to show that after the first reply a suitable *fixed* list of at most three further columns suffices in the double-strict case. The tight-threshold case has a separate proof. At depth four, an example would need to defeat every two-list strategy costing five. A single fixed list of six always works.

## Proof map

1. [ColumnTransport](formal/ColumnTransport.lean) and [ColumnSort](formal/ColumnSort.lean) transport the tree and the lists through a reindexing. A publicly zero column can be dropped and the [six-column bound](SIX.md) applied.
2. **Equality with a row total.** A passing row with $U=R$ has at most three positive entries. [SevenScreen](formal/SevenScreen.lean) studies the possible supports. The remaining configurations give constraints on pairs among five columns. [SevenGraphEnd](formal/SevenGraphEnd.lean) proves these constraints incompatible using [a propositional lemma](formal/SevenGraphLogic.lean). [SevenTight](formal/SevenTight.lean) exchanges the rows to cover $V=S$. A cutoff above the total precludes passage.
3. **Both cutoffs below the totals.** In a depth-three tree, fix the first answer and consider how the last question can depend on the second answer. [SevenJump](formal/SevenJump.lean) and [SevenExtreme](formal/SevenExtreme.lean) restrict changes of the decision. [SevenFixed](formal/SevenFixed.lean) gives a fixed continuation for that branch. [SevenStrictThree](formal/SevenStrictThree.lean) puts the branches together.
4. [SevenGeneral](formal/SevenGeneral.lean) combines both arguments. Its `of_strict_four` theorem specifies the **missing hypothesis** that would settle this dimension. It does not establish that hypothesis.

The [seven-column example](ROUNDS.md) with $D=5$ and $B_2=6$ shows that the worst penalty is at least one. [Eight columns](EIGHT.md) suffice for two. The seven-column maximum is still either one or two.

## A further exclusion by finite arguments

Let $q$ be the smallest capacity and $p$ the second smallest, counting repetitions. Put $L=R-U$, $K=S-V$ and $B=L+K$. Any example still capable of a two-question gap must satisfy

$$
B\ge p+q+1.
$$

The [proof map](seven/) combines mathematical arguments with finite program checks. Below $p+q$ the witnessing triples must be disjoint. At equality they can intersect in only one position. When $p=q$, [one-unit](seven/ONE.md), [two-unit](seven/TWO.md) and [small-parameter](seven/FINITE.md) arguments finish the cases left by the [earlier reductions](seven/BALANCED.md). The five small pairs alone use 5,335 sorted tails, with arbitrary large capacities represented by bounded data.

For $p>q$, order the slacks so $L\le K$. The [equality cases](seven/#cases-on-the-first-overlap-boundary) include [the unit minimum](seven/LAST_UNIT.md), [two units](seven/SHORT_TWO.md) and [one unit below both minima](seven/SHORT_ONE.md). The last argument uses a separate compression for $(p,q)=(3,2)$ and a final test on ten abstract patterns for $p\ge4$. The bound on $B$ depends on these reductions and has no Lean certificate. The general problem for $B>p+q$ remains open.

From the repository root use Python 3.12 for the 38 programs.

~~~sh
python -B tourism/adaptivity/batches/extensions/seven/verify.py --jobs 3
~~~

## Computation and replication

The [search table](data/README.md) gives the exact limits of three overlapping finite searches. A zero count applies only to the stated range. The reduction above uses none of the large search totals. Run the following at the repository root with Lean 4.37.1 and Python 3.10+.

~~~sh
python -B tools/check.py --track proofs --proofs-only --lean lean
python -B tourism/adaptivity/batches/extensions/check_release.py --full
~~~

The second command checks the layer counts and replays the positive examples. Rebuilding the negative searches requires the [grid programs](LEADER.md). [Contribute a proof or a counterexample](https://github.com/VelVet8418/what-follows/discussions/7). Independent review is welcome.
