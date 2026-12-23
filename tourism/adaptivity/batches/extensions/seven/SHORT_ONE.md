# One unit below two distinct minima

Consider the [seven-column problem](README.md) with $p>q\ge2$, $L=1$, $K=p+q-1$. Then $D\le4$ implies $B_2\le5$. We use the crossing argument and the pass records from [the case with unit minimum](ONE_SLACK.md). The modifications below are needed because a second first-row unit can now enter the smallest column. This is a paper argument with finite Python checks.

Use ordinary positions $S=\{0,\ldots,5\}$ and the smallest position $h=6$. The capacities are descending, $c_5=p$, $c_h=q$, and $P$ is the ordinary suffix of capacity $p$. Write $c(X)$ for a sum. For an ordinary triple $X$ put $\alpha_X=c(X)-U$. The family $F$ has $0\le\alpha_X\le p$. High means $\alpha_X=p$, near means $\alpha_X=p-1$, and low means any member of $F$ below high. Write $H$ for all triples with $\alpha_X\ge p$.

## The small pair

For $(p,q)=(3,2)$ run [small_one.py](small_one.py) with the class enumeration of [FINITE](FINITE.md). Use $C=L+K+4=9$, $a=L+2=3$. There are zero through five large positions. Each remaining ordinary capacity before the final two ranges from 3 through 8, and the last two are 3 and 2.

The middle-entry argument needs one clarification for different minima. A middle entry and a neighboring value one step away both exceed the respective slacks in both rows. They must be shared in any passing witnesses. The two omissions must then have capacities $p,q$ exactly. The unique $q$ is omitted at both ends. Every position above $p$ other than the shared position is exclusive and saturated at both ends, and cannot switch sides in a single unit move. The other first-exclusive positions all have capacity $p$. Their number is fixed. Thus the first-exclusive capacity sum cannot change, and the tight first witness fixes the shared value. No passing neighbor can change that value. The same argument works on the coded capacities. The remainder of the class test depends on the sum of the last two capacities and on the two slacks, with no need for equality of the minima.

The check covers 462 sorted tails and 70,920 retained coded rows. It resolves 389 tails by one common plan and visits 16,606 plan nodes and 14,174 split nodes. Henceforth take $p\ge4$.

## Probing disjoint witnesses

For disjoint triples $X,Y$ with omitted position $m$, write $\alpha=c(X)-U$ and $\beta=c(Y)-V$. If both margins are nonnegative, put $x_m=1$, $x(Y)=0$, $y(X)=\alpha$. This is feasible since $\alpha+\beta=p+q-c_m$, so $\alpha\le p$ for ordinary $X$ and $\alpha\le q$ when $h\in X$. In particular every ordinary $X\in F$ can use marker $h$.

Follow the tree with the roles $X,Y,m$ revealed, which only makes it easier. On the marker answer one first unit and on $Y$ answer zero. On the first two questions $u,v$ in $X$ give second entries

$$
d_1=\max(0,c_u+5-U),\qquad d_2=\max(0,c_u+c_v+2-U-d_1).
$$

The replies use only previously observed roles and public data. For any $u\in X$, $U-c_u\ge p$, since the other two capacities sum to at least $2p$ for an ordinary triple and at least $p+q$ otherwise. Thus $d_1\le1$ and $U-c_u+d_1\ge5$. A positive $d_1$ is possible only at an ordinary position, since $U-c_h\ge2p-q\ge5$ when $h\in X$. The first queried $X$ retains at least two first units. Also $d_2\le\max(0,c_v-3)$ and $d_1+d_2\le\alpha$ since the last capacity is at least two.

As in [ONE_SLACK](ONE_SLACK.md), drop a state if either colour is exhausted in the first three queries. Otherwise the fourth question is fixed before its reply, so the fourth position can still be used in a completion.

* If both colours are hidden, put the remaining second deficits on the available $X$ members, keeping each first value positive and reserving a first unit above one at a hidden donor. With only one available, its first value is $U-c_u-c_v+d_1+d_2\ge2$. With two available their first sum is at least five. With three available the sum is $U\ge2p$. Every capacity is at least two, so in the latter cases first reserve the lower bounds, then fill to the specified sum. This gives a pass. Move one unit from the donor to a hidden $Y$. All three $X$ entries remain positive and both outside units are ones. The first maximum falls by one.
* If $m$ and two $X$ members are hidden, the fourth question completes $Y$. Only one $X$ was read. The two hidden first entries can have sum $U-c_u+d_1\ge5$, both at least two and one at least three. On the pass just described, move a unit from the larger hidden entry to $m$. Its capacity is at least two. Even after the move the three $X$ entries reach two, and the first maximum again drops by one.

Consequently the ordinary simulation uses `probes(f, f, frozenset())`. At four ordinary questions only two hidden $Y$ may be left with $h$. The same restriction applies to the root and joint tests in [one_slack.py](one_slack.py) with `larger=True`. Its low-family root test with a fixed outside unit uses the same charges. The unused complement has zero first entries, and the first maximum falls by the mixed-colour move even if the recipient is $h$.

## Crossings and answers at most one at h

When $x_h\le1$ and the first inequality holds, at least three ordinary positions outside a first witness have second entries at least $p-1\ge q$. Hence the second maximum can omit $h$. Equivalently, on this restricted domain replace $c_h$ by one and subtract $q-1$ from the second total, keeping both cutoffs. The second maximum on rows meeting the first test is unchanged. These inputs are exactly the unit-minimum case. A query there also reconstructs the original full reply.

In particular the strict crossings, their forced query sets, suffix comparisons and special-answer distinctions from [ONE_SLACK](ONE_SLACK.md) still apply. In its joint test, a crossing whose first queried first-exclusive member is $u$ has $U\ge c_u+p+2$, hence $d_1=0$. On reading the shared position or a second $X$ member the test already drops the indistinguishability constraint.

For the sufficient plan keep the old records on $x_h\le1$, with one change. In a canonical high state remove the blanket permission to leave $h$ paired with an arbitrary member of $X$. The remaining pairs still work in the original capacities. Pairs inside a witness preserve that witness sum. In a low canonical state any outside pair works because the total outside first mass is at most one and the second margin is at least one. With zero outside first mass a transfer to $h$ uses the spare first unit. A near member with first entry one can be replaced by $h$ if that unit moves to it. The special high permission for $h$ with a tied outside member and the noncanonical $h,m$ permission involve a pair of total at most one. The crossing pairs containing $h$ also have total at most one.

## Additional records for larger answers at h

If $x_h\ge2$, every first witness contains $h$. An intersection would omit $h$ since the omitted capacities must sum to at most $p+q$. Thus write the disjoint first witness as $X=A\cup\{h\}$, with ordinary pair $A$. Write $J=S\setminus A$, $e=U-c(A)$, and $d=x(J)\le1$. If the omitted ordinary position is $j$, the margins are $q-e$ and $p+e-c_j$. Therefore $0\le e\le q$. Every projection $A\cup\{i\}$ for $i\in J$ has margin $c_i-e>0$. The projection at a smallest $m\in J$ must belong to $F$.

If that projection is low, its second margin is at least one. All pairs in $J$ are safe using that marker. Otherwise the second margin is zero even at the smallest position. Any outside unit must be on an eligible marker, exactly a position whose projection is high. Redistributing among those tied markers is safe, as are zero pairs and pairs inside $X$. With no outside unit choose $m$.

Every $i\in A$ satisfies $x_i\ge c_i-q+e+1-d$. It can fall below two only if $p=q+1$, $c_i=p$, $e=0$ and $d=1$. Its first value is then one, and the marker must have capacity $p$. Only one such member can occur since it consumes the whole deficit $q$. These are the extra records in [short_one.py](short_one.py). They distinguish $x_h\ge2$ from zero and one. No special second entry at least $p$ can occur at a position with first value above one here.

## Final ten families

The ordinary filters and the sufficient plan test leave ten patterns. Add the mandatory states $(X,h)$ for $X\in F$. For each high or near $X$ containing $m\in P$ also add $((X\setminus\{m\})\cup\{h\},m)$. The new first margin is $\alpha_X-p+q\ge q-1$ and the second witness is unchanged. Both roles are covered by the same disjoint probe. The bitset routine [probe_fast](one.py) with the extra label set empty implements exactly the two forbidden hidden configurations above, requiring both colours to remain before the fourth query. No initial position survives on any of the ten patterns.

Run `python -B short_one.py` to obtain 3,916 initial patterns, 337 retained, ten requiring the final probe and 81 mandatory states counted across them. Run `python -B small_one.py` for the small pair. A separate [numerical sample](short_one_sample.py) checks the pass records against actual feasible unit moves. These tests use only the Python standard library. The mathematical coverage arguments above still require review.
