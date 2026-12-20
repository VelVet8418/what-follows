# Check of timing and branch quantifiers

*Separate AI-assisted reading of a project proof draft. This is an internal check, with no external peer review.*

**Verdict.** I accept the proof of $B_2\le D+1$ and its stronger first-batch assertion in the hard case. I found no unresolved mathematical gap. The most delicate points are the two late commitments in §§3–4, the preservation of the original witness when normalizing, and the quantifier over completions in §6. I give explicit arguments below. This is a mathematical review with a small scheduling check. I did not compile Lean or independently check any literature claims.

The reviewed file is the adjacent [frozen copy](BATCH_PROOF.received.md), SHA256
**DC808E9ADD000AD8468FE8B847071DAC834661BDACA033699EF00E9C3B7DFD7B**.
Line references below refer to this copy. I used the counting model of *CHALLENGE.md* and compared the initial adversaries with *ADAPTIVITY.md* and *SHARP_BOUND.md*. No previous upper bound is needed as an axiom.

## Quantifiers and reductions

Write $E=[p-1]$ and $L=\{p+1,\ldots,m\}$. The hard case has $p\ge5$, $D\le p-2$, hence $L\ne\varnothing$. Minimality of the sufficient prefix and connectivity of every box of bounded integer entries with a given sum ensure a decision-changing unit move between $p$ and $L$. Sufficiency excludes every changing move within $L$. This argument uses only $p$, so equality of the best fixed-list length with $p$ is unnecessary. In all other cases either a depth-two tree or the sufficient prefix gives the stated bound.

Each lower bound is a separate experiment against an arbitrary deterministic tree for the original instance. A rule through $d$ distinct queries with two opposite completions forces $D\ge d+1$. Replies must depend only on the current prefix of queries. Assignments to hidden coordinates can depend on the completed transcript. For shorter transcripts, extend the order of distinct queries arbitrarily to the tested length and restrict the two completions back. Any algorithm repeating a query can omit that repetition. Swapping both rows together with totals and thresholds preserves query cost, because one disclosed entry determines the other.

## Checking the inputs to §4

1. At a boundary change the first-row winning pair includes the recipient and excludes the donor. Its pre-transfer sum is exactly $U-1$ and every other entry is bounded by $s=\min(\alpha,t)\ge1$. If both rows fail initially, order the endpoints by capacity as in lines 67–71. Among the last two variable positions at most one has capacity below $c_j$. If the two companions are distinct in $E$, a small first companion can be assigned at the first query of the enlarged set. For a large companion $\alpha>c_i$, after committing to success, moving a unit to the hidden other companion leaves the donor at least $t+1$ and raises the recipient to at most $t+1$. The new peak is $\alpha-1+(t+1)=U-1$. This covers the only case where the basic count is short by one.
2. In the list rule the reply at $j$ depends only on the prepared list. With a positive list entry, the last one funds the extra unit if $j$ is visible. For an all-zero list the reply at $j$ funds it. If $j$ remains hidden, it funds the change directly. In every case the failing first-row peak is $\alpha+t$. The witness avoiding $i$ loses no second-row mass. An outside witness leaves at most two excluded columns of $E$, and with two exclusions the movable or large companion supplies the extra query. The overlap argument also covers $\alpha=t+1$ and $x_h=0$, since after moving a unit from $a$ to $h$, both $\alpha-1=t$ and $1\le t$ hold.
3. For every original boundary move, fix one of its first-row companions. Normalization yields a pair $W$ witnessing the second row **at the original losing endpoint**, with new parameter $t_{\rm norm}=s$. When $y_a=0$ a replacement pair already witnesses there. When the companion is swapped out of an overlapping pair, that pair had already witnessed there. Changing the roles of $p,\ell$ and sorting the two winning values leave $W$ alone. In particular, if the original $a\in E\setminus W$, its index survives normalization, though its value may change. This conditional preservation suffices in §6.
4. For a normal configuration, $g=p-4\ge1$, $n=g+1$, $T=t+1$ and $\alpha\ge t$. Feasibility is exactly (1), since the three independently fillable totals outside the two winning entries range from zero to $gt$, $H-1$, and $\min(K,2t)$. The tail bound leaves a position able to receive one unit. The extended list argument gives $D\ge n+1=p-2$, hence equality. All subsequent contradictions need ambiguity through $n+1$ queries.
5. For $\min(J,K)>t$ the split with sum $r=\min(J,K,2t)$ is feasible by (1). In the large-companion case, if the first $n$ queries are internal, the losing assignment is frozen **only on that internal set**. A subsequent first query in $W$ can receive $T$ since both its positions were hidden. A unit sent from $a$ to the remaining member raises it to $r-T+1\le t$ and makes the first row fail. If one outside query already occurred, its membership in $W$ is known at the $n$th internal query and determines which assignment to freeze. Thus the rule anticipates no future question. Once $\min(J,K)\le t$, a hypothetical $K\ge T$ permits $J$ on one member of $G$ and one member of $W$ in the list. The latter never receives more than $T$ and the other remains zero, so the second-row witness survives.
6. For uniqueness at fixed $a,\alpha,t$, two feasible pairs can be chosen sharing a member $b$. The threshold description of pairs uses the existence of a normal configuration to ensure $r=\max(0,J-gt-H+1)\le t$. In lines 179–187, if $c,d$ are both hidden at the $(k-1)$st internal query, the other $k-2=g+\varepsilon$ positions of $M$ and the donor have all been queried. Here $\varepsilon$ records the movable companion. The last reply, when a reduction is needed, is either the positive donor value or the positive final list value. The resulting hidden total is $T$, with alternatives $(0,T)$ and $(1,t)$. If either $c,d$ has already been asked, the first such query reserved a zero and the ordinary rule applies. The test for adjustment includes the current query, so these cases define a single online strategy. For $\alpha\le T$ two different feasible pairs anywhere in $E$ yield intersecting feasible pairs and a common eligible companion outside their union, since $|E|\ge4$.

## §4 reconstructed

### The failure criterion

Assume $x_a=\alpha$, $x_p=T$, the other entries are at most $t$, $x(W)=K+1$, and $x(L)\le H-1$. If the second row passed, sending one unit from $p$ to a free tail slot would change the decision. At the new endpoint only the first row can fail, by §1. The witness extracted in §2 at that endpoint differs from $W$, because $x(W)$ has stayed $K+1$.

For $\alpha>t$, the overlap cases either contradict the depth bound or yield a disjoint witness while keeping $a$. This contradicts fixed-companion uniqueness. For $\alpha=t$, the index may move, but uniqueness over $E$ applies. This reasoning uses the earlier uniqueness theorem with its full feasibility condition. It never assumes the still unproved inequality $J\le K$.

For a displaced $T$ at $u$, put $z=x_p\le T$. Swapping it back to $p$ changes the affected second-row pair from $(c_u-T,c_p-z)$ to $(c_u-z,c_p-T)$. The sum stays fixed and the new first entry dominates both old entries. Thus the best sum using zero, one, or two of these positions cannot decrease. The first-row multiset stays fixed. If $p$ held a movable companion, its new location is eligible and (1) keeps $W$ feasible. This proves the criterion for every role assignment in the schedule.

### The schedule and a single count for all branches

Assume $\delta=J-K>0$. Then $1\le\delta\le gt+H-1$. The choice $h=\max(1,\delta-gt+1)$ gives $1\le h\le H$ and $0\le r=\delta-h\le gt-1$, so a last ordinary entry $q<t$ exists, even for $g=1$. Prepare tail allocations of totals $h$ and $h-1$ differing by one unit. The nominal completion always passes with $x(W)=K$.

Let $k=n+\varepsilon$ where $\varepsilon=1$ for a movable companion. The following table is equivalent to lines 229–233. Positions refer to arrival order within $M$.

| First query in $L$ | Penultimate $M$ value | Last $M$ value | Tail total |
|---|---:|---:|---:|
| Before the penultimate $M$ query | $q$ | $T$ | $h$ |
| Between the last two $M$ queries | $T$ | $q+1$ | $h-1$ |
| After the last $M$ query or absent | $T$ | $q$ | $h$ |

The penultimate answer depends only on whether a tail query has already occurred. In the middle row the change to $q$ happens while its slot is hidden, and no tail reply has yet been made. The other two rows require no adjustment. The balance $h+r=\delta$ is invariant.

After exactly $n+1$ queries let $m_0,w,l$ count the queries in $M,W,L$, and let $\eta=1$ precisely when a separate large companion remains hidden. The number of queries to a separate companion is $1-\varepsilon-\eta$. Hence

$$
w+l=k-m_0+\eta.
$$

The following transfers use only hidden coordinates. The zero on $W$ can always be left to the last member asked there.

| Remaining situation | Reason and opposite completion |
|---|---|
| $m_0\le k-2$ | Both reserved entries are hidden and the middle timing case has not occurred. Send $T\to q$ by one unit. |
| $m_0=k-1$, $T$ hidden | The tail was queried early, so $l\ge1$ and $w\le\eta\le1$. Send a unit from $T$ to the hidden zero of $W$. |
| $m_0=k-1$, $q$ or $q+1$ hidden, $\eta=1$ | Send one unit from $a$ to the hidden slot. The donor remains at least $T$ and the recipient reaches at most $T$. |
| $m_0=k-1$, $q$ or $q+1$ hidden, $\eta=0$ | Exactly one query was in $W\cup L$. If it was in $W$, send a unit from the untouched positive tail to its hidden zero partner in $W$. If in $L$, the middle timing case applies. Send one unit from $q+1$ to a zero in $W$. |
| $m_0=k$, $\eta=1$ | Since $w+l=1$, send one unit from $a$ to a hidden zero in $W$. |
| $m_0=k$, $\eta=0$ | Neither $W$ nor $L$ was touched. Send one unit from the tail to a zero in $W$. |

Whenever the donor is a winning entry, the first-row peak becomes $U-1$. In the other cases $x(W)=K+1$ and $x(L)=h-1\le H-1$ with all ordinary entries at most $t$. These are precisely the hypotheses of the established failure criterion, including its displaced-role version. This proves $J\le K$. At $h=H$ the tail inequality after the change is tight, which explains why the middle timing case deserves explicit treatment.

## §5 reconstructed

With any extra tail capacity at least $T$, the enlarged set has $n+1+\varepsilon$ positions. Its last two values can be zero and $T$ since $g+1\ge2$ ordinary slots accommodate $J\le t$ and a zero. With **at least** two hidden slots, use those two. With one hidden, at most one question was outside and a zero of $W$ remains. With none hidden, all questions were internal and $a$ is separate. Each transfer drops the first-row peak. This gives $c_\ell\le t$ for every tail column.

In a normal configuration the opposite excess mass satisfies

$$
S-V=(K-J)+(c_a-\alpha)+(c_p-T)+c(G)+c(L)\ge c_p+1.
$$

A configuration with the roles reversed would bound this by $t'\le c_p-1$. Thus every original boundary change has the same uniquely failing row.

Now $J\le t\le gt$ and $H\ge1$ make the fixed-parameter minimum $r$ zero. Consequently $W$ is the sole capacity-feasible pair in $E\setminus\{a\}$. This statement is stronger than uniqueness among witnesses of one table. Each member of $W$ strictly dominates each member of $G$, including in the presence of ties elsewhere. Two different such pairs lie in the first three positions and each contains the other's companion. Their larger $t$ gives a common smaller $\alpha$, and (1) still holds for each companion with its own pair. For a large companion the first queried of the two candidate companions gets zero. If the list and donor receive at least $n$ queries, at most one query lies outside them. The three special positions still contain a hidden $\alpha$ and a hidden zero. The list's passing assignment can then be changed to failure there. With fewer internal questions the ordinary list ambiguity holds using the same special-position assignment for both completions. This proves commonality across configurations.

## §6 reconstructed

Fix either $b\in W$ before seeing any replies. For every feasible reply vector on $E\setminus\{b\}$ separately, ask whether **some** boundary change agrees with it. This is a finite existence test on public data and replies. If none does, querying $b$ fixes $E$ and connectivity in $\{p\}\cup L$ settles the decision. Otherwise fix one such change for the remainder of this branch. Write $\alpha,t$ for its original values and $s=\min(\alpha,t)$. The extracted normal configuration gives $J\le K\le s$ and $c_\ell\le s$. Thus $p$ is the original recipient and the original losing endpoint has $x(W)\le K$.

### A unified capacity formulation

Put $O=E\setminus W$. Reduce the capacity at $a$ by $\alpha$ only when $a\in O$, and call the resulting vector $c'$. Then **$W$ is the unique pair anywhere with $c'(W)\ge V$**, meaning that every other pair $P$ satisfies $c'(P)<V$. Here is a proof for each possible location of the original companion.

- When $a\in O$, its index survives normalization. By (5) any member of $G$ combined with the largest member of $W$ falls short of $V$, and $p,L$ have no larger capacities than that member of $G$. This excludes all other pairs avoiding $a$. If $c_a-\alpha+c_h\ge V$ for a largest other column $h\in E$, construct a new table with entries $\alpha,t,1,0,J$ on distinct $a,p,\ell,h,g_0$, choosing $g_0\in E\setminus\{a,h\}$. The sum is $R$, other entries are at most $s$, and $\{a,h\}$ remains a witness across $\ell\to p$. The overlap contradiction in §2 applies for $\alpha>t$. For $\alpha\le t$, its companion swap retains $\{a,h\}$, contrary to commonality. This construction tests the original instance and may change the current replies.
- When $a\in W\cup L$, $\alpha=s$ follows from the losing endpoint's bound on $W$ or the tail capacity. Each member of $O$ can play the normalized companion of value $t$, by $c_p\ge t+1$ and (1). For any $o\in O$ choose a different member of $O$ as companion, possible since $|O|\ge2$. Equation (5) excludes the pair of $o$ with the largest member of $W$. Hence $o$ is strictly smaller than both members of $W$. The same capacity exclusion extends to $p,L$.

On the entire fixed branch $y_i\le c'_i$ at every coordinate, since in the first case $x_a=\alpha$ is observed. Also $c'=c$ on $W$. Therefore the second-row test is **equivalent** to $x(W)\le K$. In the second case this equivalence holds globally, which is needed for the fresh lower bounds below.

### Deciding the entire branch

For $a\in O$, a passing second row bounds every entry outside $\{a,p\}$ by $s$ using the observed values in $O$, the sum on $W$, and the tail capacities. Thus if $x_p\le t$, the best first-row sum is at most $\alpha+t=U-1$. Conversely $x_p\ge t+1$ gives a first-row witness and leaves at most $J\le K$ outside $\{a,p\}$, so $W$ passes too.

For $a\in W\cup L$, use a fresh adversary with $M=O\cup\{p\}$ of size $p-2$, reserving $t+1$ for its last position.

- If $\alpha\ge2$, distribute $J$ on its other positions in amounts at most $\alpha-1$. The two available ordinary positions suffice since $J\le\alpha\le2(\alpha-1)$. Put $\alpha$ on the original tail position if available in this case, or on the first queried member of $W$ when $a\in W$, which implies $K=\alpha$. All other outside entries are zero. With at least two hidden positions in $M$, move one unit from the last to another hidden one. With one hidden, move it to a hidden zero on $W$. With none, both the outside $\alpha$ and the zero on $W$ are hidden, so moving one unit between them drops every entry other than $t+1$ to at most $\alpha-1$. Each change fails the first row.
- If $\alpha=1$ and $J=K$, put $K$ on $W$, one unit on $L$, and zeros in the ordinary positions. With at least two hidden positions in $M$ the first-row transfer still works. Otherwise send a unit into a hidden position of $W$ from the last position of $M$ if hidden and from $L$ if all $M$ is visible. Capacity at least $t+1\ge2$ suffices. The global uniqueness assertion just proved rules out every alternative second-row witness.

Both rules preserve ambiguity through $p-2$ questions, so the only remaining integer possibility is $\alpha=1,J=0,K=1$. Conditional on the second-row test, all entries except $x_p$ are then at most one. Necessity of $x_p\ge t+1$ follows. For sufficiency, $R=U=t+2$ leaves at most one unit outside $p$, so the support has size at most two and $x(W)\le1$.

In every branch with a compatible change, the predicate $[x_p\ge t+1]$ has been proved on **every completion of that branch**. Its proof needs neither a common $t$ across different branches nor agreement of the artificial lower-bound tables with the observed replies. The first list is common to all branches and costs $p-2$. The second choice is a single column depending only on that branch's replies. Hence $B_2\le p-1=D+1$.

## Finite scheduling check and editorial suggestions

[check_timing.py](check_timing.py) independently builds the nominal completion from each full query order in §4 and compares every reply across identical prefixes. It verifies total, capacities, agreement on queried columns and actual opposite two-row decisions after the indicated unit move. I ran it with Python 3.12 and bytecode disabled. It passed 900 parameter tuples and 181,220 group-order words, reaching all seven implemented transfer cases. The ranges were $1\le g,t\le3$, $\alpha\in\{t,t+1,t+2\}$, $0\le K\le t$, tails $(1)$ or $(t,1)$, and every permitted positive $\delta$. Queries within $M$ and $W$ are numbered by arrival, with individually named tail columns. The synthetic capacities on $W$ make the failure criterion true directly. This experiment checks timing in a small family. The proof of the general criterion and the universal result is the argument above.

For revision, I would add the count $w+l=k-m_0+\eta$ in §4, write “at least two” in line 254, and explicitly mark the distinction between global and branch-specific second-row equivalence in §6. The word “commit” in lines 154–159 should refer only to the internal list and donor positions. These changes clarify the scope of already valid arguments.
