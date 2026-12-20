# Which short drafts guarantee EFX with agent-specific rank scores?

**Working note for independent review, 20 December 2026.** This AI-assisted note accompanies the [paper](../notes/draft/drafts.tex). The [Lean development](FORMAL.md) verifies Theorem 1, the sharpness of its bound on exceptional rows, the three-agent classification and both positive-Borda structures. No publication priority or external peer review is claimed. The note and paper number results separately.

## Question and attribution

Anholcer, Bartkowiak, Bosek and Grytczuk [1, Conjecture 4.4] ask for the exact universal picking orders on a complete graph at lengths $2n-1$ and $2n$ for $n\ge3$ with positive Borda scores. Problem 8.2 repeats the even case. Their Propositions 4.2 and 4.3 give constructions and count the even family. Corollary 6.2(a,b) gives necessary bounds on differences in bundle sizes and late picks. Matthew-Eucaristo [4] already gives a public proof of both classifications. The cited commit is dated 1 December 2026. The date alone cannot establish when it first became public. He [2] also reports both classifications in an indexed abstract. The full proof was unavailable for this review.

We derive both classifications as special cases and study what changes when each agent has a different fixed score row. Theorem 4.5 of [1] quantifies over all nonnegative additive valuations and all tie-breaking choices. The authors' companion paper [3] discusses paths, repeated rounds and removal budgets.

## Setting

There are $n\ge2$ labelled agents and $m\ge1$ distinct goods. A word $w\in[n]^m$ fixes the order before the rankings are known. Repeats, consecutive turns and absent agents are allowed as inputs. Each agent $i$ has a fixed row of real scores

$$
a_{i,1}>a_{i,2}>\cdots>a_{i,m}>0.
$$

Each ranks **all** goods strictly, gives her rank-$r$ good value $a_{i,r}$, and adds values over bundles. Rankings vary independently over every permutation. On turn $t$, agent $w_t$ takes her highest-ranked remaining good. There are no strategic deviations in the model. Every good is picked.

Write $X_i$ for the bundle of $i$ and $v_i$ for her additive valuation. A word is **universal** if, for every such profile, every ordered pair $i\ne j$, and every $g\in X_j$,

$$
 v_i(X_i)\ge v_i(X_j\setminus\{g\}).
$$

This compares every pair. The condition is vacuous when $X_j$ is empty. The only outcome under consideration is the final allocation.

## 1. A position test

**Theorem 1.** Suppose $n<m\le 2n$. If $m\ge n+2$, assume that all but at most $2n-m$ agents satisfy

$$
 a_{i,2}+a_{i,3}>a_{i,1}. \tag{A}
$$

Set $s=2n-m,\ k=m-n,\ b=s+1$. A word is universal exactly when both conditions hold.

1. Its first $s$ turns belong to $s$ distinct agents who never pick again. Each of the remaining $k$ agents picks exactly twice.
2. For each twice-picking agent $i$ **except** $w_b$, her positions $p<q$ satisfy
   $$
   a_{i,p}+a_{i,q}\ \ge\ a_{i,1}. \tag{1}
   $$

The first twice-picking agent is **exempt** from (1) regardless of her row. An **exceptional row** is one that fails (A). These are separate conditions. If $k=1$, no row needs (A) and condition 2 is empty.

**Two observations.** At turn $t$, a sincere pick gives its owner at least her rank-$t$ score. At most $t-1$ higher choices could have disappeared. For constructing a failure, name the goods $1,\ldots,m$ in intended pick order and let all agents except observer $i$ prefer the smaller number. If, for every turn $t$ of $i$, her ranking places $t$ before every number larger than $t$, then turn $t$ indeed takes good $t$ throughout the draft. This follows by induction and is the chronological labelling technique of [1, Lemmas 2.1 and 2.3].

**Necessity.** An absent agent would face someone with at least two goods, and removal of one would still leave positive value. Every agent therefore picks. If some agent $j$ picks three or more times, we have $m\ge n+2$. The number of singleton agents is

$$
  2n-m+\sum_{\ell=1}^n\max\{0,|X_\ell|-2\}.
$$

Indeed, summing $2-|X_\ell|$ gives $2n-m$, and all bundles are nonempty. Thus there are at least $2n-m+1$ singleton agents. Choose one of them, $i$, who satisfies (A). Give $i$ the ranking with her own good first and $j$'s first two goods next, followed by all remaining goods in increasing order. The second observation applies. Removing $j$'s third good leaves at least $a_{i,2}+a_{i,3}>a_{i,1}$, violating EFX. Thus every agent picks once or twice, and counting gives exactly $s$ and $k$ agents of the two kinds.

Under a common increasing-number ranking, a once-picking agent who goes after a twice-picking agent's first turn strictly prefers that earlier good to her own. Removing the twice-picking agent's second good then witnesses failure. All singletons must come first.

Now let $i\ne w_b$ pick twice, at $p<q$. We have $b<p$. Change only $i$'s increasing-number ranking by moving good $b$ to the front. Her two goods still have ranks $p,q$ and her picks do not change. If $w_b$'s second good is removed, $i$ values the remainder at $a_{i,1}$. Hence (1) is necessary.

**Sufficiency.** Removing a singleton leaves nothing. Any singleton observer and the first twice-picking observer choose their first good while both goods of every *other* twice-picking agent are available. They therefore prefer that first pick to either possible remaining good of any such target. Each other twice-picking observer obtains total value at least $a_{i,p}+a_{i,q}$, hence at least her top score by (1). A target leaves at most one good after any removal. These cases cover every ordered comparison. $\square$

**Sharpness of the exception allowance.** For every $n+2\le m\le2n$, the number $s$ in the assumption cannot be raised to $s+1$ uniformly. Give $s+1$ agents scores $a_r=3^{m-r}$ and let them pick once each at the start. Give the others scores $a_r=2m+1-r$. Next let $k-2$ agents each take two consecutive turns, and let the final agent take three turns. This uses exactly $s+1+2(k-2)+3=m$ turns. All $s+1$ early agents violate (A), and their selected good is worth more to them than the sum of every lower-ranked good. A twice-picking agent values her pair above any single good, and both picks precede all three goods of the last agent. Her two goods therefore beat any two of the latter goods. The last agent also values her bundle above any single good. The word is universal despite a triple.

**Why the hypotheses matter.**

- Equality in (A) lies outside the hypothesis when $s=0$ and $k\ge2$. With $A$'s row $(5,3,2,1)$, $ABBB$ is universal for any strictly decreasing positive row of $B$. Agent $A$ gets her favourite, and the two largest remaining values sum to 5.
- In [1, Example 2.6], the positive-Borda word $12323$ hides a violation under a common ranking. Such rankings give EFX even on the complete graph. With agent 3 alone ranking $2,1,3,4,5$, her own value is 4 and agent 2 keeps value 5 after removing good 4.
- For a concrete **heterogeneous** universal word take $CABBA$ with $(100,65,39,30,24)$ for $A$, $(100,93,80,45,20)$ for $B$, and positive Borda for $C$. Agent $B$ meets (1) with $80+45$. Agent $A$ is exempt because she picks at $b=2$. Her row satisfies (A), but her chronological lower bound at $2,5$ is only 89.

**A change in the structure of rounds.** For three agents and six goods give $A,B$ the row $(100,64,40,30,20,10)$ and $C$ the row $(10,9,8,7,6,5)$. The word $ABBCCA$ is universal since $64+40\ge100$ and $7+6\ge10$. At least one of $A,B$ is outside the exception. The only pair of positions after turn 1 meeting their threshold is $\{2,3\}$. Thus **no** word formed by two permutations of the agents is universal. In fact the exempt agent must be one of $A,B$. The other takes turns 2 and 3, the exempt agent's second turn is any of 4, 5, 6, and $C$ takes the remaining two. This gives six universal words.

## 2. Existence and counting with a common row

Let all rows be $a=(a_1,\ldots,a_m)$ under Theorem 1. For $q>b$ put $T_q=\{b+1,\ldots,m\}\setminus\{q\}$. On $T_q$, join distinct positions $u,v$ when $a_u+a_v\ge a_1$. Write $M(T_q)$ for the number of perfect matchings, with $M(\varnothing)=1$.

**Theorem 2.** The number of labelled universal words is
$$
 n!\sum_{q=b+1}^{m}M(T_q).
$$
A universal word exists exactly when the word
$$
 1\,2\,\cdots\,n\,\,n\,(n-1)\cdots b
$$
is universal. Equivalently, test $a_i+a_{b+m-i}\ge a_1$ for $b<i\le n$.

**Proof.** Reserve the pair $\{b,q\}$ for the exempt agent. The remaining pairs must form precisely a perfect matching on $T_q$. Each grouping of positions into $s$ singletons and $k$ pairs has $n!$ distinct labellings. The first twice-picking agent and her second position can be read off uniquely.

For existence, if an admissible grouping pairs $b$ to $q<m$ and pairs $m$ to $t$, replace these by $b,m$ and $t,q$. The latter is allowed since $a_q\ge a_m$. We may therefore choose $q=m$. On the remaining set let $v$ be its largest position and $u$ its smallest position. Any neighbor of $v$ is compatible with every other remaining position because $a_v$ is minimal. In a perfect matching where $v$ is paired with $x\ne u$ and $u$ with $y$, switch to $v,u$ and $x,y$. This shows that pairing outer positions recursively works whenever a perfect matching exists. The result is the displayed word. $\square$

**Counting a matching.** In any current set $T$, take the largest position $v$. Zero available partners gives zero matchings. Otherwise, every neighbor of $v$ is adjacent to all other vertices. Permuting these neighbors preserves the graph. If $u$ is any one of them then
$$
 M(T)=\deg_T(v)\,M(T\setminus\{u,v\}).
$$
This is the multiplicative rule implemented in `count_words`. The common-row assumption matters for the matching count and the existence test.

**One product for all partners.** Theorem 3 in the paper combines the terms by keeping $b$ in the graph as a vertex adjacent to every other vertex. Let $d_j$ be the degree of $m-j$ on the interval $[b+j,m-j]$. Every neighbour of the right endpoint is still adjacent to all other vertices there. Whenever a neighbour exists the left endpoint is one, so removing both ends gives the next interval. The same rule gives $n!\prod_{j=0}^{k-1}d_j$. A rightward pointer tracks the prefix meeting $a_t\ge a_1-a_{m-j}$ as the threshold decreases. Intersect it with the current candidates and count $b$ separately at $j=0$. This takes $O(k)$ score comparisons after validation. See `count_one_pass` in [the comparison script](checks/independent_checks.py).

**Corollary 3 (an additive shift).** Take $a_r=m-r+c$ with real $c>0$, so positive Borda is $c=1$. For $k=1$ there are $n!$ words. For $k\ge2$ the number is zero when $c<s$. Otherwise it is
$$
 n!\prod_{t=1}^{k}\min\{2t-1,\,1+\lfloor c\rfloor-s\}.
$$

**Proof.** For $k=1$ only the exempt pair remains. For $k\ge2$ we have $m\ge4$ and $a_2+a_3-a_1=m-4+c>0$. The nonexempt pairs must satisfy $p+q\le m+1+c$. In the extreme-pair construction of Theorem 2 every pair sums to $m+s+1$, giving the existence criterion when at least one pair is nonexempt. For $c\ge s$, even the exempt pair automatically meets that inequality, since its first turn is $s+1$. Subtract $s$ from all paired positions and put $d=\lfloor c\rfloor-s\ge0$. We count perfect matchings on $1,\ldots,2k$ with endpoint sum at most $2k+1+d$. Choose the smallest partner for the largest remaining position at each step and apply the multiplicative rule. With $2t$ positions remaining they are $k-t+1,\ldots,k+t$, so the largest position has $\min\{2t-1,d+1\}$ partners. This proves the product. $\square$

**Positive Borda, the two cases of [1, Conjecture 4.4].** For $m=2n$, every pair has sum at most $2n+2$. Two turns both in the second half sum to at least $2n+3$. Each half must therefore be a permutation. Relabel so the second half is $n,\ldots,1$. Agent $a$ has second turn $2n+1-a$, so her first position must satisfy $p_a\le a+1$, and this condition suffices. The product gives $n!\,2^{n-1}$. For $m=2n-1$, remove the initial singleton. All remaining pairs have sum at most $m+2$. Their average sum is precisely $m+2$, so each pair attains equality. This forces the mirror order following the singleton and gives $n!$ words. Neither statement asserts these lengths are the maximum for small $n$.

## 3. A separate worst-case test for general rank scores

This section allows **any** positive strictly decreasing rows, arbitrary $m\ge1$, and any integer removal budget $h\ge0$. Fix a word and an ordered pair $i\to j$ with $i\ne j$. Consider the largest value, over all strict rankings and choices of $\min(h,|X_j|)$ items removed from $X_j$, of the remainder's value to $i$ minus the value of $X_i$ to $i$. For $h=1$ this is the signed EFX defect. Empty targets always give a nonpositive difference. For positive Borda and nonempty targets [1, Theorem 2.7] gives a linear-time formula per pair. We adapt its target-sorting argument to general score rows using a quadratic dynamic program.

Name goods by pick time and write $I,J$ for the turn sets of $i,j$. Let $J^+$ be the first $\max(0,|J|-h)$ elements of $J$ in chronological order. Give weight $-1$ to $I$, $+1$ to $J^+$ and 0 elsewhere. List the nonzero goods in increasing numerical order as $A$, and the zero goods in increasing numerical order as $B$.

**Lemma 4.** The worst defect is the maximum of $\sum_{r=1}^{m}w(g_r)a_{i,r}$ over interleavings $g_1,\ldots,g_m$ of $A,B$ in which each own good $x\in I$ precedes every good numbered greater than $x$. Here $w(g)$ denotes its weight.

**Proof.** Any such interleaving is an admissible observer ranking under chronological labelling. Removing $J\setminus J^+$ is permitted, so the maximum in the lemma is achievable as a signed difference.

For the reverse inequality, start with a maximizing admissible observer ranking. Each own good must precede all higher-numbered goods, and these are the only constraints. The target can be relabelled into chronological order *within its ranking slots*. Indeed, if a later-numbered target precedes an earlier-numbered target, swapping them preserves feasibility. The earlier one has a subset of the own predecessors of the later one, and the later one moves back. The set of ranks occupied by targets is unchanged. Keeping their highest-valued $\max(0,|J|-h)$ goods therefore selects exactly $J^+$.

The own goods are already ordered. Process the active targets in chronological order, moving each left across any intervening zeros and later-numbered own goods until it follows the last required own good and all previous active targets. Every required predecessor remains in front. Each displaced own good moves right past an earlier-numbered target, preserving feasibility. Moving a positive-weight good left and shifting only zero or negative weights to the right cannot decrease the weighted sum. These moves put the nonzero goods in chronological order. Finally sort all zero-weight goods within their slots using the same nested-predecessor argument. This changes no weighted value. The fixed removal set remains an allowed choice regardless of the order of the zero goods. The resulting interleaving realizes the stated upper bound. $\square$

**Recurrence.** State $(u,v)$ records the best weighted sum for prefixes of $A,B$ of lengths $u,v$. Start at $(0,0)$ with zero. At rank $r=u+v+1$ one may append $A_{u+1}$ if present, adding $w(A_{u+1})a_{i,r}$. A next $B$-good may be appended with zero contribution if its number is smaller than the first unused own good, with sentinel $m+1$ when none remains. Take the larger value at each reachable state. The terminal value is the desired maximum by Lemma 4. Retaining predecessors recovers the observer ranking. Precomputing the next-own sentinel for every prefix gives $O(m^2)$ arithmetic operations and $O(m^2)$ space per ordered pair. No independence between comparisons is required to disprove universality, since one failing comparison under one profile is enough.

## Scope of the checks

The [Lean 4.37.1 development](FairDraft.lean) proves existence and uniqueness of sincere runs, the chronological score bound and the reduction to one observer. Its abstract ordered additive scale comes with a natural-number instance. It uses zero-based indices. When $m\ge n+2$, a list of at most $2n-m$ labels must cover all exceptional rows. The following declarations are in the `FairDraft` namespace.

| Checked result | Declaration |
|---|---|
| Theorem 1, including the case $m=n+1$ | `universal_iff_position_sparse` |
| Special case requiring (A) on all rows when $m\ge n+2$ | `universal_iff_position` |
| Sharpness at every $n+2\le m\le2n$ | `Sharp.sharpness` |
| Six words and failure of two rounds | `Three.classification`, `Three.no_two_rounds` |
| Positive-Borda structures | `Borda.even`, `Borda.odd` |

`Form.counts` counts agents picking once or twice. The general counts of labelled words, the shifted product, the dynamic program, the paper's two-type algorithm and its proposed complexity reduction lie outside this formalization. The [Python checks](README.md#reproduce-the-checks) compare finite sets of words, rankings and score rows using exact integers or fractions. Lean does not verify these programs.

## References

1. M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk. [How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile](https://arxiv.org/abs/2611.41596v1), 30 November 2026. See Sections 2, 4, 6 and 8.
2. Z. He. *Universal positive-Borda drafts: exact words, spectra and removal budgets*, 3 December 2026. [Indexed abstract](https://api.openalex.org/works/W7242395652), [Zenodo record](https://zenodo.org/records/24767333). The abstract reports both Borda classifications. The full argument was unavailable for this review.
3. M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk. [First in, last out: fair drafts along a line and in the long run](https://arxiv.org/abs/2612.02800v1), 1 December 2026.
4. Matthew-Eucaristo. [Complete Classification of Universal EFX Drafts of Lengths 2n and 2n−1 on Kₙ](https://github.com/Matthew-Eucaristo/universal-efx-draft-classification/blob/36b2eeab0c863586008695284b27a53d326cb607/proof.tex), commit dated 1 December 2026. [Maintained project](https://github.com/Matthew-Eucaristo/math-problems/tree/main/problems/universal-efx-draft-classification).
