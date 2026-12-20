# Two batches cost at most one extra question for two-month peaks

Proof draft for review. All tables in this note have nonnegative integer entries. The argument uses no numerical search.

## Statement

The column totals $c_1,\ldots,c_m$ are positive integers. The possible first rows are precisely the integer vectors $0\le x_i\le c_i$ of a given total $R$, where $0<R<\sum_i c_i$. The second row is $y=c-x$. For integer thresholds $U=u+1$ and $V=v+1$, decide

$$
[T_2(x)\ge U]\ \land\ [T_2(y)\ge V],
$$

where $T_2$ sums the two largest entries. Each question reveals one column. Write $D$ for the optimal deterministic worst-case depth and $B_2$ for the optimal worst-case number of questions in two batches. The first list is fixed. The second list may depend on all replies to the first. Either list may be empty.

**Theorem.** For every such instance with $m\ge3$,

$$
B_2\le D+1 .
$$

Sort in nonincreasing order of $c_i$, breaking ties arbitrarily. Write $p$ for the shortest prefix length for which knowing all entries in that prefix determines the decision on every table. We prove the following stronger description of the only case needing work.

> If $p\ge5$ and $D\le p-2$, then $D=p-2$. There is a pair $W\subseteq\{1,\ldots,p-1\}$ such that either of its members $b$ may be omitted when asking the first $p-1$ columns. On each resulting branch, asking **one** of $p,b$ suffices.

Indeed, $D\le2$ already allows two batches. If $p\le D+1$, asking the prefix suffices. In every other case $p\ge5$ and $D\le p-2$.

The proof starts with a unit transfer between column $p$ and a later column that changes the decision. Name the rows so the first reaches $U$ in this transfer. Denote its remaining mass outside the two witnessing entries by $J=R-U$. The second row will have a specific witnessing pair $W$ with room for $K=\sum_{i\in W}c_i-V$ units of the first row. We prove $J\le K$, then show why the same pair works across the relevant changes.

## 1. A transfer at the prefix boundary

Throughout the proof assume $p\ge5$ and $D\le p-2$. Write

$$
E=\{1,\ldots,p-1\},\qquad L=\{p+1,\ldots,m\}.
$$

For a vector $z$ and a set $I$, use $z(I)=\sum_{i\in I}z_i$. The last column is determined by the rest, so $L$ is nonempty.

Any two rows agreeing on a fixed list are linked by single-unit transfers between unobserved columns. Repeatedly move a unit from an entry above its target to one below. This respects all bounds and terminates. Thus there is a decision-changing transfer outside $E$, by minimality of $p$. No transfer internal to $L$ can change the decision, by sufficiency of the prefix. We call any decision-changing transfer between $p$ and a member of $L$ a **boundary transfer**.

Take any boundary transfer. Call its failing and passing tables $z,w$. Name a row failing at $z$ the first row, interchanging rows, totals and thresholds together when necessary. Denote its values at $z$ by $x$, and those in the other row by $y$. We have

$$
x(w)=x+e_i-e_j,\qquad \{i,j\}=\{p,\ell\},\quad \ell\in L .
$$

A pair witnessing the first-row test at $w$ must include $i$ and omit $j$. Write it as $\{a,i\}$, and put

$$
\alpha=x_a,\quad t=x_i,\quad d=x_j,\quad s=\min(\alpha,t).
$$

Then

$$
\alpha+t=U-1,\qquad 1\le d\le s,\qquad c_i\ge t+1 .
$$

All entries of $x$ outside $\{a,i\}$ are at most $s$. Otherwise one could replace a smallest member of that pair and pass at $z$.

### Conventions for the lower bounds

We can restrict attention to distinct queries. To force $k$ questions it suffices to maintain opposite completions through $k-1$ queries. A shorter transcript can be extended to that length. Replies give entries of the row currently named first. Unless stated otherwise, entries outside a specified set retain their original values. A reply taken from a list is given to the next distinct query in the specified set, irrespective of the queried index. When places are reserved for last, their roles can be chosen after the earlier questions. In a completion, append any unqueried positions in a suitable order to assign these roles.

### Both rows cannot fail at $z$

If both fail, name the rows so $c_i\le c_j$. Swapping the rows exchanges the two transfer roles. A second-row witness at $w$ is $\{h,j\}$ with $h\notin\{i,j\}$.

Take $M=(E\setminus\{a,h\})\cup\{i,j\}$. Give the first $|M|-2$ replies in $M$ the original first-row entries on $E\setminus\{a,h\}$. These are at most $t<c_i$. The last two places admit roles $i',j'$ of capacities at least $c_i,c_j$ respectively, since only the original $i$ can be smaller than $c_j$. Give them $(t,d)$ or $(t+1,d-1)$. The former fails by permutation of the first row. The latter passes on $\{a,i'\}$ and $\{h,j'\}$, since the new second-row entry at $j'$ is at least $c_j-d+1$.

This forces $|M|-1$ questions, already at least $p-1$ unless $a,h$ are distinct members of $E$. In that case $|M|=p-1$. If $\alpha\le c_i$, include $a$ in $M$, answer the first query there by $\alpha$ as the new companion, and run the same rule with the remaining places. This forces $p-1$ questions. If $\alpha>c_i$, then $\alpha\ge t+2$. Provided all $p-2$ queries so far are in $M$, commit to the passing choice on the last of them. Both $a,h$ are hidden. Moving one first-row unit from $a$ to $h$ is feasible since $x_h\le t<c_h$. It lowers the peak to $U-1$. With any query outside $M$ the earlier ambiguity suffices. Again $D\ge p-1$, a contradiction.

## 2. The second-row witness and a reply rule

The second row passes at $z$. Choose a witnessing pair $Y$ there omitting $i$. If necessary replace $i$ by some $g\in E\setminus(\{a\}\cup Y)$. Such a column exists and satisfies $c_g\ge c_i$ and $x_g\le t$, so $y_g\ge y_i$.

Here is a reply rule we will reuse. Put

$$
M=(E\setminus(\{a\}\cup Y))\cup\{i\},\qquad n=|M|.
$$

All capacities in $M$ are at least $t+1$. List the entries on $M\setminus\{i\}$ in an order with a positive entry last if possible. Give the successive queries in $M$ the successive listed entries. At $j$, reply $d$ if the list has a positive entry and $d-1$ otherwise. After $n-1$ queries in $M\cup\{j\}$ the two remaining places admit the following choices.

| Remaining situation | Failing | Passing |
|---|---|---|
| $j$ hidden, listed second | $(t,d)$ | $(t+1,d-1)$ |
| $j$ asked, last listed entry $r>0$ | $(t,r)$ | $(t+1,r-1)$ |
| $j$ asked, all entries listed are zero | $(t,1)$ | $(t+1,0)$ |

The first-row sum is preserved. The last line uses the unit saved by the reply at $j$. Apart from the companion and the first place in the displayed pair, all entries are at most $s$. The first-row peak therefore changes from $U-1$ to $U$. The second-row sum on $Y$ does not decrease, even when $j\in Y$. Call this the **list rule**. It forces $n$ questions in $M\cup\{j\}$. When a further question there is needed, one can answer from either displayed completion.

Two ways of gaining a question will be useful.

* **A movable companion.** If $a\in E\setminus Y$ and $\alpha\le t+1$, include $a$ in $M$. Answer the first query in this enlarged set by $\alpha$ as the new companion. Apply the list rule with the original list on the other $n$ places and $j$. The answer at $j$ is independent of when it is asked. This forces $n+1$ questions.
* **A large companion.** If $a\in E\setminus Y$, $\alpha\ge t+2$ and $h\in Y\cap E$, commit to the passing completion at the $n$th question in $M\cup\{j\}$. If all $n$ questions were there, move one unit from $a$ to $h$. This is feasible and lowers the peak to $U-1$, since $\alpha-1\ge t+1$ and $x_h+1\le t+1$. With a question outside this set the previous ambiguity suffices. This too forces $n+1$.

We must have $Y\subseteq E$. Indeed, $n=p-|E\cap(\{a\}\cup Y)|$. If $Y$ has a member outside $E$, either $n\ge p-1$ or $n=p-2$ with $a\in E\setminus Y$ and $Y\cap E\ne\varnothing$. Each possibility contradicts $D\le p-2$.

### What if $a$ belongs to $Y$?

Write $Y=\{a,h\}$, so $n=p-2$. If $\alpha>t$ and $x_h=0$, commit to a passing completion at the $n$th query in the list rule. When all $n$ queries were there, move a first-row unit from $a$ to $h$. Now $\alpha-1\ge t$ and $x_h+1=1\le t$, so the peak is $U-1$. Thus this case is impossible.

If $x_h>0$ and $\alpha<c_a$, instead commit to the failing completion. Moving a unit from $h$ to $a$ raises the first-row peak above the cap and preserves the second-row sum on $Y$. Again this is impossible. If $\alpha=c_a$, then $y_a=0$ and one can replace $a$ in $Y$ by a member of $E\setminus\{a,h\}$, obtaining a disjoint witness.

For the remaining overlap with $\alpha\le t$, swap the first-row entry at $a$ with the entry at some $g\in E\setminus Y$, in both tables. The companion is now $g$. The entries fit since $\alpha\le t<c_g$ and $x_g\le\alpha$, and the second-row sum on $Y$ does not decrease.

### Normal configurations

If the companion is outside $E$, it is outside $Y$. Swap its first-row entry with the one at any $g\in E\setminus Y$. The new place has capacity at least the old one and the old place receives at most $\alpha$. The witness $Y$ stays unchanged.

We have obtained a companion in $E$ and a disjoint witnessing pair there. If the recipient was $\ell\in L$, we can exchange the roles of $p,\ell$ in both tables. The larger capacity $c_p$ accommodates $t+1$, and $\ell$ accommodates $d\le t$. Finally, if $\alpha<t$, interchange $\alpha,t$ at the failing table and then make the transfer into $p$. The new recipient needs $\alpha+1\le t+1$ units. The bounds outside the first-row pair and the second-row witness are preserved.

We call the resulting situation a **normal configuration**. It has the following description, with the letters $\alpha,t$ now in nonincreasing order.

* The companion $a\in E$ and the pair $W\subset E\setminus\{a\}$ are disjoint. Write $G=E\setminus(\{a\}\cup W)$, $g=|G|=p-4\ge1$ and $n=g+1=p-3$.
* At the passing table $x_a=\alpha$ and $x_p=T=t+1$, where $\alpha\ge t\ge1$, $\alpha+T=U$, $\alpha\le c_a$ and $T\le c_p$. All other entries are at most $t$.
* The second row passes on $W$. Some member of $L$ can receive a unit from $p$ while staying at most $t$, giving the failing table.

To use the list rule, move one unit back from $p$ to a suitable $j\in L$, giving the failing table. Now $j$ is the donor in the transfer to the passing table. The rule on $G\cup\{p\}$ with this donor, together with the movable or large companion, forces $n+1=p-2$ questions. Hence $D=p-2$.

For later reference, each original boundary transfer has produced such a configuration. Its new $t$ is the original $s=\min(\alpha,t)$. The pair $W$ witnessed the second-row test already at the original $z$, even when we moved the first-row companion.

For any fixed row naming define

$$
J=R-U,\qquad K=c(W)-V,\qquad H=\sum_{\ell\in L}\min(c_\ell,t).
$$

Thus $J$ counts first-row units outside the witnessing entries in the passing table, and $x(W)\le K$. For specified $a,W,\alpha,t$ satisfying the size, disjointness, capacity and threshold conditions above, the remaining feasibility test is exactly

$$
K\ge0,\qquad 0\le J\le gt+H-1+\min(K,2t). \tag{1}
$$

Indeed, $G$ holds up to $gt$, $L$ up to $H-1$ to leave room for the transfer, and $W$ up to $\min(K,2t)$. All intermediate integer totals are attainable by filling the bounded positions successively.

## 3. The upper bound $K\le t$ and uniqueness for fixed parameters

We now work with an arbitrary normal configuration. Every contradiction in this section and the next forces $n+2=p-1$ questions.

### First, $\min(J,K)\le t$

Otherwise, by (1), take the passing table with

$$
x(W)=r=\min(J,K,2t)\ge t+1 ,
$$

using two entries at most $t$. Keep their total fixed. The split $(T,r-T)$ also fits, with $0\le r-T\le t-1$. In a failing completion of the list rule this latter split gives a passing table. It makes a pair of sum $\alpha+T$ with the companion and preserves the second-row sum on $W$.

Use the list rule on $G\cup\{p\}$ and the donor $j\in L$. If $\alpha\le T$, include the movable companion. This forces $n+1$ questions there. After $n+1$ total questions all spent there, commit to the failing completion and use the two splits on $W$. If a question was spent elsewhere the list rule still gives ambiguity.

Suppose $\alpha>T$. The list rule alone forces $n$ questions in $G\cup\{p,j\}$. Use the original split on $W$ if queried before these $n$ questions have been reached. We need ambiguity through $n+1$ total questions.

* With fewer than $n$ questions in this set, the list rule suffices.
* If the $n$th question in this set comes after one outside question in $W$, commit to the passing completion. Both $a$ and the other member of $W$ are hidden. Transfer one unit from $a$ to that member as in the large companion argument.
* If that outside question was elsewhere, commit to the failing completion. Both members of $W$ are hidden and we can use the two splits.
* If the first $n$ questions are all in this set, commit to the failing completion there. A last question outside $W$ still allows the two splits. For a last question in $W$, reply $T$ at the queried member and use $r-T$ at the other. This gives a passing table. Move one unit from $a$ to the **unqueried** member of $W$. Now $\alpha-1\ge T$ and $r-T+1\le t$. The first-row peak drops to $U-1$.

All cases contradict $D=p-2$.

### Next, $K\le t$

If $K\ge T$, we have just proved $J\le t$. Give one member of $W$ value zero and include the other in the set $G\cup\{p\}$ of the list rule. Use $J$ at a member of $G$, zeros at the other listed places and zero on $L$ at the passing table, so the donor in the failing table has value one. Every entry used in the enlarged set is at most $T$ in passing completions, including a movable companion if present. Thus the sum on $W$ is at most $K$. The enlarged rule forces $n+1$ questions, and the movable companion gives another if $\alpha\le T$. If $\alpha>T$, use the large companion argument with the zero member of $W$ to gain the extra question.

### For fixed $a,\alpha,t$ there is only one feasible $W$

By (1), the feasible pairs in $E\setminus\{a\}$ are those satisfying

$$
c(W)\ge V+r,\qquad r=\max(0,J-gt-H+1).
$$

Here $r\le K\le t$. If there are at least two feasible pairs, there are two sharing one member, say $\{b,h_1\}$ and $\{b,h_2\}$. Indeed, a largest-capacity member of $E\setminus\{a\}$ can replace either endpoint of a pair not containing it.

Fix $x_b=r$. One of $h_1,h_2$ is to receive zero and join $b$ in the second-row witness. The other serves as an ordinary position. To prepare the list, take $W=\{b,h_1\}$, set $x_{h_1}=0$ and distribute $J-r$ over $G$ and $L$ with individual bounds $t$ and $x(L)\le H-1$. Choose a donor $j$ with room in $L$ and prepare the list rule using these entries on $G$. The order again ends with a positive value if possible.

Let $M=(E\setminus\{a,b\})\cup\{p\}$, of size $n+1$. If $\alpha\le T$, include $a$ as well. Denote the resulting size by $k$. Use the following rule through $k-1$ questions in $M\cup\{j\}$.

* The first query among $h_1,h_2$ is answered zero. Treat that place as the reserved member of the second-row witness.
* On all other queries in $M$, first give $\alpha$ if the companion was included, then use the prepared list. At $j$ use the usual list reply.
* There is one adjustment if neither $h_1$ nor $h_2$ has been queried when the $(k-1)$st question in $M\cup\{j\}$ arrives, including that question. Now all places except $h_1,h_2$ have been queried in this set. If the prepared list contained a positive value, lower this last reply by one. This is feasible because it is either the positive donor reply or the last, positive, listed entry.

If a member of $\{h_1,h_2\}$ was queried, removing the reserved zero and any movable companion reply leaves exactly $n-1$ queries in the list rule. If neither was queried, the remaining total on $h_1,h_2$ equals $T$. Indeed the ordinary list entries and the optional companion are all assigned. The donor has used its passing value if the list was all zero, and otherwise the adjustment pays for the extra unit used by the donor. The choices $(0,T)$ and $(1,t)$ give opposite decisions. The former has a witnessing pair with $b$ and the zero position. The latter fails the first-row test.

This forces $k$ questions in the set. For a movable companion $k=n+2$. For a large one $k=n+1$. If all $k$ questions are spent there, give the $k$th reply from the passing completion just specified, using the list rule or the choice $(0,T)$ as applicable. In that completion every entry outside $a$ is at most $T$. Both $a,b$ are hidden. Transfer a unit from $a$ to $b$. Now $\alpha-1\ge T$ and $r+1\le T$, so the peak is at most $\alpha-1+T=U-1$.

We have proved uniqueness. A useful special case occurs when $\alpha\le T$. Every member of $E$ then has capacity at least $\alpha$, so feasibility of a pair depends only on its capacity sum and the availability of a companion outside it. There is only one feasible pair even over **all** of $E$. Otherwise choose two sharing a member and place the companion outside their union, possible since $|E|\ge4$.

## 4. The lower bound $J\le K$

We first describe a family of failures and then use it to give a reply rule. The failure criterion will keep working if a large entry has to be assigned to a different place in response to the order of questions.

### A failure criterion

Keep $x_a=\alpha$ and $x_p=T$. Suppose all other entries are at most $t$ and

$$
x(W)=K+1,\qquad x(L)\le H-1. \tag{2}
$$

Such a row, if feasible, must fail the second-row test. Otherwise move a unit from $p$ into a member of $L$ having room below the bound $\min(c_\ell,t)$. This gives a boundary transfer whose failing table has first-row peak $U-1$. Both rows cannot fail there, by Section 1. Apply Section 2 to its second-row witness, which cannot be $W$ since the sum in (2) stays unchanged.

If $\alpha>t$, Section 2 either gives a contradiction or a disjoint witnessing pair with the original companion $a$. This contradicts uniqueness for fixed $a,\alpha,t$. If $\alpha=t$, Section 2 may move the companion, but the witnessing pair still differs from $W$ because it witnessed the test at the failing table. This contradicts uniqueness over all of $E$.

The criterion still works if the entry $T$ is placed in $G\cup\{p\}$, with the other entries there at most $t$. When $\alpha\le T$ we may also place the roles $\alpha,T$ anywhere at distinct positions of $G\cup\{p,a\}$. To see this, swap the entry $T$ back to $p$ if needed. If $p$ held the companion, that role moves to the old position of $T$. The new companion is eligible since its capacity is at least $T\ge\alpha$ in the movable case. The same pair $W$ is feasible with that companion by (1). Swapping $T$ back to $p$ cannot decrease the second-row peak. The two affected second-row entries retain their sum and their maximum can only increase, since $p$ has the smaller capacity and receives the larger first-row entry. A pair using both keeps its sum and the best pair using just one does not get worse. Failure after the swap thus implies failure before it.

### If $J>K$, an extra question can be forced

Put $\delta=J-K$. By (1) and $K\le t$,

$$
1\le\delta\le gt+H-1.
$$

Choose integers $h,r$ with

$$
h+r=\delta,\qquad 1\le h\le H,\qquad 0\le r\le gt-1 .
$$

For example use $h=\max(1,\delta-gt+1)$. Prepare $g$ entries in $[0,t]$ summing to $r$, the last one $q<t$. Prepare two allocations on $L$ with entries bounded by $\min(c_\ell,t)$. The first has total $h$ and the second is obtained by removing one unit, so its total is $h-1$.

Take $M=G\cup\{p\}$ and include $a$ if $\alpha\le T$. Let $\varepsilon=1$ when $a$ is included and $0$ otherwise, so $k=|M|=n+\varepsilon$. We keep ambiguity through $n+1=k+1-\varepsilon$ questions.

The replies describe a passing completion. The first query in $W$ gets $K$, the second gets zero. If the companion is fixed separately it gets $\alpha$. On $M$, give the movable companion first if included, then the first $g-1$ prepared entries. Reserve the last two places of $M$ for $T$ and $q$, subject to the following timing rule. The roles are distinguished even if $\alpha=T$.

1. If a query in $L$ came before the penultimate query in $M$, give $q$ at that penultimate query and reserve $T$ for last.
2. Otherwise give $T$ at the penultimate query in $M$ and reserve $q$ for last.
3. Use the first allocation on $L$ except when the first query in $L$ comes after **exactly** $k-1$ queries in $M$. In that case use the second allocation and raise the still hidden $q$ to $q+1$.

The choice of allocation is made at the first query in $L$. With no such query use the first allocation in the completion. The change is balanced and $q+1\le t$. Hence the total is correct, the roles $\alpha,T$ pass in the first row, and $x(W)=K$ gives the second-row witness.

For the first $n+1$ queries write $d_M,d_W,d_L$ for the counts in $M,W,L$. Let $\eta=1$ if a separate large companion is still hidden and $\eta=0$ otherwise. The number of queries spent on a separate companion is $1-\varepsilon-\eta$. Since $k=n+\varepsilon$, we have

$$
d_W+d_L=k-d_M+\eta .
$$

Here are opposite completions for every possible distribution of the queries.

* **At most $k-2$ queries in $M$.** The two reserved entries are hidden and no adjustment was needed. Transfer one unit from $T$ to $q$. The peak is now $U-1$.
* **Exactly $k-1$ in $M$, with $T$ hidden.** A query in $L$ came early. Thus $d_L\ge1$ and $d_W\le\eta\le1$. Use the hidden zero of $W$ as the recipient of a unit from $T$. The first row fails.
* **Exactly $k-1$ in $M$, with the last prepared entry hidden.** If $\eta=1$, transfer one unit from the separate companion to the hidden entry. The donor remains at least $T$ and the recipient becomes at most $T$, so the first row fails. Otherwise $d_W+d_L=1$. If $L$ has not been queried, move a unit of its positive total $h$ to a hidden zero of $W$. If $L$ has been queried, its first query came after exactly $k-1$ queries in $M$. No member of $W$ was asked. Move one unit from the hidden $q+1$ to a zero in $W$. In both cases (2) holds, with $x(L)=h-1$ and all entries outside the two roles at most $t$. The failure criterion applies.
* **All $k$ queries in $M$.** If $\eta=1$, at most one member of $W$ has been queried. Move a unit from the separate companion to the hidden zero in $W$, making the first row fail. Otherwise neither $W$ nor $L$ has been queried. Move one unit from $L$ to a zero in $W$ and use (2).

This would give $D\ge n+2$. We have proved, for every normal configuration,

$$
0\le J\le K\le t . \tag{3}
$$

## 5. Small tail columns and a common witnessing pair

### Every tail capacity is at most $t$

Suppose $c_\ell\ge T$ for some $\ell\in L$. Include $\ell$ in $M=G\cup\{p\}$, and include $a$ too if $\alpha\le T$. Outside $M$ use zeros except for a separate large companion if present. In $M$, give the movable companion first if included, assign $J$ to one further place, and use zeros until the last place receives $T$. There are $g+1\ge2$ places apart from the roles $\alpha,T$, so the last two places in $M$ have entries zero and $T$. This passes by (3).

After $n+1$ total queries, if at least two places in $M$ remain hidden, move one unit from $T$ to the reserved zero. If exactly one remains, it holds $T$ and at most one question was outside $M$. Move one unit from $T$ to a hidden zero of $W$. If all of $M$ was queried, there is a separate large companion and every query was in $M$. Move a unit from the companion to a member of $W$. All these changes make the first row fail, contradicting $D=p-2$.

Thus

$$
c_\ell\le t\quad(\ell\in L). \tag{4}
$$

### The same row is critical in every boundary transfer

Write $S=\sum_i c_i-R$ for the second-row total. A normal configuration gives

$$
S-V=(K-J)+(c_a-\alpha)+(c_p-T)+c(G)+c(L)\ge c_p+1,
$$

since $g\ge1$ and $L$ is nonempty. If the row names were reversed in another normal configuration, its outside mass would be $S-V$. By (3) that mass would be at most its own $t\le c_p-1$, an impossibility. Section 2 produces a normal configuration for every boundary transfer, so we may keep the same row names throughout.

### The same pair $W$ works for every normal configuration

By (3), $J\le t$ and $g\ge1$. Thus the minimum $r$ in Section 3 is zero. For each normal configuration,

$$
W\ \text{is the unique pair in } E\setminus\{a\}
   \ \text{with capacity sum at least } V. \tag{5}
$$

In particular both members of $W$ strictly exceed every member of $G$ in capacity. Hence $W$ lies among the first three columns.

Suppose two configurations have different pairs. They intersect, and each must contain the other's companion by (5). Write the pairs as $\{b,a'\}$ and $\{b,a\}$ with companions $a,a'$ respectively. Take the larger of the two values of $t$ and its corresponding $\alpha=U-1-t$, the smaller companion value. Both configurations still work with these common parameters. Each companion can hold $\alpha$, and (1) holds since $J\le t$ and each pair can witness the second row.

If $\alpha\le T$, uniqueness over all of $E$ in Section 3 is contradicted. Thus $\alpha>T$. Use the list rule with $G=E\setminus\{a,a',b\}$ and $M=G\cup\{p\}$. Prepare its list with $J$ in one place and zeros in the others. Take all of $L$ zero at the passing table and use a donor of value one at the failing table. Give $b$ value zero. The first queried of $a,a'$ gets zero and the other gets $\alpha$, with these roles decided upon completion if necessary. The second row passes on $b$ and the zero member of $a,a'$.

The list rule forces $n$ questions in $M$ and the donor together. Through $n+1$ total questions, if at least $n$ were in that set, commit to its passing completion. At most one question was outside it. Among $a,a',b$ an unqueried companion of value $\alpha$ and an unqueried zero remain. Transfer a unit from the former to the latter. The first-row peak drops to $U-1$. This contradiction proves uniqueness of $W$ across configurations.

## 6. The two batches

Fix $b\in W$ and ask

$$
E\setminus\{b\}
$$

in the first batch. Consider any feasible answers. If no boundary transfer is consistent with them, asking $b$ suffices. Indeed any two completions agreeing on this additional answer are connected by transfers among $\{p\}\cup L$. No such transfer can change the decision, including transfers internal to $L$. Whether a consistent boundary transfer exists can be decided by finite enumeration without further questions.

Otherwise take a consistent boundary transfer and return to its **original** notation from Section 1. In particular, $t,\alpha$ may now be in either order. The normal configuration obtained from it has parameter $s=\min(t,\alpha)$. By (3), (4) and the uniqueness results,

$$
0\le J\le K\le s,\qquad c_\ell\le s\quad(\ell\in L).
$$

The original recipient must be $p$, since it needs capacity at least $t+1>s$. Also the original failing table satisfies $x(W)\le K$, by Section 2. Put $O=E\setminus W$.

### The original first-row companion belongs to $O$

The first batch has fixed $x_a=\alpha$. The normal configuration kept the companion index $a$. By (5), any witnessing pair for the second row avoiding $a$ must be $W$. This also excludes pairs using $p$ or $L$, since some member of $G$ has capacity at least that of any such column and even the largest member of $W$ together with any member of $G$ falls short of $V$.

We claim even a pair using $a$ cannot witness the second-row test with $x_a=\alpha$. Otherwise $c_a-\alpha+c_h\ge V$ for some $h\in E\setminus\{a\}$, taking a largest capacity other than $a$ if necessary. Construct a failing table with

$$
x_a=\alpha,\qquad x_p=t,\qquad x_\ell=1,\qquad
x_h=0,\qquad x_{h'}=J
$$

for any $\ell\in L$ and $h'\in E\setminus\{a,h\}$, with zeros elsewhere. These values fit, sum to $R$, and $J\le s$. Transferring one unit from $\ell$ to $p$ makes the first row pass. The second row passes throughout on $\{a,h\}$. If $\alpha>t$, this is the impossible overlap with $x_h=0$ in Section 2. If $\alpha\le t$, the swap in that section gives a normal configuration with pair $\{a,h\}$, contradicting uniqueness of $W$.

Thus the second row passes exactly when $x(W)\le K$. In that event every position outside $\{a,p\}$ has first-row entry at most $s$. This follows from the first replies on $O\setminus\{a\}$, the bound on $W$, and (4) on $L$. The first row passes exactly when $x_p\ge t+1$. Conversely, this inequality already leaves at most $J\le K$ units outside $\{a,p\}$, so the second row then passes automatically. The decision on the whole branch is $[x_p\ge t+1]$.

### The original companion belongs to $W\cup L$

Here $\alpha=s$. Indeed $x(W)\le K\le s$ at the original table, and all capacities in $L$ are at most $s$. Every column of $O$ can play the companion in the normal configuration. Its required entry is the original $t$, and all those capacities are at least $c_p\ge t+1$. Feasibility follows from (1) and $J\le s$.

Consequently $W$ is the only pair of columns anywhere with capacity sum at least $V$. For each column of $O$, use another column of $O$ as the companion in (5), possible since $|O|\ge2$. Even the largest member of $W$ together with that first column falls short of $V$. All columns in $O$ are therefore smaller than both members of $W$, and $p,L$ have no larger capacities. Hence the second row passes exactly when $x(W)\le K$.

We show that this case requires $\alpha=1$, $J=0$ and $K=1$. Write $M=O\cup\{p\}$, of size $p-2$. We will derive contradictions by maintaining ambiguity through $|M|$ questions. These are lower bounds for the original problem, so the first-batch answers need not be preserved.

**Suppose $\alpha\ge2$.** Prepare a passing completion with $t+1$ at the last queried place of $M$. Distribute $J$ among the other $|M|-1\ge2$ places in entries at most $\alpha-1$. This is possible since $J\le\alpha$ and $2(\alpha-1)\ge\alpha$.

If the original companion was in $L$, put $\alpha$ there and zero elsewhere outside $M$. If it was in $W$, then $K=\alpha$, and we can put $\alpha$ at the first queried member of $W$ and zero at the other, with $L$ zero. These assignments have total $R$ and pass on the last place of $M$ together with the position holding $\alpha$, and on $W$ in the second row.

* With at least two places of $M$ hidden, move one unit from its last place to another hidden place there. All entries except the former are at most $\alpha\le t$, and the largest two sum to at most $t+\alpha=U-1$.
* With exactly one hidden, at most one question was outside $M$. Move a unit from the last place of $M$ to a hidden zero of $W$. Again the first row fails.
* With all of $M$ queried, the position holding $\alpha$ and a zero of $W$ are hidden. Move a unit from the former to the latter. Every entry except the one holding $t+1$ is now at most $\alpha-1$, so the first row fails.

This contradicts $D=p-2$.

**Suppose $\alpha=1$ and $J=K$.** Here $J=K$ is either zero or one. Use zeros in $M$ except for $t+1$ at its last queried place. Put $K$ units on $W$ and one unit in $L$. This passes and has the required total. If at least two places of $M$ are hidden, move one unit from its last place to another hidden place there. This makes the first row fail. If exactly one is hidden, move one unit from it to a hidden member of $W$. Such a member has room since its capacity is at least $t+1\ge2$. If all of $M$ has been queried, move the unit from $L$ to $W$. The latter two moves make the second row fail. This too contradicts $D=p-2$.

The only remaining possibility is $\alpha=1$, $J=0$ and $K=1$. On our branch, when the second row passes, all entries other than $x_p$ are at most one by the fixed replies on $O$ and the bounds on $W,L$. Thus $x_p\ge t+1$ is necessary. It is also sufficient, since $R=U=t+2$ leaves at most one unit outside $p$. The first row then has all its mass on at most two columns and $x(W)\le1$.

In all cases with a consistent boundary transfer, asking $p$ suffices. The first batch has $p-2$ questions and the second at most one. This proves $B_2\le p-1=D+1$ in the remaining case, completing the theorem.
