# Two batches for two peaks of rank three

Proof draft for independent review, 20 December 2026. This extends the reply arguments in the What Follows? project's *A sharp bound for any two peak lengths* and *Two batches cost at most one extra question for two-month peaks*. No priority claim is intended. The proof below uses no enumeration.

## Statement

Let $c_1\ge\cdots\ge c_m$ be positive integers, with $m>3$. All integer first rows $x$ with $0\le x_i\le c_i$ and $\sum_i x_i=R$, $0<R<\sum_i c_i$, are possible. The complementary row is $y=c-x$. For integer thresholds $U,V$ decide

$$
[T_3(x)\ge U]\ \land\ [T_3(y)\ge V],
$$

where $T_3$ sums the three largest entries. A query reveals a whole column. Let $D$ be the minimum worst-case cost of a deterministic sequential strategy, $B_2$ that of a fixed first list and a single follow-up list chosen from its answers, and $p$ the shortest sufficient prefix length in the given capacity order. Each column in either list costs one. Empty lists are allowed.

**Theorem.** We have $B_2\le D+2$. More specifically, if $p\ge6$ and $D\le p-3$, then $D=p-3$ and there is a column $b$ among the first five with the following strategy. Ask the first $p-1$ columns except $b$. After the answers ask just one of $b,p$.

Indeed $D\le2$ allows the whole tree in two batches, and $p\le D+2$ allows the prefix. In the remaining case $p\ge6$ and $D\le p-3$. We assume these two inequalities throughout. The known general prefix bound already gives $D=p-3$. We also give the needed lower bound directly below.

Write

$$
E=\{1,\ldots,p-1\},\qquad L=\{p+1,\ldots,m\},\qquad
g=p-6,\qquad n=g+1.
$$

In particular $p-3=n+2$. For a vector $z$ write $z(I)=\sum_{i\in I}z_i$.

## 1. Transfers and the two witnesses

Rows agreeing on a fixed list are connected by single-unit transfers on its complement. Move a unit from an entry above its target to one below until they agree. This preserves the total and respects all bounds. Also $L$ is nonempty since the last column follows from all the others. Minimality of $p$ gives a decision-changing transfer outside $E$. Every such transfer uses $p$ and some $\ell\in L$, since the prefix suffices. Call these **boundary transfers**.

Take any boundary transfer with failure $z$ and success $w$. Name a failing row at $z$ the first row, interchanging rows, totals and thresholds together if needed. Use $x,y$ for the rows at $z$, so that

$$
x(w)=x+e_i-e_j,\qquad \{i,j\}=\{p,\ell\}.
$$

A witnessing triple for the first row at $w$ consists of $i$ and two companions $A$, with $j\notin A$. Put $t=x_i,\ d=x_j,\ s=\min(\{t\}\cup\{x_a:a\in A\})$. We have

$$
x(A)+t=U-1,\qquad 1\le d\le s,\qquad c_i\ge t+1.
$$

Every entry outside $A\cup\{i\}$ is at most $s$, by replacing a smallest entry there if necessary.

### Conventions

To contradict $D\le p-3$ we keep opposite completions through $p-3$ questions. We may assume distinct queries. Give entries of the row currently called first. Unmentioned positions have their specified values, and lists are used in order of first queries in the indicated set. When a role is reserved for a last position, an unfinished transcript is completed by appending the unqueried positions. All choices affecting already given answers must be made in time.

### Two basic reply rules

Suppose the second-row success at $w$ uses $H\cup\{j\}$ with $|H|=2$, $i\notin H$. For the first rule assume $c_i\le c_j$. Put the entries of $x$ on $E\setminus(H\cup A)$ in a list. We may include any companions in $E\setminus H$ of value at most $c_i$ as additional listed entries. Use the list on the corresponding set of positions together with $i,j$, reserving the last two places for $(t,d)$ or $(t+1,d-1)$. The last two have capacities at least $c_i,c_j$ in some order. Only the original $i$ can be too small for the second role. The first allocation fails by permutation. The second passes by the substituted first-row companions and the second-row witness using $H$ and the new donor. All listed entries fit. This forces the size of the set minus one questions there, and either completion can then be chosen.

For the second rule suppose the second row at $z$ passes on a triple $Y$ omitting $i$. Let $G=E\setminus(A\cup Y)$. Take $M=G\cup\{i\}$ and include any companions in $E\setminus Y$ of value at most $c_i$ as movable companions. Give the movable values first in $M$. List the entries on $G$, putting a positive one last if possible. After the movable values, give the list on $M$. At $j$ reply $d$ if the list has a positive entry, and $d-1$ otherwise. For $|G|\ge1$, after $|M|-1$ queries in $M\cup\{j\}$ all the movable values have been given and the two remaining places allow these choices.

| Remaining situation | Failure | Success |
|---|---|---|
| $j$ hidden, listed second | $(t,d)$ | $(t+1,d-1)$ |
| $j$ asked, last listed value $a>0$ | $(t,a)$ | $(t+1,a-1)$ |
| $j$ asked, list all zero | $(t,1)$ | $(t+1,0)$ |

In the last line the answer at $j$ paid for the extra unit. Outside the first-row roles all entries stay at most $s$, and the second-row sum on $Y$ does not decrease, even if $j\in Y$. Thus this **list rule** forces $|M|$ questions in $M\cup\{j\}$. At that count one may commit to either displayed completion. With $G$ empty and no movable companions, the original two tables give the same conclusion for $|M|=1$. We will handle an empty $G$ with movable companions separately.

### Both rows cannot fail

Otherwise name the rows so $c_i\le c_j$. The second-row witness must be as in the first rule. We show how to count the extra questions beyond that rule.

Move any companion outside $E$ into $E\setminus H$, exchanging its first-row entry with a spare position outside $A\cup H$ in $E$. Do the same with any companion in $H$ of value at most $t+1$. Such spare positions exist when needed since $|E|\ge5$. They can hold the moved entries, and the old positions receive values at most $s$. The second-row witnessing sum at $w$ stays at least $V$. From here we need only that success, regardless of the new second-row value at the failing table.

If one companion exceeds $t+1$ and the other has value $\beta\le t$, the latter lies outside $H$. If $\beta<t$, swap $\beta,t$ at the failing table and use the new smaller recipient value in the transfer. If $\beta=t$, move one unit from the larger to the smaller companion. The latter has capacity at least $c_i\ge t+1$. In each operation both companion values become at least the current $t+1$. A decrease at a companion in $H$ only improves the second-row witness.

Let $r=|H\cap E|$ and let $k$ count the companions outside $H$ exceeding the current $t+1$ after these operations. Include all other exclusive companions in the first rule. It forces $N=p-r-k$ queries. To force $p-2$ we need $q=r+k-2$ more if positive. In this event $k\ge q$, and at least $q$ members of $H\cap E$ are outside $A$, since at most $2-k$ are companions. Both companions have value at least $t+1$ when $k>0$, by the preceding adjustment. Commit to success on reaching $N$ queries there. Through $N+q-1$ questions an unqueried large companion and an unqueried member of $(H\cap E)\setminus A$ remain. Move one unit from the former to the latter. The donor stays at least $t+1$, and the recipient reaches at most $t+1$. The first-row peak falls to $U-1$. With fewer than $N$ queries in the rule its original ambiguity suffices. This is a contradiction.

### The second-row triple is inside $E$

The second row passes at $z$. A witnessing triple omitting $i$ exists. If needed replace $i$ by an element of $E\setminus(A\cup Y)$ for the current triple $Y$, since $|E|\ge5$ and $i\notin E$. Its first-row value is at most $s$ and its capacity at least $c_i$.

Take **any** such witness $Y$ omitting $i$. As above move companions outside $E$ or shared companions of value at most $t+1$ to spare positions in $E\setminus(A\cup Y)$ by swaps. This preserves the witness. For a remaining shared companion with second-row value zero replace its membership of $Y$ by a spare position in $E\setminus(A\cup Y)$. These replacements preserve $r=|Y\cap E|$. The new triple still witnesses success at the original $z$, as each removed entry there was zero in the second row. All remaining shared companions exceed $t+1$ and have positive second-row values.

Suppose $r\le2$. Make the same balancing adjustment as above if one companion exceeds $t+1$ and the other has value at most $t$, using $Y$ in place of $H$. The adjustment in the equal case may decrease a shared large companion, which improves the witness. With $k$ the number of exclusive companions exceeding the current $t+1$, the list rule including all other exclusive companions forces $N=p-r-k$ questions. Here $G$ is nonempty. As before $q=r+k-2$ more are needed if positive. The same count leaves an unqueried large companion and an unqueried member of $(Y\cap E)\setminus A$ available for the transfer from success. This contradicts $D\le p-3$. Hence $r=3$.

If there are still shared companions, $G$ is again nonempty. With $k$ counting exclusive companions above $t+1$, the list rule gives $N=p-3-k$. If both companions exceed $t+1$, at least one is shared and we need $k+1\le2$ more questions. There are at least $k+1$ members of $Y\setminus A$. Use the preceding transfer from success with **both** companions available as donors, including shared ones. Otherwise the one shared companion exceeds $t+1$ and the other is movable, so $k=0$ and one more question suffices. If some entry on $Y\setminus A$ is positive, commit to failure and transfer one from that entry to the shared companion. Its positive second-row value allows the transfer, which preserves the second-row sum on $Y$ and raises the first-row peak. If both entries are zero, commit to success and move a unit from the shared companion to either zero. The first-row peak drops, since $1\le s$. In both cases all $N$ questions would have to be in the list rule, leaving the two places of the transfer hidden. This excludes the remaining overlap.

### Normal configurations

We have companions in $E$ and a disjoint witnessing triple $W$ there. If $i\ne p$, exchange the two endpoint roles in the two tables. The larger capacity at $p$ can hold $t+1$, and the other endpoint can hold $d\le t$. If a companion value is smaller than $t$, swap a smallest one with $t$ at the failing table before making the transfer. This keeps $W$ and makes the new recipient value the original $s$.

Thus a **normal configuration** has two companions $A\subset E$, a disjoint triple $W\subset E$, $G=E\setminus(A\cup W)$ of size $g$, and the following data at success.

* The companions have specified values at least $t\ge1$. At $p$ the value is $T=t+1\le c_p$. Together these roles sum to $U$.
* All other entries are at most $t$. The second row passes on $W$. One tail position can receive a unit from $p$ while keeping its first-row value at most $t$.

For every original transfer the new $t$ is its original $s$, and the new $W$ was a witness at its original failure. Define

$$
J=R-U,\qquad K=c(W)-V,\qquad H=\sum_{\ell\in L}\min(c_\ell,t).
$$

For specified roles meeting the size, disjointness, threshold and capacity conditions, the exact remaining feasibility test is

$$
K\ge0,\qquad 0\le J\le gt+H-1+\min(K,3t). \tag{1}
$$

This follows by distributing the remaining mass on $G,L,W$ up to the three indicated bounds. Every intermediate integer total can be filled, and the tail bound leaves room for a transfer.

In lower bounds from normal configurations we call companions exceeding $T$ large and all others movable. Write $k$ for the number of large ones and

$$
M=G\cup\{p\}\cup\{\text{movable companions}\},\qquad m_0=|M|=n+2-k.
$$

The count through which we seek ambiguity is $n+2=m_0+k$. A useful adjustment, when a large companion occurs with one of value $t$, moves one unit from the former to the latter. This preserves (1) and makes both at least $T$. It can decrease $k$. Whenever used we take the counts after the adjustment.

## 2. Upper bound on $K$ and uniqueness at fixed roles

### First $\min(J,K)\le t$

Suppose otherwise. Put $r_0=\min(J,K,3t)\ge T$ on $W$ at success, possible by (1). Use the standard split

$$
(a,t,b),\qquad a=\max(0,r_0-2t),\qquad b=r_0-a-t\in[1,t].
$$

Assign these in order of queries in $W$ unless a change is specified. At a failing completion of the list rule, the split $(a,T,b-1)$ makes the table pass. The new $T$ replaces the entry $t$ in the first-row peak and the sum on $W$ is unchanged.

Suppose $g\ge1$ or $k=2$. The list rule forces $m_0$ queries in $M\cup\{j\}$, using a suitable donor $j\in L$. With fewer queries there the standard split always allows both completions. If $k\le1$, commit to failure on reaching $m_0$ queries there. At most one question is in $W$ through the required count, so both splits are possible.

If $k=2$, on reaching $m_0$ queries in the rule commit to success if two questions have already been asked in $W$. Both large companions and one member of $W$ are hidden, and moving a unit from a large companion to that member lowers the peak. Otherwise commit to failure. With at most one question in $W$ the two splits still work. If a second question in $W$ follows commitment to failure, answer $T$ there and use $b-1$ at the last position. This passes. Both large companions remain hidden. Move one unit from one of them to the **unqueried** member of $W$. The peak drops to $U-1$.

For $g=0,\ k\le1$, give the failing values on $L$ and give the movable companions first in $M$, reserving $t$ for last. Through three questions, at most one in $W$ allows both splits. With at least two in $W$, at most one question is outside, so the last position in $M$ is hidden since $m_0=3-k\ge2$. If two questions were in $W$, move one unit from its hidden value $b$ to that position. If all three were in $W$, use the original donor in $L$. The first-row peak rises and the second-row sum on $W$ does not decrease.

### Now $K\le t$

If $K\ge T$ we have just proved $J\le t$. Include one member of $W$ in the ordinary set $G$ of the list rule and put zero at the other two. Prepare the enlarged list with $J$ in one place and zeros elsewhere, and take the tail zero at success with donor value one at failure. The enlarged ordinary set is nonempty. The included member of $W$ receives at most $T$ in every passing completion, including when it receives a movable companion. The rule forces $m_0+1$ questions. If that count is reached, at most $k-1$ questions are outside. A hidden large companion can give a unit to a hidden zero of $W$, lowering the peak. This includes the possibility $k=0$, in which the count cannot be reached. We conclude $K\le t$.

### Uniqueness with the large companions fixed

Fix the row naming, the values of $t$ and both companions, and the positions of any large companions. The movable companions may go anywhere in $E$ outside these positions and the chosen triple. By (1), among triples $W\subset E$ avoiding the large positions the eligible ones satisfy exactly

$$
c(W)\ge V+r,\qquad r=\max(0,J-gt-H+1).
\tag{2}
$$

Here $r\le K\le t$ from the given configuration. There is room for all movable companions because $|E|\ge5$.

Suppose two eligible triples exist. There are two sharing two members, say $B\cup\{h_1\}$ and $B\cup\{h_2\}$. To see this, replace positions of any eligible triple by the three largest available capacities one at a time, retaining eligibility. Give the first member of $B$ queried value $r$, the other zero. Set

$$
M'=(E\setminus(B\cup\{\text{large companions}\}))\cup\{p\},
\qquad |M'|=m_0+1.
$$

One of $h_1,h_2$ is to receive zero for the second-row witness. The first of these queried is assigned that role. The remaining ones in $M'$ play the roles of the original $M$.

For $g\ge1$ distribute $J-r$ on $G,L$ with entries at most $t$ and tail sum at most $H-1$. Prepare the list rule with these ordinary entries and a donor $j\in L$. The replies at nonreserved places of $M'$ give the movable companions first, then the ordinary list. At $j$ use the list rule. There is one adjustment. If neither special position has been queried through the $m_0$th question in $M'\cup\{j\}$, including that question, lower this last reply by one when the ordinary list had a positive value. The reply being lowered is either the positive donor reply or the last, positive, listed entry.

If the reserved zero was given, removing it leaves $m_0-1$ queries of the ordinary rule. If neither special position was queried, their remaining total is $T$. Indeed all ordinary and companion replies have been given, and the adjustment pays for the extra donor unit if needed. The choices $(0,T)$ and $(1,t)$ give success and failure, with the first coordinate assigned to whichever special position is queried first. Thus $m_0+1$ questions are forced. If reached, commit to success. At most $k-1$ questions lie outside this set, leaving a large companion and a zero of $B$ hidden. Move one from the former to the latter, lowering the peak.

For $g=0$ put $J-r$ on $L$ within its bounds, leaving room for one more. In $M'$ give the reserved zero by the same rule. Give the movable companions at the first other positions and $T$ last. The zero cannot be the last reply in $M'$ since it is assigned at the first of two special positions. This gives a passing completion.

Through three questions, if $M'$ is not exhausted, $T$ is hidden. Transfer a unit from it to a hidden zero of $B$ if possible, or to the tail if no tail question was asked. The only other case has two questions in $B$ and one in $L$. All of $M'$ is then hidden. Assign $T$ and zero to $h_1,h_2$ and transfer between them. If $M'$ is exhausted, at most $k-1$ questions were outside, and a large companion can give one unit to a hidden zero of $B$. All these moves lower the peak.

This proves uniqueness in (2).

## 3. The lower bound $J\le K$

### A failure criterion

Keep the specified companion values and $x_p=T$ with all other entries at most $t$. Suppose

$$
x(W)=K+1,\qquad x(L)\le H-1. \tag{3}
$$

Such a feasible table fails. Otherwise move a unit from $p$ to a tail entry with room under its bound $\min(c_\ell,t)$. The first-row peak drops to $U-1$, giving a boundary transfer. Section 1 gives a triple witnessing the second row at this failure. It differs from $W$ since (3) still holds on $W$. The normalization keeps every large companion at its position. A shared large companion can only be removed from the second-row witness, since the remaining overlap was ruled out. The recipient value at failure is already the minimum $t$. This contradicts uniqueness in (2).

The criterion also works for the same movable roles and $T$ at arbitrary distinct places of $M$, with the other entries there at most $t$. Exchange $T$ back to $p$ if necessary. The movable companion values fit in their new positions. The second-row peak cannot decrease in the exchange. The two affected second-row entries retain their sum, and their maximum can only increase since $p$ has the smaller capacity and receives the larger first-row entry. A witnessing triple using both keeps its sum and one using just one can take the larger. Thus success before the exchange would imply success afterwards.

### The extra question if $J>K$

Suppose $\delta=J-K\ge1$. By (1) and $K\le t$, $\delta\le gt+H-1$. Make the adjustment of companion values from Section 1 if needed so that whenever a large companion is present both companions are at least $T$. Section 2 and the failure criterion apply to the adjusted configuration. Use the current $M,m_0,k$. Give the first query in $W$ value $K$ and the other two zero. Large companions are fixed separately.

For $g\ge1$ choose integers

$$
h+r'=\delta,\qquad 1\le h\le H,\qquad 0\le r'\le gt-1.
$$

One can take $h=\max(1,\delta-gt+1)$. Prepare $g$ ordinary entries in $[0,t]$ summing to $r'$, the last $q<t$. Prepare a first allocation on $L$ of total $h$ with bounds $\min(c_\ell,t)$ and a second obtained by removing one unit.

In $M$ give the movable values, then the first $g-1$ ordinary entries. Keep $T$ and $q$ for the last two places, using the following rule.

1. If a tail question came before the penultimate question in $M$, give $q$ at the penultimate question and reserve $T$ for last.
2. Otherwise give $T$ at the penultimate question and reserve $q$ for last.
3. Use the first tail allocation except if the first tail question comes after **exactly** $m_0-1$ questions in $M$. In that case give the second allocation and raise the still hidden $q$ to $q+1$.

When the tail is untouched use the first allocation in the completion. This describes a passing table of the correct total. Distinguish the roles even for equal values.

Through $m_0+k$ questions let $d_M,d_W,d_L$ count the queries in these sets, and $\eta$ the number of unasked large companions. Since $k-\eta$ separate large companions have been queried,

$$
d_W+d_L=m_0-d_M+\eta.
$$

* If $d_M\le m_0-2$, both reserved entries are hidden and no adjustment was made. Transfer a unit from $T$ to $q$. The first row fails.
* If $d_M=m_0-1$ and $T$ is hidden, a tail query came early. Thus $d_W\le\eta\le2$. Transfer one from $T$ to a hidden zero in $W$, lowering the peak.
* If $d_M=m_0-1$ and the last ordinary position is hidden, first consider $\eta>0$. A hidden large companion can donate to the hidden ordinary position, even if its value is $q+1$. The donor stays at least $T$, the recipient reaches at most $T$, and the other companion is at least $T$, so the first-row peak drops. When $\eta=0$, we have $d_W+d_L=1$. With no tail query move a unit of the positive tail mass to a hidden zero of $W$. With a tail query its first one came after exactly $m_0-1$ questions in $M$. Move one unit from the hidden $q+1$ to a zero in $W$. Both cases give (3) with tail sum $h-1$.
* If $d_M=m_0$ and $\eta>0$, then $d_W\le\eta\le2$, and a hidden large companion can give a unit to a hidden zero of $W$. Otherwise neither the tail nor $W$ was queried, so move a unit from the tail to $W$ and apply (3).

For $g=0$ we have $1\le\delta\le H-1$. Put $\delta$ in the tail with room for one more, and use movable companions first and $T$ last in $M$. Through three questions, if $M$ is not exhausted, move one from $T$ to a hidden zero of $W$, or to the tail if all three questions were in $W$. If $M$ is exhausted, the last bullet applies with tail total $\delta$ in place of $h$.

These contradictions establish, for every normal configuration,

$$
0\le J\le K\le t. \tag{4}
$$

## 4. Tail bounds and a common omitted column

### Small tail capacities

If some $\ell\in L$ has capacity at least $T$, include it in $M$, increasing its size to $m_0+1$. Put $J$ at the first queried member of $W$ and zero at the others. Use zero on the rest of the tail. In the enlarged set give movable values first, then $g+1$ zeros, then $T$. This passes by (4).

Through $m_0+k$ questions, with at least two positions hidden in the enlarged set move a unit from $T$ to its reserved zero. With one hidden, at most $k\le2$ questions were outside. Move one unit from $T$ to a hidden zero of $W$. With no hidden position there, at most $k-1$ questions were outside, and a hidden large companion can give one unit to a hidden zero of $W$. The first row fails in each case. Hence

$$
c_\ell\le t\quad(\ell\in L),\qquad H=c(L). \tag{5}
$$

For completeness the same passing rule on $M$ **without** any extra position, now using just $g$ zeros, forces $D\ge m_0+k=p-3$. Through $m_0+k-1$ questions with at most one position of $M$ hidden the preceding counts are unchanged. With at least two hidden and $g\ge1$ use the reserved zero. For $g=0$ there are just two total questions through which ambiguity is needed, so a hidden $T$ can always give a unit to a hidden zero of $W$.

### The triple is the same for a fixed row naming

For each row naming that occurs in a boundary transfer, we show all normal configurations use one triple $W$ inside the first five columns. In (2) we now have

$$
r=\max(0,J-gt-c(L)+1).
$$

This is zero for $g\ge1$ by (4). It is independent of $t$ also for $g=0$. Given two companions, $W$ is the only triple in $E\setminus A$ with capacity sum at least $V+r$. Every member of $W$ therefore has strictly larger capacity than every member of $G$. In particular $W$ lies within the first five, including when $G$ is empty.

All configurations can be compared at

$$
t_*=\min(c_p-1,\lfloor (U-1)/3\rfloor),\qquad T_*=t_*+1 .
$$

This $t_*$ is at least each earlier $t$. For the same $W$ choose the two largest remaining capacities in $E$, resolving ties by the given order, as companions. These are exactly the other two among the first five. Their sum is at least $U-T_*$ since they dominate the original companion capacities, and each has capacity at least $T_*$. They can hold $U-T_*\ge2t_*$ in entries at least $t_*$. Feasibility follows from (1) and (4).

If $U-T_*\le2T_*$, both companion values can be made movable with the same values across configurations. Uniqueness follows from (2) with no fixed large companions. Otherwise set $Q=U-T_*>2T_*$ and give both companions values at least $T_*$.

Suppose two different companion pairs $A_1,A_2$ among the first five are possible, with the complementary triples there as witnesses. If they share a column $a$, give it the common value $\min(c_a,Q-T_*)$. The other required value fits either partner by feasibility. For disjoint pairs choose any feasible values at least $T_*$ on each. At the first query in the symmetric difference of the pairs, choose the pair **omitting** that column. Before then only common companions and common witness members among the first five could have been queried. Give the first queried witness member $J$ and the others zero. With no query in the difference either choice remains available.

Independently run the list rule without movable companions on the $g$ positions in $E$ after the first five, together with $p$ and a tail donor. Use zeros in the list and in the tail at success, with donor value one at failure. This forces $n$ queries there, also when $g=0$. On reaching that count commit to success. At most two questions were outside the rule. An unqueried companion remains because identifying both selected companions would require also querying an omitted member in the symmetric difference. A hidden zero of the witness triple remains as well. Move a unit from the companion to that zero. The donor stays at least $t_*$ and the first row fails. This contradiction proves uniqueness.

Uniqueness here concerns the normal triple for a fixed row naming. We make no uniqueness assertion for the original companion set or for all possible witnesses at an individual table. There are at most two possible row namings. Their normal triples, if both occur, intersect because they are triples in the same five columns. Choose $b$ in every resulting triple. We will omit this column from the first batch.

### A capacity gap, including the case $p=6$

We need

$$
c_w>c_p+K-r\qquad(w\in W). \tag{6}
$$

For $g\ge1$ replace $w$ by any member of $G$ in (2). Its capacity is at least $c_p$, so uniqueness proves (6).

Take $g=0$. If (6) fails at $w$, the triple $(W\setminus\{w\})\cup\{p\}$ also has capacity at least $V+r$. Write $B=W\setminus\{w\}$. Give $B$ zeros and put $J-r$ in the tail, which leaves at least one unit of room by the definition of $r$. Give large companions their fixed values. Among $M\cup\{w\}$, of size $4-k$, give the first query in $\{p,w\}$ value $r$. Give the movable companion values at the first other positions and reserve $T$ for last. A last query cannot be the first in $\{p,w\}$. This gives a passing completion witnessed in the second row by $B$ and the position receiving $r$.

Through three questions, if the enlarged set is exhausted, at most $k-1$ were outside and a large companion can give a unit to a hidden zero of $B$. Otherwise $T$ is hidden. Move a unit from it to a hidden zero of $B$ if possible, or to the tail if no tail question was asked. The remaining case has two queries in $B$ and one in $L$. All the enlarged set is hidden. If $r<t$, move one unit from $T$ to the position receiving $r$.

When $r=t$, necessarily $J=t$, $c(L)=1$ and the planned tail total is zero. On receiving the **third** query, before answering it, check if the three queries are exactly the two positions of $B$ and one tail position in any order. In that case answer one instead of zero and lower the value $r$ on its still hidden position by one. The passing witness still has first-row sum at most $r$, even if the adjusted reply was in $B$. Move a unit from $T$ to the position now receiving $r-1$. The failure follows as in the other cases because all entries outside the three roles stay at most $t$. This proves (6).

We record a consequence. Every $w\in W,\ell\in L$ satisfy

$$
c_w-c_\ell>K . \tag{7}
$$

For $r=0$ this follows immediately. For $r>0$ we have $g=0$, and $c_p-r=c_p-J+c(L)-1\ge c(L)$ by (4). Apply (6).

## 5. Returning to an original transfer

Take an arbitrary original boundary transfer and name its failing row first as before. Use its **original** $A,t,s$ and set $T=t+1$. Thus a companion can be smaller than $t$. Let $W$ denote the unique triple for this row naming. The normalization kept $W$ as a witness at the original failure and used $s$ as its new minimum. Therefore

$$
0\le J\le K\le s,\qquad c_\ell\le s\ (\ell\in L),\qquad x(W)\le K.
$$

The recipient has to be $p$ because it needs capacity at least $t+1>s$. Write

$$
O=E\setminus W,\qquad A_0=A\cap O,\qquad d_0=2-|A_0|.
$$

Each of the $d_0$ other companions, in $W$ or $L$, has value exactly $s$. Every member of $O\setminus A_0$ has value at most $s$. For this transfer put $r=\max(0,J-gs-c(L)+1)$, as in Section 4.

### Which triples can witness the second row?

First, for every $w\in W$ and $o\in O\setminus A_0$,

$$
c_w>c_o+K-r. \tag{8}
$$

In fact $W$ is the only triple of capacity at least $V+r$ in $E\setminus A_0$. When $d_0=0$ use the original companion values and recipient, placing a smallest value at the recipient if needed. For $d_0>0$ keep the values at $A_0$ and choose $d_0$ remaining companion positions in $E$ outside the proposed triple and $A_0$. They can hold the other original companion values $s$ and, when interchanging a smallest value with the original recipient, the original $t$. All these capacities are at least $t+1$. With recipient value $s$ at failure, (1) holds for the proposed triple. Indeed the mass required there is at most $r\le s$. Uniqueness in Section 4 proves the claim. Replacing $w$ by $o$ gives (8).

In particular $W$ consists of the three largest capacities outside $A_0$ by (6)–(8). Even the two largest there have sum less than $V$ since $c_w>K$ for every $w\in W$.

Second, with the values on $A_0$ fixed as in the original transfer, **no** second-row witness can use a member of $A_0$. Otherwise a triple meeting $A_0$ would have

$$
c(Y)-x(Y\cap A_0)\ge V .
$$

Replace members outside $E$ by unused members of $E\setminus A_0$, of at least as large capacity. At least one used member of $A_0$ has positive second-row value, by the two-largest bound just proved. Replace any used member of $A_0$ of zero second-row value by an unused member of $E\setminus A_0$ as well. There is space since $|E|\ge5$.

Construct a new failing table. Keep $A_0$ at its specified values, complete the first-row companion positions by giving $s$ to $d_0$ members of $E\setminus(A_0\cup Y)$, and put $t$ at $p$. Give an arbitrary tail donor one unit. There is still at least one spare position in $E$ outside the new companion set and $Y$, since these sets intersect. Put $J$ there and zeros elsewhere. This fits since $J\le s$ and gives first-row peak $U-1$. A transfer from the tail donor to $p$ passes, with $Y$ witnessing the second row throughout. In Section 1 each shared companion of this triple has positive second-row value. Its position can be freed by swapping a movable value, or the overlap is impossible. No zero second-row value needs replacing. Thus $Y$ itself would occur as the normal triple, contradicting its intersection with $A_0$.

One special extension will be useful. If $|A_0|=1$, its value is $s=1$, and $d_0=1$, inequality (8) also holds for this member of $A_0$. Indeed both normalized companion values, $1$ and the original $t$, fit anywhere in $E$. The preceding capacity argument applies with no position fixed.

### Companions outside $O$

We prove that $d_0>0$ requires

$$
d_0=1,\qquad s=1,\qquad J=0,\qquad K=1 . \tag{9}
$$

These are again lower bounds for the full problem. They need not keep any particular first-batch answers. Keep the $2-d_0$ positions of $A_0$ fixed separately. Put

$$
N=(O\setminus A_0)\cup\{p\},\qquad |N|=g+1+d_0.
$$

Reserve $T$ for the last position of $N$. We keep opposite completions through $|N|+|A_0|=p-3$ queries.

Suppose first $s\ge2$. Put the $d_0$ external values $s$ on $W,L$ as in the original transfer. At most one is on $W$, and then $K=s$. Use zero elsewhere outside $N\cup A_0$ for now. Distribute $J$ over the $g+d_0$ ordinary positions of $N$ in entries at most $s-1$. This is possible when $g+d_0\ge2$ because $2(s-1)\ge s$. The only shortage has $g=0,d_0=1,J=s$. Put $s-1$ on the ordinary position, and put one further unit in the tail if the external companion is in $W$, or in $W$ if the companion is in the tail. In each case $W$ has at most one positive entry. Assign it first when queried. This gives a passing completion.

* With two or more of $N$ hidden, transfer one from $T$ to a hidden ordinary entry.
* With just one of $N$ hidden, at most $|A_0|+1\le2$ queries were outside. Transfer one from $T$ to a hidden zero of $W$.
* With all of $N$ queried, at most $|A_0|\le1$ question lies outside. At least one of the two companions and a zero of $W$ remain hidden. Transfer one from that companion to that zero. The donor remains at least $s-1$, and all entries outside the three roles become at most $s-1$.

Each move drops the peak to $U-1$. Thus $s=1$.

Now suppose $d_0+J>K$. Put $K$ on the first queried member of $W$ and zero on the other two. Put a unit on one tail position. Give $d_0+J-K-1$ ones followed by zeros on the ordinary positions of $N$. This number of ones is between zero and $d_0-1$, so the last ordinary entry is zero. This passes since there are at least $d_0$ ones apart from $A_0$ and $T$.

With at least two positions of $N$ hidden, move one from $T$ to the reserved zero. With exactly one hidden, move one from $T$ to a hidden zero of $W$ as before. All the entries outside $A_0$ and the reduced $T$ are at most one, so the first row fails.

If all of $N$ has been queried, at most $|A_0|\le1$ question is outside. If the tail unit is hidden, transfer it to a hidden zero of $W$. If it was queried, $A_0$ consists of one still hidden companion. Transfer one from that position to a zero of $W$. When the companion had value at least two, this drops the first-row peak. Otherwise, as in the case of a transfer from the tail, the second row fails for the following reason.

The new sum on $W$ is $K+1$, with all its positive entries equal to one. For a transfer from the tail, the values of $A_0$ are unchanged and no witness can use $A_0$. For a transfer from a companion of value one, the special extension after (8) allows us to consider all triples. By (6)–(8) every replacement of a member of $W$ by an allowed outside column loses at least $K-r+1$ in capacity. If $r=0$ this already prevents any other witness. If $r=1$, then $K=1$, and two replacements lose at least two. A single replacement leaves capacity at most $V$ and retains at least one of the two positive first-row entries, so again the second-row sum falls short.

We conclude $d_0+J\le K$. With $d_0\ge1$ and $0\le J\le K\le1$ this proves (9).

## 6. Choosing the second batch

Ask $E\setminus\{b\}$, where $b$ was chosen in Section 4. If no boundary transfer is consistent with these answers, ask $b$. After this additional answer, any two completions are connected by transfers inside $\{p\}\cup L$, none changing the decision.

Otherwise take any consistent boundary transfer in its original notation from Section 5. The test for existence can be made by finite enumeration without further questions. All entries on $O$ and $W\setminus\{b\}$ have been fixed. We show that asking $p$ suffices on the entire branch. In particular, for any completion with $x_p<T$ and $W$ witnessing success in the second row, the entries outside $A_0\cup\{p\}$ are at most $s$. Since the entries on $A_0$ are at least $s$ and $s\le t$, even if $x_p<s$ we have

$$
T_3(x)\le x(A_0)+t+d_0s=U-1 .
$$

If $d_0=1$, (9) holds. In particular $r=0$. The witness exclusions and capacity gaps of Section 5 show that the second row passes exactly when $x(W)\le1$. Under this condition all entries except the fixed companion and $x_p$ are at most one. Hence $x_p\ge T$ is necessary. It is sufficient since $J=0$ and $x_p\ge T$ leaves at most one unit outside the fixed companion and $p$. All first-row mass lies in at most three positions and $x(W)\le1$.

It remains to consider $d_0=0$. If $x_p\ge T$ the two fixed companions with $p$ meet $U$, leaving at most $J\le K$ outside them, and $W$ witnesses the second row. Suppose $x_p<T$. A second-row witness $W$ would imply $x(W)\le K\le s$. Every entry outside $A\cup\{p\}$ would be at most $s$ by the fixed answers and (5), so the first row would fail.

Any other second-row witness must avoid $A$. By (6)–(8) there is none for $r=0$. For $r>0$ we have $g=0$, $r=J-c(L)+1$, and $E=A\cup W$. By (7) a witness cannot use a tail column. The only remaining possibility is $Y=(W\setminus\{w\})\cup\{p\}$ for some $w\in W$. Its success implies

$$
x_p+x(W\setminus\{w\})\le K-(c_w-c_p)\le r-1=J-c(L).
$$

The mass outside $A$ is $T+J$. Hence $x_w\ge T$, so the first row passes too. Every member of $W$ except $b$ has already been observed at a value at most $s<T$. Consequently $w=b$, and the test on $Y$ uses only known entries once $p$ is asked.

All branches therefore cost at most $p-1=D+2$. This proves the theorem. The project's five-column example at ranks three, $c=(4,3,3,2,1)$, $R=4$, $U=4$, $V=8$, has $D=3$ and $B_2=4$. Together these results leave one and two as the possible maximum losses.

## 7. Constructing a plan without knowing $D$ when $p\ge6$

For this algorithm only, use the project's polynomial-time test for the existence of a decision-changing transfer on a prescribed hidden pair with fixed observations. This is the test in the appendix to *How many questions can adaptivity save?*, implemented as the separator function in the project's frontier.py. All ranks here are fixed. Testing hidden pairs for each prefix gives $p$ by connectivity.

For $p\ge6$ the following plan costs at most $D+2$ on every instance, including those with $D>p-3$.

1. For each of the two row namings compute $t_*=\min(c_p-1,\lfloor(U-1)/3\rfloor)$ and $T_*=t_*+1$, using its own $R,U,V$. Skip a naming if $t_*<1$. Try all ten triples $W$ among the first five, with $A$ the other two positions there. Retain $W$ if $c(A)\ge U-T_*$ and (1) holds with $t=t_*$, $H=\sum_{\ell\in L}\min(c_\ell,t_*)$. This tests feasibility exactly for these roles, since $U-T_*\ge2t_*$ and both companion capacities are at least $T_*$.
2. Pick $b$ in the intersection of all retained triples. If none were retained or the intersection is empty, pick any of the first five. Ask $E\setminus\{b\}$.
3. With these actual replies fixed, test for a changing transfer on any pair $p,\ell$ with $\ell\in L$. If none exists, ask $b$. Otherwise test for one on any pair $b,\ell$ with $\ell\in L$. If none exists, ask $p$. In the remaining case ask both $b,p$.

Each plan is correct by connectivity. When testing the sufficiency of an additional query, any transfer avoiding that position already agrees there. Pairs internal to $L$ can never change the decision. Thus no values of the proposed additional query need enumerating.

If $D\le p-3$, every retained triple is a normal triple, and Section 4 proves that each row naming occurring in a boundary transfer contributes its triple to the test at $t_*$. The intersection is nonempty. Section 6 shows that step 3 then asks only one column. If $D\ge p-2$, even asking both gives cost at most $p\le D+2$. The work before the first batch and the work on an observed branch are polynomial in the input bit length. This is a cost guarantee for the plan, with no claim of optimality for an individual instance.
