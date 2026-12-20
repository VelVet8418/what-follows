# Two batches for arbitrary peak lengths when the prefix reaches their sum

20 December 2026. This note extends the methods of *A sharp bound for any two peak lengths* and *Two batches for two peaks of rank three*. It concerns deterministic query cost. [A separate note](SHORT_PREFIX.md) addresses shorter prefixes.

## Statement

Suppose the positive integer capacities are $c_1\ge\cdots\ge c_m$. The possible first rows are the integer vectors $0\le x_i\le c_i$ with integer total $0\le R\le\sum_i c_i$. Write $y=c-x$. For integer thresholds $U,V$ the two tests are

$$
T_h(x)\ge U,\qquad T_k(y)\ge V,
$$

where $T_s$ denotes the sum of the largest $s$ entries. The decision is their conjunction. Both ranks lie between $2$ and $m-1$. A question reveals the column. Let $D$ be the least worst-case depth of a deterministic tree, $B_2$ the least worst-case cost of a fixed list and a single follow-up list, and $P$ the shortest sufficient prefix length for this order. Empty lists are allowed. Put

$$
a=\min(h,k),\qquad r=\max(h,k).
$$

**Proposition.** If $P\ge h+k$, then $B_2\le D+r-1$. In particular the inequality holds for every instance with $D\ge a$, whether or not its prefix reaches $h+k$.

More precisely, if $P\ge h+k$ and $D\le P-r$, then $D=P-r$. One can omit some $b$ among the first $h+k-1$ columns from the first $P-1$ and complete the computation by asking just $b$ or $P$, as a function of the initial answers.

The [prefix bound](../../general/README.md) gives $P\le D+r$. A fixed prefix suffices when $P\le D+r-1$. This also settles $D\ge a$ and $P<h+k$. We may therefore assume

$$
P\ge h+k,\qquad d=D=P-r,\qquad g=P-h-k\ge0 .
$$

Write $p$ for column $P$, $E$ for the first $P-1$ columns and $L$ for the columns after $p$. The total determines the final column, so $L$ is nonempty. For a set $Z$ write $x(Z)=\sum_{i\in Z}x_i$ and use the same convention for $c,y$.

## 1. A transfer at the boundary

Completions of any fixed answers are connected by transfers of a single unit on the unobserved columns. Move one unit from an entry above its target to one below until the rows agree. Hence insufficiency of $E$ gives a changing transfer outside $E$. Every such transfer uses $p$ and a member of $L$, since $E\cup\{p\}$ is sufficient. We call these boundary transfers.

Fix any boundary transfer from a failing table to a passing one. Call a failing row the first, exchanging the ranks, thresholds and totals along with the rows when necessary. Use $h,k,U,V,R$ in this orientation. Write $x$ for the first row at failure, and $x+e_i-e_j$ for that at success. Thus $\{i,j\}=\{p,\ell\}$ for some $\ell\in L$. A first-row witnessing set at success consists of $i$ and $h-1$ companions $A$, with $j\notin A$. At failure, put

$$
t=x_i,\quad z=x_j,\quad s=\min\bigl(\{t\}\cup\{x_b:b\in A\}\bigr).
$$

Then $x(A)+t=U-1$, all entries off $A\cup\{i\}$ are at most $s$, and $1\le z\le s\le t<c_i$.

### Reply conventions

To contradict the depth bound we preserve opposite completions through $d$ questions. Repeated questions receive their previous answers. It suffices to discuss distinct ones. A list is assigned in order of first queries in its specified block. For a partial history, append the as yet unqueried positions to obtain a completion. We give first-row answers. Unless explicitly reassigned, entries retain their specified values.

A rule forcing $n$ questions in a block keeps two completions through $n-1$ queries there, independently of questions elsewhere allowed by the argument. On the $n$th query there one can commit to either completion before answering that query. The two completions may still differ at another unqueried position. A subsequent ambiguity argument preserves all answers made on commitment.

### Two list rules

**Rule I.** Suppose the second row passes at success on $H\cup\{j\}$, with $|H|=k-1$ and $i\notin H$, and $c_i\le c_j$. Put $G=E\setminus(A\cup H)$. Include as movable companions any subset $B$ of $(A\cap E)\setminus H$ with values at most $c_i$. In $G\cup B\cup\{i,j\}$ give their values first, then the entries of $G$. The final two positions have capacities at least $c_i,c_j$ in some order since only the old $i$ can be too small for the larger role. Put $(t,z)$ there for failure or $(t+1,z-1)$ for success. The former permutes the failing row. The latter passes by the reassigned first-row roles and by $H$ with the new donor. This forces $|G|+|B|+1$ questions there.

**Rule II.** Suppose a second-row set $Y$ of size $k$ passes at failure and omits $i$. Take $G=E\setminus(A\cup Y)$, choose movable $B$ as above avoiding $Y$, and put $M=G\cup B\cup\{i\}$. For now assume $G\ne\varnothing$. In $M$ give the movable values first and then the entries of $G$, putting a positive ordinary entry last if available. Answer $z$ at $j$ if the ordinary list has a positive entry, and $z-1$ otherwise.

After $|M|-1$ questions in $M\cup\{j\}$ all movable roles have been assigned. The final two positions admit these completions.

| Situation | Failure | Success |
|---|---|---|
| $j$ hidden, listed second | $(t,z)$ | $(t+1,z-1)$ |
| $j$ seen, last ordinary entry $b>0$ | $(t,b)$ | $(t+1,b-1)$ |
| $j$ seen, ordinary entries all zero | $(t,1)$ | $(t+1,0)$ |

All first-row entries outside the peak roles remain at most $s$, so the first test changes. The second-row sum on $Y$ never decreases. Thus $|M|$ questions are forced. With both $G,B$ empty, the original transfer gives the same conclusion for $|M|=1$.

### Moving and balancing companions

Use $H$ as above in Rule I, and write $H=Y$ in Rule II for this paragraph. Move every companion outside $E$ to a spare column of $E\setminus(A\cup H)$ by exchanging their first-row entries. Do the same with any companion in $H$ of value at most $t+1$. Apply each exchange to both tables. The spare receives an entry fitting its capacity, and the old position receives an entry at most $s$. The first-row tests and the bound outside the peak are preserved. The relevant second-row witness does not lose value. The required spare always exists when making such a move, since $|E|\ge(h-1)+k$ and the companion being moved is outside $E$ or belongs to $H$.

If $s<t$, exchange a smallest companion with the recipient at failure and make the transfer into this new smaller entry. The companion in question is outside $H$. The new recipient value at failure is $s$. Write $t$ for it from now on and $T=t+1$. All companions are at least $t$. In Rule I the donor and $H$ still witness success. In Rule II the witness at failure still works.

While some companion has value greater than $T$ and another has value $t$, transfer one unit from the former to the latter in both tables. The latter is outside $H$. If the former is shared with $H$ and becomes $T$, move that role to a spare column as before. No witness is harmed. Each balancing operation removes at least one companion of value $t$. At the end, either every companion is at most $T$, or all are at least $T$. Any still shared companion exceeds $T$.

We call values above $T$ large. In either rule let $l$ count the large companions outside $H$, and $q=|H\cap E|$. Include all remaining companions outside $H$ as movable. The rule forces $N=P-q-l$ questions in its block whenever applicable. The number of further questions needed for a contradiction is

$$
u=d+1-N=q+l-r+1.
$$

If $u\le0$ we are done. For the rest of this paragraph suppose $q\le r-1$ and $u>0$. Then $0<u\le l$. Moreover
$$
|(H\cap E)\setminus A|\ge q-(h-1-l)\ge u.
$$
Since $l>0$, balancing makes all companions at least $T$. Commit to success upon reaching $N$ questions in the block. At most $u-1$ other queries have been made through depth $d$. A hidden large companion can give a unit to a hidden column in $(H\cap E)\setminus A$. The former stays at least $T$ and the latter reaches at most $T$. The first-row peak falls from $U$ to $U-1$.

### Consequences

Both rows cannot fail. Otherwise name the rows so that $c_i\le c_j$. The second-row witness at success must contain $j$ and omit $i$, and Rule I applies with $q\le k-1\le r-1$.

The second row therefore passes at failure. There is a witnessing $Y$ omitting $i$. If necessary replace $i$ by a spare column in $E\setminus(A\cup Y)$. Its first-row value is at most $s$ and its capacity is at least $c_i$.

Take any such $Y$ and perform the companion moves above, preserving this same set $Y$ throughout. If $q<k$ then $|G|\ge g+k-q\ge1$, so Rule II gives the contradiction just proved. Thus $Y\subseteq E$. Any overlap with the current companions also gives $|G|\ge1$. If $q<r$ the same contradiction applies. If $q=r$, the required extra count is $l+1$. A shared large companion now supplies the additional possible donor. The receivers in $Y\setminus A$ number at least $l+1$. Exactly the same transfer lowers the first-row peak.

We obtain disjoint $A,Y$ inside $E$. For $k<r$ only $g=0$ still needs consideration. We exclude it in Section 2. If the recipient is not $p$, interchange the two endpoint roles in both tables, possible since $c_p$ is at least the old recipient capacity and the other role only needs $z\le t$. The witness in $E$ is unaffected. In particular the original $Y$ has been retained, and the new minimum $t$ equals the original $s$.

A **normal configuration** has $|A|=h-1$, $|W|=k$, disjoint in $E$, with specified companion values at least $t\ge1$. At success the companions and $x_p=T=t+1$ sum to $U$. All remaining entries are at most $t$, the other row passes on $W$, and a position in $L$ can receive one further unit without exceeding its capacity or $t$. The previous argument produces one with $W=Y$. Whenever the starting companion values are already balanced and the recipient is already a minimum, moving shared movable roles leaves every large companion fixed.

For given roles with the stated sizes, capacities and threshold sum, put
$$
J=R-U,\quad K=c(W)-V,\quad H=\sum_{i\in L}\min(c_i,t).
$$
The exact feasibility test is
$$
K\ge0,\qquad 0\le J\le gt+H-1+\min(K,kt). \tag{1}
$$
Indeed the remaining positions are $G=E\setminus(A\cup W)$ of size $g$, the tail $L$ with one unit of room required, and $W$. Each block admits every integer total from zero up to its indicated bound.

## 2. The witness budget and the rank of the failing row

Consider any normal configuration. Balancing companion values while staying in $A$ preserves (1), $J,K,t,W$. Assume henceforth either no companion is large or all are at least $T$. Let $l$ count the large companions, let $B$ be the other companions and put
$$
M=G\cup B\cup\{p\},\qquad m_0=|M|=g+h-l,\qquad d=g+a .
$$
Move one unit from $p$ to a suitable $j\in L$ to obtain failure. Rule II applies to this pair when $g\ge1$ or $B$ is empty.

### First $\min(J,K)\le t$

Suppose both exceed $t$. Put $w=\min(J,K,kt)$ on $W$ at success, possible by (1). Choose a list of $k$ entries in $[0,t]$ of sum $w$, ending in $t,b$ with $1\le b\le t$. This is possible by reserving $t,1$ and filling up to the bounds. Assign it in order of queries on $W$. Through $k-2$ such queries its ending can also be $T,b-1$. At the failing endpoint of Rule II this second ending makes the first row pass, substituting $T$ for a value $t$ of the peak. The second-row witness retains its sum.

When Rule II applies, it forces $m_0$ questions in its block. With fewer there use the standard list on $W$. When the count is reached, we need ambiguity through at most
$$
d-m_0=a-h+l\le k-1
$$
outside questions. If the count cannot be reached we already have a contradiction. Otherwise commit to failure unless $k-1$ queries on $W$ have already occurred. Up to $k-2$ queries on $W$ both endings work. Reaching $k-1$ outside questions requires $l=h-1$, so all companions are fixed and large. There are two cases.

* If $k-1$ queries in $W$ preceded commitment, commit to success with the standard list. An unqueried large companion can give a unit to the final unasked member of $W$. Its new value is at most $T$ and the donor stays at least $T$.
* If the $(k-1)$st query in $W$ follows commitment to failure, reply $T$ there and use $b-1$ at the last position. This passes. An unqueried large companion can give a unit to the last position, lowering the first peak by one.

When $g=0$ and $B$ is nonempty, give the failing tail replies, the movable values first in $M$, and $t$ last. Both endings in $W$ work up to $k-2$ questions there. If at least $k-1$ have been asked there, at most one was elsewhere since $d=a\le k$. The final $t$ in $M$ is hidden since $m_0\ge2$. With exactly $k-1$ queries in $W$, transfer to it from the last hidden $b$ of the standard list. With all $k$ queries in $W$ use the hidden positive tail donor. The peak rises and the other witness does not lose value. This proves the claim in all cases.

### Now $K\le t$

Otherwise $J\le t$. Add one member of $W$ to the ordinary positions, prepare the enlarged ordinary list with $J$ in one place and zeros elsewhere, and put zero on the rest of $W$ and on $L$ at success. For Rule II use one unit at a tail position at failure. The enlarged ordinary set is nonempty. In every passing completion the added member of $W$ has value at most $T\le K$, so this witness works even when that member receives a different role.

The rule forces $m_0+1$ questions. When reached, commit to success. Through depth $d$ at most $a-h+l-1\le l-1$ other questions have been asked, and also at most $a-2\le k-2$. A hidden large companion can give a unit to a hidden zero among the remaining $k-1$ members of $W$. This lowers the first peak, a contradiction.

### The failing rank satisfies $h\le k$

Section 1 left only $g=0$ to check when $h>k$. In this case $d=k$. Put the entire success mass of $W$, at most $K\le t$, on its first queried member and give the rest zero. Use the success tail, the movable companion values first in $M$ and $T$ last.

If $M$ is unexhausted, transfer from the last unasked $T$ to a hidden zero in $W$. When all $k$ members of $W$ were queried, use the free tail position instead. If $M$ is exhausted, at most $k-m_0=k-h+l\le l-1$ other queries have occurred, so a hidden large companion and a hidden witness zero remain. Transfer between them. Both alternatives contradict the depth bound.

In fact the argument applies to every normal configuration with $h>k$. For $g\ge1$ use Rule II, which forces $m_0$ and leaves at most $k-h+l\le l-1$ outside questions. There are at most $k-1$ such questions. A hidden large companion can give a unit to a hidden member of $W$ whose entry is at most $t$. Thus **only the smaller rank can fail at a boundary transfer when the ranks differ**. From now on $h=a$, $k=r$ in the current orientation, so $d=m_0+l$.

## 3. Uniqueness with large companions fixed

Define the reserve
$$
\rho=\max(0,J+1-gt-H).
$$
By (1) and the last section, $\rho\le\min(J,K)\le t$. Avoiding the large companion positions, $W$ is the only $k$-set in $E$ with
$$
c(W)\ge V+\rho . \tag{2}
$$
We will also exclude any replacement of one of its members by $p$ satisfying this inequality.

To prove both claims it suffices to exclude sets $C\cup\{u\}, C\cup\{v\}$ satisfying (2), where $C=W\setminus\{u\}$ and $v$ is outside $W$ and the fixed large companions. Indeed, if a second eligible set exists, a one-element exchange produces an eligible neighbor of $W$. If some incoming capacity is at least the smallest departing capacity, make that swap. Otherwise all replacements decrease the sum and any one decreases it by at most the loss on the full exchange. Balancing, if needed, only reduces the set of large companion positions.

Put $\rho$ in the common set $C$, at the first queried position, and zeros at its other $k-2$ positions. Add $u$ to $M$, obtaining $M'$ of size $m_0+1$. Both $u,v$ belong to $M'$. Reserve zero for the first of these two positions queried. This position together with $C$ supplies the witness. The remaining positions of $M'$ carry the roles of $M$. The mass $J-\rho$ fits in $G,L$ with entries at most $t$ and tail sum at most $H-1$.

### If $g\ge1$

Prepare the ordinary entries and the tail as just described, using Rule II with a tail donor. In $M'$ give the reserved zero at the first special query, and at the other queries give the movable values followed by the ordinary list. Use the stated reply at the donor. There is one adjustment. Before answering the $m_0$th question in $M'\cup\{j\}$, check whether either special position has been queried, counting the current question. If neither has been queried and the ordinary list had a positive entry, reduce the current reply by one. In this event all nonspecial places in the block have been asked. The reduced reply is either the positive donor answer or the final positive ordinary entry.

If the zero was given, its removal leaves $m_0-1$ ordinary rule questions and the two completions of Rule II. If it was not given, the two special places are the only unasked places in the block. Their remaining total is $T$. The donor reply pays for the extra unit in the all-zero case and the adjustment pays for it otherwise. Give $(0,T)$ for success or $(1,t)$ for failure, in either order. Hence $m_0+1$ questions are forced. On reaching the count commit to success. At most $l-1\le h-2\le k-2$ questions then lie outside. A hidden large companion gives one unit to a hidden member of $C$, whose value may rise from $t$ to $T$. The first peak falls.

### If $g=0$

Here $d=h\le k$. Put $J-\rho$ in the tail leaving the required room. Give the reserved zero in $M'$ by the same rule, the movable values first at the other places and $T$ last. The first of the two special positions cannot be the last position. These replies give a passing completion.

If $M'$ is exhausted there are at most $l-1\le k-2$ outside queries. A hidden large companion can give a unit to any hidden member of $C$. Otherwise the final $T$ is hidden. Fix one free tail position. A hidden zero in $C$, the reserved zero of $M'$ or this tail position can all receive one unit from $T$. If $C$ has been exhausted then at most one other position has been queried, so at least one of the latter two is hidden. If $k\ge3$ and $C$ is unexhausted, its list always leaves a hidden zero.

For $k=2$ the sole unasked member of $C$ could hold $\rho=t$. Necessarily $h=k=d=2$. The only situation with all three options lost is that the first two queries hit exactly the reserved zero and the free tail position, in either order. In that event add one to the second answer before giving it and lower the still hidden $\rho$ by one. The passing witness has first-row sum at most $\rho$ even if the adjusted answer was on the witness. The last $T$ and the entry $t-1$ on $C$ are hidden. Transfer one unit between them. This settles the two-query case as well.

Consequently (2) gives uniqueness and the capacity gap
$$
c_w>c_p+K-\rho\qquad (w\in W). \tag{3}
$$

## 4. All residual mass fits the witness budget

We prove
$$
0\le J\le K\le t. \tag{4}
$$

Use balanced companions. Suppose a feasible row has $T$ at $p$, the specified companion values, every other entry at most $t$, and
$$
x(W)=K+1,\qquad x(L)\le H-1. \tag{5}
$$
It must fail. Otherwise move one unit from $p$ to a free tail position within its bound $\min(c_j,t)$. The first-row peak falls below threshold. The resulting boundary transfer yields a normal configuration by Section 1, retaining a second-row witness from this new failure. It differs from $W$ by the mass condition. The original companions were balanced, so all large ones remain fixed and the minimum is still $t$. By (1) the new witness satisfies (2), contradicting uniqueness.

The same failure conclusion applies to any placement of the movable roles and $T$ within $M$, with the remaining ordinary entries at most $t$. Exchange $T$ back to $p$. Both first-row values fit and their multiset is unchanged. The pair of second-row values keeps its sum and its maximum cannot fall, because $p$ has the smaller capacity and receives the larger first-row value. Thus any second-row witnessing set using just one of the two positions can choose the better position after exchange. A witness using both or neither loses nothing. Now apply the previous paragraph to the relocated movable companions. Their large positions are unchanged and their set is disjoint from $W$.

Assume $\delta=J-K>0$. By (1), $\delta\le gt+H-1$. Put $K$ on the first queried member of $W$ and zero on all the others. The fixed large companions stand separately.

### Positive $g$

Choose
$$
z=\max(1,\delta-gt+1),\qquad w=\delta-z .
$$
Then $1\le z\le H$ and $0\le w\le gt-1$. Choose $g$ ordinary entries in $[0,t]$ summing to $w$, ending in $q<t$. Choose a tail assignment with entries bounded by $\min(c_j,t)$ and total $z$, and a second one obtained by removing one unit.

In $M$ give the movable values and then the first $g-1$ ordinary entries. Reserve $T,q$ for the two last positions.

1. If any tail position was asked before the penultimate query in $M$, put $q$ there and reserve $T$ for last.
2. Otherwise put $T$ there and reserve $q$ for last.
3. The first tail question fixes the assignment for every tail reply. Choose the first assignment except when exactly $m_0-1$ positions of $M$ have been asked. In that case the penultimate reply was $T$, by item 2. Use the second assignment and raise the still hidden $q$ to $q+1$.

Before any tail query the completion uses the first assignment. All histories extend to a passing table by construction. Extend a shorter transcript to $d$ distinct questions. If $d_M,d_W,d_L$ were asked in the respective sets and $\eta$ large companions are still hidden, then
$$
d_W+d_L=m_0-d_M+\eta .
$$

* When $d_M\le m_0-2$, both reserved entries are hidden and no adjustment occurred. Transfer one unit from $T$ to $q$.
* When $d_M=m_0-1$ and $T$ is hidden, at least one tail query occurred. Thus $d_W\le\eta\le h-1<k$. Transfer from $T$ to a hidden zero in $W$.
* When $d_M=m_0-1$ and the last ordinary position is hidden, first take $\eta>0$. Transfer from a hidden large companion to that position. The donor stays at least $T$, the recipient reaches at most $T$, and the other companions are at least $T$. If $\eta=0$, only one question occurred in $W,L$ together. With no tail query, send one unit from the positive tail to a hidden zero in $W$. With a tail query, it was the one triggering the adjustment. Send a unit from the hidden $q+1$ to a zero in $W$. Both changes give (5).
* When $d_M=m_0$ and $\eta>0$, at most $\eta<k$ questions were in $W$. Transfer from a hidden large companion to a hidden witness zero. If $\eta=0$, neither $W$ nor the tail was queried. Move one tail unit to a zero in $W$ and apply (5).

Every transfer either lowers the first peak or invokes the failure criterion.

### Zero $g$

Put $\delta$ in the tail leaving one unit of room. Give the movable values first and $T$ last in $M$. Through $h\le k$ questions, while $M$ is unexhausted, transfer from $T$ to a hidden witness zero or, if all $k$ witness columns were asked, to the free tail position. On exhaustion the final bullet applies with tail total $\delta$. This proves (4).

## 5. Tail capacities and a common witness

### The tail

If some tail position has capacity at least $T$, add it to $M$. Put $J$ on the first queried position of $W$ and zero on the other positions there and on all other tail positions. Give the movable values followed by $g+1$ zeros and finally $T$ in the enlarged block. This passes by (4).

Through $d=m_0+l$ questions, if the block has at least two hidden positions transfer one unit from $T$ to the reserved zero. With just one hidden, at most $l\le h-1<k$ outside queries were made. Use a hidden witness zero instead. On exhaustion, at most $l-1$ outside queries were made, so a hidden large companion can give a unit to a hidden witness zero. These failures prove
$$
c_j\le t\quad(j\in L),\qquad H=c(L).
$$

Consequently $\rho=0$ when $g>0$ and $\rho=\max(0,J+1-c(L))$ otherwise. For $w\in W,j\in L$ we have
$$
c_w>c_j+K . \tag{6}
$$
Indeed $c_p-\rho\ge c_j$ is clear for $\rho=0$ and follows from $c_p\ge t+1\ge J+1$ in the positive case. Apply (3).

### Synchronized companions

All normal witnesses for one fixed orientation coincide. First, every member of $W$ has strictly larger capacity than every member of $G$, since replacing one by an equally large or larger ordinary capacity would contradict (2). Thus $W$ lies in the first $h+k-1$ positions, denoted by $C$.

Take
$$
t_*=\min(c_p-1,\lfloor (U-1)/h\rfloor),\qquad T_*=t_*+1,\qquad S=U-T_*.
$$
This minimum $t_*$ is at least each original $t$. Choose the complementary set $C\setminus W$ as companions. These are the $h-1$ largest capacities of $E\setminus W$ in the given order. Their capacity sum dominates the original one and each can hold $T_*$. Since $S\ge (h-1)t_*$, they can hold $S$ with every entry at least $t_*$. Conditions (1) and (4) give feasibility for these roles.

If $S\le(h-1)T_*$, all companion values can be movable. Then (2) with no fixed large positions proves uniqueness. Otherwise compare two possible companion sets $A_1,A_2$. Assign both values at least $T_*$ with the same value at every shared position. To see this, put $I=A_1\cap A_2$ and $n=|A_1\setminus I|=|A_2\setminus I|$. The common positions receive total
$$
b=\min(c(I),S-nT_*).
$$
This is at least $|I|T_*$. The remaining total $S-b$ is at least $nT_*$ and fits either exclusive part. If the minimum is $c(I)$ use $S\le c(A_j)$ for each $j$. Otherwise the residual is exactly $nT_*$. Bounded integer allocations on each of these intervals give the claim.

### Choosing between two companion sets

Suppose $A_1\ne A_2$. At the first query in the symmetric difference choose the companion set omitting it. Before then either set is possible. Common companions have the same values. For the witness $W=C\setminus A_j$ give the first queried member $J$ and the rest zero. Any prior witness queries were common to both sets.

Independently, in $(E\setminus C)\cup\{p\}$ give $g$ zeros and finally $T_*$. Give zeros throughout the tail. This is a passing completion by (4) for the selected witness. Through $d=g+h$ questions a donor strictly above $t_*$ remains hidden. If the independent block is unexhausted take the last position $T_*$. Otherwise at most $h-1$ queries were outside the block. Asking all $h-1$ selected companions would require also asking the omitted position in the symmetric difference, which is impossible.

A hidden zero remains as well. If $W$ is not exhausted use a hidden witness zero. Otherwise the $k$ queries on $W$, the $g$ zero positions of the independent block and one fixed tail question would cost $k+g+1>d$. At least one of those zeros is hidden. Transfer from the hidden donor to this zero. The donor stays at least $t_*$ and the recipient reaches at most $t_*$, so the first peak falls. This contradiction proves uniqueness.

When the ranks differ only the orientation $h<k$ can occur. For equal ranks the two orientations each give at most one $k$-set in the same $2k-1$ positions, and these sets must intersect. In either case choose $b$ in every resulting witness. There is at least one because a boundary transfer exists.

## 6. Returning to an original boundary transfer

Fix a boundary transfer in its original notation from Section 1, including $A,t,s$, and set $T=t+1$. The unique normal witness $W$ in this orientation was a witness at the original failure, and the normal minimum there was $s$. Thus
$$
J\le K\le s,\qquad x(W)\le K,\qquad c_j\le s\ (j\in L).
$$
As the recipient needs capacity at least $T>s$, it must be $p$. Write $O=E\setminus W$ and put
$$
A_0=A\cap O,\qquad e=h-1-|A_0|.
$$
Every external companion in $W$ or $L$ has value exactly $s$. Every member of $O\setminus A_0$ has value at most $s$.

### Keeping any subset of the fixed companions

The next point is important for higher ranks. Let $F\subseteq A_0$ be any subset containing every member of $A_0$ of value strictly above $s$. All omitted companions have value $s$. Put $e'=h-1-|F|$. Then
$$
x(F)+e's+t=U-1.
$$
For $w\in W$ and $o\in O\setminus F$,
$$
c_w>c_o+K-\rho. \tag{7}
$$
Indeed any $k$-set $Y\subseteq E\setminus F$ with $c(Y)\ge V+\rho$ can be used in a normal configuration. Start with the given values on $F$ and choose $e'$ further companions in $E\setminus(F\cup Y)$ with value $s$. The recipient value $t$ at failure and a smallest companion value can be exchanged to make the minimum $s$ at the recipient, if needed. This auxiliary exchange can change a value on $F$ and keeps $Y$ unchanged. All these positions can hold $t+1$. The test (1) holds since $\rho\le s$, $c(Y)-V\ge\rho$ and $H=c(L)$ at level $s$. Thus $Y=W$ by Section 5. Apply this to a replacement to get (7).

Furthermore no second-row witnessing set can meet $F$ on any feasible row with these fixed values. Suppose otherwise. At every position outside $F$ allow its entire capacity to contribute to the second row. The resulting sum on a suitable $k$-set still reaches $V$. The largest $k$ capacities outside $F$ are exactly $W$ by (3), (6), (7) and $\rho\le K$. Its largest $k-1$ sum to less than $V$, since every $c_w>K$ by (6). Thus at least one used position of $F$ contributes a positive value.

Keep the used positions of $F$ with positive second-row contribution. Replace all used positions outside $E$ or of zero second-row contribution in $F$ by unused positions of $E\setminus F$. There are enough since $|E|\ge k+h-1$. This gives a $k$-set $Y\subseteq E$ meeting $F$, whose allowed second-row contribution reaches $V$.

Construct a new failure using $F$ at its fixed values and $e'$ additional companions of value $s$ in $E\setminus(F\cup Y)$. Put $t$ at $p$, one unit at a tail donor and $J$ at a spare position in $E$ outside the companions and $Y$. The overlap $F\cap Y$ ensures there is such a spare after filling the $e'$ positions. Put zero elsewhere. This has total $R$ and first-row peak $U-1$ as $J\le s$. The second row passes on $Y$. Transfer the tail unit to $p$ to obtain success. The normalization of Section 1 retains this same witness $Y$, contradicting the common witness $W$ disjoint from $F$.

### External companions

We claim
$$
e>0\ \Longrightarrow\ e=1,\quad s=1,\quad J=0,\quad K=1. \tag{8}
$$
Assume $e>0$. Let $N=(O\setminus A_0)\cup\{p\}$. It has $g+1+e$ positions, and $|N|+|A_0|=d$. Keep $A_0$ separately. Reserve $T$ for the last query in $N$. The following depth arguments apply to the original problem, with reassigned values elsewhere when specified.

Suppose $s\ge2$. Keep the $e$ external companion values $s$ in $W,L$, with at most one in $W$ since $x(W)\le K\le s$. Distribute $J$ over the $g+e$ ordinary positions in $N$ with entries at most $s-1$. This is possible unless $g=0,e=1,J=s$. In that case put $s-1$ in the ordinary position. Put the remaining unit in $L$ if the external companion is in $W$, and in $W$ otherwise. Use zeros elsewhere. At most one member of $W$ is positive. Give that value on its first query if present. The resulting completion passes, including in the exceptional allocation since there $J=K=s$.

* While two positions are hidden in $N$, transfer from $T$ to a hidden ordinary position.
* With just one hidden in $N$, at most $|A_0|+1=h-e<k$ questions were outside, leaving a hidden zero in $W$. Transfer to it from $T$.
* On exhaustion, at most $|A_0|< h-1$ questions were outside. Some companion and some witness zero are hidden. Transfer one unit from this companion to that zero. The donor remains at least $s-1$ and all positions outside the peak are now at most $s-1$.

Each transfer lowers the peak by one. Hence $s=1$.

Suppose $e+J>K$. Give $K$ on the first queried member of $W$ and zero on the others. Put one unit in the tail at a fixed position. In the ordinary positions of $N$ give $e+J-K-1$ ones then zeros. The count of ones lies between zero and $e-1$ since $J\le K$, so the last ordinary entry is zero. This passes with $e+J$ ones outside $A_0$ and $T$. With at least two positions hidden in $N$ transfer from $T$ to the reserved zero. With exactly one hidden transfer from $T$ to a hidden witness zero. The first-row peak falls.

If $N$ is exhausted, at most $|A_0|$ observations were outside. If the tail unit is hidden transfer it to a hidden witness zero. If it was queried, some member of $A_0$ is hidden. Transfer from it to a hidden witness zero. For a donor of value at least two this lowers the first peak. For a donor of value one in $A_0$, apply the fixed-subset argument above with $F$ obtained by deleting just that donor. For a tail donor use $F=A_0$.

In the latter two cases $W$ now carries $K+1$ units at distinct positions. Any second-row witness must avoid $F$. Each replacement of a member of $W$ by an allowed position costs at least $K-\rho+1$ units in capacity by (3), (6), (7). For $\rho=0$ this excludes all alternatives. For $\rho>0$, $K=\rho=1$, so two replacements cost at least two units. One replacement leaves capacity at most $V$ and retains at least one positive first-row entry. Again no witness works.

Therefore $e+J\le K\le1$, proving (8).

## 7. Choosing the second batch

Ask $E\setminus\{b\}$ with $b$ chosen in Section 5. If there is no boundary transfer consistent with the answers, ask $b$. Connectivity among completions of $E$ and sufficiency of $E\cup\{p\}$ show this resolves the decision. Otherwise take one such transfer in its original notation, choosing its failing row first. Ask $p$. We verify this works for all completions of the same answers, including ones with different values at $b$ or in the tail.

The entries on $O$ and $W\setminus\{b\}$ are fixed. For any completion with $x_p<T$ and $W$ witnessing the second test, all entries outside $A_0\cup\{p\}$ are at most $s$, by $x(W)\le K\le s$ and the tail bound. Hence
$$
T_h(x)\le x(A_0)+t+es=U-1.
$$
This upper bound holds even when $x_p<s$.

If $e=1$, then (8) gives $s=1$, $J=0$, $K=1$ and $\rho=0$. The witness exclusion and capacity gaps imply that only $W$ can witness the second test. When $x_p\ge T$, at most one unit is left outside $A_0$ and $p$. Thus all positive entries lie in at most $h$ positions and $x(W)\le1$. The decision is positive exactly for $x_p\ge T$.

For $e=0$ and $x_p\ge T$, the fixed companions with $p$ meet the first threshold, leaving at most $J\le K$ outside, so the second row passes on $W$. If $x_p<T$, a different witness could matter only for $\rho>0$. Then $g=0$, $E=A_0\cup W$, and $\rho=J+1-c(L)$. A member of $L$ is impossible by (6), and the witness must avoid $A_0$. The only remaining candidate is $(W\setminus\{w\})\cup\{p\}$, whose success implies
$$
x_p+x(W\setminus\{w\})\le K-(c_w-c_p)\le \rho-1=J-c(L).
$$
The total outside $A_0$ is $T+J$, so $x_w\ge T$. This also gives the first-row threshold. All members of $W$ except $b$ were fixed at values at most $s<T$. Thus $w=b$. The test uses only known coordinates once $p$ is asked.

The two batches cost $P-1=D+r-1$. The proof is uniform in $h,k$ and in the ordering of equal capacities. The branch test may be performed by finite enumeration. No running-time estimate is required.
