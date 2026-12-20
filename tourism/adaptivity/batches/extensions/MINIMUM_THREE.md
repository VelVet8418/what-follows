# Fixed lists at depth two and the first sharp size for ranks $3,p$

Independent proof draft for review, 20 December 2026. This result concerns $F-D$, the saving against a fixed list. The two-batch loss $B_2-D$ is a separate question.

Fix ranks $a,p$ with $3\le a\le p$, in either order. Consider positive integer capacities, all complementary nonnegative integer rows $x,y$ of prescribed positive totals, and a decision requiring both peak sums to meet integer thresholds. Here $T_k$ sums the $k$ largest entries and one question reveals a whole column. Let $F$ be the minimum worst-case cost of a fixed list and $D$ the minimum deterministic sequential depth.

**Proposition.** For every number of columns $m>p$, $D\le2$ implies $F\le p+1$. Consequently for **$a=3$** the least number of columns permitting $F-D=p$ is $p+4$. For two ranks of three the first such size is seven.

Indeed $F\le m-1$ on $m$ columns because the last column is determined. Depth at most one already permits a fixed list of the same cost. Thus a saving of $p$ below $p+4$ columns would require $m=p+3,D=2,F=p+2$. Conversely, [the smaller sharpness construction](SMALL_SHARPNESS.md) with $a=3,s=1$ has $F=p+3,D=3$ at $m=p+4$. For $p=3$ use capacities $(11,11,6,5,4,2,1)$, total $R=23$ and thresholds $U=23,V=14$.

## 1. The last query in a depth-two tree

Suppose $D=2$ and $F\ge p+2$. Then $m\ge p+3$. Fix an optimal tree with root column $Q$ of capacity $C$. For each feasible root answer, either the decision is constant or it depends on just one of the other $m-1$ positions. Delete any unnecessary second queries. At least $p+1$ different positions must occur as the last query, since otherwise a fixed list of the root and all possible last queries would have length at most $p+1$.

Any position queried on a nonconstant branch has a unique capacity among the hidden positions. Indeed if two positions have equal capacity, swapping them preserves the decision on that branch. A decision determined by either one separately would be constant. To see this, all pairs except possibly the pair of those two admit no decision-changing transfer. If a unit transfer between the two were changing, split it through a third hidden position. Send the unit there first if it has room. Otherwise send a unit from it to the recipient first, then replenish it. The third capacity is positive, so this works even at the bounds. Neither step changes the decision. Finally all rows on the branch are connected by unit transfers, by repeatedly moving one from an entry above its target to one below.

Write $b_i$ for the capacity of a hidden position $i$. Choose $j$ of smallest capacity among the actual last queries. Choose $p$ other actual last queries of larger capacities and denote them by $1,\ldots,p$ in strictly decreasing capacity order. At this stage there may also be other hidden positions of large capacity.

## 2. A branch determined by a small position

Take a nonconstant branch determined by $j$. The possible values at $j$ form an integer interval because the other positions are individually bounded with a given remaining sum. There are two adjacent values giving opposite decisions. Name the rows so that the larger first-row value $v$ passes and $v-1$ fails, exchanging the rows, ranks and thresholds together if necessary. Write $R$ for the first-row total, $z$ for its known value at $Q$, $k$ for its rank, and $U,V$ for the thresholds, with the test in each row using $\ge$.

Let $I$ consist of all positions other than $Q,j$, with $|I|=m-2\ge p+1$. Write $B=\sum_{i\in I}b_i$ and $r=R-z-v$. **Every** allocation of $r$ on $I$ passes with $x_j=v$, and moving one unit from $j$ to **any** position of $I$ with room gives failure. We have $v\ge1$ and $r\le B-1$.

### There is room at every position in $I$ simultaneously

Put $e=B-r$, the second-row total on $I$. If $1\le e\le p$, put all of it at position $1$. Then $x_1\ge b_1-p\ge b_j\ge v$ and $x_2,\ldots,x_p\ge v$. Transferring one first-row unit from $j$ to position $1$ cannot decrease the first-row peak, since $k\le p$ and a maximizing set can omit $j$. The second row has support within $\{Q,j,1\}$ both before and after the move, so its peak is its entire total. This contradicts failure.

If $p<e<|I|$, put one second-row unit on each of $e$ positions of $I$. Again the first-row entries on $1,\ldots,p$ are at least $b_j\ge v$. At least one position carrying a second-row unit is omitted by a second-row witness, since its size is at most $p$. Move one first-row unit from $j$ to that position. Both tests still pass. Therefore $e\ge |I|$, and allocations with $x_i\le b_i-1$ for all $i\in I$ exist.

### Rigidity of the first-row peak

At every such allocation, dropping the value at $j$ by one and moving the unit into any position of $I$ causes failure. If the first-row peak exceeded $U$, it would still be at least $U$ after every move. The same holds if any witnessing set avoids $j$. Then all $|I|$ moves would have to destroy second-row success. A fixed second-row witness before the move would have to contain every possible recipient, because only the second-row value at the recipient decreases. Its rank is at most $p$, which is impossible.

Thus $T_k(x)=U$ and every witnessing first-row set uses $j$. In particular

$$
T_{k-1}\bigl(z,(x_i)_{i\in I}\bigr)=U-v \tag{1}
$$

is constant over the allocations of $r$ with these reduced capacities.

For $1\le i\le p$ set $d_i=b_i-1$, so $d_1>\cdots>d_p\ge b_j\ge v$. We must have $r<pv$. Otherwise place at least $v$ on $1,\ldots,p$ and complete arbitrarily within the reduced bounds on $I$. This allows a maximizing first-row set to omit $j$. Consequently the $p$ strictly ordered reduced capacities alone suffice to hold $r$, with room to spare. Use zero on the other members of $I$ for the following allocations.

* If $r>d_1$, put $h=k-1$. Reserve one unit each in positions $2,\ldots,h$ and fill the remaining amount greedily from largest to smallest, writing the result as $u_1,\ldots,u_p$. Then $u_1-1\ge u_2\ge\cdots\ge u_h\ge1$. Indeed if the first position is full this uses strict capacity order. If it is not full, all other positive entries are reserved ones and $u_1=r-h+1\ge3$ since $d_1\ge p$. There is a position past $h$ with room. If $u_h$ is full, all such later capacities are below $u_h$. Otherwise all later entries are zero, and some later capacity is positive since $h+1\le p$. Move one from $u_1$ to such a position. The new later entry is at most $u_h$. The sum in (1) drops by one. It equals $u_1+\cdots+u_{h-1}+\max(u_h,z)$ before the move, and the same formula with $u_1-1$ in place of $u_1$ afterwards. This contradicts (1).
* For $0\le r\le d_1$ concentrate any residual units in the first reduced position. The first row has at most three positive entries, and at most four after any transfer from $j$. If $k\ge4$, the first row would still pass after all $|I|$ moves, again impossible. The same argument works for $k=3$ if $z=0$ or $r=0$, since the support then starts with at most two positions.

We are left with $k=3,z\ge1$ and $1\le r\le d_1$. This already excludes $a>3$. For $r\ge2$, concentrating the $r$ units or dividing them as $r-1,1$ between the first two reduced positions gives different top-two sums together with $z$. This too contradicts (1).

Only $r=1$ remains. The first row has exactly three positive entries, so $U=R$. Also $v\ge2$, since for $v=1$ each move would still leave at most three positive entries and a single second-row witness could not be destroyed by all $|I|$ moves.

### Determining $j$ and the other threshold

At most $p$ positions of $I$ can have capacity at least two. Otherwise choose the smallest of $p+1$ such positions and put the residual unit there. It can receive one more. Moving one from $j$ to it preserves the support bound, and the second row can use a witness avoiding the recipient because the other $p$ selected positions are full in the second row and larger than the recipient's second-row entry. This is impossible.

Thus all members of $I$ outside $W=\{1,\ldots,p\}$ have capacity one, and there is at least one such member. None is ever a last query because $b_j\ge v\ge2$ and $j$ was chosen of smallest capacity among last queries. Relabel $j=p+1$ and choose one unit position to label $p+2$.

Put the residual unit at position $p$. A transfer to that position preserves first-row success, so it must destroy second-row success. Beforehand every second-row witness must contain $p$. The second-row entries on the first $p-1$ positions are their full capacities, and the entry at $p$ is $b_p-1$. Thus $C-z\le b_p-2$. Otherwise a maximizing set could omit $p$. The maximum second-row sum at the passing table is therefore $\sum_{i\in W}b_i-1$. Its decrease by at most one must cause failure, so

$$
V=\sum_{i\in W}b_i-1 . \tag{2}
$$

Retain the row naming just obtained from this branch.

## 3. The other root answers

Put $s=R-C$. We have $R=z+v+1$ with $z\ge1,v\ge2$. We claim $s\ge3$.

Otherwise $z'=R-2$ is a feasible root answer leaving two units. The corresponding second-row answer is

$$
C-z'=C-z-(v-1)\le b_p-3 .
$$

Putting one unit each at any two of the $p$ positions of $W$ gives failure. Those $p$ second-row entries are all at least $b_p-1$, no smaller than any other entry, and sum to $V-1$. In contrast, placing both units at $p+1$ passes, as does placing one at $1$ and one at $p+2$. For each proposed last query one can choose the failing pair to avoid it and one of the passing allocations to avoid it too. Thus no single query suffices on this branch. This proves $s\ge3$.

Now consider **any positive** first-row root answer $z'$ and let $T=R-z'\ge s\ge3$. If a nonconstant branch is determined by position $i\in\{1,\ldots,p-1\}$, some feasible value $x_i=w$ must force success. Necessarily

$$
w\ge T-1 .
$$

Indeed $w=0$ would allow three positive remaining positions. With $w>0$ and $T-w\ge2$ one can use at least two positive remaining positions. In either case first place one unit at each required position and fill the rest within the capacities, which is possible by feasibility. Together with $z'>0$ these completions have more than three positive entries, contrary to $U=R$.

But now

$$
y_i+y_Q=b_i-w+T-s\le b_i-2 .
$$

No second-row set of size $p$ can reach (2). If it uses one or both of $i,Q$, their contribution is at most $b_i-2$. The at most $p-1$ other entries have sum at most the capacity sum on $W\setminus\{i\}$. If it uses neither, its sum is at most this same capacity sum plus $b_{p+1}$, and $b_{p+1}\le b_i-2$ by strict order. Thus every such sum falls short of $V$. This contradiction excludes all positions $1,\ldots,p-1$ as last queries after positive root replies.

Only $p,p+1$ are therefore available after positive replies. There is at most one other branch, for the root reply zero, and it uses at most one last query. The root and all possible last queries form a sufficient fixed list of size at most four. This contradicts $F\ge p+2\ge5$ and proves the proposition.
