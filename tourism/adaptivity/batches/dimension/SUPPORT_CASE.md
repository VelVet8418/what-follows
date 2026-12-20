# The remaining support test

This lemma finishes the proof in [DIMENSION.md](DIMENSION.md). Its proof uses only the two-row model, a symmetry argument and unit transfers.

## Lemma

Let $d\ge2$, $r\ge1$, $a=d+r\le p$ and $m=a+p$. Partition the columns into $O,Y,J$ of sizes $d,p,r$, respectively. The decision is

$$
|\operatorname{supp} x|\le a,\qquad T_p(c-x)\ge V
$$

with both tests required and $V\le c(Y)-1$. Here $c(S)$ denotes the total capacity on $S$. Suppose there are $i\in O$, $j\in J$ and a positive integral vector $z$ on $O$ such that

$$
c_i=\min_{b\in O\cup Y}c_b,\qquad c_j=\max_{b\in J}c_b,\qquad
1\le t=z_i<c_i,\qquad z_b\le c_b,\qquad
R=z(O)+r+1.
$$

Then either $D\ge d+1$ or $F<m-r$.

We use the following baseline pair throughout. Take $x_O=z$, one unit in any one column of $Y$, and one unit in each column of $J$. This fails with $a+1$ positive positions. Moving the unit of $j$ to $i$ gives a passing table. Every undisclosed transfer between feasible tables with opposite decisions rules out termination.

## Reductions

Assume $D\le d$ and $F\ge m-r$. We may discard repeated queries. A reply rule giving opposite completions after $d$ queries in every order contradicts the depth assumption. Any shorter history can be extended to $d$ distinct questions.

**The second threshold.** If $V\le c(Y)-2$, fix $x_O=z$, put $x_j=0$ and give one to every other column of $J$. Give zero to successive queries in $Y$. After $d$ questions there is still a free position in $Y$. Putting the remaining two units there passes. If two positions in $Y$ are free, splitting the two units fails. Otherwise all $d=p-1$ questions were in $Y$, so we may split the two units between the last position and $j$. Thus $V=c(Y)-1$.

**The last columns.** Suppose $c_j\ge2$. Put

$$
S=\{i\}\cup\{b\in O\setminus\{i\}\mid z_b\le t+1\},\qquad L=O\setminus S.
$$

Answer with $z$ on $L$, one on $J\setminus\{j\}$ and zero on $Y$. Give the values of $z$ on $S\setminus\{i\}$ in any fixed order to the first $|S|-1$ distinct queries in $S$. Only the last value in $S$ and the answer at $j$ remain to be specified.

* If $j$ is queried before $S$ is exhausted, answer zero there and use $t+1$ for the last position of $S$. Put one unit in a free position of $Y$ to get a passing table. At most $d-1$ questions were in $Y$, leaving at least two free positions there. Either the last position in $S$ or a member of $L$ remains hidden, since $j$ was asked. Moving a unit from that position to a free empty position of $Y$ increases the support to $a+1$.
* Otherwise use $t$ for the last position in $S$, two at $j$ and zero throughout $Y$. This passes. If $j$ has been asked then $S$ has been exhausted and some member of $L$ is hidden. If $j$ is hidden it is itself a donor. Move a unit from the hidden donor to a free position of $Y$.

Both alternatives fit because $c_b\ge c_i\ge t+1$ on $S$. This proves $c_j=1$. By the choice of $j$, all capacities on $J$ are now one.

**A minimum in $Y$.** Let $\nu=\min_{b\in Y}c_b$ and choose $w\in Y$ of capacity $\nu$. We claim

$$
c_i<\nu,\qquad c_b-z_b\le\nu-2
\quad\text{for every }b\in O\text{ with }c_b>\nu .
\tag{1}
$$

For the first assertion suppose $c_i=\nu$. For the second, suppose $c_b>\nu$ and $c_b-z_b\ge\nu-1$. If $z_b=1$, exchange $b$ and $w$ between $O$ and $Y$, giving value one to the new member of $O$. This is the same setup with $c(Y)$ increased by at least one, contradicting the threshold reduction above. It remains to handle $z_b\ge2$.

In either outstanding case, consider the $d+1$ positions $O\cup\{w\}$. Keep fixed at $z$ all members of $O$ with $z$-value greater than $t+1$. In the second case also keep $b$ fixed. Call the fixed set $L$ and the rest $S$. On successive queries in $S$ give the old values of $S\setminus\{i\}$, with value one for $w$, reserving $t+1$ for the last position. Give zero on $Y\setminus\{w\}$ and at $j$, and one on $J\setminus\{j\}$. This produces a passing table. In the first case use $Y\setminus\{w\}$ together with the position receiving the designated one, of capacity at least $\nu$. In the second case use $Y\setminus\{w\}$ together with $b$.

After $d$ questions either the last position in $S$ or a member of $L$ is hidden. Its value is at least two. If any position in $Y\setminus\{w\}$ is free, move one unit to it to fail. Otherwise $d=p-1$ and all questions were in that set, so the baseline pair works. This proves (1), in particular $\nu\ge3$.

## Replacing a column of minimum capacity

We first rule out any $b\in O$ with $c_b=\nu-1$ or $c_b\ge\nu+1$. The same argument rules out $c_b=\nu$ if $r\ge2$. Put

$$
\beta=c_b-\nu+1,\qquad \Delta=z_b-\beta .
$$

For $c_b=\nu-1$ we have $\beta=0$ and $\Delta\ge1$. For $c_b\ge\nu+1$ we have $\beta\ge2$ and $\Delta\ge1$ by (1). For $c_b=\nu$ we have $\beta=1$ and $\Delta\ge0$. Always $\Delta\le\nu-1$.

Start from the failing baseline with its one unit in $Y$ at $w$. Set $x_b=\beta$ and $x_w=1+\Delta$. If $\beta>0$, also move one unit from $j$ to $i$ when $\Delta>0$, or from $j$ to $w$ when $\Delta=0$. Here $b\ne i$ when $\beta>0$ by (1). The result has exactly $a$ positive entries and $x_w\ge2$. It passes the second test with equality on

$$
Y'=(Y\setminus\{w\})\cup\{b\},\qquad y_b=\nu-1 .
$$

Use $d+1$ possible donors, consisting of $w$, all of $O\setminus\{b\}$ and one further column. For $\beta\ge2$ use $b$ as the further column. For $\beta=0$ use any member of $J$. For $\beta=1$ use a member of $J\setminus\{j\}$, which exists since $r\ge2$ in this case.

Any donor of value at least two can send a unit to any empty position and cause a support failure. A donor of value one and capacity at most $\nu-1$ can send a unit to any position of $Y\setminus\{w\}$ and cause a second-row failure. Indeed it is outside $Y'$. All entries of $y$ outside $Y'$ are at most $\nu-1$ by (1) and positivity on the remaining columns of $O$. After the move this remains true and all entries in $Y'$ are still at least $\nu-1$. Thus $Y'$ still maximizes the sum, which has dropped by one.

The remaining possible donors of value one have capacity $\nu$. Group them with $w$. These positions all lie outside $Y'$ and have the same capacity. Give one to successive queries in this group, leaving the value $x_w\ge2$ for last. This simply permutes the table, preserving both tests. Whenever any donor is hidden, one can therefore arrange for a hidden donor of one of the two useful kinds above.

After $d$ questions, some donor is hidden. If some member of $Y\setminus\{w\}$ is also hidden, the preceding move suffices. If all $p-1$ members have been queried, all $d=p-1$ questions were there. Move one unit from $w$ to the empty position $b$ for $\beta=0$, or to $j$ for $\beta>0$. This proves the claimed exclusions.

## Equal capacities

If every column of $O$ has capacity at most $\nu-2$, no second-row witness can omit a member of $Y$. Thus the second test is exactly $x(Y)\le1$. All of $Y$ can be left unobserved, since its total follows from the other answers and a total of at most one determines its support size. As $p>r$, this contradicts $F\ge m-r$.

We are left with $r=1$. All capacities on $O$ are at most $\nu-2$ or equal to $\nu$, with at least one equal to $\nu$. Let $n$ and $q$ count the positions of capacity $\nu$ in $Y$ and $O$, respectively. We must have $n+q\le p$. Indeed $F=m-1$ forces a decision-changing transfer on any pair, by fixing the other $m-2$ answers and walking by unit steps between two opposite completions. On $N$ equal-capacity columns containing such a pair, one can force $N-1$ queries by serving the common values first and reserving the two differing positions for last. Thus $n+q\ge p+1$ would force $D\ge p>d$.

Suppose $w'\in Y$ has capacity $\nu+1$. Take $b\in O$ of capacity $\nu$ and use the baseline with its unit in $Y$ at $w'$. Move all $z_b$ units of $b$ to $w'$. This passes with support $a$ and with second-row sum exactly $V$ on

$$
Y''=(Y\setminus\{w'\})\cup\{b\}.
$$

We exhibit $d+1$ disjoint decision-changing pairs. Match $w'$ to $b$. For the other $d$ donors use $O\setminus\{b\}$ and $j$. Match each to a different empty position of $Y\setminus\{w'\}$. Donors of capacity $\nu$ and value one must be matched to positions of capacity at least $\nu+1$. This is possible since there are at most $q-1$ such donors, at least $p-n-1\ge q-1$ such targets and $p-1\ge d$ targets in total.

Moving a unit from a donor of value at least two breaks the support test. For a donor of value one and capacity at most $\nu-1$, after the move every outside $y$-entry is at most $\nu-1$ and every inside entry at least $\nu-1$. For a donor of capacity $\nu$ and value one the same statement holds with $\nu$ replacing $\nu-1$, by the matching restriction. In both cases $Y''$ is still maximizing and its sum fell by one. Every certificate for the passing table must meet all $d+1$ disjoint pairs, a contradiction.

Finally no capacity in $Y$ is $\nu+1$. Every column in $Y$ of capacity at least $\nu+2$ must belong to every passing second-row witness. The total of $x$ on all these columns is then at most one, because $c(Y)$ is the largest capacity sum of $p$ positions. If there were two such columns, one could omit them both. Indeed for a fixed total above one all completions fail, and for a total at most one the support size and all candidate sums on witnesses containing both are fixed. Hence $n\ge p-1$. Since $q\ge1$ and $n+q\le p$, we have $n=p-1$, $q=1$. Write $b$ for the unique member of $O$ of capacity $\nu$ and $v$ for the unique member of $Y$ of larger capacity.

Use the construction above with $\beta=1$, which still gives a passing table when $r=1$. It has $x_w\ge2$, $x_j=0$, $x_b=1$ and every other column of $Y$ empty. A transfer from $w$ to another empty position of capacity $\nu$ breaks the support test. Such a position exists since $p\ge d+1\ge3$. Independently, moving a unit from $i$ to $v$ breaks the support test if $x_i\ge2$, and otherwise breaks the second test by the same argument on $Y'$ above, since $c_i\le\nu-2$.

The $p$ positions of capacity $\nu$ force $p-1$ queries by reserving the first transfer pair for last. Commit there to the passing assignment upon the $(p-1)$st query in this set. A further query is forced by the pair $i,v$ outside the set. Indeed permutations within the group commute with the move from $i$ to $v$ and preserve both row multisets before and after that move. If an outside query came earlier, the first pair already supplies the needed ambiguity. Thus $D\ge p>d$, the last contradiction. $\square$
