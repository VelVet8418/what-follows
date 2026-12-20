# A loss of $r-1$ questions in two batches at equal ranks

Proof draft for independent checking, 20 December 2026. The rank-three instance is given separately in [GAP_TWO.md](GAP_TWO.md).

## Parameters and result

Let $r\ge3$, $q\ge r-1$ and $t\ge r$ be integers. Use five groups in decreasing capacity order.

| Group | Number of columns | Capacity per column |
|---|---|---|
| $B$ | $r-1$ | $r+3$ |
| $A$ | $r-1$ | $r+2$ |
| $\{g\}$ | $1$ | $3$ |
| $O$ | $q$ | $2$ |
| $L$ | $t$ | $1$ |

Let $x$ range over all nonnegative integer first rows bounded by the capacities $c$, of total $R$. Put $y=c-x$. Write $T_r$ for the sum of the largest $r$ entries. A table passes when $T_r(x)\ge U$ and $T_r(y)\ge V$, with

$$
R=U=(r-1)(r+2)+1=r^2+r-1,\qquad
V=(r-1)(r+3)+3=r^2+2r .
$$

One question reveals a column. Denote optimal worst-case costs by $D$ for deterministic sequential questions, $B_2$ for a fixed first list with a single follow-up list chosen from all its answers, and $F$ for one fixed list. Denote the shortest sufficient prefix length by $P$.

**Proposition.** For every instance in the family,

$$
D=q+r,\qquad B_2=F=P=q+2r-1 .
$$

Thus $B_2-D=r-1$. Taking $t=r$ gives an example on every $m\ge4r-2$ columns by setting $q=m-3r+1$. For this choice $D=m-2r+1$ and $B_2=m-r$.

## Characterization of success

Write $C=A\cup B\cup\{g\}$ and $c(I)=\sum_{i\in I}c_i$, with $x(I)$ defined in the same way. The $2r-1$ largest capacities have sum $c(C)=U+V-1$. The first-row threshold equals the total, so all positive entries of $x$ are contained in any first-row witnessing set of $r$ positions. There must be exactly $r$ positives and a second-row witnessing set disjoint from them. Indeed any overlap or any smaller support would give $U+V\le c(C)$.

Write $X$ for the support. It contains exactly $r-1$ columns of $C$. With at most $r-2$ such columns,

$$
c(X)\le (r-2)(r+3)+4=U-1 .
$$

With all $r$ in $C$, the maximum capacity sum on a disjoint $r$-set is at most $(r-1)(r+3)+2=V-1$.

Put $Z=X\cap C$ and $S=(r-1)(r+2)=U-1$. The $r$ largest capacities outside $X$ are those of $C\setminus Z$, so

$$
S-1=U-2\le c(Z)\le c(C)-V=S .
$$

If $g\notin Z$ then $c(Z)=S+|Z\cap B|$, which forces $Z=A$. If $g\in Z$ then $c(Z)=S-(r-1)+|Z\cap B|$, which forces $|Z\cap B|=r-2$.

This gives exactly the following passing assignments. All unmentioned entries of $x$ are zero.

1. Fill every member of $A$ to capacity. Put one unit at any $j\in O\cup L$.
2. Fill every member of $A$ to capacity except one, whose value is reduced by one. Put two units at any $j\in O$.
3. Fill $g$ and all but one member of $B$ to capacity. Put two units at any $j\in O$.

Each assignment has total $U$. In each case $C\setminus Z$ witnesses success for the second row.

## Cost of sequential questions

At any cost at most $q+2r-2$, at least $t+1\ge r+1$ columns are hidden. At a passing input this leaves a hidden zero. Every column with a positive value at least two must have been asked before a correct decision. Otherwise moving one unit from it to a hidden zero gives $r+1$ positive entries, making the first row fail without altering any answer.

Ask $g$. If positive, ask $B\cup O$ and check assignment 3. Otherwise ask $A$. If $x(A)=S$, ask $B$ and require all zeros. The remaining unit then lies in $O\cup L$. If $x(A)=S-1$, ask $O$ and require one entry equal to two. Reject in all other cases. This costs at most $q+r$ since $q\ge r-1$.

For a lower bound use assignment 3. Give the first queried member of $B$ zero and fill its other members to capacity. Reserve the two units in $O$ for the last member queried there. Give $g$ value three and use zeros elsewhere. Every partial transcript extends to an assignment of type 3. In particular, before the first query in $B$, there is a choice of which member receives zero and at least one member must be positive since $r\ge3$. Until $B$ is exhausted a passing completion has an unqueried positive in $B$, and the same holds independently for $O$. The preceding observation forces every query in $B\cup O\cup\{g\}$, costing $q+r$.

## Cost of two batches

The first $q+2r-1$ columns suffice by the sequential strategy. Assume a two-batch strategy costs at most $q+2r-2$. Let $I$ be the set of columns in its first list. For any given first answers write $Q$ for all columns in the two lists together. They are the same for every table giving those first answers.

**Suppose $A\subseteq I$.** Use assignment 3. When at least two members of $B$ are unqueried, vary the omitted member over those unqueried positions. Otherwise fix an omitted member in $B\cap I$, which is nonempty since $|B|\ge2$. In $O$ let the positive position vary over the unqueried members, or fix any position if all have been asked.

All these assignments agree on $I$. Each unqueried member of $B$ and of $O$ is positive on at least one of them, and $g$ is always positive. The required-query observation gives $A\cup B\cup O\cup\{g\}\subseteq Q$, exceeding the budget.

**Suppose $A\not\subseteq I$.** If $O\cup L\subseteq I$, any assignment of type 1 also forces all of $A$. The cost is at least $q+t+r-1\ge q+2r-1$.

Otherwise fill the queried members of $A$ to capacity and give zero on the rest of $I$. Each member $j\in(O\cup L)\setminus I$ permits a passing input with these first answers. Use assignment 2 for $j\in O$, reducing a member of $A\setminus I$, and assignment 1 for $j\in L$. At least one such input exists, forcing $A\subseteq Q$. Every $j\in O\setminus I$ is positive with value two on one such input, forcing $O\subseteq Q$.

After including $A\cup O$, the budget leaves room for at most $r-1$ other positions. Hence some $\ell\in L$ lies outside $Q$. Use assignment 1 with the extra unit at $\ell$. Any unqueried member of $B\cup\{g\}$ could receive this unit in a transfer preserving all answers and putting all $r$ positives in $C$. This fails by the support characterization. Thus $B\cup\{g\}\subseteq Q$ as well, again exceeding the budget.

We conclude $q+2r-1\le B_2\le F\le P\le q+2r-1$. The assertion for $r>3$ is a lower bound on the largest possible two-batch loss. This proof does not give a matching universal upper bound for those ranks.
