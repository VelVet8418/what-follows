# An exact two-batch loss when a rank-two threshold equals the row total

Proof draft, 20 December 2026. No enumeration or general adaptivity bound enters the proof. See the [review and finite checks](REVIEW.md).

## Statement

Let $m>k\ge2$ and let $c_1\ge\cdots\ge c_m$ be positive integer capacities. All nonnegative integer first rows $x\le c$ with total $R$, $0<R<\sum_i c_i$, are possible. Put $y=c-x$. Write $T_j$ for the sum of the largest $j$ entries. A table passes when

$$
T_2(x)\ge R,\qquad T_k(y)\ge V.
$$

Take $R,V$ integral, replacing a real second threshold by its ceiling. Each question reveals a whole column. Let $D$ be the optimal deterministic worst-case sequential cost, and $B_2$ the corresponding cost with a fixed first list and one follow-up list chosen from its replies. Cost counts the total number of columns queried on the input. Either list can be empty. Repeated questions can be omitted. Computation on known data is free. In particular, the strategy may determine which passing completions are compatible with the replies already seen.

**Theorem.** For every such instance,

$$
B_2\le D+\lfloor k/2\rfloor .
$$

This bound is attained for every $k\ge2$. An explicit attaining family is given in Section 7. The theorem applies also after interchanging the two rows with their data. The rank-two threshold must equal that row's total. This argument leaves smaller rank-two thresholds open.

## 1. The first positive value

The first test says exactly that $x$ has at most two positive positions. Suppose one positive answer has been observed and all preceding answers were zero. Let $v$ be the remaining first-row total and $N$ the number of still hidden columns. With $v=0$ the table is known. Otherwise a passing completion must put the entire $v$ at a single remaining position in a known set $J$. This set is obtained by testing the capacity and second-row condition for each such position.

The exact optimal cost on this branch is achievable with a fixed list.

* With $v=1$ it is $\min(|J|,N-|J|)$. Query the smaller side of this partition. Until one side has been exhausted, zero answers permit the unit on either side.
* With $v\ge2$ it is $\min(|J|,N-1)$. Query all candidates, or all but one remaining position. For the lower bound, while the number of questions is smaller, all zeros leave an unqueried candidate and at least one other hidden position. Concentrate $v$ on the candidate or transfer one of those units to the other position. The latter completion has three positives.

Put $d=\lfloor k/2\rfloor$ and $a=d+1$. When $D\le a$, ask the questions on the all-zero path of an optimal sequential strategy as a single first list. Stop forming that list at a leaf or when an all-zero reply first becomes infeasible. If a positive answer occurs, the residual problem just after the first such answer has a fixed list of cost at most $D-1$ by the preceding argument, since the sequential continuation is available. Any replies in the first list beyond that first positive can also be used. The total is at most $D+d$. If $D=0$ there is nothing to ask.

When $D\ge m-2$, asking all but one column costs at most $D+d$. Thus throughout the remaining proof we may assume

$$
a+1\le D\le m-3 . \tag{1}
$$

In particular at least three columns are hidden whenever a depth-$D$ tree stops.

## 2. Lower bounds from passing pairs

On a passing input with exactly two positive entries, a depth-$D$ tree must query every entry of value at least two. This holds even if the other positive entry equals one. Otherwise there is also a hidden zero by (1). A unit transfer from the hidden positive of value at least two to that zero gives three positives and changes the decision.

We use the following two consequences.

**Independent choices.** Suppose every assignment putting two specified values at least two at one member of each of two disjoint nonempty sets $E,F$, with zeros elsewhere, passes. Then

$$
D\ge |E|+|F| . \tag{2}
$$

Reserve the positive answer for the last question in each set and give zeros elsewhere. A passing completion with a hidden required positive remains possible until both sets are exhausted. The same argument forces $|F|$ questions if only the positive in $F$ has value at least two. In that case fix the unit at a specified member of $E$ in advance.

**A residual unit.** Suppose one positive of value $R-1\ge2$ is at an arbitrary member of a nonempty set $G$. Put one unit at a member of $J$ or $K$, where $G,J,K$ are pairwise disjoint. Suppose these inputs always pass for $J$ and always fail for $K$. If both $J,K$ are nonempty, then

$$
D\ge |G|+\min(|J|,|K|). \tag{3}
$$

Reserve the large positive for the last question in $G$. Give zero on the first $\min(|J|,|K|)-1$ questions in $J\cup K$. Until the next such question the two decisions remain possible. Just before answering that next question, fix the unit at a still unqueried member of $J$ and answer accordingly. This retains a passing completion, so every member of $G$ must be queried as well. Answers outside the three sets are zero.

## 3. The leading $k+1$ capacities

Let $C=\{1,\ldots,k+1\}$ and call the positions after $C$ ordinary. Put

$$
b=c_{k+1},\qquad \sigma=T_k(c)-V .
$$

A negative $\sigma$ gives constant failure. Assume $\sigma\ge0$. A second-row witness means a set of $k$ positions with second-row sum at least $V$. Split $C$ into

$$
X=\{i\in C:c_i>b+\sigma\},\qquad Y=C\setminus X .
$$

The set $Y$ contains position $k+1$. Define numbers

$$
u_i=\begin{cases}
\sigma & i\in X,\\
c_i & i\in Y.
\end{cases}
$$

Every passing row has $x_i\le u_i$ for $i\in C$. Indeed a second-row witness containing $i\in X$ loses at least $x_i$ against $T_k(c)$, and one omitting $i$ loses at least $c_i-b>\sigma$.

For a first row supported at $i\in C$ and an ordinary position $j$, the condition $x_i\le u_i$ is also sufficient for the second-row test. The largest $k$ entries of $y$ can be taken in $C$, since at least $k$ of its positions are unchanged and no ordinary capacity exceeds $b$. The best such sum is

$$
T_k(c)-\min(x_i,c_i-b).
$$

To see this, one can omit $i$ or omit an unchanged smallest-capacity member of $C$. When $i$ is the unique smallest, omitting $i$ already gives $T_k(c)$. The displayed formula covers that case too. A first row supported entirely at ordinary positions automatically passes the second test.

We will also use a fixed-list observation. Suppose $R\ge3$ and the intended questions leave only ordinary positions hidden. If every passing completion of the current branch has values at most one on those positions, the proposed list suffices. Indeed, fix any final replies compatible with a passing completion. At least one queried position is positive in that completion, so at most one unit remains. With one unit left, every placement at an unqueried ordinary position gives the same decision by the preceding formula. With zero units left the table is known. Final replies with no passing completion always give failure.

For $R\le2$, asking $C$ alone suffices. If no queried position is positive, both tests pass, since the first row has total at most two. Otherwise the remaining total is at most one and the same reasoning applies. This costs at most $D+d$ by (1), since

$$
k+1\le 2d+2\le D+d. \tag{4}
$$

Henceforth $R\ge3$. If there is no ordinary position of capacity at least two, the fixed-list observation and (4) finish the proof.

## 4. An exceptional case with no second-row slack

Suppose $\sigma=0$ and some ordinary column has capacity at least $R-1$. A passing row must vanish on $X$. Put

$$
G=Y\cup\{j\text{ ordinary}:c_j\ge R-1\},\qquad
N=\{j\text{ ordinary}:2\le c_j<R-1\},
$$

and let $L$ be the ordinary unit positions. Every member of $G$ has capacity at least $R-1$.

Ask $G$. If at least two positives are observed, accept only if there are exactly two, their sum is $R$, and the resulting known row passes. If one positive is observed and the remaining total is one, the row passes exactly when that unit lies in $N\cup L$ by Section 3. Ask the smaller of $N\cup L$ and $X$. In all other cases ask $N$. With a single observed positive and at least two units left, passing requires the entire balance at a single member of $N$. With no observed positive, a passing completion must use only $N$ since every position of $N\cup L$ holds at most $R-2$. A balance of zero determines the row.

The list costs are bounded by the larger of

$$
|G|+|N|,\qquad |G|+\min(|X|,|N|+|L|).
$$

For the first bound fix an ordinary $z\in G$, put $R-2$ there and put two at any other member of $G\cup N$. All these rows pass by Section 3, and $G\setminus\{z\}$ contains $Y$. By (2) this forces $|G|+|N|$ questions if $R\ge4$, and at least $|G|+|N|-1$ when $R=3$. The second bound follows from (3) when the minimum is positive. Otherwise it is at most the first. This proves the theorem in this case.

## 5. Total three

Assume $R=3$. Some ordinary $z$ has capacity at least two by Section 3. We have $\sigma\ge1$ by Section 4. Write $r$ for the number of ordinary columns of capacity at least two.

If $\sigma\ge2$, put one at $z$ and two at any other position of $C$ or of the $r$ ordinary columns. Section 3 and the last part of (2) give $D\ge k+r$. The first $k+1+r$ positions suffice by the fixed-list observation.

Now $\sigma=1$, so members of $X$ can have value at most one on a passing row. Write $g=|Y|+r$. Put one at $z$ and two at any other member of $Y$ or of the $r$ ordinary positions. This gives $D\ge g-1$. If an ordinary unit position is available, put the one there instead and allow all $g$ choices for the two. Then $D\ge g$.

If $|Y|\ge a+1$, with a unit position the first $k+1+r$ columns suffice at cost at most $D+d$ since $k+1-|Y|\le d$. Without a unit position, one fewer question suffices by the total and $D\ge g-1$ gives the same conclusion.

Suppose $|Y|\le a$. Ask $Y$. If at least two positives are seen, a passing completion, if any, is fully specified. If a two is seen alone, test the location of the remaining unit by asking the smaller side of the pass/fail partition. With both sides nonempty (3) applied to that fixed location of the two gives cost at most $D-1$ for this second list. A three determines the row.

In all other cases ask all $r$ ordinary columns of capacity at least two. A passing row must have a value at least two there, since none was observed and $X$ can hold only ones or zeros. If any mass remains hidden on a passing completion, the observed positives must consist of a single two in an ordinary column. The residual unit is allowed anywhere still hidden, including $X$, by Section 3 and $\sigma=1$. These lists cost at most $\max(a+D-1,g)\le D+d$.

## 6. Total at least four

Assume $R\ge4$. Ask the $a$ positions in $C$ with the largest $u_i$, breaking ties arbitrarily. Call the set $I$.

### 6.1. At least one positive answer

If two or more positives have been seen, any passing completion must have exactly two and no further mass, so the branch is resolved. Suppose the only positive answer is $x_i=\alpha$. Let $v=R-\alpha$. A zero balance determines the row. With $v=1$ use Section 1. The needed second-list size is at most $D-1$ by (3) for this fixed $i$ whenever the two classes are nonempty.

For $v\ge2$ let $J$ be the unqueried candidates for holding all $v$ units as in Section 1. We will ask $J$. If $J$ is empty the answer is immediate. When $\alpha\ge2$, (2) gives $D\ge1+|J|$.

It remains to consider $\alpha=1$, so $v=R-1$. If $J\subseteq C$, its size is at most $k+1-a\le D-1$ by (1). Otherwise take an ordinary $z\in J$. Its capacity is at least $R-1$, so $b\ge R-1$. The largest $u_i$ over $C$ is at least $b$ since $k+1\in Y$. Choose $w\in I$ with $u_w\ge b$. Each member of $J\cap C$ has $u_j\ge R-1$ by Section 3. Put $R-2$ at $z$ and two at any member of

$$
(J\setminus\{z\})\cup\{w\}.
$$

The new inputs all pass by Section 3. Both positive entries are at least two, so (2) again gives $D\ge1+|J|$.

Thus on every such branch the total cost is at most $a+D-1=D+d$.

### 6.2. All first answers zero

If no passing completion has a value at least two at an ordinary position, finish by asking $C\setminus I$ using Section 3 and (4). Otherwise let $p$ be the last ordinary position where such a value is possible on this branch. Let $O$ consist of the first $r=p-k-1$ ordinary positions. Define

$$
u=\max(2,R-c_p),\qquad v=R-u,\qquad
E=\{i\in C:u_i\ge u\}.
$$

Here $2\le v\le c_p$. Every choice of $u$ at a member of $E$ and $v$ at a member of $O$ passes by Section 3. These lower-bound inputs need not agree with the observed replies. If $|E|\ge a+1$, then (2) gives

$$
D\ge r+a+1,\qquad k+1+r\le D+d.
$$

Ask the rest of $C$ and all of $O$ by the fixed-list observation.

Now suppose $|E|\le a$, so $E\subseteq I$. We claim $u\le b$. For $u=2$ use $b\ge c_p\ge2$. For $u>2$ the passing completion at $p$ has a second positive of value at least $u=R-c_p$. It cannot be in $C$, since that position would lie in $E$ and already have answered zero. An ordinary position therefore has capacity at least $u$, proving the claim. Consequently

$$
E=Y\subseteq I,\qquad \sigma<u,\qquad D\ge r+|Y|\ge r+1. \tag{5}
$$

Indeed $Y\subseteq E$ by $u\le b$, and if $\sigma\ge u$ then all $k+1$ members of $C$ would be in $E$.

First consider the possibility of a passing completion on this branch having value at least two at a member of $X$. Then $\sigma\ge2$ and $u>\sigma$, so $u=R-c_p>2$ and $R>\sigma$. Such a passing input cannot be supported within $X$. On $X$ all second-row values remain strictly above $b$ since $x_i\le\sigma$. They therefore all count in the second-row peak, whose loss would be $R>\sigma$. Since $Y$ is known to be zero, the other positive is ordinary and has value at least $R-\sigma$.

Let $z$ be the largest-capacity ordinary position. We have $c_z\ge R-\sigma>c_p$, so $z\in O$ and $z\ne p$. We also have $c_z\ge u=R-c_p$ by the earlier completion at $p$. Thus

$$
w=\max(2,R-c_z)\le\min(\sigma,c_p).
$$

Put $R-w$ at $z$ and $w$ at any other member of $C\cup O$. All these inputs pass by Section 3 and (5), since every $u_i$ on $C$ is at least $w$. Both values are at least two. By (2), $D\ge k+1+r$ and again $C\cup O$ suffices within budget.

Finally suppose that every passing completion on the branch has values at most one in $X$. Ask only $O$ in the second list. By the definition of $p$, each still hidden entry is at most one in any passing completion. Therefore any such completion has at most one hidden unit, since $R\ge4$ and at most two positions are positive. If a unit remains on a passing completion, there is a single observed positive of value $R-1$ in $O$. Section 4 has already handled $\sigma=0$ when such an ordinary capacity exists. Thus $\sigma\ge1$ here. Placing the remaining unit at any unobserved position, whether in $X$ or ordinary, preserves success by Section 3. Hence the observed answers determine the decision. The cost is $a+r\le D+d$ by (5).

This proves the upper bound in all cases.

## 7. Attainment

Here is the $h=2$ example from the [unequal-rank family](../gap/UNEQUAL_RANKS.md), with its proof included for every $k\ge2$. Put $e=\lceil k/2\rceil$ and choose integers $q\ge k-e$ and $t\ge k$. Use $k-e$ columns of capacity seven in a set $A$, one column $b$ of capacity six, $e$ columns of capacity three in a set $Z$, $q$ columns of capacity two in a set $O$, and $t$ unit columns in a set $L$. The symbol $b$ now labels a column. Set

$$
R=8,\qquad V=7k-4e-1.
$$

Put $C=A\cup\{b\}\cup Z$. Its capacity is $c(C)=7k-4e+6=R+V-1$. If the support of a passing $x$ and a second-row witness had union of size at most $k+1$, its capacity would be at least $R+V$ and at most $c(C)$. Thus a passing $x$ has two positive positions disjoint from a second-row witness. Exactly one positive is on $A\cup\{b\}$, since two other positions hold at most six and two high positions leave complementary capacity at most $c(C)-13+2<V$. The complete passing list follows.

| First position and value | Second position and value |
|---|---|
| $b$ with 6 | A member of $O\cup Z$ with 2 |
| $b$ with 5 | A member of $Z$ with 3 |
| A member of $A$ with 7 | A member of $O\cup L$ with 1 |
| A member of $A$ with 6 | A member of $O$ with 2 |

Indeed a member of $A$ cannot be paired with $Z$, since the largest disjoint complementary capacity would be $c(C)-7-3+2<V$. All other listed pairs leave complementary capacity at least $V$.

Ask $b$. If positive, ask $O\cup Z$ and check the first two rows. Otherwise ask $A$. If one member of $A$ has value 7 and the others are zero, ask $Z$ and require zeros. If one member has value 6 and the others are zero, ask $O$ and require a two. Reject otherwise. This costs at most $q+1+e$ since $q\ge k-e$ and $k-e\le e$. The first row of the table forces $1+q+e$ queries by reserving the two for the last member of $O\cup Z$. The transfer argument of Section 2 applies since the proposed smaller budget would leave at least three positions hidden.

The fixed list $C\cup O$ costs $q+1+k$. Suppose two lists cost at most $q+k$, leaving at least $t+1\ge3$ columns hidden. If the first list includes $A$, use the first row of the table. Vary the two over the unqueried members of $O\cup Z$, or fix its position if all are already queried. These inputs agree on the first list and force $b$ and all of $O\cup Z$, exceeding the budget.

If the first list misses some $i\in A$ and includes $O\cup L$, the third row at $i$ already forces one further question and exceeds the budget. Otherwise give all zeros on the first list. Each unqueried member of $O\cup L$ permits a passing input with $i$ positive, using the fourth row for $O$ and the third for $L$. This forces $i$ and every member of $O$, leaving room for at most $k-1$ other questions. At least one $\ell\in L$ remains hidden. Use the third row at $i,\ell$. Moving its unit to any hidden member of $C\setminus\{i\}$ would give a failure with the same replies. Thus all of $C$ is required too, a contradiction.

Hence $D=q+1+e$ and $B_2=q+1+k$. Their difference is $\lfloor k/2\rfloor$.
