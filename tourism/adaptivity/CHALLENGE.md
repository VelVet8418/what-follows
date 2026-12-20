# Can two batches cost two extra questions?

> **Update, 20 December 2026.** This page records the starting question and a family giving a one-question loss. A [subsequent proof draft](batches/) gives a one-question upper bound in the stated model. Retest it, check the [order of the replies](batches/REPLAY.md) or [join the discussion](https://github.com/VelVet8418/what-follows/discussions/7). The following question is retained as originally posed.

In Saarland three disclosed months [certify the published result](../QUESTIONS.md). In the [worst case](../WORST_CASE.md), eleven questions are necessary whether or not each choice can depend on earlier replies. Suppose the data provider accepts only two requests, each containing a list of months. How much can that limit cost?

| Instance | Fixed list $F$ | Two batches $B_2$ | Fully adaptive $D$ |
|---|---:|---:|---:|
| Saarland | 11 | 11 | 11 |
| [Seven months](ADAPTIVITY.md) | 5 | 3 | 3 |
| Five months below | 4 | 4 | 3 |

All costs are worst-case numbers of columns disclosed. The second line shows that two batches can capture the full saving. The third shows that an additional round can matter.

## The challenge

Fix $m\ge3$, positive integer monthly totals $c_1,\ldots,c_m$, an integer first-row total $0<R<\sum c_j$ and integer caps $u,v$. Every integer row $0\le x_j\le c_j$ with $\sum x_j=R$ is possible. The second row is $y=c-x$. Let $T_2$ denote the sum of the largest two entries. Decide

$$
[T_2(x)>u]\ \land\ [T_2(y)>v].
$$

The peak months may differ between rows and need not be consecutive. Equality to a cap fails that row's test. A question reveals both entries of one month. All strategies are deterministic.

* $F$ is the shortest fixed list sufficient on every table.
* $D$ is the least worst-case number of questions when the choice of each month can depend on all previous replies.
* $B_2$ is the least worst-case number when one submits a fixed first list, sees all its replies, then submits a single final list. Either list may be empty. Each column in either batch costs one question. All answers in a batch arrive together.

**Is $B_2\le D+1$ on every such instance?**

The [two-month theorem](ADAPTIVITY.md) gives $D\le B_2\le F\le D+2$. The family below attains $B_2-D=1$, so the maximum is either one or two. A counterexample must have $B_2=F=D+2$. It must also have $D\ge3$, since a depth-two tree uses at most two batches. Thus $m\ge6$ by $F\le m-1$. This question asks whether an optimal saving of two questions always leaves at least one question that can be saved in two batches.

This is a request for a proof, a counterexample or a reference resolving the statement. It makes no claim of priority or of unresolved status in the literature.

## What a checkable answer needs

For a first list $S$ and feasible replies $a$, write $F(S,a)$ for the minimum number of further fixed questions required on that branch. Then

$$
B_2=\min_S\bigl(|S|+\max_a F(S,a)\bigr).
$$

The second list can be chosen separately on each branch. [Transfer equivalence classes](ADAPTIVITY.md) still apply after fixing replies because unobserved cells have the same box-and-total constraints. For any first list shorter than $F$, some branch requires at least one further question.

A counterexample can therefore give a strategy of depth $F-2$, the fixed optimum, and, for every first list of size at most $F-2$, one feasible reply forcing at least $F-|S|$ extra fixed questions. Symmetry can shorten the list of cases. A proof of the universal inequality must handle arbitrary capacities and ties. Finite searches alone settle their tested ranges.

For a small instance use [frontier.py](frontier.py) and the [independent checks](FRONTIER_METHODS.md). Put this object in a file named `five.json` and run `python -B frontier.py --input five.json --depth --two-rounds`.

~~~json
{"c":[4,3,3,2,1],"R":5,"u":4,"v":5,"h":2}
~~~

The expected values are $F=B_2=4$ and $D=3$. Either of the two months of total three is an optimal first question.

## An infinite family where the second batch is insufficient

For any $q\ge1$, use months $A,B,C$ with totals $4,3,3$, a set $G$ of $q$ months with total two each, and a final month $E$ with total one. Take $R=5,u=4,v=5$. There are $m=q+4$ months.

The first row passes only if all five units lie in two positions. Checking the complementary row gives exactly the following passing allocations. All unlisted positions are zero.

| Positive positions of $x$ | Counts |
|---|---|
| $B,C$ | $(2,3)$ or $(3,2)$ |
| One of $A,B,C$ and one member of $G$ | $(3,2)$ |
| $A$ and one member of $G\cup\{E\}$ | $(4,1)$ |

For instance, using $A$ and $B$ leaves the second row with at most $3+2$. When $B,C$ carry all five, $y$ can take four at $A$ and two from $G$.

### Three rounds suffice and fewer than $q+2$ questions cannot

In the first batch ask $B$ and any $q-1$ members of $G$. Denote the last candidate by $J$.

If one or more of the queried candidates are positive, only the following possibilities can pass. A single one requires $A=4$ and no other positive position. A single two requires that one of $A,B,C$ contain three. These conditions take at most two further questions, since $B$ is known. Two positive candidates give an immediate failure.

If those candidates are all zero, use the reply at $B$.

| $x_B$ | How to finish |
|---:|---|
| 0 | Ask $A$. For replies $0,3,4$ decide yes exactly when $E=0$, $J=2$, $C=0$, respectively. Replies 1 and 2 fail. |
| 1 | Decide no. |
| 2 | Decide yes exactly when $C=3$. |
| 3 | Decide yes exactly when $C=2$ or $J=2$. |

Thus at most $q+2$ questions in three batches suffice. For the lower bound reply three at the last of $A,B,C$ queried and zero at the others. Reply two at the last member of $G$ queried and zero at the others. Give zero at $E$. After $q+1$ questions complete in the same order, appending unasked columns arbitrarily. This is a passing table. At least one of the two positive positions remains hidden because $q+3$ positions belong to the two sets. Three months are still hidden, so an empty one remains too. Moving a unit from the hidden positive position to the hidden empty one leaves three positive entries and flips the decision. Consequently $D=q+2$.

### Two batches need $q+3$ questions

For any first list leaving a set $H$ of at least two months hidden, we give replies for which **every pair inside $H$** has a transfer flipping the decision. The second batch must then contain at least $|H|-1$ questions. The case of an empty first list gives $F=q+3$ as well.

Write $r=|H\cap\{A,B,C\}|$ and $s=|H\cap G|$. Unless a nonzero first reply is specified below, give zero. In each case the transfer starts from a passing row.

* If $r=0$, give three at $A$. A hidden candidate can hold the remaining two. Moving one unit from that candidate to any hidden empty position flips the decision. Every pair contains a candidate.
* If $s=0$, give two at any member of $G$. Any hidden member of $A,B,C$ can hold the other three. Again a transfer to a hidden empty position serves for every pair.
* If $r,s\ge1$ and $r+s\ge3$, fill one hidden member of $A,B,C$ with three and one hidden candidate with two. For any prescribed pair choose the two positive positions to meet the pair in exactly one place. For a pair spanning both groups this uses the extra choice on one side. Move one unit from that positive place to the other member of the pair.
* Suppose $r=s=1$, with hidden candidate $J$. If the hidden large month is $B$ or $C$, give three at the other one. Either the hidden large month or $J$ can take the remaining two. This covers every pair, including pairs with $E$.
* The last case has only $A,J$ and possibly $E$ hidden. If $E$ is visible, give three at $B$. Then $(x_A,x_J)=(0,2)$ passes and $(1,1)$ fails. If $E$ is hidden, give zeros outside. In order $A,J,E$, the passing triple $(3,2,0)$ permits a unit move from either positive position to $E$. The passing triple $(4,0,1)$ permits a move from $A$ to $J$. Each move fails.

All first lists therefore incur at least $m-1=q+3$ total questions. Asking any $m-1$ months in one batch gives the matching upper bound.

## Other results in this project

The [two-month proof](ADAPTIVITY.md) explains the difference between certificate size and query cost. A [separate proof draft](SHARP_BOUND.md) gives a sharp bound for two possibly different peak lengths. The [positive example](POSITIVE_GAP.md) realizes the full two-question saving with strictly positive baseline and observed tables and a falling aggregate peak. The compatible tables in all these tests are nonnegative integer tables. All examples except Saarland are synthetic.

## Research context

* H. Buhrman and R. de Wolf, [Complexity measures and decision tree complexity: a survey](https://doi.org/10.1016/S0304-3975(01)00144-X), *Theoretical Computer Science* 288 (2002), 21–43. Background on deterministic trees and certificates.
* C. L. Canonne and T. Gur, [An Adaptivity Hierarchy Theorem for Property Testing](https://doi.org/10.4230/LIPIcs.CCC.2017.27), CCC 2017. [Definition 4.2 of the preprint](https://arxiv.org/html/1702.05678v1) specifies round-adaptive decision trees, including the deterministic version. Their convention counts $k+1$ rounds for $k$ adaptive steps. Our $B_2$ uses two rounds and the bounded-count domain above.
* N. Dafni, Y. Filmus, N. Lifshitz, N. Lindzey and M. Vinyals, [Complexity Measures on the Symmetric Group and Beyond](https://arxiv.org/html/2010.07405v1), especially Sections 2 and 3. The weight-one Boolean domain already separates one-coordinate certificates from linear worst-case depth. See also the [ITCS 2021 extended abstract](https://doi.org/10.4230/LIPIcs.ITCS.2021.87).
* F. Byramji, [Query complexity of Boolean functions on slices](https://doi.org/10.1016/j.disc.2024.113954), *Discrete Mathematics* 347 (2024), 113954. [Sections 2–4 of the preprint](https://arxiv.org/html/2211.16402v1) discuss fixed Hamming weight, deterministic queries and examples of savings, including equality and element distinctness.
* D. Gerbner, B. Keszegh, D. T. Nagy, K. Nagy, D. Pálvölgyi, B. Patkós and G. Wiener, [Query complexity of Boolean functions on the middle slice of the cube](https://doi.org/10.1016/j.dam.2024.11.018), *Discrete Applied Mathematics* 362 (2025), 43–49. [Theorem 1.3 of the preprint](https://arxiv.org/html/2309.13678v3) gives near-full query lower bounds for some Boolean functions on balanced slices.

A binary slice fixes the number of ones and a query reads one bit. If every $c_j=1$ here, both peak sums are constant. Expanding a column into individual binary positions also changes the cost of a question. These references motivate the distinction between certificates and decision trees. The bounds in this note have their own proofs for complementary bounded counts and whole-column queries. The literature check was targeted, using Crossref, DataCite, the cited preprints and references among them.
