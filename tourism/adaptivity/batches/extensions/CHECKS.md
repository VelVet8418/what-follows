# Reproducing the finite checks

This folder contains working proofs for independent review. [RANK_THREE.md](RANK_THREE.md) gives the rank-three two-batch upper bound and a plan for $P\ge6$. [SMALL_SHARPNESS.md](SMALL_SHARPNESS.md) gives the fixed-list saving construction for general ranks. [MINIMUM_THREE.md](MINIMUM_THREE.md) proves the depth-two bound $F\le p+1$ when the smaller rank is at least three, implying the matching size lower bound for ranks $3,p$. Their arguments use arbitrary integer margins. The finite checks below test selected consequences or exclude gaps on explicitly bounded ranges.

The [eight-column equality example](EIGHT.md) attains a two-question loss. The [extended searches](LEADER.md) give the ranges checked with the C implementation and the [strict joint inequality](SUPPORTS.md) has its own finite verification.

Run the programs below from this directory with Python 3.10 or later. They use the standard library, one process and no network. Leave assertions enabled. No data files are required.

## Three-entry peaks

Use strict caps $u,v$ or, equivalently, the thresholds $U=u+1$, $V=v+1$ of the manuscripts. For each sorted capacity vector $c$ let $a$ be the sum of its three largest entries. Both row totals are positive. A negative cap acts like zero, and any cap at least $a$ makes the decision constant. Thus the $a^2$ cap pairs $0\le u,v<a$ cover every nonconstant possibility. The two ranks agree, so exchanging rows allows $1\le R\le\lfloor\sum c_i/2\rfloor$.

[check_rank_three.py](check_rank_three.py) represents all these cap pairs by bits in a Python integer. The state records the hidden capacities, residual first-row total, and the largest three observed entries of each row, padded by zeros. These data suffice for all future decisions and replies. The program computes, for each cap pair, whether the decision can vary after a specified prefix. For a tree budget of zero it tests constancy over all feasible completions. For a positive budget it takes the union over possible next queries of the intersection over their feasible answers of the masks solvable with one fewer query. Equal-capacity positions are interchangeable. This method follows the bitset idea of the project's two-peak structural checks.

### Tight prefix settings

~~~powershell
python -B check_rank_three.py 7 5 6
python -B check_rank_three.py 8 4 6
python -B check_rank_three.py 8 4 7
python -B check_rank_three.py examples
~~~

The three numeric arguments are the number of columns, the maximum capacity and the required shortest sufficient prefix $P$. From every sorted capacity vector in the indicated range, keep settings having this prefix and $D\le P-3$. The program also checks that none of those settings has $D\le P-4$.

| Columns | Capacity limit | $P$ | Vectors | Settings | Configurations | Row evaluations | Boundary transfers | Omission choices |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | 5 | 6 | 330 | 76 | 111 | 125,675 | 193 | 228 |
| 8 | 4 | 6 | 165 | 13 | 16 | 22,560 | 54 | 39 |
| 8 | 4 | 7 | 165 | 13 | 45 | 26,831 | 63 | 39 |

The two eight-column runs share the capacity vectors and have disjoint settings by prefix. Different settings can represent the same Boolean decision. The rows in the table are counted separately at each setting.

The program generates every normal configuration passing test (1), counting each placement and admissible pair of companion values. It checks (4)–(6), uniqueness for a fixed row naming, and the exact list of triples produced by the $t_*$ shortcut in Section 7. It then labels the feasible tables directly and enumerates every changing transfer from $P$ to a tail position or vice versa. It checks the failing row, orientation, and (9) for every choice of first-row companions. For each allowed omission $b$ the program groups tables by their actual first replies. It asks $P$ when that group contains a boundary transfer, and $b$ otherwise. It verifies consistency of the decision for each combined reply.

The separate examples mode retains 15 settings at $P=6$ from the vectors $5543221$, $5533321$ (entries written as digits) and $(11,11,6,5,4,2,1)$. It retains two settings at $P=7$ from $(6,4,4,4,3,3,3,1)$ and $(6,4,4,4,3,3,3,1,1,1)$. These include examples from both sharpness constructions. The example runs overlap the numeric ranges and are reported separately.

### Searching for a two-question loss

~~~powershell
python -B search_two.py 6 7
python -B search_two.py 7 5
~~~

[search_two.py](search_two.py) tests the stronger inequality $B_2\le D+1$ on these finite ranges. It reuses the state recursion to select all settings with $P\ge5$ and $D\le P-2$. All others satisfy the inequality by using the prefix or a tree of depth at most two. On retained settings the code checks whether the depth is $P-2$ or $P-3$, explicitly excluding any smaller depth. Trees of depth at most two need no further test.

For $d=D\ge3$ use budget $d+1$. The program computes every changing single-unit transfer directly from feasible rows. For each fixed first list it groups those transfers on the remaining positions by the first replies. On a given branch, any $m-(d+1)$ hidden positions can be left unasked exactly when no changing transfer on the branch joins two of them. This follows by the connectivity of rows agreeing on a fixed list. If the branch has no changing transfers every choice works. Checking all first lists up to size $d$ suffices, because a first list spending the whole budget is already a fixed list.

| Columns | Capacity limit | Vectors | Retained settings | $D\le2$ | $D\ge3$ and $F\le D+1$ | $F>D+1$ and a follow-up succeeds | $B_2\ge D+2$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | 7 | 924 | 1,194 | 84 | 1,083 | 27 | 0 |
| 7 | 5 | 330 | 801 | 7 | 721 | 73 | 0 |
| 7 | 6 | 792 | 3,890 | 28 | 3,501 | 361 | 0 |
| 8 | 5 | 495 | 1,967 | 7 | 1,752 | 208 | 0 |
| 9 | 5 | 715 | 3,435 | 7 | 3,039 | 389 | 0 |
| 8 | 6 | 1,287 | 10,192 | 28 | 9,067 | 1,097 | 0 |
| 9 | 6 | 2,002 | 19,306 | 28 | 16,987 | 2,290 | 1 |

At each dimension the larger capacity grid includes the smaller one. Keep the counts separate. The two new grids have 4,218,425 and 7,639,779 raw settings respectively, counting $\lfloor\sum_i c_i/2\rfloor a^2$ per vector before filtering. We split the same calculation by capacity vector for a parallel run. The commands below replay the grids serially. These larger searches run separately from the default suite.

~~~sh
python -B search_two.py 7 6
python -B search_two.py 8 5
python -B search_two.py 9 5
python -B search_two.py 8 6
python -B search_two.py 9 6
~~~

The one [nine-column witness](../triple/nine/) has capacities $(6,5,5,3,3,2,2,1,1)$, first total 11 and inclusive thresholds 11 and 12. Run `python -B check_nine.py` here to replay that setting alone. The costs are $D=5$ and $B_2=F=P=7$. The additional column of capacity three explains why deleting a column of the ten-column example cannot yield this vector.

### Can we simply delete a month?

Take the synthetic [ten-column example](../gap/GAP_TWO.md) with capacities $(6,6,5,5,3,2,2,1,1,1)$. Hold the first total at 11 and the inclusive thresholds at 11 and 15. The second total follows from the remaining capacities.

| Deleted capacity | Feasible rows | Passing rows | Sequential $D$ | Two lists $B_2$ | Fixed $F$ |
|---|---:|---:|---:|---:|---:|
| None | 24,452 | 13 | 5 | 7 | 7 |
| One unit column | 13,906 | 12 | 5 | 6 | 7 |
| One column of capacity two | 10,430 | 8 | 5 | 6 | 6 |

Deleting a column of capacity three, five or six leaves no passing row. The [projection checker](../../../../notes/sharp/check_sharp.py) uses equality of replies and separate minimax calculations. Run `python -B notes/sharp/check_sharp.py` from the repository root. The deletion test was added after the working paper.

**Try the first deletion.** Label the remaining nine columns A through I in decreasing order of capacity. Ask C. After a reply of 0 ask A, B, E, F, G. After 4 ask D, F, G. After 5 ask D, F, G, H, I. Any other first reply implies failure. The checker verifies that every resulting transcript determines the decision and that no two lists costing five suffice.

**What if the totals and thresholds change too?** Run `python -B search_deletions.py` from this directory. The [script](search_deletions.py) checks the ten-column positive control, then considers every distinct sorted capacity vector retaining seven, eight or nine columns. For each vector the raw grid has $\lfloor\sum_i c_i/2\rfloor a^2$ choices of total and strict caps, including constant decisions. It applies the same prefix and depth tests as above.

| Columns retained | Vectors | Raw grid | Selected | $D\le2$ | Fixed suffices | Follow-up needed | Gap of two or more |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | 27 | 70,755 | 79 | 4 | 68 | 7 | 0 |
| 8 | 14 | 46,008 | 65 | 4 | 51 | 10 | 0 |
| 9 | 5 | 19,801 | 39 | 0 | 29 | 10 | 0 |

**Separate replay using reply partitions.** Run `python -B check_partitions.py` in this directory. This [second checker](check_partitions.py) imports no project modules. It enumerates 187,424, 308,349 and 365,715 feasible first rows respectively across the vectors and retained row totals, before applying thresholds. Each row carries a bit for every threshold pair it satisfies.

* In lexicographic order, rows with a common prefix form one interval. If both decisions occur in that interval, an adjacent pair changes the decision. The longest common prefix of any adjacent pair of opposite labels therefore has length $P-1$ for a nonconstant decision.
* A depth budget fails on a mixed group of rows if it is zero or every next column admits a reply defeating the remaining budget. The checker partitions the explicit rows by each possible next reply, testing budgets from $P-2$ downward when $P\ge5$.
* For a first list $S$, consider each total queried set $Q$ of size $D+1$ that contains $S$. Collect the replies on $S$ for which two rows with opposite decisions agree on $Q$. The intersection of these collections is empty exactly when the provider can be asked a sufficient follow-up on every first reply. Shorter lists may be padded. This uses direct agreement of rows without the transfer criterion.

Both programs recover the ten-column control and agree on all three rows of the deletion table. This is a computational cross-check within the project.

These deletion grids overlap the capacity grids. The checks exclude a loss of two only within the stated ranges. The [minimum dimension question](https://github.com/VelVet8418/what-follows/discussions/7) is now down to six, seven or eight. The added calculations are AI-assisted finite tests. Independent human replication is welcome.

## Smaller sharpness examples

~~~powershell
python -B check_small_sharpness.py
~~~

[check_small_sharpness.py](check_small_sharpness.py) enumerates every feasible first row for seven instances of [the general construction](SMALL_SHARPNESS.md). Here $a,p$ are the smaller and larger ranks and $s$ is the number of unit columns. The program checks the proposed two-batch decisions against direct peak sums, the support bound used for certificates, the formula for the number of passing rows, all pair transfers required for the fixed-list lower bound, and a failing alternative for each set of $a-1$ observations on the designated passing table.

| $a$ | $p$ | $s$ | Feasible rows | Passing | Pair transfers | Excluded sets of size $a-1$ |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 1 | 174 | 7 | 10 | 5 |
| 2 | 3 | 1 | 1,084 | 9 | 15 | 6 |
| 3 | 3 | 1 | 10,640 | 13 | 21 | 21 |
| 3 | 3 | 2 | 21,982 | 14 | 27 | 28 |
| 2 | 5 | 1 | 45,359 | 13 | 28 | 8 |
| 3 | 4 | 1 | 107,392 | 16 | 28 | 28 |
| 4 | 4 | 1 | 854,454 | 21 | 36 | 84 |

The 1,041,085 row checks verify the indicated examples. The transfer and certificate arguments in the manuscript prove the cost equalities for the full family.

## A low-capacity final query

~~~powershell
python -B check_depth_two.py
~~~

[check_depth_two.py](check_depth_two.py) tests Section 2 of [the depth-two argument](MINIMUM_THREE.md) with a fixed root capacity of five. For each of the six listed hidden vectors and rank orders it tries every root answer, residual total and threshold pair and every prospective last question beyond the largest $p$ hidden capacities. The script counts transitions where the answer of that one question suffices for the entire branch and increasing the first-row value by one switches failure to success. Every such transition must meet the rank, mass, position and threshold restrictions in that section. The six tests give 0, 3, 3, 3, 0 and 0 transitions respectively. A transition here is a property of one branch and does not imply that the complete instance has depth two.
