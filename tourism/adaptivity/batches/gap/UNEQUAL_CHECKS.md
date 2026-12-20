# Finite checks for the ordered-tree construction

The proof in [UNEQUAL_RANKS.md](UNEQUAL_RANKS.md) does not require computation. A separate Python 3.10+ check is in [check_unequal.py](check_unequal.py). Run it from this directory with assertions enabled.

~~~powershell
python -B check_unequal.py
~~~

The script constructs an ordered tree recursively and verifies the path costs. For all heights $s=1,\ldots,4$ and allowances $e=0,\ldots,3$, it tests each size claimed in the tree lemma, for 202 triples $(s,e,n)$ in total.

For each instance below, it enumerates every $h$-element set of columns. The checked inequality $U+V$ above the combined $h+k-1$ largest capacities forces the positive positions to be such a set with a disjoint second witness. The script checks both capacity conditions, verifies that every surviving support has excess capacity zero or one over $U$, and enumerates every possible filling. It compares the resulting passing rows with the four types in the proof.

It then enumerates every unit transfer from a passing row to a failure. These transfers verify the sequential lists and the fixed prefix by the connectivity argument in [CHECKS.md](CHECKS.md). The program checks the independent choices and transfer property used for the sequential lower bound. The two smaller examples with $k=4$ also receive a separate minimax calculation of sequential depth.

The last lower bound is checked against every first list up to permutations of columns of the same capacity. For each possible first answer group, draw an edge on two hidden columns if the group admits a passing row with a changing transfer on those columns. The script finds, for every first list under the proposed cheaper budget, one common answer group on which each hidden position has at most $t$ nonneighbors, counting itself. Thus no choice of $t+1$ final hidden positions can be independent.

The two $h=2$ rows and the $h=3,k=4,q=3$ row use the small capacities in Section 6. The other rows use the potential construction.

~~~text
Ordered tree sizes verified 202
h k e q t m paths passing first_list_types D B2 minimax
2 4 2 2 4 11 3 22 183 5 7 5
3 4 1 3 4 13 3 32 1041 6 9 6
2 7 4 3 7 18 4 50 860 8 11 -
3 4 1 4 4 14 3 39 1360 7 10 -
3 6 2 4 6 18 4 64 4017 8 12 -
4 5 1 4 5 17 3 50 6658 8 12 -
4 7 1 6 7 23 4 103 49922 10 16 -
~~~

A dash indicates that the displayed $D$ uses the direct lower-bound family in the proof together with the checked strategy. The program does not run the full minimax recursion on that row.
