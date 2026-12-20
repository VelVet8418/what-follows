# Finite checks for the two-batch proof draft

[BATCH_PROOF.md](BATCH_PROOF.md) gives the mathematical argument. The following optional checks exercise the stated structural restrictions and two of the response schedules. They are finite tests. The argument for arbitrary capacities is in the proof.

Both scripts use only the Python standard library. Run them in this directory without optimization, since the checks use assertions. The reported runs used Python 3.12.4.

## Checking the structural conclusions

~~~sh
python -B check_structural.py 6 7 5
python -B check_structural.py 7 6 5
python -B check_structural.py 7 5 6
python -B check_structural.py 8 5 6
~~~

The arguments are the number of columns, the maximum allowed capacity and the specified shortest sufficient prefix length $p$. The script examines every nonincreasing capacity vector in the indicated box. It uses first-row totals from one through half the grand total rounded down. Interchanging the rows covers the other totals. For each vector it represents the decisions for all pairs of strict caps in $0,\ldots,c_1+c_2-1$ as bits of one integer. A negative cap acts like zero since each row total is positive. A cap at least $c_1+c_2$ gives constant failure.

The exact recursion keeps the unqueried capacities, the remaining first-row total and the two largest disclosed entries of each row. At a depth limit it evaluates the possible decisions by completing the hidden positions. One query unions the sets of solvable cap pairs over choices of column, after intersecting over all feasible answers for that column. Another recursion asks the specified prefix. Together these select exactly the parameters with the specified shortest prefix and $D\le p-2$. The script also checks that none of these labels is solvable at depth $p-3$.

For each selected parameter setting it enumerates all normal configurations using equation (1) in the proof, in both row orders. It checks (3), (4), (5), the common row naming and the common pair $W$. It separately enumerates all feasible rows, evaluates both peaks directly, checks each boundary transfer, and tests the final decision rule for **both** choices of the omitted member of $W$ on every branch.

| Columns | Maximum capacity | $p$ | Capacity vectors | Selected settings | Configurations | Boundary transfers |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 7 | 5 | 924 | 1,051 | 2,245 | 3,724 |
| 7 | 6 | 5 | 792 | 401 | 824 | 2,854 |
| 7 | 5 | 6 | 330 | 103 | 290 | 417 |
| 8 | 5 | 6 | 495 | 116 | 327 | 1,019 |

These counts are parameter settings and their associated witnesses. Distinct caps can induce the same decision function.

## Checking the order of replies

~~~sh
python -B check_replies.py
~~~

The script builds bounded-count examples for the alternative witnesses in Section 3 and the timing rule in Section 4. It varies $t$ from one to three, uses companion values $t,t+1,t+2$, and uses one or two positions in $G$. The first collection varies the donor amount, the common witness entry and lists of zero, positive and saturated values. The second varies the tail capacities, $K$ and the excess $\delta$ in the proof. In that collection the two witness capacities are chosen large enough that the failure criterion can be checked by the peak decision directly.

For every example the script tries all ordered lists of distinct queries through the stated ambiguity budget. For each order it verifies the proposed passing and failing completions against the margins, capacities and both peak thresholds. It checks that the two tables agree on every reply and that a shared prefix of queries always receives the same replies, regardless of the continuation.

| Rule | Generated examples | Ordered lists | Distinct nonempty prefixes summed over examples |
|---|---:|---:|---:|
| Section 3 | 282 | 137,520 | 179,784 |
| Section 4 | 954 | 704,160 | 897,906 |

These generated examples isolate the reply rules. Their shortest prefix lengths and optimal depths are immaterial to these checks.
