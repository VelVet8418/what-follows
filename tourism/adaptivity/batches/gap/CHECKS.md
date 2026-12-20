# Reproducing the two-batch lower bounds

The two proofs in [GAP_TWO.md](GAP_TWO.md) and [EQUAL_RANKS.md](EQUAL_RANKS.md) are independent of the programs. The finite checks below used Python 3.10 or later with no third-party packages. Run them from this directory with assertions enabled.

~~~powershell
python -B check_gap.py
python -B check_equal.py
~~~

## Ten columns

The first program enumerates every integer row in the box with total 11. It computes both three-entry peaks directly, compares the passing rows with the displayed list, and tests the proposed sequential strategy on every input. It separately computes optimal sequential depth by minimax on decision-changing unit transfers, checks the fixed prefix, and excludes every first list of at most six columns.

~~~text
Feasible rows 24452
Passing rows 13
Worst sequential plan cost 5
Changing row and pair combinations 253
First lists excluded at budget six 848
Sequential depth 5
Two batches and fixed list 7
~~~

The count 253 includes each passing row and unordered changing pair once, even if transfers in both directions could change the result. For each first list there is a single possible reply that defeats every follow-up reaching a total of six columns. Any cheaper follow-up can be padded to six distinct queries.

## Equal ranks

The second program first verifies that the threshold sum exceeds the combined largest $2r-1$ capacities. Since the first threshold equals the first total, all passing rows then have exactly $r$ positive entries and a disjoint second witness. It enumerates all candidate $r$-element supports, checks both capacity conditions, and generates every possible positive assignment on the surviving supports. It compares the resulting rows with the three explicit types in the proof. This avoids enumerating the full box for the larger parameters.

For every passing row it computes all incident decision-changing transfers. It checks that the proposed sequential and fixed lists separate those transfers. It verifies the two independently varying choices and the positive-to-zero transfer property used in the sequential lower bound. The $D$ column for this program uses that lower-bound argument. Only the ten-column program computes sequential depth by an independent minimax search.

The two-batch check uses one representative of each possible first list up to permutations of identical-capacity columns. For each first reply, draw an edge on two hidden columns if any passing completion permits a decision-changing transfer on that pair. The final hidden positions must form an independent set. For every candidate first list the program finds a reply for which each hidden vertex has at most $t$ nonneighbors, counting itself. Thus every independent set has size at most $t$, whereas a total budget of $q+2r-2$ leaves at least $t+1$ positions hidden.

~~~text
r q t m passing first_list_types D B2
3 2 3 10 13 169 5 7
3 5 3 13 28 384 8 10
3 2 6 13 16 189 5 7
4 3 4 14 25 538 7 10
4 5 6 18 41 1049 9 12
5 4 5 18 41 1307 9 13
5 6 5 20 59 1906 11 15
6 5 6 22 61 2691 11 16
7 6 7 26 85 4951 13 19
~~~

## Why the transfer checks suffice

Two feasible rows agreeing on a queried set are connected by single-unit transfers outside that set. Repeatedly move one unit from a position above its target value to a position below its target. Each step respects all bounds. If the two labels differ, one of these steps changes the decision. Conversely, leaving a changing pair hidden on any compatible branch gives two inputs that the branch cannot distinguish.

For minimax, a changing pair stays relevant until one endpoint is queried. Before that happens its two rows answer identically. After an endpoint is queried the pair can be discarded. A node with no remaining changing pairs is a valid stopping node by the same connectivity argument.
