# Unequal slacks 1 and 2 at a repeated minimum, finite cases

Consider seven sorted positive capacities with two smallest capacities q, slacks L and K=2q−L, and the two top-three tests of BALANCED.md. The following finite implication is independent of the size of the five largest capacities.

    (q,L) = (2,1), (3,1), (3,2), (4,2), (5,2)
    D ≤ 4 implies B₂ ≤ 5.

The proof uses the standard-library Python checks below. It has no Lean certificate.

## Reduction to bounded data

Write x and y for the complementary rows with totals R and R′. A pass means there exist two triples, one per row, with respective outside sums at most L and K. Overlapping witnesses omit at least two positions, whose capacities are charged against L+K=2q. Thus they share precisely one position, the two omitted positions are minima and both slack budgets are exhausted on those omissions. The first-exclusive pair A is full in x and the second-exclusive pair is zero in x.

Put C=L+K+4 and a=L+2. Replace every capacity at least C by C, retaining its position. Encode its first answer by x if x≤L+1, by C−y if y≤K+1, and otherwise by a. These three cases are disjoint. Entries changed in either row exceed that row's slack before and after encoding. Hence every fixed pair of witness tests is preserved. At most one middle answer occurs since it must belong to both witnesses. The high positions I have to belong to the first witness and all low positions among the large capacities to the second.

Group all coded passes at a fixed sorted small tail by I, the middle set D, and r equal to the sum of coded first entries minus (C|I|+a|D|). For actual capacities c and total R the class is present exactly when

    c(I) + r + a|D| ≤ R ≤ c(I∪D) + r − (K+2)|D|.

Every row of a present class lifts, with middle answer R−c(I)−r if D is nonempty. Conversely every actual pass occurs.

A passing unit transfer cannot touch a middle position. At both endpoints it would still be shared since both entries remain above their slacks. Every other nonminimum must be exclusive and saturated in one of the rows. Its side cannot change in one unit. This fixes the sum c(A), since any remaining positions of A have capacity q. The shared first entry R−L−c(A) is therefore unchanged. A unit step cannot jump directly from low to high either. Thus every passing neighbor has the same class. Testing neighboring rows inside that class is exact, including at the ends of the coding ranges.

## Finite implication

The generator enumerates allowed answer ranges by position, using permutation symmetry among the coded large positions before restoring all label sets. It maintains the three largest entries in each row seen so far, initially padded by zeroes. Appending a value adds the smaller of it and the old third largest to the outside sum. Exceeding a slack prunes that prefix.

Mark a pair in a passing row when some feasible unit transfer on it fails. At a four-query leaf every pair of the hidden three must be unmarked for every consistent pass. The recursive test tries each unread position, requiring success on all answer groups of passing rows. Failing this necessary test on just one class excludes that class under D≤4. For multiple classes the test further distinguishes middle answers by class, so it gives the adaptive solver at least the actual information.

Two classes are incompatible if one lower bound exceeds the other's upper bound for all descending large capacities at least C. The code uses only sufficient comparisons. For c(I)−c(J) write the result by summation by parts in terms of adjacent nonnegative capacity differences and the last capacity. Nonnegative prefix differences imply the lower bound C(|I|−|J|). Thus present classes form a clique in the retained graph.

For a sufficient two-batch plan choose at most five first queries, then for every coded answer group find a pair of unqueried positions unmarked throughout that group. Query all remaining positions except that pair. This gives at most five queries in total. With a fixed sum the possible entries on the last pair form an integer interval. A pass and a failure in that interval would have an adjacent transition, contradicting the pair test. Merging middle answers for this plan is conservative.

The script first tests for a common plan across the retained classes. Otherwise it starts from each maximal clique. On failure of the plan test, a successful adaptive test gives a reported exception. A failed adaptive test persists on supersets with the same row marks. The script shrinks to a failed core and recurses by deleting each core member in turn. Every potentially present adaptive-success subfamily is covered. Both recursions cache visited states.

## Replay

From this directory use Python 3.12 with assertions enabled. [finite.py](finite.py) enumerates both groups with helpers from [endpoint_two.py](endpoint_two.py). It checks the expected totals before reporting success. To run just one group append `--batch 1` or `--batch 2` to the first command.

~~~sh
python -B finite.py --jobs 4
python -B crossvalid.py
~~~

| Group | Pairs (q, L) | Tails | Retained coded rows | Common plan | Plan nodes | Split nodes | Exceptions |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | (3,1), (3,2), (4,2) | 2,871 | 978,736 | 2,656 | 34,169 | 17,840 | 0 |
| 2 | (2,1), (5,2) | 2,464 | 1,593,083 | 2,276 | 50,233 | 33,431 | 0 |

For each pair, the number of large positions runs from five down to zero. The variable small positions form a sorted list with entries from q through 2q+3, followed by the two minima. These loops cover **5,335** tails. The **2,571,819** row count is after the single-class necessary tests. The common-plan column counts tails resolved without splitting the family. Plan and split nodes count visited families.

As a separate regression check, [crossvalid.py](crossvalid.py) compares the generator and single-class test on 15 tails with [balanced_tiny.py](balanced_tiny.py). It excludes labels with more large positions than exist, since these have no realizations and are automatically discarded by the permutation loop.
