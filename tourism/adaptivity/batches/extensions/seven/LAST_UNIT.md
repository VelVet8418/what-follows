# The remaining unit boundary

Take q=L=1 and p=K=2. The implication D≤4 ⇒ B₂≤5 holds without a capacity bound. Use ONE_SLACK.md with the following modifications. The Python part checks the finite combinatorial implication, and the reductions below are paper proofs.

## Ordinary simulation

At the first X question u precharge a second entry d=max(0,c_u+3−U). This is at most one since the two other capacities sum to at least four and α≤2. A positive d requires a high X and both remaining capacities two. At the second X question v charge r=max(0,c_u+c_v−d+2−U). Then r≤c_v−1 by construction and r+d≤α, since the last capacity is at least two. All answers have positive first entry on X, and depend only on observed colours.

With one X available the pass first entry there is at least two. With two available the remaining α−d deficits plus one can fit while keeping both entries positive. Indeed if both capacities are two and α=2 then d=1, and otherwise the claim follows from the sum of the two capacities. With three available the deficit plus one is at most three. Reserve the last deficit slot on a hidden X, possible by first placing this slot there and then distributing the others. This proves the mixed-leaf test. The low tests with hidden h or with a root marker are unchanged, since α≤1 and d=0. For joint, a first X question shared with an undistinguished strict pass at a full member u of A always has d=0 because U≥c_u+4. At k the code already drops the constraint.

## Strict passes

Keep only crossings with at most one tied member in X for the forced-set tests. All crossings remain in the pass records. The old argument for the retained crossings with x_m=1 has a possible failed move when an A member of capacity two sends a unit to m. A hidden triple containing this pair still fails. Its third member is either the other A member (of capacity greater than two, so send from that member to m), k (send a second unit from k to the tied A member), or a zero-first position (send a first unit from the tied A member to it). In the second move both other omitted second entries are one, below the original y_k. This recovers the forced queries. All swaps used in their consequences preserve the number of tied A members, including the comparison with a larger or equal nonminimum common position. The specification of the label at a special position for |P|≤2 only uses retained crossings because at least one tied position is outside X.

Exclude a crossing above the high family with both A members tied as follows. Put x_h=1 and x_m=0. Now x_k≥2, y_k>2, the two tied A members are full, and Y comprises three zeros in the first row. Permute the two A members arbitrarily within P. For every such pass a hidden triple cannot contain k. With A, transfer a second unit from k to A, decreasing the tight second maximum since y_k>2 and y_m=2. With Y, send a first unit from k to Y, decreasing the tight first maximum. At least one of these partners is available. Likewise A and Y cannot be hidden together, by sending a first unit from A to Y. Finally h cannot be hidden with any Y member of capacity above two, by sending the first unit from h to that member. Its second entry drops by one to at least two, the omitted second entries become two and one, and the second maximum drops.

Thus a hidden triple can only be A with h, all of Y, or h with two tied zeros. The four questions include k.

* For three tied positions, the last option is impossible. Answer full on the first tied question. Only hiding Y remains possible, requiring the tree to locate the other full member in just one further tied question. Answer zero on that question.
* For four tied positions, at most two tied questions are possible, as h or the unique nontied Y member must be queried. Every possible successful set queries two tied members of the same colour. Reply full then zero.
* For five tied positions, at most three tied questions are possible. Success requires querying both full members or all three zeros. Reply full followed by zeros.

Each adversary prefix extends to an assignment with two full members. If the tree stops asking tied questions early, the same obstruction holds by extending the prescribed replies on arbitrary further tied positions.

## Pass records and replay

The low family outside near now has constant margin zero, so linked also applies to that family. In a high canonical state the previous bound on the number of X members below two has one exception. Two such members must both have capacity two and first entry one, consuming the entire deficit and forcing x_h=1. The new pair loop adds precisely these reports with the ordinary high safe pairs. Three such members would cost three deficits. The noncanonical argument uses c_m≥2, so remains valid.

The two direct patterns in ONE_SLACK.md have the same solution. In each the capacities in G are at least four, so a member of G in a canonical X retains at least two first units. In a low state, position 4 retains at least one. In a noncanonical state each member of A is full, and the only ordinary first unit outside A is on a member of capacity above three. Thus the same count and full-entry tests still apply.

Run python -B last_unit.py with the original majority.py and check_small_slack.py. The run gave 10,067 inputs, 346 retained cases, two direct patterns and zero exceptions.
