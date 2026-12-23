# Seven positions, unequal slacks below the overlap boundary

This file proves a finite implication over arbitrarily large integers. It is a paper proof with a Python check, without a Lean certificate. With the notation and model of MAJORITY.md, assume

    1 ≤ L ≤ W,   W = L+K−q,   q ≥ W+2.

Then D ≤ 4 implies B₂ ≤ 5. Together with MAJORITY.md and row exchange this covers **L+K ≤ 2q−2** for positive integral slacks. If W<0 there are no passes. If W≥0 and the two slacks exceed W then both are below q.

## Feasibility and two reports

Two witnessing triples X,Y cannot meet, since their union would omit at least 2q in capacity, exceeding L+K. Write m for the leftover index, h=c_m−q, w=W−h, α=c(X)−U, β=c(Y)−V. A partition is feasible exactly for α,β≥0. Indeed α+β=w, and x_m=L, y(X)=α, x(Y)=0 realizes it. In general put d=y(X)≤α and f=x(Y)≤β. Then

    x_m = L−α+d−f,     0 ≤ x_m ≤ L.

Report X if 2x_i>L+c_i−q, and Y otherwise. Some witnessing partition of every passing row has all ordinary positions correctly reported. An X error costs y_i≥q−L/2, and a Y error costs x_i>L/2. Two X errors cost more than W, two Y errors exceed x(Y)≤L, and errors of opposite types cost more than q. For an X error,

    x_m ≥ L−W+h+y_i ≥ x_i+q−W+h,
    2x_m ≥ L+2(q−W)+2h > L+h.

For a Y error, x_m≤L−x_i, so 2x_m<L≤L+h and x_i−x_m>c_i−q≥c_i−c_m. This gives y_m>y_i. In each case swap i with m in its witness. The old marker now reports the correct colour and the new marker may report either colour.

A second report records whether x_i>L. It can hold only inside X. Call X visible if α<q−L. For visible X the second report is exactly membership in X, since x_i≥q−α there. For every other X allow any subset of X to have this report.

## Outside pairs

Fix X, set J=T minus X, and put z_j=c_j−K−1+α for j in J. If d=y(X)≤α then x(J)=L−α+d. A marker j works for this X exactly when x_j≥z_j+1−α+d. It is eligible in some partition precisely if z_j<L.

Call X loose if min z<0 or sum z<L. Every pair in J is then safe for any pass witnessed by X. In the first case there is always a marker. In the second, the four upper bounds excluding all markers sum to less than x(J). At d=α this is the sum test, and reducing d by one reduces that sum by four.

If fewer than four markers are eligible for a loose X, some z_j must be negative. Thus α≤K−q=W−L, and X is visible. More generally if β≥L for any feasible (X,m), then z_m=L−β−1<0, and again X is loose and visible. Visibility is preserved on increasing the sorted indices of X. For the monotonicity checks write F(X) for X with its smallest remaining capacity adjoined. The sum test simplifies to 3α<4(K+1)−R', and the minimum test is c(F(X))≤U+K. Both are preserved on increasing sorted triple indices. In fact replacing a chosen index by a larger unchosen one does not increase the sum on F. If the new index was the minimum remaining capacity, the old index is now available as replacement. Otherwise a minimum remains available. Where X is loose with fewer than four eligible markers the minimum test is forced. It thus transfers even to Y with just F(X)≤F(Y) in componentwise index order.

## Simulating the tree

Use the saturated ordinary replies and the same convention on dropping exhausted colours as in MAJORITY.md. For a queried m choose one common t=x_m in [max(0,L−w),L]. If h≤L impose

    L+h ≤ 2t ≤ q−K+c_m−1 = q+L−w−1.

The cutoffs differ by q−W−1≥1. The lower one is at most 2L and the upper one is at least 2 max(0,L−w). If h>L choose t=L. The upper cutoff still holds since q−W+h−1≥L, and we will only need that cutoff. Set a=L−t and b=w−a. In the presence of one unread ordinary position of each colour, put d=max(0,α−a) and f=max(0,a−α) on those positions. These realize the prescribed replies.

A hidden triple containing both ordinary colours is impossible. Use this same t even if m is hidden. On hidden i in X and j in Y increase both d and f by min(α−d,β−f)+1, transferring that many first units from i to j. Then d'+f'≤w+2≤q, so the transfer fits and x_i≥x_j, y_j≥y_i. When α≤b, d'=α+1 and x_i≥q−b−1≥t. Thus X still maximizes the first sum but falls short. When α>b, f'=β+1≤a and y_j≥q−a≥c_m−t. Now Y still maximizes the second sum but falls short. This latter case never arises if h>L, since then b=w.

Suppose m and two X positions i,j are hidden. Use the realization with x_m=L and put α at i in the second row. If replacing i by m in X is forbidden, c_i−α>c_m. Moving one first unit from i to m leaves every original X entry at least L+1, as large as every outside entry, and reduces the maximum to U−1. The same argument works for j. Thus both swaps are required. Additionally when X is visible the triple is impossible even with both swaps. Put α at i as before, and transfer one first unit from the full j to m. Every original X entry is at least L+1 since q≥L+2.

Suppose m and two Y positions are hidden and X is not loose. Three ordinary X positions have been asked. The last X was the fourth question on a surviving path. Place the entire second deficit α there. The L first units outside X can be concentrated on m to pass. They can instead be concentrated at any hidden j. If j is ineligible, the three positions of J other than j have combined capacity below V. Each has second value at least q>α, so any second witness must use j. Disjointness then forces the first witness to be X, because its three positive entries sum to exactly U and all entries outside X except j are zero in that row. No zero position in J can be a marker since z≥0 and d=α, and j itself is ineligible. This contradicts a constant leaf. All three hidden positions must therefore be eligible. For loose X impose no such requirement.

## Root in X

Take the first question r in X. Suppose X is not loose, at least two markers are eligible, and some i in X other than r cannot swap with some eligible m. Place α at i in the second row. All X entries in the first row are at least q≥L+2 since c_i−α>c_m. The first question k in J is determined by these X replies. If the other three z values do not all vanish, let u be their minimum and H their sum. Then u<L and H≥u+1. Since sum z≥L we can choose 0≤s≤z_k so u+1≤L−s≤H. Answer s at k. Concentrating L−s at a minimizing position passes. If all X are asked the other three outside entries can instead stay within their z limits, which fails because the X entries exceed L and X is forced. Otherwise there is a hidden X and a hidden outside position. Transferring one first unit from the former to the latter reduces the maximum from U to U−1.

Hence at least three outside z values vanish. Positions with z=0 are a tied minimum of J. Two of these are safe together. For d<α either works automatically, and for d=α their combined first value tells whether either is positive. For the same root all such exceptions have the same tied capacity. If there were two different capacities, the three smaller tied positions would all be inside the other X, leaving no room for r. Test every contiguous block of equal capacities compatible with the permutation symmetry of the states.

## Root in Y

Take r in Y and suppose there are two distinct eligible markers m each of which cannot replace either of the other two Y positions, with c_r≥c_m in both cases. The code certifies the last comparison by r<m in sorted order or by a forbidden replacement of r. Let C be the larger of these two marker capacities. The nonroot Y capacities are at least C+β+1. If β≥L we have already proved the corresponding X triples loose and visible. For β<L we prove the reverse sum test and therefore that every pair outside Y is safe.

Put J=T minus Y and Z_j=c_j−L−1+β≥q−L−1≥1. The reverse sum test is sum Z<K. It implies four eligible markers and outside safety by the same counting argument as for X. Suppose instead sum Z≥K. Put β first units at one nonroot Y, all other Y positions full in the second row. Both nonroot second entries are at least C+1. The root has second entry at least C. Let k be the first question in J determined by those replies, and choose j of smallest capacity in J minus k. Write A=c_j≤C since at least one of our two markers remains. Then u=Z_j satisfies u+1≤min(K,A−1), by eligibility and β≤L−1.

Clip all four upper bounds to P_i=min(Z_i,A−1). Each is at least q−L−1. Their total remains at least K. Indeed if any clipping occurs the total is at least

    q−1+3(q−L−1) ≥ q+W−L = K,

using q≥W+2 and q−L≥2. Let H be the sum of P over J minus k. The minimum there is u, hence H≥u+1. Choose an integer s with

    max(0,K−H,K−A+1) ≤ s ≤ min(P_k,K−u−1).

The total gives K−H≤P_k. Also K−A+1≤W−L+1≤q−L−1≤P_k. The remaining comparisons follow from H≥u+1 and A≥u+2.

Answer s second units at k, and concentrate K−s on j. This fits, makes j a marker, and leaves all outside second entries at most A−1. If some Y position remains hidden, transfer one second unit from such a nonroot position to a hidden outside member. There is such a recipient because r is asked. All Y entries remain at least C, all outside entries at most C, and the top-three sum drops from V to V−1. If all Y are asked, distribute K−s within P on J minus k instead. Every outside second entry is then below C, so Y is the only possible second witness and no marker works for it. Both alternatives contradict a constant leaf.

## Count and replay

Run python -B unbalanced.py with majority.py, visible.py and check_small_slack.py in the same directory. Only the standard library is needed. The preliminary probes, groups, order check and ordinary plan follow MAJORITY.md exactly, using the new first report. The unrestricted initial options call treats every X as loose and none as visible. The next stage enumerates loose subsets satisfying the monotonicity implications and applies the root-in-X condition. For a root with no outstanding X restriction, strong lists the Y triples meeting the two-marker and root-capacity hypotheses. Enumerate weak, those among strong with β≥L. For the other strong triples the reverse sum test is forced. Its four-marker consequence and the newly visible triples are used to prune the simulation. The final two_reports routine intersects safe pairs over all compatible first-batch responses, allowing either first report at the marker and every subset of a nonvisible X in the second report. As in MAJORITY.md an initial batch has at most four questions, then the tree asks every remaining position except the selected pair.

The full run recorded 933 preliminary families, 516 expanded families, 207,296 patterns, 15,352 order-compatible patterns, 371 residual families, 3,557 loose choices, 692 surviving roots, 28 tie plans, 484 reverse roots, 46 final plans and 2 uses of both reports. Zero exceptions remained.

## Limits

The proof covers q≥W+2. At q=W+1 the mixed hidden transfer may cost q+1 and the common t cutoffs may coincide at an odd integer. The visible double-X transfer and the clipped reverse root bounds also need separate checks there. At q≤W even the initial exclusion of overlapping witnesses from 2q>L+K need not hold. The count in this file makes no claim for these cases.
