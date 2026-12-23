# Seven positive capacities with both slacks below the minimum capacity

Let q be the smallest capacity. Use inclusive top-three thresholds U,V, totals R,R' and slacks L=R−U, K=R'−V. We prove

    1≤L,K<q and D≤4 imply B₂≤5.

There is no capacity cutoff. This is a paper proof combined with a finite Python implication check. For this case only majority.py and check_small_slack.py are needed.

## Feasible partitions

Write x for the first row and y=c−x for the second. Two witnessing triples cannot overlap since the omitted capacities would total at least 2q>L+K. Let X and Y be the two disjoint triples and m the omitted position, called the marker. Put W=L+K−q, so q≥W+2. If W<0 there are no passes. A partition is feasible exactly when

    α=c(X)−U≥0, β=c(Y)−V≥0.

Indeed α+β=w=L+K−c_m≤W. Use any t in [L−w,L] as x_m, then choose

    d=y(X)=max(0,α−L+t), f=x(Y)=max(0,L−t−α).

The two amounts fit any one position of their respective triples, satisfy d≤α and f≤β, and give the required total. Taking t=L−α gives saturation of every ordinary position, full on X and zero on Y. Conversely every pass with these witnesses satisfies d≤α, f≤β and x_m=L−α+d−f. Any marker necessarily has x_m≥L−W>0 and y_m≥K−W>0.

## How to read the colours

Report X at a position if x_i>y_i, and Y otherwise. Every pass has a witnessing partition for which all six ordinary positions report their correct colour. To see this, a misclassified member i of X costs y_i≥q/2, and a misclassified member of Y costs x_i>q/2. There is at most one error since d+f≤W<q.

For an error on X we have x_m≥L−w+y_i>y_i≥x_i. Moreover

    x_m−y_m = 2x_m−c_m ≥ L−K−w+2y_i ≥ L−K−W+q = 2(L−W)>0.

Thus replace i by m in X, improving the first witness and leaving the second unchanged. The old marker now reports X. For an error on Y use the exchanged inequalities to obtain y_m>x_m and y_m>y_i. This proves the claim. We allow either report for the new marker.

## Necessary simulation of four adaptive questions

Pad the tree to four distinct questions. On each partition simulate saturated ordinary replies and one common reply t at each possible marker m, granting its identity when asked. Choose t in [L−w,L] satisfying

    L+c_m−q ≤ 2t ≤ q−K+c_m−1.

The two cutoffs differ by q−W−1≥1. The lower cutoff is at most 2L because c_m−q≤W<L. The upper cutoff is at least 2(L−w) since c_m−q≤W<K. Thus such an integer exists. Write a=L−t and b=K−c_m+t, so a+b=w.

As long as each colour has an unread member both saturated replies and the common t are possible. In the simulation of the first three questions we may drop any partition as soon as one colour has no unread member. This relaxation avoids assuming that a third saturated reply must be possible. The fourth question is chosen before its answer.

A hidden triple with ordinary positions of both colours is impossible. Put d,f on a hidden i in X and j in Y as above, using the common t even when m is also hidden. Transfer min(α−d,β−f)+1 first units from i to j. The resulting d',f' satisfy d'≤α+1, f'≤β+1 and d'+f'≤w+2≤q. The transfer fits and x_i≥x_j and y_j≥y_i still hold. The original margins differ by

    (α−d)−(β−f)=α−b.

If α≤b, then d'=α+1 and x_i≥q−b−1≥t by the upper cutoff. Since the other ordinary entries are saturated, X still achieves the first maximum but its sum is too small. If α>b, then f'=β+1≤a and y_j≥q−a≥c_m−t by the lower cutoff. Now Y still achieves the second maximum but fails.

For a hidden m and two Y positions use saturation with x_m=L−α, since the marker was never asked. These first units can all be placed at any one j of the hidden triple. Every position outside j has one row zero and cannot be a marker. Every full X exceeds L and therefore belongs to any first witness, since the total outside a first witness is at most L. Thus all three hidden positions must be possible markers for the same X. Row exchange gives the corresponding condition for a hidden m and two X positions. These checks are root_choices in majority.py.

## A restriction at the first question

Let r be the first question, and take any first triple X containing r with at least two eligible markers. Suppose some eligible m and some i in X different from r cannot swap, meaning that replacing i by m in X and leaving Y unchanged gives an infeasible partition. Then

    α<c_i−c_m.

On X place the whole second deficit α at i, so all first entries on X are at least q>L and one outside the root is at least q+1≥L+2. Let J be the four positions outside X. Their total in the first row is L. At this placement j in J can serve as a marker precisely when

    x_j≥z_j+1,   z_j=c_j−K−1+α≥0.

Consequently the eligible markers are precisely those with z_j<L. We show that the tree forces one of two helpful situations.

If the sum of z_j over J is less than L, every marker is eligible and any two positions of J are safe together. Indeed for an arbitrary pass with this X and d=y(X)≤α, the total on J is L−(α−d), and the upper bounds without a marker would be z_j−(α−d) at each j. Their sum is strictly smaller. A marker always exists after a redistribution inside J.

Otherwise let k be the first question in J on the prescribed X replies. If the other three z_j are not all zero, their sum is at least one plus their minimum, and that minimum is below L because at least two markers are eligible. Choose an integer s in [0,z_k] with

    1+min_{j in J minus k} z_j ≤ L−s ≤ sum_{j in J minus k} z_j.

This is possible since the sum over J is at least L. Answer s at k and put L−s on a minimizing position to get a pass. Follow that row. If all X positions are asked, the remaining three can distribute L−s within their z_j limits, producing failure since the sole possible first witness X then lacks a marker. If two X positions remain hidden, transfer one first unit from the larger one to the hidden member of J. The donor had at least L+2 and the recipient at most L. If one X position remains hidden, transfer from it to a hidden J member with at most L−1 first units, possible since two such outside positions remain and their combined total is at most L. Either way the donor remains at least L and the recipient at most L. The top-three sum drops from U by one, a contradiction.

The remaining possibility is three zero z_j. Then α=0 and their capacities are K+1=q. Any two positions of minimum capacity in J are safe together. A positive first entry at such a position is the exact marker condition there, and the combined first sum determines whether either is positive. Nothing else changes. All root restrictions apply in the opposite orientation by exchanging rows.

## Finite implication and replay

Order the indices 0 to 6 by decreasing capacity. Put h=6 and S the first six. For m=h the family F of feasible X consists of the triples U≤c(X)≤U+W. It is a difference of nested ideals under componentwise order of the sorted indices. Every other feasible partition gives a member of F by replacing h by its marker in the triple containing h. Thus empty F means there are no passes.

The preliminary probes(F,F,F) from check_small_slack.py simulates only m=h. It allows either orientation on a hidden h. If h is asked, only three ordinary questions can actually be used. A mixed hidden set is impossible, so letting the simulation proceed to a fourth ordinary question when necessary is a relaxation. In particular a path with three equal ordinary colours can already be accepted before their third reply.

For an actual first triple containing h, write it as a union of h with a pair A. Replacing a position m of a member A union {m} of F with h is allowed exactly when c(A)+q≥U, independently of m. Hence all its possible replacements occur as a group. If any such replacement works, then A union {j} is also in F whenever j outside A in S has j>m. This follows by swapping h for j in the first triple and j for m in the second. The functions movable and groups use these conditions in both orientations and enumerate all subsets of the resulting groups.

Every known partition forces the first threshold for every componentwise earlier triple and the second threshold for the complement of every componentwise later four-set. The routine order_check counts all inclusions of such a first triple in such a four-set. Each inclusion is a forced partition, with the difference position as marker. The family is contained in this list and must equal it.

The sufficient plan tries every initial set of up to four questions. It uses just the majority reports, allowing either report on a marker. For each first answer class seek a common unread pair safe for all compatible representations. Two ordinary positions of one colour are always safe since their combined sum is fixed. Ask all remaining positions except the selected pair. If any pass is compatible with the final observed values it stays passing under any change in the hidden pair, so the decision is determined. Initial success on the union of all optional groups covers every subgroup.

For any surviving root, required computes the triples subject to the root restriction in either row. Enumerate every possible minimum suffix invariant under permutations in the actual family. For each required triple with at least three minimum positions outside, both root possibilities guarantee the tied pairs are safe. For the other required triples, the first possibility is forced and grants every outside pair, requiring all four possible markers. Test the resulting additional plans.

Run python -B majority.py alongside check_small_slack.py. The expected output gives 933 preliminary families, 516 expanded families, 207,296 patterns, 15,352 surviving order checks, 38 residual patterns, 94 root checks, 88 further plans and zero exceptions. The check uses no capacity cutoff, optimizer or third-party library.
