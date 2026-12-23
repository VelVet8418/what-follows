# First entries below the detection threshold

Seven positive integer capacities are sorted in decreasing order, with p and q the last two. Write h for the final index. A row of integers x has prescribed total R and 0≤x_i≤c_i. The complementary row y=c−x has total R'. A pass requires the three largest entries of each row to sum to at least U and V respectively. A query reveals one x_i. D and B₂ are the optimal deterministic worst-case numbers of queries with fully adaptive choices and with at most two batches.

Put L=R−U and K=R'−V and exchange the rows to have L≤K. We prove D≤4 implies B₂≤5 under the unbounded hypotheses

    B=L+K=p+E,   0≤E<q,   t=q−E,   1≤L<q,
    t≥2,   p+t≥2L+3.

This is a paper proof with a finite Python verification. No capacity cutoff is used. The case E=0 is included. In this case w≥0 forces c_m≤p, so the exceptional inequality c_m−p>L never arises.

## Partitions and first-batch observations

Two witnessing triples cannot meet since B<p+q. Denote them X,Y and the remaining index m. Put α=c(X)−U, β=c(Y)−V and w=α+β=B−c_m. A partition is feasible exactly for α,β≥0. Indeed x_m=L, y(X)=α, x(Y)=0 realizes it with the entire deficit on any one X, because every i other than m satisfies c_i−w≥p+q−B=t.

In general d=y(X)≤α and f=x(Y)≤β satisfy x_m=L−α+d−f. No first value outside X exceeds L. Report whether x_i>L. At most one X position is missed, since any two X entries together total at least c_i+c_j+c_m−B≥p+t≥2L+3. If i is missed, write A=X minus i. Then c(A)+L≥U, so c(A)+c_j≥U for every j outside A. Replacing i by m in X is feasible. Furthermore every j in Y with index larger than both i,m has c_j≤min(c_i,c_m). Either i or m can replace j in Y and still attain the capacity threshold. Hence both states (A union {j},i) and (A union {j},m) are feasible. This gives the additional order test in plan. Every pair within A or within Y is safe for the original representation.

## Outside safety

For J the complement of X put z_j=c_j−K−1+α. A marker j works for this X precisely if x_j≥z_j+1−α+d. Eligibility is z_j<L. Call X loose if min z<0 or sum z<L. Then every pair in J is safe. In the first case a marker always exists. In the second case the upper bounds for having none total less than x(J)=L−α+d, since their sum starts below L at d=α and falls by four per unit decrease of d.

Looseness is preserved on increasing the sorted indices of X. The sum condition simplifies to 3α<4(K+1)−R'. The minimum condition is c(F(X))≤U+K, where F adjoins a smallest remaining capacity. Increasing the sorted indices cannot increase this augmented sum, since in a single replacement the displaced index is available to replace the added minimum if necessary. With fewer than four eligible markers, looseness requires the minimum condition and thus transfers even under the weaker assumption F(X)≤F(Z) in componentwise index order.

## Simulated probes

Use only partitions with m=h or h in X for the necessary sequential test. This relaxes the test. The first-batch plans and the first-question argument below keep every partition. Every Y in the reduced simulation has capacities at least p. Every X has capacities at least n, where n=p if m=h and n=q otherwise. Thus n+p−B≥t≥2.

Pad to four distinct questions. Give full X and zero Y replies, and on questioning m reveal its identity and reply v=x_m. Choose an integer v in [max(0,L−w),L] satisfying

    L+c_m−p ≤ 2v ≤ n−K+c_m−1.

Indeed the cutoffs differ by n+p−B−1≥1. If c_m−p>L choose v=L instead, and retain only the upper inequality. In that case w=B−c_m<E−L, so n−K+c_m−1=n+L−w−1≥2L. Otherwise the lower cutoff is at most 2L, and the upper one is at least 2(L−w) since n>L. The upper cutoff is positive since c_m+n−B≥t. Set a=L−v and b=w−a.

Drop a state once either ordinary colour is exhausted in the first three questions. Otherwise d=max(0,α−a) and f=max(0,a−α) fit on unread members and give the prescribed replies. The fourth question is selected before its answer.

If i in X and j in Y remain hidden, place d,f there and then increase both by min(α−d,β−f)+1 to get a failing row. Indeed d'+f'≤w+2≤n, since c_m+n−B≥t, so the transfer fits and x_i≥x_j and y_j≥y_i afterwards. When α≤b we have d'=α+1 and x_i≥n−b−1≥v by the upper cutoff. The original X is maximizing but falls short. When α>b we have f'=β+1≤a and y_j≥p−a≥c_m−v by the lower cutoff. Now Y is maximizing but fails. The latter case cannot occur when the lower cutoff was dropped, since v=L gives b=w.

If m and two X positions i,j are hidden, use x_m=L and put α on i to pass. Instead put x_m=L+1 and distribute α+1 over i,j in the second row leaving both first entries at least L+1. This fits since c_i,c_j≥L+1 and c_i+c_j−α≥p+t≥2L+3. The first maximum drops to U−1.

If m and two Y remain hidden with X nonloose, the fourth question completes X. Put α on that last X position i. Concentrate the L outside units on any hidden j. This passes for j=m. If j is ineligible then j belongs to Y and c_j>c_m+β. Since c_j>w we have c_j−max(α,c_m)>β. The two full X positions exceed L and are compulsory. The first witness must use either i or j as its third positive entry. It cannot use i because then X has no marker. If it uses j, the second witness must draw from i,m and the two Y positions other than j. These latter positions both exceed α since their capacities exceed w. Thus the best second sum there is c(Y)−c_j+max(α,c_m)<V, again impossible. Every hidden j must be eligible.

## First question

For a nonloose X containing the root with at least two eligible markers, distribute d=α so every X first entry exceeds L and one nonroot entry is at least L+2. This fits because the larger nonroot capacity is at least p≥L+2 and c(X)−α≥3p+q−B=2p+t≥3L+4.

Let k be the first outside question on these replies. If the other three outside z values are not all zero, their minimum u is below L and their sum H≥u+1. Choose 0≤s≤z_k with u+1≤L−s≤H, possible because sum z≥L. Answer s at k. Putting L−s at a minimizing position passes. If the tree asks all X, distributing L−s within the three z bounds instead fails since X is forced. If two X are hidden the one at least L+2 can donate one unit to the hidden outside position. If only one X is hidden, two outside positions are hidden and at least one has at most L−1 first units because their total is at most L. That position can receive one unit from the hidden X. Both moves reduce the first maximum to U−1.

Thus at least three z values must vanish. These positions form part of a tied block of capacities at the minimum of J. Two tied outside positions with z=0 are safe since either is automatic at d<α and at d=α their sum tells whether either is positive. All such exceptions at a common root have the same tied capacity. Otherwise the three smaller tied positions would all belong to the other X, leaving no room for the root.

## Count and replay

Run python -B spread.py in this directory using Python 3.12. The local imports only need the standard library. The six-position preliminary probe restricts to m=h, permits h hidden with two Y and forbids h hidden with two X. If h is asked, the three remaining ordinary questions must leave a monochromatic triple, so allowing a fourth ordinary question is a relaxation. A third equal-colour ordinary question can already be accepted because the remaining ordinary positions then all have the opposite colour.

On the six indices excluding h the possible X form the difference of nested componentwise ideals, since U≤c(X)≤U+B−q. For any other marker replace h in its witness by the marker to get a state on the six indices. Conversely a pair A in that witness admits replacement of a third member by h exactly when c(A)+q reaches the threshold, independently of that third member. If replacement succeeds, adjoining any smaller-capacity third member to A also gives a state on the six indices whenever the original complement can be improved by exchanging them. This is the movable test in majority.py. Enumerating subsets of optional groups in both orientations includes every legal pattern.

The order filters in spread.py impose first-witness monotonicity on triples and second-witness monotonicity on complements of four-sets. Then enumerate loose subsets, surviving first questions and contiguous tied blocks consistent with permutation symmetry. For each first batch of up to four positions, intersect the safe pairs over compatible reports. A common unread pair permits asking everything else in batch two. Any passing completion then forces every completion to pass. Safety of a plan for a superset of patterns implies safety for every subset.

Expected counts are 1,376 nonempty families, 479 preliminary families, 104 expanded families, 9,568 patterns, 3,470 residual patterns, 364 order-compatible patterns, 3,522 loose choices, 32 tie checks and zero exceptions.
