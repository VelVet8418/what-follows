# One-unit slack and one-unit minimum at the overlap boundary

Assume L=q=1, K=p≥3 and B=p+1. Then D≤4 implies B₂≤5 without a capacity cutoff. Use the notation of EDGE.md with zero-based indices, ordinary positions S={0,...,5}, h=6 and P the ordinary suffix of capacity p. In this document high means α=p, low means 0≤α≤p−1 and near means α=p−1. The script uses h as the name of the high family locally.

## A necessary ordinary simulation

For each ordinary triple X put α=c(X)−U, and let F comprise the triples with 0≤α≤p. Set Y=S−X. The complementary margin is p−α. Simulate the two colours X,Y with saturated answers, except x_h=1 and a charge on the second queried X member. At that question write A for the two queried X members and answer with second entry

    r=max(0,c(A)+2−U).

We have r≤max(0,α−p+2)≤2, so the charged first entry is positive. Unread X members can always take the remaining deficits as follows.

A mixed hidden leaf cannot occur. If h has not been queried, prescribe x_h=1 freely. Use the fourth question, if ordinary, as an available position whose answer is still free. With one X available the two previously observed X members have charge r and the final X first entry at a pass is U−c(A)+r≥2. With at least two X available no charge has been made. Distribute α deficits over the available X members, reserving one additional unit of deficit capacity at a hidden X member, with every resulting first entry still at least one after the extra deficit. This is possible since 2(p−1)≥p+1. Set all Y first entries zero. This gives a pass at first sum U on X. Move one first unit from the indicated hidden X to a hidden Y. The first maximum is now U−1 since both outside units are ones. No answer changes.

When h and two X are hidden on a live branch the fourth question completes Y. If X is low, put one first unit on that last Y question and set x_h=1. The two hidden X positions can carry α+1 deficits while both retain at least one first unit. The same first failure results. Move a unit from h to a deficient X to pass, using the second margin p−α≥1. We impose no extra condition on two hidden Y.

Consequently probes(f,f,high) is necessary, using the monochromatic stop after three ordinary questions from EDGE. The routine roots keeps the possible initial queries and allows an initial h only when the three-ordinary-question version works.

There is also a necessary test at root i for answer x_i=1. Simulate just low X avoiding i with the other six positions coloured X and its complement, now including h in the complement if present. All complement replies are zero. Use the same charge on the second X. A mixed hidden triple permits the previous one-unit move, now with i supplying the fixed outside one. Both before and after the move the total is correct. The pass has x(Y)≤1 as required, and after the move even if the new recipient is h the first maximum still fails. Thus the remaining three questions must leave a monochromatic triple. This is regular in the script.

## Strict intersections and forced questions

As in STRICT_INTERSECTION, at a pass without disjoint witnesses the two tight triples share k. Their exclusive pairs A and C are full in their own rows. The two omissions are h and m in P. For X=A∪{k} and Y=S−X we have

    y_k=α_X≥p,    x_k≥2,    x_h+x_m=1.

Indeed the larger omitted first entry is one and the larger omitted second entry at least p−1. Conversely any such X,k with W=P∩Y nonempty gives a strict pass for each m in W by taking x_m=1, x_h=0, filling C=Y−m in the second row and assigning the displayed k values. This is exactly a crossing in the program. For Z=X−k+m the test x_k≥2 means α_Z≤p−2.

On each of these passes with x_m=1 the tree must query all three X positions. A hidden member of A can send a first unit to any outside position, including m since p≥3. With k it can instead receive a second unit from k. Each such move lowers a tight maximum by one. A hidden k can send a first unit to C or h. This rules out every hidden triple meeting X. In addition a hidden m can send its first unit to any hidden member of Y−W. The latter loses a second unit and still has at least p, while y_m becomes p, so the second maximum drops by one.

If |W|=1 the fourth position is therefore m. If |W|=2 the fourth is the sole member of Y−W. Indeed only one question outside X is available. Its index must be the same for both possible choices of m before any outside answer is known. A choice in W fails when the other member carries the one, and h also fails. Denote the forced set of four by Q in these cases.

If |W|≥2 then X cannot contain any member of P. For |W|=2, swap a tied X member with a tied Y member other than m. The forced sets differ but the two passes agree on their intersection. For |W|=3 fix m, vary the positions of the tied X members among P−{m} and keep every other value fixed. The tree must query all of X. Within P−{m} there are exactly two zero positions. Answer zero on the first two such questions, assigning the other positions to X. This requires two questions outside X, an impossibility. The argument also works if fewer such positions are queried, since some required X member could then be left unread.

For |W|=1, k strictly exceeds all Y capacities. Otherwise exchange k with a larger or equal member of Y−W, keeping the same first entry at the new common position. The new strict pass has a different Q and agrees on A,m. Also two different X with the same k,m and identical margin cannot both give such crossings, by the same forced-set contradiction. The script uses this last condition on high X, all of margin p.

Each possible root must belong to all forced Q. In the x_i=1 root test, if W={i} the second question must also be in Q. Finally joint combines the ordinary simulation with forced sets. Until a crossing path has been distinguished from simulated saturated answers, its next question must be in Q. The routine discards that constraint once k is read, the sole m in W is read, the colours differ, or a second X member is read, allowing for a possible charge. In the two-member W case neither member can be queried because both are outside Q. A monochromatic residual state may be discarded after three ordinary questions. All these are necessary relaxations, so the tests may retain extra instances.

## Enumeration and pass records

Write H for the triples of margin at least p, including those above F. Then H, H−F and H∪F are componentwise ideals. The near family is relatively initial in the low family. Equal-margin comparable triples force equality of all intervening capacities in corresponding sorted positions. These forced adjacent ties are checked by linked and tieok, including invariance under permuting P.

Report at each ordinary position whether its first entry is zero, one, or at least two. In the last case distinguish a special entry when its second value is at least p. The two bit masks in add encode these four possibilities. At h use zero and one. In all records a pair of zero entries is safe.

* For a canonical pass x(Y)+x_h≤1. The usual pairs in X and Y are safe, with every outside-X pair safe in a low state and every outside-Y pair safe in a high state. If all outside X are zero, an additional pair comprising h and any X member is safe since X starts at U+1. Except in near and high states all X entries are at least two. In a near state a first entry one within X must be at a tied member k, using the entire deficit. Then k,h is safe since lowering k to zero permits h to replace it, with Y unchanged.
* In a high canonical state x(Y)=0. At most one X member k can have first entry below two, since 2(p−1)>p. A zero requires c_k=p and x_h=1. A one requires c_k≤p+1. If c_k=p+1, replacing it by any tied outside position produces a near triple, and x_h=1. At a special entry y_k=p necessarily, all other X deficits vanish and x_h=1. A pair of h and any tied Y member is then safe, since that member can be replaced in the second witness by k if it loses one unit.
* For a disjoint pass without canonical witnesses, h must lie in the first witness. Indeed with h in the second the omitted position can replace it unless its second entry is zero, impossible since its first entry is at most one. With h in the first, replacement failure forces x_h=1, x_m=0. The total outside budget beyond the omitted capacity is at most one. Unless Y carries one first unit, h can be replaced using the first threshold slack or the first row would have an extra unused unit outside its witness. More explicitly, when x(Y)=0 the true witness has first sum U+1 so replacement works. Thus x(Y)=1, c_m=p, and the two other first members A are full. Z=A∪{m} is near. The unique first unit on Y lies at j with c_j>p+1, since otherwise swapping h for j and j for m works. Thus A∪{j} lies above F. Use the true witness pairs and the pair h,m, which preserves a pass by switching to Z.
* A strict pass has one special k. The safe pairs include pairs within A, within Y−W, and within W∪{h}. The last assertion holds since the outside one can be moved between tied omissions and h, keeping the tight overlapping witnesses with a suitable omission.

When a special entry is read, separate y_k=p from larger values. For a larger value and |P|=1 the k answer determines X by the forced-set argument. For |P|=2 and |W|=1 it determines the other nonminimum member i of X among such states. Indeed permute the tied positions to use the same m and apply the same argument. A state with |W|=2 can have the same answer as this state only when its other two X members a,b satisfy c_a+c_b=c_i+p. Hence i is strictly larger than both, and is the first nonminimum index other than k, absent from this second X. The code includes the two-member-W records in a common group 99 as well as in the indicated shared group when possible. Larger tied sets need no further separation. For each first batch the routine intersects all safe-pair masks in each report group.

## Two remaining patterns

The finite check leaves precisely two patterns for a direct plan. In each there are no strict crossings. Write G={1,2,3}. The low triples are i45 for i in G, all near. The high triples are 045 and, only when P={5}, every ij5 for distinct i,j in G. Otherwise P={4,5}. In both patterns the capacities in G are equal and at least p+2. For P={5}, compare high ij5 with near i45 to get c_j=c₄+1. For P={4,5}, replacing a tied member in a near triple by another G member gives a triple above F, so the gap exceeds one.

Ask G and 4 first. Count members of G with first entry at least two. Zero forces the high triple 045, so leave 0 and 5 unread. Two force a high ij5, so leave 5 and h. One identifies i of a low or disjoint noncanonical state. If position 4 has value zero the state is noncanonical with omitted 4, so 5,h are safe. If 4 and i are both full, leave 5,h again. In a low state the full pair already contributes U−1, and the remaining first total is two. At least one of 5,h stays positive after any redistribution on that pair, and Y is unchanged. In a noncanonical state the same pair is h with the omitted member. Otherwise the state is low canonical, so leave 0,h. This proves the direct plan in both patterns.

## Replay

Run python -B one_slack.py with majority.py and check_small_slack.py unchanged. The run gave 10,067 input families with tied suffix, 365 retained cases, two direct patterns and zero exceptions.
