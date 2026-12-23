# Strict intersections at B=p+q

Assume p>q≥3, q≤L≤K and L+K=p+q. Call a pass disjoint if it admits two disjoint witnessing triples. We prove the following without a capacity cutoff.

* If K<2q, every pass of a function with D≤4 is disjoint.
* Without the restriction K<2q, any nondisjoint pass of a function with D≤4 must have x_h=0 and y_k=K−q+1 with K≥2q, or x_h=q and x_k=L−q+1 with L≥2q. Here h is the unique position of capacity q and k is the common witness position.

## Form of the intersection

On a nondisjoint pass the witnesses omit exactly two positions, h and one m of capacity p. The entire outside budget is used by those two positions. The witnesses therefore share a single position k, while their two first-only members A are full in the first row and their two second-only members C full in the second. With v=x_h,

    x_m=L−v,   y_m=K−q+v,   y_h=q−v.

The witnesses are tight. We must have x_k>max(x_m,x_h) and y_k>max(y_m,y_h), since otherwise replacing k in one witness gives disjoint witnesses. These strict inequalities imply c_k≥p+2. All integral v between 0 and q are feasible on the same witnesses with all other answers fixed, although the strict inequalities need not persist.

## An interior strict pass forces five questions

Suppose we can choose v satisfying both strict inequalities and

    1≤v≤q−1,   2≤x_m≤p−2.

Then each of x_m,y_m,x_h,y_h is positive and at most p−2. Every witnessing first member strictly exceeds all first outsiders, and likewise in the second row. A transfer of one first unit from a witnessing first member to an outsider whose first value is smaller by at least two therefore reduces the first maximum by one. The symmetric move applies to the second row.

Each member of A forms such a first transfer pair with any member of C or either omission. With k instead, move one second unit from k to that member of A. This is possible since k has at least two second units. Each member of C has the symmetric property. Consequently any hidden triple meeting A or C contains a pair supporting a failing move. The only remaining triple is {k,m,h}. Since c_k−q≥3 and both differences x_k−x_h,y_k−y_h are positive, at least one is at least two. Transfer that row's unit from k to h. This also fails. Every set of three unread positions thus permits a failure matching the answers of the pass. No depth-four tree exists.

## Moving to the interior

Here K≥q+1. The interior interval for v is precisely [1,min(q−1,L−2)]. When L>q it is [1,q−1]. A strict point v=0 can be moved to 1 unless y_k=K−q+1. In that exceptional case strictness y_k>q implies K≥2q. Indeed the only growing entries are x_h, which becomes 1<x_k, and y_m, which becomes K−q+1. From v=q move to q−1 by row exchange unless x_k=L−q+1, which forces L≥2q.

When L=q the upper endpoint is instead q−2. For v=q−1 or q move directly to q−2. The two growing entries are x_m and y_h, both becoming 2. Originally x_k>v≥q−1 and y_k≥p, so both comparisons remain strict. This exhausts the possible failures of the interior test.
