# One-unit smallest capacity, both slacks at least three

Assume q=1, p=L+K−1, L,K≥3. Then D≤4 implies B₂≤5, with no capacity cutoff. Use EDGE.md for the notation and grouping of canonical states, and LARGE.md for the forced-query technique. The check unit_bound.py is independent apart from the unchanged majority.py and check_small_slack.py helpers. Positions are numbered 0 through 6, with h=6.

## Canonical probe

There are no disjoint noncanonical passes. The argument of EDGE for such a pass would require 2v>L or 2(1−v)>K. Every canonical projected triple is either low (α≤K−1) or high (α≥K). Simulate saturated ordinary replies and v=0. With h and two X hidden and the state not high, put L first units on the last Y question. Set x_h=1. Put α+1≤K deficits on the two hidden X entries, each at most p−L=K−1, ensuring every X first entry is at least L. X maximizes at U−1. Transfer one first unit from h to a hidden X with positive deficit to pass. Reverse the argument for hidden Y, using the reversed h value since h has not been queried.

For mixed leaves a=L≥3, b=K−1≥2. Use EDGE with the small-leaf refinement of SMALL.md. Its extra charge on the third ordinary question is allowed when the three remaining ordinary capacities are p, h is still unasked, and α=b, β=a with min(a,b)=2. This is one unit on the third position in its own colour. Keep v=0. The charged first entry in X is at least p−1≥β+1, or the reverse in Y, and both remaining margins are positive. The charged doubled cutoffs 2−K−s≤0≤L+r−1 hold. In the hidden same-colour construction the charged entry is still at least max(L,K), and the last Y reply becomes L−s with remaining hidden deficit α−r+1. The reversed version holds as well. This gives the usual canonical probe including its restriction on possible roots.

## Strict passes

A nondisjoint pass has the tight form in STRICT_INTERSECTION, with omissions m of capacity p and h of capacity one. Here v is zero or one. Write A,C for the two exclusive positions of each witness and k for the shared position. At v=0 we have

    x_m=L,    y_m=K−1,    x_k≥L+1,    y_k≥K.

Every depth-four tree must ask exactly A∪{k,m} on this pass. The transfers in LARGE apply directly since p≥L+2, y_k≥K≥3 and y_m+1=K≤y_k. Specifically either member of A can transfer a first unit to C,m,h or receive a second unit from k. A member of C can receive a first unit from k or m. A first unit from k to h rules out the last triple k,m,h. Thus only C∪{h} may be hidden. At v=1 reverse the rows to get forced queries C∪{k,m}.

As in LARGE, two forced query sets cannot differ when the passes agree on their intersection. For v=0 this implies c_k>c_j for every j in C. Indeed if c_j≥c_k, use j as the new shared position, with the same first entry, putting k wholly in the second row. Both totals and tight witnesses are preserved and both query sets agree on A,m. Also c_j>p for every j in C, by swapping j and m if equal.

In fact m is the unique ordinary minimum. Suppose i in A has capacity p. We must have y_k=K, since at a larger value the same witnesses would also be strict with v=1, contradicting the reversed conclusion c_i>p. Exchange i with any j in C, decreasing x_k by c_j−p and increasing y_k equally. The new x_k is at least L since c_k>c_j, and the new y_k exceeds K. This gives a strict v=1 pass. The new x_k must be exactly L, since a larger value also gives a v=0 strict pass with i in the new C. In particular the two choices of j give identical k answers. Their v=1 forced query sets differ but agree on k,m,i. This contradiction proves uniqueness. Reverse for v=1. Thus whenever any strict pass exists, m=5.

## Two possible forms

If all strict passes have k=0, call this the center case. Otherwise orient so a strict v=0 pass has k≠0. Then 0 belongs to A since c_k strictly exceeds both C capacities. The same witnesses cannot be strict with v=1, since that would require c_k>c₀. Hence y_k=K. Put X=A∪{k}.

For i in A and j in C, equality c_i=c_j is impossible by interchanging them. If c_j>c_i, replace i by j in A, decreasing x_k by c_j−c_i and increasing y_k equally. The new x_k is at least L since c_k>c_j and c_i≥p. Thus v=1 gives a strict pass, with 0 still in the first exclusive pair. This is impossible since c_k≤c₀. Therefore X is the unique largest ordinary triple T={0,1,2}. Its margin is K. All other ordinary triples are strictly below K, including those outside F. No v=1 strict pass is possible since such a pass needs margin at least K+1 on its first witness. All v=0 strict passes use T. Call this the top case.

## Finite necessary conditions

Let H be all ordinary triples with α≥K, including those above the upper limit of F. Then H, H∪F and H−F are componentwise ideals, and H∩F is the high subfamily. The ordinary positions of capacity p+1 form a suffix W of {0,...,4}, possibly empty. All families are invariant under permuting W. Replacing a W position in a high triple by m stays in F, and replacing m in a low triple by any W position stays in F when these swaps are defined.

For X in H avoiding m and k in X with c_k≥p+2 write Z=X−k+m. Record a crossing if Z is outside H. Then

    y_k=α_X≥K,    x_k=p−α_Z≥L.

They sum to c_k≥L+K+1. Filling A=X−k and C=S−X−m in their own rows and using the reported h,m values gives a strict pass at v=0 if x_k>L and at v=1 if y_k>K. At least one holds. Conversely every strict pass is recorded. In particular X outside F forces the v=1 pass, and Z outside F forces the v=0 pass. The probe root must belong to each applicable forced query set. The script allows a root k or m, a root in A only when X is high in F, and a root in C only when Z is low in F. It uses this necessary condition even if both orientations are possible. In the center case all crossings have k=0. In the top case all have X=T and the only high member is T.

## Sufficient plans

With no strict pass use only canonical grouping from EDGE, testing every possible tied suffix. With strict passes m is the unique minimum.

In the center case the first batch includes 0 and m and has size at most three. These answers distinguish a strict pass from every canonical pass. For example at v=0, k must be in the canonical first triple because x_k>L. Its second entry consumes at least K, so h must have first entry one and m cannot be in that triple since y_m>0. But then x_m=L already exceeds the available first budget L−1 on the second triple. Reverse for v=1. The reply at m distinguishes the two orientations. Within an orientation the k answer determines A,C since distinct forced query sets with identical k,m replies are impossible. The extra first question can touch at most one of A,C, so leave the other pair unread.

In the top case add all three possible k in T as v=0 states with projected triple T. Safe pairs are those in T−k, those in C∪{h}={3,4,6}, and {m,h}. The latter preserves both tight witnesses. If h has been read only v=0 states can coexist with these. For a shared report the top state intersection is contained in the canonical intersection since each T first entry exceeds L. The only possible extra canonical member is m since C positions have second entries above K. This justifies the two extra compatibility tests. The rest of the canonical grouping is the same as EDGE.

## Replay

Run python -B unit_bound.py. The completed run accepted 7,684 oriented canonical families including the empty family, 8,110 canonical plans over tied suffixes, 16 center families and 10 top families, with zero exceptions.
