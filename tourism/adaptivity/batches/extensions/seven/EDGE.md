# The first overlap boundary with both slacks below 2q

Use the seven-position problem of LOWTOTAL.md. Assume

    p>q≥5,    q≤L≤K<2q,    B=L+K=p+q.

The same proof includes q=4 with p≥6. Then D≤4 implies B₂≤5, without a capacity cutoff. This paper proof uses the accompanying STRICT_INTERSECTION.md and edge.py, plus LOWTOTAL.md and its script at the lower end. UPPER.md provides context for the simulation and grouping.

## Lower thresholds

If either threshold is at most 3q orient that row first and write M,N for the two slacks in this order. Use U for this threshold. Put d=M−q, n=N−q, w=p−q=d+n≥1 and δ=3M+3−U≥3d+3. In the notation of LOWTOTAL let βmax be the largest second capacity margin. If negative there is no pass. Otherwise

    βmax≤U−c₄−c₅≤U−2p≤q−2w,
    βmax≤M+3−2n−δ.

Use g=1+min(floor(δ/3),βmax). This truncation changes the original g only when all triples are easy. For z=g−1 we have 4z≤M+3−2n and z≤q−2w. Thus 2z<q−n when q>d+3. Otherwise w≥q−3, so for q≥5 we have z≤6−q≤1 and q−n≥q/2>2. For q=4 the condition w≥2 gives z=0. Therefore N<2(q−g+1), q−g≥1 and N+1≤4(q−g).

If a hard triple exists then g≥d+2 and δ+g≤M+3, giving 4g≤M+6. Hence b=M−g+1 satisfies b≥g and b+1≤q. The extra-report estimate becomes

    x_j+β≤3M+2−δ−c₅−q+g≤M+d+2−n−δ+g≤M+1−w≤M.

Here g≤δ/3+1 and δ≥3d+3. These are all numerical changes needed for LOWTOTAL and its program. We henceforth assume U,V≥3q+1.

## Projections and compulsory replacements

Assume D≤4. By STRICT_INTERSECTION every pass has disjoint witnesses. Let h be the position of capacity q and S the other six. Call a pass canonical if it has witnesses partitioning S, and use such witnesses whenever possible. Otherwise replace h in its witness by the omitted ordinary position m to obtain the projected partition X,Y of S. Type + means h belonged to the first witness, type − to the second.

Set α=c(X)−U and β=c(Y)−V. Then α+β=p, and every projected X belongs to F={X of size three in S with 0≤α≤p}. A low X has α≤K−q, a high X has β≤L−q or equivalently α≥K. The family F is a difference of nested componentwise ideals. Its low members are relatively final, its high members relatively initial. Let P be the tied suffix of S having capacity p. All three sets are invariant under permuting P.

If X is high, m in P outside X and i in X, then Z=X−i+m belongs to F and cannot be low. Otherwise α_Z≤K−q because replacing i by m cannot increase α. We would have y_i=α_X≥K and x_i=c_i−α_X=p−α_Z≥L in the following overlap construction. Fill the two positions X−i in the first row, the two Y−m in the second, and give h,m first values 1,L−1. This has the right totals and two tight witnesses sharing i. Both entries of i strictly exceed both corresponding omitted entries. The other witness members do as well because p>K. Both maximizing triples are therefore unique, contradicting STRICT_INTERSECTION. Reversing the rows gives the other compulsory replacement in edge.py. This argument uses a hypothetical failure of disjointness only to rule out the indicated numerical inequalities.

## Necessary probe

Use the two ordinary colours of the projected partitions in F, simulating canonical completions. Before h is asked, charge the first queried X member u by answering y_u=r=max(0,c_u−U+2q+1). On the first Y member apply the reversed charge s in the first row. Remaining ordinary replies are saturated. Do not start a new charge after h is asked. Write zero for any charge not made. As in UPPER, a state can stop when a colour is exhausted within the first three questions. The fourth index is selected before its answer.

Each charge fits. For r>0,

    α−r≥2p−2q−1,   r≤2q−p+1≤q,   x_u≥q,   β≤2q−p≤q−1.

The reversed statements hold for s>0. If h and two X remain hidden, the fourth question completes Y on a surviving branch. Unless X is high, set f=max(s,L−q+1)≤q and place f−s on the last Y question. Put x_h=L−f+1 in [1,q]. Give X total U−1 with each hidden first entry at least q. This fits since U−x_u−1≥2q and the remaining deficit is α−r+1≥1. The first maximum fails. Moving one unit from h to an X with positive hidden deficit gives a pass. Thus this orientation requires high, and the reversed one requires low.

### Mixed hidden case

Write v=x_h, a=L−v−s, b=K−q+v−r, α₀=α−r, β₀=β−s. The marker reply depends only on the charges known at the time it is asked. If h remains hidden both charges have already been determined on any surviving mixed leaf. In every case a+b=α₀+β₀.

When r+s≥2 choose v as in UPPER within

    max(0,q−K+r)≤v≤min(q,L−s),
    2q−K−s≤2v≤L+r−1.

The first interval is nonempty by r+s≤p and r,s≤q. The doubled cutoffs differ by p−q+r+s−1≥1. The lower is at most q and L−s. The upper is at least twice the lower endpoint of the first interval since K≥q+1 and r≤q. When r+s=1 use v=floor(q/2), except for even q with L=q and r=0 where v=q/2−1. These values satisfy both cutoffs and a,b≥1. When r=s=0 use v=floor(q/2), except for q=L=4 where v=1. Now a,b≥3, a≥v and b≥q−v. The last exception uses K≥6.

The smallest remaining deficits d=max(0,α₀−a), f=max(0,a−α₀) on an unread X and Y produce a pass, since v=L−α₀−s+d−f. Increase both by min(α₀−d,β₀−f)+1 to get

    d′+f′=p−r−s+2−|α₀−b|.

If α₀≤b then d′=α₀+1, and if α₀≥b then f′=β₀+1. For the moment regard these as total deficits to distribute. Let e=max(0,d′+f′−p).

If e>0, there are two ordinary positions of one colour available. When h was asked these are hidden. Otherwise one is hidden and the other is the fourth question, whose answer is still free. Put e units of the repeated colour's deficit at the second position and the balance at the hidden one. For e=2 we have no charges and α₀=b, so d′=b+1 and f′=a+1 are each at least four. For e=1 both totals are at least two, by the bounds on a,b and |α₀−b|≤1. Thus either split leaves the larger share at the hidden position, and the largest first and second deficits across opposite colours sum to at most p. If e=0 use only the hidden positions. In all cases subtracting one from each main hidden deficit gives a pass with unchanged queried entries. The subtracted deficits are nonnegative since d′,f′≥1 and the main shares remain positive.

It remains to check failure before subtraction. All active X first entries dominate all ordinary Y first entries and all active Y second entries dominate the ordinary X second entries, by the split comparison. This also holds for separate charges. For example if r>0 the charged first entry is at least q and s+f′≤β+1≤q, while r+f′≤p because α−r≥1. The other charge is symmetric.

For r+s>0 use the doubled cutoffs. If α₀≤b every first entry in X is at least v since p−b−1≥v and a charged entry is at least q. X maximizes at U−1. If α₀>b then f′≤a and every second entry in Y is at least q−v since p−a≥q−v. Y maximizes at V−1. Without charges, α₀<b gives d′≤b and p−b=a≥v. The case α₀>b gives f′≤a and p−a=b≥q−v. At equality both witnesses fall short. If the repeated colour is X the largest X deficit is at most b−1, so X still maximizes. If it is Y the largest Y deficit is at most a−1, so Y still maximizes. This excludes every mixed hidden leaf.

The known h response can now be skipped. After three ordinary questions a monochromatic residual triple may stop. Otherwise one further ordinary question must leave two X in a high state or two Y in a low state. These are exactly the probes used in edge.py.

## Possible noncanonical states

For type + set v=x_h and f=x(Y). Then v+f>L by failure of the canonical replacement. The true first margin is α−c_m+q, which accommodates q−v. Thus f≤β≤B−c_m−q+v≤v, giving 2v>L. Also α≥p−q≥K−q. Equality with K−q is possible only at c_m=p and L=q. High is impossible because β>L−q. For type − we get 2(q−v)>K, low is impossible and high is impossible since K>q. Thus h, if read, permits at most one noncanonical type.

For type + write A=X−m. Any later ordinary j in Y can replace m in the projected triple while retaining membership in F, since c(A)+q≥U and the complementary capacity cannot decrease. Reversing rows gives the type − test, now excluding high because p−q>L−q. Likewise for type − no complement of a high member can have its first two sorted indices at most those of Y−m. These are all optional-state filters in expand.

## Reports and compatibility

Canonical entries satisfy x_i≥x_j and y_i≤y_j for i in X and j in Y since y(X)+x(Y)≤p. Equalities in both rows can be settled by a fixed index order, swapping the tied ordinary entries between witnesses. Thus the X members come first both in decreasing x order with increasing y as a tie breaker, and in increasing y order with decreasing x as a tie breaker. For type + choose Y first in decreasing y order among S−A, breaking ties in the reverse of the latter order. This is valid because it only improves the second sum. Members of A have second values at most v−f, strictly below the Y values at least p−f. Their first values strictly exceed all Y first entries. Thus X is initial in the increasing y order. Use the symmetric convention for type −.

For any first batch the possible projected X intersections with its ordinary indices are nested. Canonical and same-type cases follow by the common orders. Between opposite types, if i belongs to X only in type + and j only in type −, then x_i≤x_j forces i to be the type + marker, and y_i≤y_j forces it to be the type − marker. This gives x_i+x_j≤L and y_i+y_j≤K, impossible since 2p>B. Nested intersections differ at most by one for the same capacity reason, using y(X)≤K and x(Y)≤L in every projection.

For a difference i write X for the larger state's projected triple, Z the smaller one's, with omitted positions m,n respectively. Use h as the omitted position in a canonical state.

* If X is low and i≠m, then y_i≤K−q and x_i≤L, forcing c_i=p. When also i≠n we have β_Z≥x_i=L so Z is low. In reverse, a high Z is canonical and forces c_i=p, and if i≠m then X is high.
* When h was read and c_i>p, in the type + regime the smaller state must have type +. Otherwise x_i≤L−v and y_i≤K−q+v give a contradiction. Reverse the argument for type −.
* If i is neither marker then c_i≤α_X+β_Z, giving c(Z)−c(X−i)≤p. When Z avoids P, its first two sorted indices therefore cannot be at most those of X−i. Apply the reversed test as well.

Inside either true witness a pair is safe. In canonical low states any pair outside X is safe since y(X)+q≤K. Use the reverse for canonical high. For a single projected intersection take all its states. For two intersections take the endpoints of every compatible pair. A pair safe throughout the resulting group can be left unread, as in UPPER.

## Replay

Run python -B edge.py using the included majority.py and check_small_slack.py. These two helpers are unchanged from UPPER. The finite check covers every tied suffix preserving the componentwise families, applies the compulsory substitutions and tests first batches of at most four positions.
The completed run gave 1,376 families, 933 preliminary survivors, 23,630 orientations, 1,738 plans and zero exceptions.
