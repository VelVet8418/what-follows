# Large thresholds on both rows

For seven positive integer capacities in decreasing order write p,q for the last two. Let h be the final index and S the other six. Use the notation of LOWTOTAL.md. We prove D≤4 implies B₂≤5 in the range

    2≤q≤L≤K,    B=L+K<p+q,    p≥q+2,    U,V≥3q+1.

This paper proof uses a finite Python check with no capacity cutoff. The lower-end extension below and LOWTOTAL cover the same range when one threshold is smaller. The last section explains why reversing the two rows in that argument is allowed.

## Ordinary projections

Put t=p+q−B≥1 and W=B−q=p−t. Witnessing triples are disjoint since two omitted positions have capacity at least p+q>B. Call a pass canonical if there are witnesses X,Y partitioning S. For any pass choose such witnesses whenever possible. Otherwise choose maximizing triples, breaking ties by a fixed index rule on each row. Let m be the omitted ordinary position. Replacing h in its triple by m gives a partition of S meeting both **capacity** thresholds. Denote the projected first triple by X and its complement in S by Y even when the actual witnesses differ.

The possible projected X form a subset of

    F={X⊂S of size three with 0≤α=c(X)−U≤W}.

Write β=c(Y)−V=W−α. F is a difference of nested ideals in componentwise index order. A low X has α≤K−q, a high X has β≤L−q, equivalently α≥K. The low family is relatively final in F, the high family relatively initial. These families are disjoint. If F is empty the predicate is constant.

A noncanonical state of type + has h in the true first triple, so X includes m. With v=x_h and f=x(Y), failure of the canonical replacement implies v+f>L. As c_m≥p we have α≥p−q>K−q. Also β≥f>L−q, so X is neither low nor high. The true first margin is α−c_m+q and y_h=q−v fits in it. Thus f≤β≤B−c_m−q+v≤v−t and 2v>L+t. Type − reverses rows, with 2(q−v)>K+t. The intervals are disjoint. If h is observed we can therefore work with canonical states and at most one noncanonical type.

For type + put A=X minus m. Since c(A)+q≥U, replacing m in X by any later ordinary j in Y gives a member of F that is not low. Indeed its first margin is at least p−q, and its complement has not lost capacity. Also no low triple can have its first two sorted indices componentwise at most those of A. Type − gives the reversed tests. These are the optional states retained in expand.

## Necessary adaptive probe

Simulate the tree on the canonical capacity partitions in F, giving the ordinary colours as additional information. A state may be dropped once either colour has been exhausted in the first three questions. Otherwise each colour has an unread position to take the remaining deficits below. Pad to four distinct questions.

Before h is asked, charge the first queried member u of X by answering

    y_u=r=max(0,c_u−U+2q+1).

On the first queried Y member apply the symmetric charge s in the first row. Other ordinary replies have zero deficit. No new charge starts after h has been asked. Each response depends only on the known colours and indices. Use zero for any charge not yet made. We have r≤α since the other two capacities sum to at least 2p. If r>0 then

    α−r≥2p−2q−1,    r≤W−2p+2q+1≤q,    x_u≥q.

The same bounds hold with the rows exchanged. When a charged state has a mixed hidden triple, the first three replies already fix the charges, since h has been seen or both ordinary colours were queried.

### Mixed hidden triples

Use a common marker reply v=x_h, even for purposes of constructing a pair of completions when h is hidden. Choose it in

    max(0,q−K+r)≤v≤min(q,L−s),
    L+q−p−s≤2v≤p−K+q+r−1.

The first interval is nonempty by r+s≤W and L,K≥q. The doubled cutoffs are separated by 2p−B+r+s−1≥1. The lower is at most both q and L−s, the upper at least q+r and thus at least twice max(0,q−K+r). This proves existence. Put a=L−v−s and b=K−q+v−r. With α₀=α−r and β₀=β−s we have a+b=α₀+β₀.

On hidden i in X and j in Y put respective second and first deficits d=max(0,α₀−a), f=max(0,a−α₀). This gives a pass with the prescribed total as v=L−α₀−s+d−f. Increase both by min(α₀−d,β₀−f)+1. The new deficits satisfy d′≤α₀+1, f′≤β₀+1 and d′+f′≤W−r−s+2, with a saving of one if α₀≠b.

First suppose d′+f′≤p. If α₀≤b then d′=α₀+1 and x_i≥p−b−1≥v, while x_i≥f′. A charged u also dominates f′ since s+f′≤β+1≤q when r>0, using α≥2p−2q. It dominates v as well. Thus X maximizes and has sum U−1. If α₀>b then f′=β₀+1≤a and y_j≥p−a≥q−v, with y_j≥d′. The symmetric comparison for a charged Y member holds because s>0 implies α+1≤q. In both cases any separate opposite charge is also dominated since d′+s and f′+r are at most W+1≤p.

The remaining possibility is t=1, r=s=0, α=b. Choose v=floor(q/2) in this uncharged endpoint, which is interior and satisfies the cutoffs since L+q−p=2q−K−1≤q−1 and p−K+q−1=L≥q. If h was asked, one ordinary colour repeats among the hidden three. Now a,b≥1, d′=b+1, f′=a+1 and p=a+b+1. With two X split d′ as b and 1 on them. Every X first entry is at least a+1≥v. With two Y split f′ as a and 1, so each X first entry is at least a≥v and dominates all outside entries. Thus X still fails.

If h was not asked, simply increase v by one for this state. With the changed a,b we have α<b and d′=α+1, so x_i≥p−α−1=L−floor(q/2). This dominates the increased v unless L=q is even. In that last case decrease v by one instead. Then α>b and f′ equals the old a plus one. Since p≥q+2, y_j≥p−q/2−1≥q/2+1, the new second marker value. The mixed pair fits in both alternatives by the unequal-margin saving. The marker was hidden, so no observed answer changes.

### Hidden h and two members of X

In a surviving state the fourth question completes Y, and the only observed X member u has already been asked. If β>L−q take f=max(s,L−q+1). Put the balance f−s at the last Y question. Set v=L−f+1 in [1,q]. Make X sum to U−1, leaving both hidden X entries at least q. This fits since U−x_u−1≥2q by the charge rule, and the required deficit on the two is α−r+1≥1. If f≤q, X maximizes and fails. If f>q then f=L−q+1, α≤K−1, and each X first entry is at least p−α−1≥p−K≥f. Thus X still maximizes. Move one first unit from h to a hidden X having positive deficit. This passes without changing answers. The surviving orientation therefore requires X high. Hidden h with two members of Y symmetrically requires X low.

Skipping the known h reply gives the six-position recursion probes. If h was read, the three ordinary questions must leave a monochromatic triple. Otherwise at most four ordinary questions may be used, with the two indicated orientations. A prefix of three equal ordinary colours may always stop. For a root h require the shorter three-question test. When h is skipped later the four-question recursion can only be more permissive.

## Two-batch plans

Pairs inside either true witness are safe. For canonical low X, any pair outside X is safe, because y(X)≤α and y_h≤q, also after redistributing a fixed outside pair sum. Reverse this for high X.

Group states for any first batch by their projected intersections with the queried ordinary indices. Among states having identical actual replies these intersections are nested. Indeed canonical states strictly separate X from Y in both orders, since y(X)+x(Y)≤W<p. Type + has X first in increasing y order, and type − has X first in decreasing x order, including the fixed tie convention. Within each type this gives nesting, and either order works for canonical states. For opposite types suppose i lies on the X side only in type + and j only in type −. In type + a true X member must strictly exceed every true Y member in first value, as equality would allow overlapping witnesses. But type − gives x_i≤x_j. Hence i must be the type + marker. The analogous second-entry comparison forces i to be the type − marker too. Thus x_i+x_j≤L in type + and y_i+y_j≤K in type −, contradicting c_i+c_j>B. This also shows why no common ordering between the two types is needed.

The nested intersections differ by at most one element since y(X)≤K and x(Y)≤L hold for every projection. For a difference i let X be the larger state's first triple and Z the smaller one's. X cannot be low and Z cannot be high, by c_i≥p>W. If i is neither marker then c_i≤α_X+β_Z, giving c(Z)−c(X minus i)≤W. Thus the first two sorted indices of Z cannot be componentwise at most those of X minus i.

When h is read and type + allowed, the smaller state must actually have type +. Otherwise x_i≤L−v there, whereas y_i≤K−q+v in the larger state, impossible. For type − the larger state must have that type. These filters give comp. For a single intersection test all its states. For two intersections retain the endpoints of every compatible pair. This contains every state in a real answer group. Intersect their safe pairs and leave a common pair unread, querying all other positions in batch two.

## First question refinement

For an optional type − state let A=X be the ordinary first witness and J its complement in the seven positions. The reversed case applies to type +. Suppose the actual first question lies in A, and replacing a nonroot i in A by a later j in S outside A gives a low triple A′. Require i not to be the earliest index in A. Since A is not low, c_i>c_j≥p. Also A′ retains a capacity at least c_i, so

    U≥3p+1−(K−q)≥3L+4.

We prove all pairs in J safe. Put α=c(A)−U and z_j=c_j−K−1+α for j in J. Write d=y(A)≤α. A marker j works for this A exactly when x_j≥z_j+1−α+d. We have 0≤z_h≤q−2 by K−q<α<K. The other z values are at least p−q. Besides h the actual ordinary marker has z<L by feasibility. If sum z<L, absence of a marker would give x(J)≤sum z−4(α−d)<L−α+d=x(J). Thus preserving A suffices.

Assume instead sum z≥L. Choose the replies on A to sum to U, each at least L+1 and the specified nonroot i at least L+2. This fits by the preceding bounds. At the first outside question k let u and H be the minimum and sum of the three other z. Then u<L and H≥u+1. Choose 0≤s≤z_k with u+1≤L−s≤H. When k is ordinary also impose s≥L−q+1, possible since z_k≥p−q>L−q and u=z_h≤q−2. The other comparisons follow from sum z≥L and H≥u+1. Answer s at k and concentrate L−s on a minimizing position to pass. If k=h its own answer fits by z_h≤q−2. For an ordinary k the extra bound makes the concentration fit h.

If all A are read, redistribute L−s within the three z bounds instead, clipping ordinary bounds at L if needed. This fails because A is forced and has no marker. With two hidden A members the specified i is hidden and can donate one unit to the hidden outside position. If that position is h, the bound s≥L−q+1 ensures spare capacity. With one hidden A member two outside positions are hidden and one has at most L−1 units. It has room by the same bound. Either donation lowers the first maximum by one, since the donor and all remaining A members dominate every outside entry afterwards. This contradiction proves the additional safe pairs in expand.

## Replay

Run python -B upper.py with majority.py and check_small_slack.py. This is a direct finite verification over ordered families. The completed run gave 1,376 families, 933 preliminary survivors, 23,630 orientations, 10 root cases, 20 roots and zero exceptions.

## Lower threshold on either row

When one threshold is at most 3q orient that row first for LOWTOTAL, calling its slack M and the other slack N. Here M,N≥q and p≥M+1. Put δ=3M+3−U in this orientation. If a second capacity triple exists then β≤3M+2−δ−c₄−s≤M−δ with s=c₅. Hence 3(M−q)+3≤δ≤M and q≥2M/3+1. With g=floor(δ/3)+1 and b=M−g+1 we obtain b≥g and b+1≤q. Also N≤q+(M−δ)/2<2(q−g+1), since q>M/2+δ/6. Thus q−g≥1 and N+1≤4(q−g). In the extra reporter estimate use s≥M+1, giving 3M+1−δ−s−q+g≤M+(M−q)−δ+g≤M. These are precisely the numerical conditions needed in LOWTOTAL. No ordering of M,N is required in that proof.
