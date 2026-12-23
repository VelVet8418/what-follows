# A unique minimum and a small first slack at the overlap boundary

Assume p>q, L≥4, q≥2L+2 and K=p+q−L. Then D≤4 implies B₂≤5 for the seven-column top-three problem. The argument below uses a finite Python implication check and the projected-state conventions of EDGE.md, STRICT_INTERSECTION.md and LARGE.md. It has no Lean certificate.

Write h=6 for the minimum q, S for the remaining positions of capacities at least p, and P for the suffix of S of capacity p. Set B=p+q. A disjoint state consists of triples X,Y and the remaining marker m. Put

    α=c(X)−U,   β=c(Y)−V,   w=α+β=B−c_m,
    d=y(X),   f=x(Y),   x_m=L−α+d−f.

Nonnegative margins suffice for a pass by taking d=α, f=0 and x_m=L. If m=h then w=p, otherwise w≤q. In particular both margins always fit any ordinary member of either witness, where ordinary here means any position other than the marker.

## Shared-only passes

The overlap argument in STRICT_INTERSECTION applies with omissions h,m of capacities q,p. Write v=x_h, so 0≤v≤L and x_m=L−v. A strict shared position k has x_k>max(v,L−v) and y_k>max(q−v,p−L+v). The interior contradiction of that note applies for 1≤v≤L−2. Indeed all omitted entries are at most p−2, all positive, and the exclusive capacities are at least p.

Move v=L−1 or L to L−2. The growing first entry at m becomes 2, below x_k. The growing second entry at h becomes q−L+2, below y_k≥p. From zero move to one unless y_k=p−L+1, which by strictness forces p≥q+L. This leaves exactly the endpoint of LARGE.md. Its forced-query and exchange proof there applies unchanged. In detail x_k>L, y_k=p−L+1, the two exclusive pairs A,C are full in their own colours and x_h=0,x_m=L. A hidden triple meeting A or containing k with C permits the same unit transfers since p≥q+L, and C with m permits a second transfer since p≥y_k+2. The triple k,m,h fails by donation from k to h. Hence X=A∪{k} and m are mandatory. Equality exchanges with C contradict these mandatory queries. A larger C member in place of k, or in place of a smaller A member after k is known larger than C, gives the same interior contradiction with v=1 as in LARGE.md, using L−1≥2. Swapping an equal C member with m is also impossible. Consequently P={5}, X={0,1,2}, and X alone has α>p−L among projected feasible triples, since α_X=p−L+1.

## Necessary probe

Answer X full and Y zero. At a marker use

    t₀=floor((L−1)/2) for m=h, otherwise floor(L/2),
    t=max(t₀,L−w),   a=L−t.

The probe distinguishes the marker and may reveal whether h is in X on this question. The answer depends only on the marker. Drop a state after exhaustion of a colour in the first three questions. On any surviving branch the fourth position is fixed before its value is given. A marker answer t with both colours still available permits d=max(0,α−a), f=max(0,a−α), placing each deficit on a hidden member.

### Homogeneous leaves with a hidden marker

The marker with two X hidden is impossible. The fourth question completes Y. Keep Y zero and give the hidden X total deficit α+1, retaining first entries at least L+1. If m=h the available deficit is at least 2p−2L−2≥p+1. Otherwise the two capacities sum at least p+q, giving at least q+1. Put x_m=L+1. The first maximum falls short, while moving one unit from m to a deficient X passes.

With m and two Y hidden, the fourth query completes X. Give it deficit α. Write J=T minus X. Call X loose if α+min c(J)≤K. Then all outside pairs are safe, since taking the smallest outside position as marker meets the second outside bound after any outside redistribution.

For a nonloose X every hidden marker must be eligible. Suppose a hidden j is ineligible, so c(J minus j)<V. If α≤q concentrate the L outside first units on j. All X second entries are at most q. Among the four outside positions the maximum second triple either excludes j and misses V, or includes j and excludes another outside position whose capacity plus α exceeds K. An X entry cannot improve the maximum since the other three outside entries are at least q.

If α>q the marker is h, with β=p−α<p−q. Nonlooseness gives β<L. Redistribute F=max(2,β+1) of the L units between the two hidden Y as 1 and F−1, leaving L−F on h. For β≥1 the Y second entries are at least p−β, at least both α and q, so their sum below V proves failure. For β=0 the single deficit α=p on X can replace at most one of the two decreased Y entries, since y_h≤q≤p−1. Again the second maximum fails. The common passing assignment in all these comparisons concentrates L on m.

### Mixed leaves with the marker queried

Use minimum baseline capacities p on S other than m, keeping h and m exact. Capacity increases at X positions are added to first entries in both completions, those at Y to second entries. The maximum in the changed row can increase by at most the threshold increase. This proves the extension from baseline whenever the queried ordinary answers are saturated.

If two X are hidden, take d=α+1, f=a+1, splitting d so that both X first entries remain at least L+1 as above. X fails. With one X and two Y hidden let r be the baseline capacity of the hidden X, D=r−w, and T₀=max(t,ceil((a+1)/2)). When r−α≥T₀+1 take the same d,f and split f evenly. The hidden X first entry reaches T₀, so X fails.

Otherwise D+β≤T₀. Here t=t₀, since w<L−t₀ would imply r−α≥q−w>L. Now use d=w−a+1 and f=β+1, splitting f evenly on the two Y. For m=h both Y have baseline p. Their largest deficit is at most ceil((T₀+1)/2)≤min(a−1,t+1), since L≥4. They dominate the hidden X second entry p−a+1 and the marker q−t, so Y fails.

For m≠h, to make this last comparison use r=q when h is in X, even if h was already queried. The resulting smaller bound r−α is still valid in the first-failure test. If h is in Y use r=p. Put b=p when h is in X and b=q otherwise. Then c_m=b+D, w≤b, T₀=t and a≥t≥2. When D<t the largest Y deficit is at most ceil((t−D+1)/2)≤t−D and at most b−w+a−1. The latter follows from ceil((t+1)/2)≤t−1 for t≥3. For t=2 either D≥1 or b−w≥1. Thus the Y entries dominate both c_m−t and w−a+1, proving failure.

If D=t then β=0. Instead use d=w−a+2 and f=2 split evenly. The marker second entry equals b. When h is in X the X deficit is at most b−1, so replacing one Y entry cannot recover both units. When h is in Y the X deficit is at most q and the marker also has q. Only one Y member can have capacity below p, so at most one lost unit can be recovered. In either case Y fails.

### Mixed leaves with the marker hidden

When the fourth query is X, put d=α+1 across it and the hidden X, keeping both first entries at least L+1 and a positive deficit on the hidden one. Take x_m=L, f=1. This fails the first maximum. Decrease both hidden deficits by one to pass.

For a fourth Y question use baseline capacities again. Let r be the hidden X capacity, b the hidden Y capacity, D=r−w and u=D+β=r−α. With fourth answer z first units on Y the total hidden first sum is u+L−z. If 2u≥L+3 take z=0 and keep each hidden first value at most u−1 to fail X. Put u−1 at X and split L+1 evenly on the other two. A pass uses d=α, f=0, x_m=L.

Now u≤floor((L+2)/2). If 2u+min(β,u−1)≥L+3 take z=min(β,u−1). A pass uses d=α, f=z, x_m=L−z. For failure put u−1 at X and split L+1−z evenly on the remaining two hidden positions. This time the fourth answer z also stays below u.

Otherwise 2D+3β≤L+2 when D≥1, and 3β≤L+3 when D=0. With fourth answer z=β the same passing rule works. The hidden second sum is W=p+q+b−L. First consider b=p. Require each hidden second entry to be at most p−1 and at least

    H=q−L+β+1 if h is outside Y,
    H=p−L+β+1 if h is in Y.

The upper bounds accommodate W, since at most one hidden capacity is q and the others are at least p. In the first case all capacities and p−1 reach H since β≤L−1. Also 3H≤W by 3β≤L+3≤2(p−q)+2L−3. In the second case h was queried, all hidden capacities reach p, and D≥p−q. Hence β≤L−2 and p−q+3β≤L+2−(p−q)≤2L−3. Again H≤p−1 and 3H≤W.

For b=q with p−q≤L−3 use upper bound q−1 and H=q−L+β+1. Now D≥p−q, so β≤L−2, and 3β≤L+2−2(p−q)≤p−q+2L−3. Thus 3H≤W=p+2q−L≤3(q−1).

In each interval case choose the hidden seconds with the prescribed total inside their bounds. For a triple using both queried Y positions the upper bound b−1 ensures failure. With one queried Y its value is at most p and the remaining two sum at most W−H, again below the threshold after adding p. Three hidden positions also fail since β<L. Queried X positions have zero second entries.

Finally if b=q and p−q≥L−2 then 2D+3β≤L+2 and D≥p−q imply β=0. Here h is the hidden Y, r=p, c_m=q+D and D≤floor((L+2)/2)≤L−1. Give the fourth Y one first unit. To fail put first entries L−1,0,D at the hidden X,Y,m. Their second entries are at most q. Both queried Y entries reach q, so the second maximum is at most V−1. To pass put D+L−1,0,0 there. X meets U and using m instead of h recovers at least the missing unit. Enlarging ordinary capacities preserves this witness because h and m are unchanged.

## Root restriction

For a canonical X on S with α>p−L and exactly two or three eligible markers, the root cannot lie in X. In this case α≤q since some ordinary marker is eligible. Let J be its complement. Distribute α in the second row evenly over X, so every X first entry exceeds L+1. Set z_j=c_j−K−1+α on J. All are nonnegative, at most one is zero, eligible positions have z_j<L and some ineligible position has z_j≥L.

At the first outside question k let u,H be the minimum and sum of the other three z values. Then u<L and H≥u+1. Choose a reply e with 0≤e≤z_k and u+1≤L−e≤H, possible since the total is at least L. Concentration of L−e at a minimizing position passes because it can be marker. If an X remains hidden it can donate to a hidden outside position, lowering the first maximum. If all X have been queried instead distribute L−e inside the remaining z bounds. X is forced and no marker works. A shared representation is impossible since all three X deficits are positive.

## Projected plans and enumeration

Follow the projections, canonical preference, ordering and compatible-pair tests of EDGE.md. The feasible ordinary family F has 0≤α≤p, low members α≤p−L and no high members since K>p. With h as marker the preceding probe gives exactly the needed six-position preliminary test probes(F,low,empty). Indeed the known h reply can be skipped, leaving either a monochromatic triple after three ordinary questions or two hidden Y in a low state. The full probe then uses all disjoint states from the movable groups and order closure of MAJORITY.md. A state X containing h is loose precisely when some projection X−h+m is low. This follows by taking the smallest outside capacity. X excluding h is loose precisely when X is low. Thus options uses exactly the sufficient relaxation proved above.

Here are the changes for the projected plans. In type +, with h in the true X and m the omitted ordinary position, v=x_h can exceed L. Its projected α is at least c_m−v. A low projection therefore implies v≥L and, if v=L, c_m=p. In this low case every pair outside the true X is safe since the projected β≥L bounds the total first entries outside the true X. In type − a low projection always permits the canonical representation, by the outside bound with marker h, so no such state is needed. The ordinary comparison and nesting arguments of EDGE use only 2p>B and the two outside bounds. For type + the first-exclusive pair has y total at most v−f, and the projected X has y total at most K because the true second witness is its ordinary complement. The reversed statements hold in type −.

If h is read, v>L leaves only type +, handled separately without the extra read-marker difference test. For v≤L split the two signs using the inequalities 2v>L and 2(q−v)>K for noncanonical + and − respectively. The latter continue to follow from f≤v and its reverse. When the larger projected intersection belongs to a low type + state, a difference i distinct from m is impossible, since y_i≤α−c_m+v<α forces x_i>L. For canonical low and nonmarker i use the original equality test. All other difference comparisons are those of EDGE, with high empty.

In the endpoint configuration the extra state and safe pairs are exactly those of LARGE.md. Since K≥2q, ordinary type − cannot occur. Endpoint X entries exceed L and the projection is the unique largest triple, so the same endpoint comparison proof applies. In particular its v=0 puts it on the minus side. The program tests all three possible shared indices.

Run python -B short.py beside majority.py and check_small_slack.py. Only standard-library imports are used. The check visits 2,332 family, low and suffix patterns, including seven possible endpoint patterns. The 212 unresolved ordinary projections expand to 3,318 order-compatible complete state families. Of these 824 require the full probe and ten reach the root test. No exceptions remain.

The supplementary numeric.py checks 537,918 parameter instances of the mixed constructions directly against the top-three predicates. It covers first slacks 4 through 16, three q choices per slack, five p choices, every location of h and every feasible baseline margin split in those samples. It reports 537,918 passing baselines, the same count for each repeated-colour failure and 1,075,836 hidden-marker comparisons. This is a regression check. The unbounded parameter coverage comes from the inequalities above.
