# Unequal slacks at the repeated-minimum overlap boundary

Use the notation of BALANCED.md and UNBALANCED.md. Here

    p=q,   4≤L<q,   K=2q−L,   γ=q−L.

We prove D≤4 implies B₂≤5 by a paper argument with finite Python implication checks, without a Lean certificate.

## Disjointness and reports

In a shared witness the two omitted minima have first sum L and second sum K. Balance their entries. Failure of all disjoint representations forces the shared entries above ceil(L/2), ceil(K/2), respectively, as in BALANCED.md. The exclusive-donor proof there applies since ceil(K/2)+1≤q−1. Thus only the shared position and the two omissions may be hidden. Transfer to the smaller omission in each row to force L=2a, K=2b and shared entries a+1,b+1. After a fourth X-exclusive query set its second entry to 1. Put (a+2,a+1,a−1) on the shared and omitted positions in the first row to pass and (a+1,a+1,a) to fail. For a fourth Y-exclusive query use b in the second row instead. These work since a,b≥2. Consequently every pass has disjoint witnesses.

For marker m set g=c_m−q, α=c(X)−U, β=c(Y)−V, d=y(X), f=x(Y). Then

    α+β=q−g,    d≤α,    f≤β,    x_m=L−α+d−f.

The margins being nonnegative suffices, by d=α, f=0. Report X for 2x_i>L+c_i−q. As in UNBALANCED.md at most one ordinary error occurs. A Y error still swaps strictly. An X error has x_m≥L−q+g+y_i≥x_i and 2x_m≥L+2g+(c_i−q). Unless the marker now reports X, we must have g=0, c_i=q, x_m=x_i=L/2. The extra report and pairs in balanced.plans apply verbatim: i,m can swap, and their combined sum maintains at least one entry reaching L/2.

Call X special if α plus the smallest capacity outside X is at most K, implying α≤γ. Then every outside pair is safe, by the negative minimum z test of UNBALANCED.md. The exceptional report just described requires α≥q−L/2>γ. By the four-set monotonicity of UNBALANCED.md, special status is inherited by componentwise later feasible triples and is invariant under permutations of the minima.

## Homogeneous hidden sets

Use the usual saturated ordinary probe. Give m the common reply t=min(L,ceil((L+g)/2)) and reveal its identity if asked. Both colours being unread suffices for a pass since t≥L−q+g. Drop a state once a colour is exhausted before the fourth question. A hidden marker and two X require both marker swaps, by UNBALANCED.md. If X is special and m is minimum, this leaf is impossible. All Y were asked and the last was fourth. Give that query one first unit, possible since β≥L. A pass uses d=α, f=1, x_m=L−1. Split d'=α+1 as evenly as possible between the hidden X and take x_m=L. Both hidden X still have at least L first units since α+1≤2γ, so the first maximum fails.

With m and two Y hidden, put the entire α on the fourth query in X in the second row. Concentrate the L outside first units on any hidden j. This passes for j=m. For an ineligible j the other three outside capacities sum below V. They have second entries at least q, so the only other competitive second triple includes j and omits another outside position. Its slack cost is at least α plus the smallest outside capacity.
For nonspecial X this exceeds K, so all three hidden markers must be eligible.

## Mixed hidden sets

As in BALANCED.md test failure first at ordinary capacities q. Any excess capacity can be added to its own colour in both completions, increasing that threshold by exactly the added amount and the maximum by at most that amount. Let a=L−t and b=q−g−a. In the tests below use saturated ordinary queries unless stated otherwise. For m asked, the convenient failing candidates have either d=α+1, f=a+1, or f=β+1, d=b+1, which keep x_m=t. A pass always exists with d=max(0,α−a), f=max(0,a−α) on hidden members of both colours.

When g>L, the first failing candidate has d≤q−L, f=1 and t=L. X fails, splitting the deficit if needed. Now let g≤L, t=ceil((L+g)/2), v=t−g, δ=2t−L−g.

**Two X and one Y hidden.** Split α+1 evenly for the first candidate. It works if α+1≤2 min(q−t,q−a−1), since both X first entries then reach max(t,a+1). If t≥a+1, the right side is q−g+γ−δ, so failure of the bound requires γ=δ=1 and β=0. Then v≥1. Otherwise g=0, L even and t=a, and failure requires β≤2−γ≤1, with v≥2. In both cases use the second candidate, splitting b+1 evenly. The Y second value q−β−1 reaches the marker second entry q−v and either split part since q≥5 and b+1≤q+1. The second maximum fails.

**One X and two Y hidden.** If α≤q−t−1, split a+1 evenly in the first candidate, so x_i≥t≥ceil((a+1)/2) and X fails. Otherwise β≤v. Split β+1 evenly in the second candidate. Both Y entries dominate the marker and the hidden X in their row provided

    β+1≤2 min(v,L−t+g−1).

This holds for L≥11 and g<L. Indeed for g≥2 the minimum is v≥1. For g=0,1 we have v≤a+1 and a≥5, so v+1≤2(a−1). For g=L we have β=0. Instead take f=2 split evenly and d=α+2=q−L+2. The marker second entry is q and the two hidden Y second entries are q−1. The second maximum is below 3q.

**Marker hidden.** The hidden totals at baseline are q+L−α and q+K−β. If 2(β+g)≥L+3, distribute the first total with each value at most q−α−1 to fail X. If 2β≤L−3 do the analogous distribution in row two. Otherwise

    L−2≤2β≤2(β+g)≤L+2.

For L≥11 both margins are at least 5. Put a deficit of 3 on the fourth query in its own colour. The corresponding hidden total rises by 3 and can be distributed with all entries at most q minus that margin plus 2. The two asked entries in that colour reach this bound, and the maximum fails. For a fourth X query a pass has d=α, f=0, x_m=L. For a fourth Y query use d=α, f=3, x_m=L−3.

**Short remaining ranges.** The script asymmetric_mix.py checks the residual cases for 4≤L≤10. For fixed L,g,β take q=L+1. Increasing q by one increases α by one and leaves the hidden X first value unchanged in both the single-X tests above. Keep all first entries unchanged except for adding one to each of the two queried X positions. The first maximum rises by at most two and the second by at most three, precisely the respective threshold increases. This extends any failing completion indefinitely. For m asked and fourth deficits u on X or w on Y, choose its reply z=t unless it is fourth itself, in which case z ranges over [max(0,L−q+g),L]. The code enforces u≤min(α,q−g−L+z), w≤min(β,L−z), so a pass uses d=max(u,α+z−L+w), f=max(w,L−α−z+u). If m is hidden take d=α, f=w.

The check runs 36 asked-marker and 66 hidden-marker baseline tests, then six increased-capacity checks. The only residuals have g=0 and all hidden positions minimum.

* For L=5, β=3 the marker is already asked and the fourth query is Y. If that Y is larger, set its first value to 2, the marker to 3 and the three hidden first entries to 1 each. The second maximum fails, while the fourth value meets the pass bounds. Otherwise at least five minima occur.
* For L=4, β=2 either the marker is fourth or it is hidden and Y is fourth. If that Y is larger, give it two first units and place (1,1,2) in the first row on the hidden positions. The second maximum fails, while d=α, f=2, x_m=2 gives a pass. Otherwise the fourth query and all hidden positions are minimum.

In the latter L=4 case with exactly four minima the first three queries are two nonminimum X and one nonminimum Y. Change the third answer, putting one deficit unit in its own colour. The four remaining positions are interchangeable. Whatever the fourth query, place a 1 there in both completions. If the third query was X, the four first entries (1,1,2,3) pass and (1,2,2,2) fail the first maximum. If it was Y, use (1,0,1,3) to pass and (1,1,1,2) to fail the second maximum. These follow by requiring the remaining largest first entry to reach 3 or 2 respectively, and the two least first entries to sum at most 2 or 1 respectively. Thus the probe need only relax mixed leaves for at least five minima, with minimum marker and hidden positions, a single hidden X, nonspecial X and the fourth query outside X.

## Root restrictions

For X use the root argument of UNBALANCED.md only on nonspecial X omitting at least one minimum, with at least two eligible markers and a forbidden swap for a nonroot i. Recall z_j=c_j−K−1+α≥0. When the sum is below L the same all-pairs and four-marker conclusion holds. With three vanishing z we only need pairs of tied outside minima, which are safe by that argument. Otherwise the specified outside pass and alternative distribution in that proof still work, as every X entry exceeds L. To check the donor step when q=L+1, with two X hidden donate from i, whose first value exceeds q. With one X hidden donate to the smaller of the two hidden outside positions. Its original value is at most floor(L/2)≤L−1.

In reverse take Y entirely above minimum with the root in Y, at least two markers, and a forbidden swap of some nonroot i with an eligible marker. Apply this only if no complementary X at a minimum marker is special. Then β<L since otherwise α=q−β≤γ for such a complement. Place all β first units at i on Y. All Y second entries exceed q. Write J for the complement of Y and

    Z_j=c_j−L−1+β,   P_j=min(q,Z_j),   u=γ+β−1.

All Z are nonnegative and their minimum u≤q−2 is attained at least twice. If their sum is below K the reverse sum test gives all outside pairs and all four markers. If three vanish, tied minimum pairs are safe. Otherwise suppose their sum is at least K. The sum of P is still at least K, because after any clipping the other three contribute at least 3(γ−1)≥γ for γ≥2 and at least one for γ=1.

Let k be the first outside query on the prescribed Y replies and H the sum of the other three P. We have H≥γ and H≥u+1. Answer s=max(0,K−H)≤P_k second units at k. A pass places u+1 of the K−s remaining second units at a minimum other than k, then distributes the remaining at most q units between the other two positions, each below q. If any Y remains hidden transfer one second unit from it to a hidden outside position. The donor stays at least q, all outside positions at most q and the second maximum fails. If all Y are asked, assign K−s inside the remaining P limits. Now Y is forced and no marker can work, a contradiction.

## Replay

Run from this directory, using only the Python standard library.

    python -B asymmetric_mix.py
    python -B asymmetric.py

The enumerator tries all minimum suffixes of size at least two. Each optional group containing a minimum marker is forced, by interchanging that minimum with 6 in the base family. Missing mandatory swaps remain missing for every longer suffix. With exactly two minima the ordinary preliminary probe applies. Other suffixes do not need this preliminary filter. The order check and plans are those of MAJORITY.md and BALANCED.md, with special sets from the monotone subset generator in endpoint.py. The first probe grants every X the homogeneous two-Y relaxation and ignores special restrictions on the other leaves. The final probe uses the enumerated special set. For a root restriction with at least three outside minima, only grant tied pairs. Otherwise the sum-test alternative is forced. The output has 2,321 order-compatible family and suffix combinations, 107 potential cases, 234 rooted choices and zero exceptions.
