# Seven positions just below possible overlap

For seven positive sorted capacities, write q for their minimum. Use inclusive thresholds U,V for the two top-three sums and row totals R,R'. Set L=R−U and K=R'−V. We prove

    L,K ≥ 1, L+K = 2q−1, D ≤ 4   imply   B₂ ≤ 5.

This is an argument with a finite Python implication check. It has no Lean certification. Exchange rows so 1≤L≤q−1. When q=2 and its minimum is repeated, apply ENDPOINT_TWO.md at B=3, p=q=2. For a unique minimum the main calculation below works even at L=1 because the mixed exception requires two distinct minima. The separate L=1 calculation with its additional probe is needed only for q≥3.

This note extends UNBALANCED.md at W=q−1. It uses that note's notation and the same feasibility proof, colour report, second report, looseness and order implications. In particular a pass has two disjoint witnessing triples X,Y since otherwise the omitted capacities cost at least 2q. The remaining position m has capacity q+h. We have

    α=c(X)−U,  β=c(Y)−V,  α+β=w=q−1−h,
    d=y(X)≤α,  f=x(Y)≤β,  x_m=L−α+d−f.

Every partition with both margins nonnegative is realizable by d=α, f=0, x_m=L. The two reports are 2x_i>L+c_i−q and x_i>L. There exists a choice of witnesses for a pass such that the first report gives membership of X correctly away from m, and the second gives a subset of X, all of X if α<q−L (called visible). The proof in UNBALANCED.md only needs q>W. Its loose condition uses J=T minus X and

    z_j=c_j−K−1+α,   min z<0 or sum z<L.

For a loose X every pair in J is safe. The eligible markers satisfy z_j<L. A loose X with fewer than four markers is visible, as is one with any β≥L.

## A common reply and the hidden mixed triple

Simulate a four-question adaptive tree with saturated ordinary answers (full on X and zero on Y) and grant the marker's identity if asked. Drop partitions with one colour exhausted in the first three questions, before assuming any unavailable saturated answer. Let k be the fourth question. Its value is free to choose in a leaf contradiction since its index was chosen before that value was known.

If h≤L take t=ceil((L+h)/2). Otherwise take t=L. Put a=L−t and b=w−a. These numbers are nonnegative since w≥L−h. With both colours unread, place d=max(0,α−a), f=max(0,a−α) on unread positions, using t as the marker answer. This fits even if the marker was not asked.

Suppose there are hidden i in X and j in Y. Change this pass by increasing d and f together by min(α−d,β−f)+1 on that pair. The new totals d',f' are at most α+1,β+1 and their sum is at most w+2, with equality only if α=b. If d'+f'≤q, the resulting x_i≥x_j and y_j≥y_i.

* If h>L then α≤b=w, d'=α+1 and x_i≥h≥t. The maximum first sum is U−1.
* Otherwise t=h+a+δ for δ in {0,1}. For α<b we have d'=α+1, x_i≥q−b=h+a+1≥t. For α>b we have f'=β+1≤a, y_j≥q−a≥q+h−t. In either case the corresponding witness still maximizes its row but fails.
* When α=b and h>0, d'=α+1, f'=a+1, and the sum is at most q. For δ=0 use x_i≥h+a=t. For δ=1 use y_j≥q−a−1=q+h−t.

The only remaining case is α=b, h=0. Write L=2a+δ, so d'=q−a, f'=a+1. If c_i>q then x_i≥a+1≥max(t,x_j) and X fails. If c_j>q then y_j≥q−a≥max(q−t,y_i) and Y fails. The new amounts individually fit even if their sum is q+1.

If m was asked, one ordinary colour is repeated in the hidden triple. For two X positions split d' as q−a−1 and 1. Both first entries are at least a+1 and X fails as above. For two Y positions and a≥1 split f' as a and 1. Both second entries are at least q−a and Y fails. Splitting the failing completion keeps its total and every asked value, and the passing completion is unchanged.

If m was hidden, only three tied minima i,j,m need analysis. Their first total for saturated ordinary replies is 3a+1+δ. If k belongs to X, set y_k=1 in both completions. A pass uses d=α≥1 with the remaining deficit on i, f=0 and x_m=L. The hidden total is now 3a+2+δ, so distribute it with all three entries at most a+1. Both asked X entries have at least q−1≥a+1. The first maximum is at most U−1. If k belongs to Y and a≥1, set x_k=1. A pass uses d=α on i, f=1, x_m=L−1. The hidden total 3a+δ can be distributed with all first entries at least a. Both asked Y entries have at least q−1≥q−a in row two, and the second maximum is at most V−1.

Finally when L=1, m was asked and two Y remain hidden, k in X again permits y_k=1. Put d=α=q−1 with the remainder on i, f=0 and x_m=1. Transferring one first unit from i to j gives five positive entries and fails the first test. Hence mixed leaves are impossible except for L=1, α=q−1, k outside X, m and the sole hidden X both minimum, and either m asked or all three hidden positions minimum. The unit calculation permits this exception whenever X has not been certified visible. The general calculation excludes it because it is used only for L≥2 or a unique minimum.

## Other hidden triples

With m and two X hidden, both swaps are required by the forbidden-swap argument of UNBALANCED.md. If X is visible, its stronger exclusion works unchanged for q≥L+2. At q=L+1 visibility gives α=0. If either hidden X has capacity above q, donate one first unit from it to m starting at x_m=L. The original X entries all remain at least L+1, a failure. If m is minimum, then β=q−1≥1. All three Y positions were queried, so k belongs to Y on a surviving path. Set x_k=1, x_m=L−1, with X full. Transferring a first unit from either hidden X to m again lowers the maximum from U to U−1. We therefore only allow a visible exception when both hidden X are minimum and m is not.

For m and two Y hidden, the proof of UNBALANCED.md is unchanged, since q>α. For a nonloose X every hidden position must be an eligible marker for X.

## Root restrictions for L≥2 or a unique minimum

The first-row root restriction of UNBALANCED.md still holds. In its prescribed distribution all X entries exceed L, and the nonroot forbidden-swap position has first entry strictly above c_m≥q, hence at least L+2. With two hidden X choose that donor. With one hidden X there are two hidden outside positions totaling at most L, so a recipient of at most L−1 exists. This is the donor argument in MAJORITY.md. The same tied-block exception and safe pairs apply.

For the reverse restriction use the conditions of Root in Y in UNBALANCED.md, with the two forbidden markers, root capacity at least C, and β<L. Keep its definitions of J,k,j,A,u. Put γ=q−L≥1, so K=q+γ−1. Write Z_i=c_i−L−1+β and P_i=min(Z_i,A−1). Suppose sum Z≥K. Each P_i≥γ−1. If some clipping occurs and γ≥2 then sum P≥q−1+3(γ−1)≥K. If γ=1 and clipping leaves sum P<K=q, three other P_i must vanish. This requires β=0 and three minimum positions in J. With H the sum of P outside k in J, we also have H≥u+1 unless all three of these P vanish, the same exception.

Apart from this exception choose

    max(0,K−H,K−A) ≤ s ≤ min(P_k,K−u−1).

Indeed K−A≤γ−1≤P_k and u+1≤A−1. The other comparisons follow from H≥u+1, sum P≥K and u<K. Put s second units on k. Place K−s on j if it is below A, and otherwise put A−1 there and one unit on another position in J minus k,j. The marker at j works, and all outside entries are at most A−1. The two leaf contradictions of UNBALANCED.md now apply without change. Thus either sum Z<K, with every outside pair safe and all four markers eligible, or the three-minimum exception holds. In the latter case the tied minima have Z=0, so any two in J are safe by their combined second value. Where either explanation is possible only those tied pairs are granted.

## The extra probe at L=1, q≥3

Call X red if it is nonloose and at least one minimum lies outside X. Since K=2q−2 we have z_j=α−(q−1) on those minima. Thus red forces α=q−1 and only minimum markers are eligible. Conversely α=q−1 forces a minimum marker and nonlooseness unless all four outside positions are minima. Any componentwise earlier feasible triple with an outside minimum must then also have α=q−1. Comparable red triples have equal capacity sums, forcing equality on each interval between their matched sorted indices. The partition family must respect the resulting permutations.

Every pair of eligible markers for the same X is safe. For nonloose X they both have z=0, and for loose X all outside pairs are safe. Use the two reports. A member of X which lacks the second report has x_i=1, forcing α=q−1, c_i=q and d=α. Hence f=0, x_m=1 and m is a minimum. The two reports as sets then have the form (X union {m}, X minus {i}). Otherwise the second report is exactly X and the first may add m. These are all cases used in plan_units.

If that plan fails, certify X visible when it has no outside minimum, has a nonminimum marker, or is loose with fewer than four markers. The ordinary probe and the following probe must permit the same first question. For the second probe retain all red X and any X certified to have greater capacity sum than a feasible triple by replacing only minima of the latter with positions including a nonminimum. These triples all have α≥1. Retain every marker for each of them. In every simulated partition answer x_m=1, ordinary Y by zero and ordinary X at saturation except for the first X query, where y=1. If no X has yet been asked the answer is determined on its first appearance, so the three-way branching still suffices. As before drop a colour exhausted before the fourth question.

A mixed hidden set leaves at least one X queried. Put the remaining deficit α−1 on a hidden X. Move one first unit from it to a hidden Y. This gives five positive entries, because q−(α−1)≥2, and fails when L=1. For m and two X hidden, put α−1 at one of those X, leaving at least two first units there. The queried X has at least q−1≥2. Move one unit from the other full hidden X to m. The original triple still maximizes the first sum at U−1. For m and two Y hidden use the same marker test as before. The remaining deficit α−1 goes on the last queried X, so the argument still has d=α and every second entry on X below q. These conditions are exactly the shifted probe.

## Enumeration

Run python -B endpoint.py. It uses only the Python standard library and majority.py, visible.py and check_small_slack.py from this directory. For q=2 with repeated minimum, replay python -B endpoint_two.py. No capacity search is part of endpoint.py.

The enumeration of nested ideals and optional groups, the order closure, and the ordinary sufficient plan are those of MAJORITY.md. Each minimum suffix is tested. A group containing a marker that is tied with position 6 is compulsory since exchanging that marker with position 6 in the corresponding base partition preserves feasibility. Conversely every such swap must be present. If a compulsory swap is missing from the union of all applicable groups, larger suffixes are impossible too, since each group consists entirely of partitions with marker different from 6 and every partition with a specified nonfinal marker belongs to just one group. The preliminary simulation on compulsory groups allows any double-X leaf and treats all X as loose, so surviving roots give a necessary condition. The full state set must respect all minimum permutations.

After the order and basic plan checks, enumerate loose subsets closed under the two order conditions of UNBALANCED.md and minimum permutations. For the general calculation apply the root tests as in UNBALANCED.md, allowing the new reverse exception and the weaker visible double-X test. For the unit calculation use the marker and red constraints above, the plan with both reports, and the common-root test. Every plan intersects the permitted pairs over all possible reports on its first list. Reading the complement of a surviving pair needs a total of five questions. A compatible pass remains a pass under every redistribution on that pair, so no transcript mixes a pass with a failure.

The general run reports 207,834 general patterns with 15,698 order-compatible, 478 residual and 4,370 loose choices. The unit calculation has 208,051 patterns with 15,817 order-compatible, 443 residual, 1,315 choices and 43 shifted probes. Neither calculation has an exception. Counts refer to abstract patterns, not individual capacity vectors.
