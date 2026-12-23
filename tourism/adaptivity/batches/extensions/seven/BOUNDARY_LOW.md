# A two-unit minimum at the overlap boundary

## The case p≥4

Assume B=L+K=p+2 and 2≤L≤K. This extends the paper and finite-check proof of D≤4 ⇒ B₂≤5. The only case with K<4 here is L=K=3, p=4. We use EDGE.md in this case and LARGE.md otherwise, with the following adjustments. The necessary probe can be proved before any claims about intersecting witnesses. It only simulates canonical completions.

### Necessary probe

Both thresholds are at least 2p>6 whenever there is a pass. Follow LARGE for hidden h with two positions of one colour. A normal positive charge implies p=4, charge one and the corresponding margin four. In particular at most one charge is positive. Use v=0 when K≥4, v=1 when L=K=3. These choices work both with and without charges.

With zero charges a=L−v and b=K−2+v are at least two, with a≥v and b≥2−v. Apply SMALL.md including its third ordinary question rule using these v values. In the exceptional charge rule the original margins are α=b≥2 and β=a≥2. Thus the charged X first entry is at least p−1≥β+1, or in reverse the charged Y second entry is at least p−1≥α+1. Either type of charge leaves both a,b at least one. The doubled cutoffs 4−K−s≤2v≤L+r−1 hold with a positive charge. As in SMALL this suffices for the one-unit split and the mixed failure comparison. The hidden same-colour argument also continues to hold since a charged entry is at least p−1≥max(2,L−1,K−1), and s≤1≤L−1 in that argument. All ordinary simulation responses through a given colour history, including the exceptional charge, are determined by that history.

### Excluding strict intersections at v=1

When L,K≥3, the proof in STRICT_INTERSECTION applies directly at v=1. Both m entries are at least two, and c_k−2≥p≥4. Suppose instead L=2, K=p. Here v=1 gives first entries one at h and m, and strictness means x_k≥2 and y_k≥p.

Every three hidden positions meeting A contain a failing transfer as before. A member of C paired with k can receive a first unit from k, decreasing the first maximum. A member of C paired with h can receive a first unit from h, decreasing the second maximum since the resulting y_h is two, strictly below p. The triple k,m,h permits a second unit from k to h, decreasing the second maximum. Thus only C∪{m} could be hidden. If either member of C has capacity greater than p it can receive a first unit from m, reducing the second maximum since y_m only reaches p. Consequently both C capacities must be p, and the tree is forced to query exactly A∪{k,h} here.

But each of the three ordinary triples consisting of A and one member of C∪{m} has margin α=p−x_k. To ensure this is nonnegative, first observe that x_k cannot exceed two. Otherwise choose v=0 on the same witnesses. Then x_m=2 and y_m=p−2. Both comparisons are strict since x_k≥3 and y_k≥p>2. Every hidden triple must now be C∪{h} by the same transfers as in LARGE, since in particular a first unit from m to C only raises y_m to p−1. The required query sets at v=0 and v=1 differ and their common answers on A∪{k} agree, which is impossible.

Thus α=p−2 for all three triples. They are low and not high. Simulate only these three states in the necessary probe. The independent tiny check boundary_low.py labels A by 0,1, k by 2, C∪{m} by 3,4,5 and h by 6. The probe permits only roots 3,4,5, contradicting the forced set above. For a root h it allows only three further ordinary questions ending in a monochromatic residual triple. For any ordinary root it gives the usual relaxation of EDGE, allowing three ordinary questions with a monochromatic remainder or four satisfying the hidden-pair condition. No compulsory replacement claim enters this check.

### Endpoints and completion

A strict point at v=0 remains strict at v=1 unless y_k=K−1, requiring K≥4. Reverse for v=2. In the case L=2 the move from v=2 still has x_k>2 and y_k>p, so causes no difficulty. This proves exactly the exceptional-point classification needed in LARGE. It also validates both compulsory replacements since the constructed v=1 intersection is now excluded. The proof of the forced endpoint queries needs only c_j≥p≥y_k+1 for j in C, because after losing one second unit that entry still reaches y_k. The earlier stronger estimate y_k+2 is unnecessary.

When both slacks are at least four, opposite endpoints would imply that the unique largest ordinary triple has α=K−1 and the unique smallest ordinary triple also has α=K−1. This contradicts uniqueness. Thus orient to retain only the first endpoint if there is one. The preceding v=0 simulation works also with L>K when K≥4. All other arguments of LARGE including large.py apply unchanged. For L=K=3 use edge.py since neither endpoint can occur.


## The case p=3

Here L=2 and K=3. If the smaller threshold is at most six, orient it first. A pass requires it to be exactly six. All second witnesses have β=0, exclude h and are easy by LOWTOTAL. The outside second total N≤3 permits the usual failing probe with N+1 split into four parts at most one. Second witnesses still have entries at least two in a failure. At a pass all witness entries are at least three, so reporting at three allows at most one outside report. Apply lowtotal.py.

Assume both thresholds at least seven. We detail the modified probe, first for the restricted family used in the root argument above and then for general F. The first application needs only α=1 states and does not require the compulsory replacements. For full F we use the compulsory replacements only after excluding interior intersections.

### Probe with three-unit ordinary lower bound

Keep the normal EDGE charges on first appearances before h. These satisfy r≤max(0,α−1), s≤max(0,β−1), leaving charged own entries at least two. For hidden h and two positions of one colour use the original EDGE argument, since L,K<4 and the additional charge below is only made after h is read.

On a mixed leaf the fourth question has not yet been answered. If h was among the first three queries, four ordinary positions are free. Otherwise three ordinary positions and h are free. In the latter case v can be chosen separately on each leaf, even for each state. If h was among the first three queries use v=1 except for s=2 where we use v=0. There is one further change. If h is third after two uncharged X answers, choose v=0 for all such states. If h is first or second and the first two ordinary indices both belong to X, with no normal charge, we may charge one on the second such X. Do this when all triples in the simulated family containing the two indices have α≥1. Their margins may include one, so this exceptional charge is checked separately. It depends only on the known colour history and is never made in a hidden-h case. The original choice v=1 is retained.

For readability, boundary_low.py checks these leaves with small integer deficit vectors D,F. For each free X position prescribe y equal to its component of D, and for each free Y prescribe x equal to its component of F. The totals d,f must obey

    f=d+2−α+r−s−v,    1≤d≤α−r+1,    1≤f≤β−s+1.

A failed row is certified by one witness missing by one and still maximizing. The comparisons use only lower bounds on capacities, with charged first entries at least max(3−r,2) and similarly in the second row. Reducing one hidden positive component of each colour by one gives a pass with the same queried answers. With four free ordinary positions there are three hidden and a fourth query. In this case the checker uses all capacities equal to the lower bound three except in the explicit improvements below. These bounds are uniform within each colour. One can permute each colour to ensure a positive hidden share. With three free ordinary positions the first component of each colour is required positive, covering either ordering of the one unequal pair.

Here are the reductions to the checked cases.

* Three free ordinary positions. When two X remain, α=2 and r=0, at least one free X capacity is at least four. Otherwise the first queried X before h would have r=α−1=1.
* Four free ordinary positions. Only one X and three Y with r=0, α in {2,3} need additional reasoning at v=1. These are exactly the two-X prefixes discussed above. With h third the common choice v=0 works at every margin. With h earlier either the added charge works, or another triple containing the two queried X indices has margin zero. If α=2 this forces the remaining X capacity at least five. If α=3 all three Y capacities exceed three. Otherwise replacing the free X by a minimum-capacity Y would give a margin at most zero, since that Y is no larger than the free member of the zero-margin triple. This contradicts the compulsory replacement for a high triple. This last reasoning is only used on full F.

### Order of the argument

First apply this probe to the three α=1 states from the preceding root contradiction when x_k=2. All their charge cases work independently of any compulsory replacement. The same root contradiction therefore applies. In the preceding proof for v=1, if both C capacities are three, A must have both capacities strictly above three. Indeed swapping equal-capacity members of A and C would give two passes requiring different four-question sets and agreeing on their intersection. Thus when x_k>2 and v is changed to zero, each A member can still send a first unit to m, as needed. Every other transfer is unchanged, using p=3>2. The move from v=0 or 2 to 1 remains strict since the two exceptional endpoint inequalities would require a slack at least four.

This rules out all strict intersections. It gives both compulsory replacements, allowing the full probe above, followed by edge.py unchanged.
