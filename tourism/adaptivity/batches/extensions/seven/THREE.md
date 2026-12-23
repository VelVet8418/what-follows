# Repeated minimum at L=3

This note extends ASYMMETRIC.md to p=q≥4, L=3, K=2q−3. The result is again D≤4 implies B₂≤5 by a mathematical argument with finite Python checks. The pattern and root tests of asymmetric.py are unchanged.

## Shared witnesses

Suppose there is a pass with no disjoint witnesses. Use the overlap notation of BALANCED.md. The shared position i has x_i≥3 and y_i≥q, since the omissions have respective totals 3 and 2q−3. Use the balanced omission values 1 and 2 in the first row. The two exclusive pairs are A and B.

At such a pass no hidden triple may include a member of A. Transfer one first unit from it to any non-A member of the triple. A transfer to i decreases the second maximum, while a transfer elsewhere decreases the first, since the recipient reaches at most 3≤q−1. Nor may a hidden triple contain i. With B present transfer one second unit from B to i, decreasing the first maximum. With i and both omissions transfer one first unit from i to the omission of value 1. Again the first maximum decreases.

Thus the three hidden positions must belong to B and the omissions. They cannot include the omission of first value 2, since a transfer to it of one second unit from B reduces the second maximum. The only possible hidden set is B and the omission of value 1. Both B capacities must be q, since otherwise the larger donor could still give a second unit to this omission at a loss. Hence all four outside capacities must be q. Now the first query in this four-set can always be given value 1, placing 2 at another position and leaving both B values zero. The preceding argument still applies since the outside capacities are interchangeable and the earlier answers are unchanged. But then the three mandatory queries in A and at i would leave the omission of value 2 hidden. This proves the disjoint conclusion.

## Mixed leaves

Keep the marker rule of ASYMMETRIC.md except when g=0, when we use t=1. For g>0 both ordinary mixed cases in that proof continue to work. In the two-X case with t≥a+1 the exceptional inequality implies β=0 and v≥1, and the split bound is q+1≤2(q−1). In the two-Y case when g is 1 or 2, v=1 and the displayed two-Y bound holds for β≤1. When g=3 the two-unit alternative still works.

For g=0 with two X hidden, α+1≤2(q−3) for q≥7, so the first failing candidate with the split deficit works. For smaller q, three_mix.py checks all fourth-query roles and margins. The only residue requires q=4, β=1, a fourth X, the marker and all three hidden ordinary positions and the fourth position minimum. This gives at least five minima and is handled separately below. In double_x the two hidden X capacities are x,h, the hidden Y capacity is j, and the queried X capacity is r. The fourth deficits obey the pass bounds of ASYMMETRIC.md.

For g=0 with two Y hidden, β≥3 permits d=α+1 and f=3 split as 1 and 2, giving x_i=β−1≥2. The other cases are tested at q=4 and extend to larger q by the single-X increase rule of ASYMMETRIC.md. The only residue is β=2 with fourth query m, and all hidden positions minimum. For m hidden, the direct inequalities of ASYMMETRIC.md leave β≥1 and β+g≤2. The analogous finite tests leave only g=0, β=2 with a fourth Y and all hidden positions minimum. If that queried Y is larger, put two first units there and one on each hidden position. This fails the second maximum. A pass with the same queries uses d=α, f=2, x_m=1.

In both remaining cases the fourth position and the hidden three are minimum, with β=2 and g=0. If exactly four minima occur, the first three queries are two nonminimum X and one nonminimum Y. Give the third query one deficit unit of its own colour. The remaining four positions are interchangeable and the fourth can always have first value 1. For a third X the four first entries (1,1,1,3) pass and (1,1,2,2) fail the first maximum. For a third Y the entries (1,0,1,2) pass and (1,1,1,1) fail the second maximum. Thus after the separately checked q=4 case only the existing mixed relaxation for at least five minima is needed. Its nonspecial condition holds since α=q−2>q−3, and there is only one hidden X and the fourth query lies outside X.

## Replay

All other arguments in ASYMMETRIC.md apply without change. In the first-row root restriction the smaller of two outside entries with total at most 3 is at most 1. In the reverse restriction the required split of at most q units between two positions each below q remains possible.

Run from this directory, using only the Python standard library.

    python -B three_mix.py
    python -B three_clip.py
    python -B asymmetric.py

The mixed check tries 54 double-X, 9 double-Y, 6 hidden-marker and 7 enlarged-capacity tests. For q=4 with five or more minima, three_clip.py uses the same disjoint-witness reduction as fast_clip.py with C=L+K+2=10, low first entry at most 3 and high second entry at most 5. There are 28 sorted tails. The disjoint conclusion above applies to every pass including all passing neighbors, so no middle position or omitted overlap neighbor is lost. The pattern run is identical to ASYMMETRIC.md.
