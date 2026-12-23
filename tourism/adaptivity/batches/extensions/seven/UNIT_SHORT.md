# One-unit smallest capacity with L=2 and K≥3

This supplements UNIT_BOUND.md for q=1, B=p+1 and p=K+1. The same implication D≤4 ⇒ B₂≤5 holds. The only extra finite check is unit_short.py with the same two helpers.

## Probe and strict passes

Use the initial orientation L=2. The canonical probe in UNIT_BOUND still works since a=2, b=K−1≥2. If a later step reverses the orientation the same probe condition is available by interchanging the two ordinary colours and reversing low and high. Both slacks are at least two, so disjoint passes remain canonical.

At a strict v=0 pass the query set is forced as in UNIT_BOUND. In particular every member of C exceeds p in capacity. At v=1 the symmetric transfer argument still works except for a member of C of capacity p paired with m. Indeed y_m=K=p−1, so the gap can be one. Thus in addition to the ordinary unread triple A∪{h}, only C∪{m} could be unread, and only when both members of C have capacity p. Call this last situation exceptional. In particular every nonexceptional v=1 pass still forces queries C∪{k,m} and A capacities strictly above p, by exchanging m with any tied A member.

If there is a strict v=0 pass then m is the unique minimum. To repeat the proof in UNIT_BOUND, if i in A has capacity p, every member of C is already strictly larger. Thus choosing v=1 on the same witnesses would be nonexceptional, forcing y_k=K on the original pass. Exchanging i with either member of C gives a v=1 strict pass whose new C has one capacity strictly above p. These are again nonexceptional. The identical query-set contradiction applies. A nonexceptional v=1 pass also forces m unique. Otherwise one of C is tied at p, and the other is larger. Both members of A exceed p. Exchanging the tied C member with either member of A as in the reversed argument produces a strict v=0 pass, which already forces uniqueness. Here the inequality c_k>c_j for j in A follows by swapping k and j if c_j≥c_k, leaving C unchanged and the pass nonexceptional.

Consequently unless an exceptional pass exists the whole proof in UNIT_BOUND applies with the same finite check.

## Exceptional case

Suppose an exceptional pass exists. No strict v=0 pass can coexist since three ordinary positions have capacity p. Thus x_k=2, since y_k>K and x_k>2 would allow v=0. Write P₀=C∪{m}. On each triple A∪{i} for i in P₀ the margin is p−2=K−1. The canonical probe restricted to these three low states forces the root to be in P₀, as checked in unit_short.py. If any member of A also has capacity p, permute the tied positions to obtain the same restriction for every equivalent P₀. The intersection of these triples is empty, which is impossible. Thus P₀ is exactly the tied suffix {3,4,5}.

The root restriction forces the actual questions P₀∪{k} on this exceptional pass, since the alternative would be A∪{k,h}. The capacity at k strictly exceeds both A capacities. Indeed a larger A member could become the common position with the same second entry, creating a strict v=0 pass. An equal member could be interchanged with k, contradicting the forced queries because the answers agree on P₀. Thus k=0 and A={1,2} in every exceptional pass.

The top triple {0,1,2} has margin c₀−2≥K+1, so if present in F it is high. The finite check imposes this, invariance under permuting P₀ and the three required low members. It leaves exactly the three low members, and one of the following high families.

* No high members.
* All triples {0,2,i} with i in P₀.
* All triples comprising 0 and two members of P₀.

In particular the top triple is absent, giving c₀−2>p. Query 0 first. At an exceptional pass x₀=2. At a low canonical pass x₀≤2. At a high canonical pass x₀≥c₀−p>2. In the first two cases leave A unread, since it belongs to the first witness. For a high answer in the second family leave 2 and h unread by the high-state guarantee. In the third family leave A unread since it belongs to the second witness. This completes the two-batch plan.

Run python -B unit_short.py. It checks possible roots [3,4,5] and exactly three ordinary families.
