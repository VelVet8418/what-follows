# Small first threshold

Use seven positive integer capacities c₁≥…≥c₇, p=c₆>q=c₇, s=c₅. A first row 0≤x≤c has total R, its complement y=c−x has total R′. Each queried position reveals both entries. The sums of the three largest entries must reach U,V respectively. Set L=R−U, K=R′−V and B=L+K.

For 1≤L≤K, L<q, B<p+q and U≤3L+3 we prove that an adaptive decision tree using at most four queries implies a two-batch plan using at most five. This is an unbounded paper proof with a finite Python check. No large-threshold result is required.

## Possible second witnesses

Write δ=3L+3−U, g=floor(δ/3)+1, and let F consist of all triples Y with β=c(Y)−V≥0. This is an ideal in componentwise index order. If empty there is no pass. For every member, with J the four remaining positions,

    β=U+B−c(J)≤3L+2−δ−c₄−s≤L−2−δ.

Consequently L≥2, δ≤L−2 and K≤2p−L−1≤2L+1−δ. Also

    K+1≤4(q−g),     K<2(q−g+1),

since q−g≥L−δ/3. A second witness requires f=x(Y)≤β. When f<g, at least one entry of J is at most L−f. Indeed the four entries sum to U+L−f<4(L−f+1) by 3f≤δ. The remaining three attain U. This observation only applies when the mass removed on Y is sufficiently small.

Call Y easy for β<g and hard otherwise. In particular for an easy Y, preserving its first sum at a passing row suffices to preserve the pass.

## At most one hard triple

For any hard Y take b=L−g+1≥g and e=3g−1−δ in {0,1,2}. A failing row has g first units on Y and on J the four entries b,b,b,b with exactly e of them raised by one. These fit since b+1≤q. They have total R because R−g=4b+e. The largest three sum to U−1 since Y entries are at most g≤b and the minimum in J is b.

Pad the tree to four distinct queries. Answer J positions in order, raising the first e by one. On Y answer zero at the first two and g at the third. The specified failure always completes these replies. If any J position remains hidden, two cases contradict the leaf. With at least one Y hidden, place g at a hidden Y member, then move one unit from there to a hidden J member at b. Such a member exists since the last J position is never raised. Now f=g−1 and the row passes. With no Y hidden, three J positions are hidden, two at b. Move one unit between those two, giving a minimum b−1=L−g. The three remaining J entries attain U and Y is unchanged.

Thus the four questions along this path must be exactly J. The four replies are common to all hard triples. Determinism forces the same J, so only the largest-capacity triple can be hard and the root must lie outside it.

## Easy probe

Split K+1 as evenly as possible into four nonnegative integers, with a positive last part. All are at most q−g. For each easy Y answer x=0 on Y and reveal the four parts in order as y on J. Whenever the hidden three include both colours, finish the J parts with the last one at a hidden position. Put β+1 first units at one hidden Y member and zero on the others. The total y is then V−1+K+1=R′. All Y second entries are at least q−g and all J second entries at most q−g. Thus the second maximum fails. Lower the last J part by one and decrease the first units at the hidden Y member to β. This preserves the transcript and total, and now the row passes by easiness. All such mixed leaves are forbidden. A prefix with three Y already read can simply be padded by a J question. This binary simulation uses only the order and colours previously observed. In particular the first question is the same one constrained by a hard triple if present.

## Two batches

Report y_i≥q−g+1. Every easy witness reports at all three positions. For the unique hard triple Y={1,2,3}, the triple {1,2,4} has margin at most g−1, even if absent from F. Hence c₃−β≥c₄−g+1 and all its positions report as well. At most one outside position reports since y(J)≤K<2(q−g+1).

A pair inside Y is safe in either case. For an easy Y every outside pair is also safe. For a hard Y with an extra reporting position j outside it,

    x_j+β≤c₄−q+g−1+β≤3L+1−δ−s−q+g≤L.

Thus J minus j witnesses U and every pair within those three is safe. The program tries all first batches of size at most four, intersects these safe pairs over the compatible report patterns, and leaves a common pair unread. If any completion passes then every completion with the same queried entries passes.

## Replay

Run python -B lowtotal.py. The code uses zero-based indices. Nonempty ideals are tested separately with no hard triple and with the first triple hard. For the latter only the easy triples undergo the binary simulation, with a root outside the hard triple. The completed run gave 352 ideals including the empty one, 7 surviving nonempty all-easy families, 12 surviving single-hard families and zero exceptions.
