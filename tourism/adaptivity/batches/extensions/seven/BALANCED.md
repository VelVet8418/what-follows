# Both slacks equal a repeated minimum

Use the seven-column notation of EQUAL_MIN.md. Assume

    L=K=p=q≥1,  D≤4.

We prove B₂≤5 by a mathematical argument with finite Python implication checks. This is not a Lean certificate. The direct finite cases are listed at the end. Throughout, pad adaptive trees to four distinct queries. A passing completion and a failing one agreeing on all four answers contradict correctness.

## Eliminating shared witnesses for q≥4

If witnessing triples are not disjoint, the omitted capacities total at most 2q. Thus they share a single position i, omit two minima, and exhaust both slack budgets on those omissions. In particular X-exclusive positions A are full, Y-exclusive positions B are zero in the first row, and the omissions have total q in each row. The thresholds are c(A)+x_i and c(B)+y_i. If an omitted entry reaches the corresponding shared entry in either row, replace i in that witness and obtain disjoint witnesses.

Otherwise both shared entries exceed ceil(q/2). Balance the two omissions in each row, maintaining both witnesses. The three largest entries in each row strictly exceed all others. In this pass any hidden triple containing an exclusive position allows a failing unit move. Indeed if it contains an A position and a position outside A, transfer one first unit from A to that position. A transfer to i reduces the second maximum by one. A transfer to B or an omission reduces the first maximum by one, since the donor stays at least q−1 and the recipient reaches at most ceil(q/2)+1≤q−1. The shared first entry is at least ceil(q/2)+1. Exchange rows for B. Thus precisely i and the two omissions must be hidden.

Transferring from i to the smaller omission in either row now fails unless that shared entry is at most floor(q/2)+1. Hence q=2t, both shared entries are t+1 and c_i=q+2. The fourth query is an exclusive position k. If k is in A, set y_k=1. A pass places first entries (t+2,t+1,t−1) on i and the two omissions. The omission with first entry t−1 has second entry t+1 and can replace i in the second witness. A failure redistributes their unchanged total 3t+2 as (t+1,t+1,t). Indeed the two asked A entries are at least 2t−1≥t+1 and their sum is c(A)−1. The first maximum is below U. Exchange rows for k in B.

This proves that under the depth assumption every pass for q≥4 admits disjoint witnesses. For q=3 with at most three minima, the same disjoint conclusion holds. A counterexample again needs both entries of the shared position at least 3. With balanced omissions the preceding unit argument applies except for a donor of capacity 3 transferring to the omission of value 2. There is at most one minimum exclusive position. A hidden triple with two A positions can therefore use the larger donor. With one A and no B, one of the other two positions is either i or the smaller omission. With A and B one transfers between them. The same holds with rows exchanged. Finally a triple with no exclusive position permits a transfer from i to the smaller omission.

## Reports and safe pairs

For the general argument take q≥4, excluding q=4 with at least three minima and q=5 with at least four. The disjoint partition notation of EQUAL_MIN.md applies with g=c_m−q, α+β=q−g, d=y(X)≤α, f=x(Y)≤β and x_m=q−α+d−f. Every partition with nonnegative margins is feasible by saturation.

Report X for x>y and Y otherwise. An erroneous X member i has x_m≥g+y_i≥x_i and 2x_m≥2g+c_i≥q+g. Replace i by m if m reports X. The reverse swap for a Y error always works since the error has x_j>y_j. Two errors require both in X, both minimum ties, g=0, d=q and f=0. Then x_m=q and swapping one leaves only the other error. Thus either the ordinary reports are correct or the sole remaining X error i and the marker m are both minimum ties. In that case the reported X set is X minus i. Both X and X−i+m are valid first witnesses with the same Y. Besides the pairs safe for the original witnesses, grant the ordinary pairs for the alternative witnesses and the pair i,m itself. In any redistribution one of those two entries is still at least q/2. Such an error requires α>0.

Call X special if α=0 and at least one minimum lies outside X. Every outside pair is then safe as in EQUAL_MIN.md. Define the reverse special set identically.

## Mixed hidden triples

Simulate saturated ordinary answers with a common marker reply ceil(c_m/2), granting its identity if asked. Drop a partition before the fourth question if a colour is exhausted. A mixed hidden triple has unread ordinary members of both colours. When the marker is asked write t for its reply, allowing either rounding after exchanging rows. A pass uses d=max(0,α+t−q), f=max(0,q−α−t) on unread ordinary members.

Suppose two X and one Y are hidden, with m asked. Set s=q−g, a=q−t, b=t−g, so a+b=s. For q≥21 the following failing completions suffice, with all ordinary queries saturated. We may take ordinary capacities equal to q in a failure check. Raising any X capacity by Δ raises its first entry and U by Δ while raising the first maximum by at most Δ. The reverse rule holds for Y.

* For s≤7 use deficits α+1 on each hidden X and first value f=a+α+2 on Y. The latter is at most 13≤q−α−1. Among the four hidden or marker values at most one exceeds q−α−1 and none exceeds q. Even with the full asked X, the first sum is below 3q−α.
* For s≥8 and α≤s−4 split d=α+1 evenly across the two X positions and put f=a+1 on Y. Since 2 min(t−1,a)≥s−3, both X first values are at least max(t,f), and X fails.
* Otherwise β≤3. Put f=β+1 and split d=b+1 evenly. The second entry q−β−1 on Y is at least c_m−t=q−b since b≥4, and at least either split part. Thus Y fails.

If m is hidden, take the fourth query k in X by row symmetry. With ordinary queries saturated the total on the three hidden positions in the first row is 2q−α at baseline capacities. If 2α≤q−3, distribute this total with each value at most q−α−1, obtaining failure. The same holds if 2β≤q−3 in row two. Otherwise both margins are between (q−2)/2 and (q+2)/2. For q≥21 set y_k=3. A pass has d=α, f=0, x_m=q. A failure redistributes the first total 2q−α+3 with every value at most q−α+2, possible since 2α≤q+2. Both asked X first entries reach that bound, so the maximum is at most U−1.

For 4≤q≤20, balanced_mix.py checks these two types directly by enumerating failing assignments at baseline capacities. For m asked, k denotes the fourth query's role. If k is the marker, vary its answer z in [g,q]. Otherwise z=t. Permit a fourth X deficit u≤min(α,z−g) or a fourth Y first value v≤min(β,q−z), as appropriate. A pass uses d=max(u,α+z−q+v), f=max(v,q−α−z+u). These satisfy d≤α and f≤β, with the remaining parts on hidden positions. For m hidden permit a fourth X deficit u≤α and use the preceding pass. When a baseline test fails to find a contradiction it checks every distinct way to increase one hidden ordinary capacity by one. All remaining cases require either q=4 and at least three minima or q=5 and at least four, exactly the finite exclusions above.

## Homogeneous hidden triples

With m and two Y hidden, the fourth query must complete X. Put all deficit α there, using f=0 and x_m=q. Concentrate the q outside first units at a hidden j. If j is ineligible, the second sum on J minus j is below V, where J is the complement of X. The only other competitive second triple includes j and omits some other member of J, since each of the three unchanged entries there is at least q and all entries on X are at most q. Its second slack cost is at least α+q, with equality at q requiring α=0 and a minimum in J. Thus all hidden positions must be eligible except for special X. Exchange rows for Y.


## Root restriction

Take a nonspecial X with root r in X, at least two minima outside X, and an eligible m that cannot replace some i in X minus r. For now also exclude α=q, which is recognized by a special complementary Y at a minimum marker. Thus 1≤α≤q−1 and c_i−α>c_m≥q. Specify y_i=α and saturate the other two X positions. For J outside X define

    z_j=c_j−q−1+α≥0.

As in MAJORITY.md, j can be a marker at this placement exactly when x_j>z_j. Eligibility is z_j<q. When the sum of z is below q all four markers are eligible and all outside pairs safe. For three or more minimum positions outside X we need only the tied pairs. These are also safe if three of the z vanish. Indeed then α=1. If d=0 any outside minimum works. If d=1 a positive entry at such a minimum suffices, and redistributing a tied pair preserves whether its total is positive.

Suppose instead the sum is at least q and fewer than three z vanish. Let k be the first query outside X on these specified replies. Among the other three outside positions let H be the sum and u the least of their z. At least one is minimum, so u=α−1<q and H≥u+1. Set x_k=s=max(0,q−H)≤z_k. We have u+1≤q−s≤H. Build a pass by placing q−s at a minimizing minimum position. We require every outside value to be strictly below q. If s=0 and u≤q−2, place just u+1 there and the remainder at a different outside position other than k.

On the resulting path at least one X has been asked and at least one outside position k has been asked. If two X remain hidden, donate from i to the sole hidden outside position. The donor stays at least q and the recipient reaches at most q. If one X remains hidden, donate from it to the smaller of the two hidden outside positions. The donor stays at least q−1, and all outside values are still at most q−1 since floor(q/2)+1≤q−1. In either case the first maximum drops by one.

If no X remains hidden, only k outside X was asked. Distribute the remaining q−s within the z limits, possible by definition of H. In a disjoint passage i must be in the first witness since x_i>q. The second witness cannot meet U's counterpart V. Indeed, on the remaining two positions of X the second entries are zero, and any three positions in J omit a j with x_j≤z_j, costing at least q+1 in total second slack when α at i is included. This proves the stated root alternatives, also in reverse orientation.

## Second question when α=q

Take a minimum marker, a special complementary Y, and X entirely above minimum, containing the root. Suppose replacing a nonroot i of X by this marker is impossible. Then c_i−q>q. After the saturated root answer the second question cannot also be in X. To prove this prescribe y_i=q, all other X entries full. All three X first entries exceed q. If both first questions are in X, wait until the first outside question k, then answer zero there. A pass places the q outside first units at a minimum different from k. If one X remains hidden there are two hidden outside positions, at least one zero. Donate one unit to it from the hidden X and the first maximum drops. If all X are asked split the q units between two hidden positions. No outside position can then serve as marker since z_j≥q−1, so the second maximum fails as above. This contradiction gives the restriction implemented in opspec.py, and its reverse. Only the saturated first answer must agree with the original probe to restrict its second question.

## Finite pattern implication

Use the family enumeration and preliminary probe of MAJORITY.md. The two last capacities are tied. Every optional group containing marker 5 is therefore forced by interchanging 5 and 6 with the corresponding base state. All other optional groups are invariant under the interchange: the pair retained when replacing a member by 6 must already contain 5. Indeed an optional group from a retained pair not containing 5 must include its replacement by 5 by the definition of movable. Thus testing symmetry before adding the remaining groups is valid. Try each possible minimum suffix of length at least two that leaves the state family invariant.

The special sets are enumerated by zero in balanced.py. A feasible componentwise later triple than a special one has equal sum, forcing each intervening interval of indices tied, with full permutation symmetry, and is special too. Swaps of minima preserve special status. If an earlier outside marker anywhere in the family replaces a member of a special triple, its sum increases by at most q because marker capacities are at most 2q. Whenever an outside minimum remains, the new triple must therefore be feasible with that minimum as marker. Complementary triples across a minimum marker cannot both be special.

First relax the homogeneous leaf checks by granting all triples special status, then by granting the union of candidate special sets. The actual special sets are then tried, including the second-query restriction. The extra bit on a marker answer in equal_min.options and opspec.options only relaxes the probe. Use the plan test of MAJORITY.md with the additional reports and pairs above. The run has 1,979 order-compatible families, 406 potential family and minimum-suffix choices, 185 surviving the second relaxation, 192 rooted special-set choices and zero exceptions. The mixed check has 7,863 asked-marker and 1,751 hidden-marker baseline tests and six tests with a larger hidden ordinary capacity.

## Small finite checks and replay

For q=3,4,5 use fast_small.py with fast_clip.py in the ranges above. They use ENDPOINT_TWO.md with C=2q+2. The sufficient hypothesis for this encoding is that every pass has disjoint witnesses, so in particular no large position has both entries at least q+1. For q≥4 it follows from disjoint witnesses. For q=3 it was proved above for at most three minima. Without large positions there is no hypothesis to check. Every class uses both top-three tests independently and includes shared tail witnesses.

For n>0 the class generator requires the high positions in the first witness and the low ones in the second, filling each witness independently from the tail. Necessity follows from disjointness and the fact that a large entry above q must be inside its witness. Sufficiency follows by those very two witnesses, even if they meet in the tail. Every generated row of a present class thus lifts to an actual pass. Every actual passing neighbor also has disjoint witnesses under the depth hypothesis and belongs to the same class, since low and high are separated by at least two. Hence testing neighbors inside each generated class is exact. When n=0 the two independent tests are the original top-three tests. The q=3 run also checks extra tails with four or more minima and n>0, unused in the proof.

For q=1,2 and for q=3 with at least four minima and at least one capacity ≥8, balanced_tiny.py and balanced_three.py use the following full overlap encoding. Set C=2q+4. A large answer is low if x≤q+1, high if y≤q+1 and middle otherwise. Encode by x, C−y and q+2 respectively. Entries modified by encoding exceed their row slack both before and after. Thus they must appear in any corresponding witness and the outside tests are preserved. At most one middle position occurs, necessarily shared in the exact overlap structure.

A unit step changing a middle position cannot lead to a pass. Both entries there would still exceed q, so both endpoints would have it shared. Its first value equals the total minus q minus the sum of the two first-exclusive capacities. Outside the shared position, every capacity greater than q must be exclusive and saturated in one of the two rows, so none can switch by a unit step, including when q=1. The number of minimum first-exclusive capacities is then fixed as well. This contradicts the unit change. Low and high cannot be joined directly either. Consequently each passing neighbor belongs to the same high set I, middle set D, and residual r equal to the sum of the codes minus C times the number of high positions and (q+2) times the number of middle positions.

For actual capacities a class is present precisely when

    c(I)+r+(q+2)|D| ≤ R ≤ c(I∪D)+r−(q+2)|D|.

With a middle position its actual answer is R−c(I)−r throughout that class. Generate every coded pass by testing the two original outside sums at coded capacities. The class comparison rules of ENDPOINT_TWO.md now compare lower and upper bounds in both directions. In the four-query necessary test the middle answer is refined to include the class index, which determines the actual value. In the five-query sufficient test all middle answers at a position are merged. This keeps both implications valid.

All scripts use only the Python standard library. The downward recursion may shrink a failed four-query family to a smaller failed core, then branch by deleting one member of that core. Every potentially successful subfamily must omit some core member by monotonicity of the fixed marked-pair test.

    python -B balanced.py
    python -B balanced_mix.py
    python -B balanced_tiny.py
    python -B balanced_three.py
    python -B fast_small.py

All five checks print to standard output. The tiny checks cover 252 and 462 tails respectively. The supplemental q=3 check covers 85 tails. The main small checks enumerate 252, 210 and 120 tails, including the unused extra checks described above. Every run finishes with zero exceptions.
