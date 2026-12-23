# Repeated minimum and first slack one

For p=q≥4, L=1 and K=2q−1 the seven-column implication D≤4 ⇒ B₂≤5 holds. This proof uses a finite Python check of abstract patterns, independent of q. It has no Lean certificate. FINITE.md covers q=2,3. Use descending capacities, minimum suffix M, complementary entries x,y, thresholds U,V and totals R=U+L and R′=V+K. A safe pair at a pass admits no feasible unit transfer to a failure.

## Disjoint and shared witnesses

Write X,Y for disjoint witness triples and m for the remaining marker. Set J=T minus X, g_j=c_j−q, α=c(X)−U, s=q−α and β=c(Y)−V=s−g_m. The partition is feasible exactly when α,β≥0. For sufficiency construct a pass with y(X)=α, x(Y)=0 and x_m=1. Thus a feasible X has s≥0 and eligible markers precisely the members j of J with g_j≤s.

If a pass has no disjoint representation, the overlap argument of FINITE.md gives two exclusive pairs A,B and a shared i. Write H=A∪{i}. The two omitted minima have first entries 1 and 0. Hence x_i≥2 and y_i≥q+1, since otherwise one can replace i in a witness by an omission. In particular c(H)>U+q and c(A)+q≤U+q−2.

At any such pass H must be queried entirely. In a hidden triple containing an A position donate a first unit from it to a hidden non-A position. Donation to i lowers the second maximum. Otherwise the first maximum falls since the recipient reaches at most 2. With i and a B hidden donate one second unit from B to i to lower the first maximum. With i and both omissions move a first unit from i to the zero omission, again lowering the first maximum. These contradictions use only a single unit within the three hidden positions.

If a member of B above minimum is hidden with the positive omission, donate a second unit from that B to the omission. The second maximum falls. Consequently at least three positions of J′=T minus H are minima. Indeed if only two were minima, choose the first J′ response to be zero and place the 1 on a different minimum. All three remaining J′ positions must stay hidden, including a nonminimum B and the positive omission. With three outside minima the first J′ query must likewise be the sole nonminimum, since a queried minimum can be given zero.

No A can be minimum. If there are three outside minima, the first minimum query can be treated as outside with value zero, forcing the sole nonminimum of J′ to be queried as well as H. If there are four outside minima, treat the first two minimum queries as outside with values zero. Both arguments use permutation symmetry of the minimum positions and keep a 1 available for a later minimum. In each case at least five queries would be needed. Thus H is entirely nonminimum. If no disjoint partition exists anywhere, every pair of minima is safe at every pass by relocating the only outside unit, and this case is finished.

## An adaptive probe

Use states (X,m) as in ASYMMETRIC.md. Label s≥2 as low and s=0,1 as high. Give ordinary Y answers zero, marker answer one and X answers full, except that at the first X query for a high state use two second units. This fits α=q−s≥q−1. The probe also reveals the role and at an X question the label. This refinement only helps an adaptive solver. Drop each state once either ordinary colour is exhausted before the fourth query.

For a remaining state a hidden X with a hidden Y is impossible. Complete to y(X)=α, x(Y)=0, x_m=1 by putting the remaining deficit on a hidden X. At least one X has been queried by the end since at most two are hidden. Every X first entry is at least 2 by the choice of shift. Moving one first unit from the hidden X to the hidden Y lowers the maximum. With the marker and two X hidden, one X has been queried. Split the remaining deficit, at most q−2, evenly between the two hidden X. Both entries are at least 3. Donate a first unit from one to the marker. Again the maximum falls.

For a hidden marker with two Y and s=0, the last question is X. Complete its answer to y(X)=q. Concentrating the sole outside unit at m passes. Concentrating it at any hidden nonminimum fails. Indeed X is forced since its first entries are at least 2. A disjoint second witness would require a minimum marker carrying that unit. An overlap would require the positive outside unit on an omitted minimum. Thus all three hidden positions must be eligible markers. The initial bitset probe drops this last condition and the refined probe includes it.

## Root exclusions

Suppose s=0, exactly two minima belong to J and the root lies in X. Prescribe second entries q−2 at the root and one at each other X. Give the first J query zero. Place the outside unit at another minimum for a pass. If an X stays hidden it is a nonroot and can donate one first unit to any hidden outside position, lowering the maximum since the donor starts at least at q−1, the recipient reaches at most 2 and all X entries start at least at 2. If all X are queried, put the unit at a remaining nonminimum instead. X is forced, no eligible marker works and an overlap is impossible since all three X second entries are positive.

Suppose Y consists of nonminima, β=0 and the root is in Y. Prescribe Y full in the second row. Outside Y give the first queried position one second unit. Put q−1 second units at a remaining minimum and split q−1 between the other two. This passes, with that minimum as marker. A hidden Y could donate to a hidden outside position below q in the second row, lowering the maximum, since the root was queried, at least one outside position is hidden and each outside entry is at most q−1. If all Y are queried distribute the remaining 2q−2 outside second units with each at most q−2, possible since q≥4. Then Y is forced, no outside position can be the marker because every first entry there exceeds one, and no shared witness can work since all Y first entries vanish. For such Y the complementary partition with marker 6 is feasible by minimum substitution and its s equals β.

## Sufficient two-batch plan

Use first replies 0 or 1 literally. For larger entries report 4 if y≥q and 3 otherwise. In a disjoint pass put z=x restricted to J and D=sum z≤1. Then y(X)=α−1+D, x(Y)≤s−g_m and at most one X first entry can be at most one. Such an entry at i satisfies x_i≥1+s+g_i−D. A report 4 inside X requires s=0, D=1 and a nonminimum position. For the low label the code uses the bound s=2, which permits every outside vector of total at most one and excludes no small X entry that can actually occur.

Pairs within either witness and pairs of zeroes are safe. When D=0 every X and marker pair is safe since X has a unit to spare. For D≤s with an outside minimum, every J pair is safe since a minimum can be marker under any redistribution. A marker and Y member j are safe if the marker is zero, if x(Y)<β or if j is eligible, since the only potentially harmful transfer moves the sole unit from m to j. The script uses a lower bound zero for β when m is nonminimum. If a small X entry h at i satisfies h≤1−D+z_m, then exchanging i and m gives another first witness with the same Y. Its internal pairs are safe. The pair i,m is also safe because moving a unit from X to m only improves the exchanged witness, and the other direction improves X.

In a shared-only pass report 4 at i, 3 on A and the actual outside values elsewhere. Pairs within A, within the minima and among zeroes are safe. The code checks the two necessary capacity bounds for H and A above against comparable disjoint triples. Intersect the safe pairs over all rows agreeing on a first batch. A surviving unqueried pair permits the remaining questions in one batch by the integer-interval argument of FINITE.md.

## Replay

Run python -B one.py with the other files in this directory. The ordered family enumeration is that of ASYMMETRIC.md without its preliminary probe. The low sets are closed under componentwise later triples and minimum permutations. For high triples refine s to zero or one, constant on minimum permutations and nondecreasing on comparable triples. Equality on comparable triples forces equal capacities on every intervening component interval and therefore permutation symmetry. Eligible markers outside both triples are nested by s. Nonminimum markers for s=1 have capacity q+1, forcing the equal block extending to just before M.

The run covers 4,560 ordered family and suffix combinations, 5,218 preliminary survivors with low labels, 128 potential cases, 291 refined label choices and 14 candidates for the root exclusions. None survives. The check uses only the standard library.
