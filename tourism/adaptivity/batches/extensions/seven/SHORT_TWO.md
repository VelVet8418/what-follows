# Unequal smallest capacities and L=2

Assume p>q≥3, L=2 and K=p+q−2. Then D≤4 implies B₂≤5. Use SHORT.md, CHARGE.md and the role conventions of THREE_SHORT.md. This is an unbounded paper proof with a finite Python implication check. For U≤9 the low-threshold inequalities of CHARGE apply verbatim, with δ≤1 whenever a pass exists. Henceforth U≥10.

## Strict passes

Use STRICT_INTERSECTION.md with x_h=v, x_m=2−v for 0≤v≤2, so y_m=p−2+v. Write A,C for the exclusive pairs and k for the shared position. Strictness means x_k>max(v,2−v), y_k>max(q−v,p−2+v). In particular c_k≥p+2.

At v=0 the required query set is exactly Q=A∪{k,m}. The argument of LARGE works even for y_k>p−1. An A member can donate to C,h,m since its first value is at least four, or receive a second unit from k. A C member can receive a first unit from k or m. In the latter case its second entry stays at least p−1, and the new omitted second values are at most p−1, so the second maximum drops by one. The triple k,m,h fails by first donation from k to h. These claims concern possible hidden pairs within a triple. They leave only C with h. Consequently C contains no tied member, since swapping it with m would give distinct forced sets agreeing on their intersection.

At v=1 we have x_k≥2 and y_k≥p. A hidden triple meeting A fails by the same moves. With k and C transfer a first unit from k to C. With k,m,h use a transfer to h in a row where the difference is at least two, as c_k−q≥3. With C and h move a second unit to h since q−1≤p−2. With a member of C of capacity above p and m transfer a second unit to m, decreasing the tight second maximum. Thus only C with m can be hidden, and only when both C members have capacity p. The forced set is A∪{k,h}. Swapping a tied A member with a C member would contradict this set, so P=C∪{m}={3,4,5}. Also x_k=2, since a larger value would allow v=0, which forbids ties in C.

Every strict v=2 can move to v=1 with x_k≥3, impossible. A strict v=0 with y_k≥p can likewise move to v=1. Thus the remaining endpoint v=0 has y_k=p−1 and p≥q+2. The exchange argument of LARGE now applies. Replacing k by a strictly larger C member gives a strict v=1 with the old nontied k in the new C. Once k exceeds both C members, exchanging an A member with a strictly larger C member gives a strict v=1 since the new x_k≥1+p−(p−1)=2. The unchanged C member is nontied. Both contradict the necessary form at v=1. Equalities contradict the forced sets directly. The endpoint therefore has the exact structure of SHORT, with K≥2q.

## Probe and charge

Use CHARGE with t₀=0 when m=h and t₀=1 otherwise. The ordinary preliminary simulation, homogeneous hidden-marker arguments and fourth-X argument with hidden marker are unchanged. In the two-hidden-X mixed case after a marker answer, the uncapped charge permits both X first entries to reach three as before. With a binding cap and ordinary marker we have a≤1, so N=max(t,a+1)≤2 and two capacities summing to at least seven suffice.

For a binding cap with m=h, t=0 and w′=2. A binding cap requires 7−p>p−2, hence p=4 and q=3. The uncapped charge is at most three, so it must equal three. Since the two companions have capacity at least four this forces α=4 and both capacities four. The actual charge is two. Take additional X deficits 1,2 on the two hidden X and three first units on the hidden Y. Then every second entry outside Y is at most three, and the reduced Y position cannot be replaced to reach V=c(Y). This fails. The usual pass has no additional deficits and no first units on Y.

## One hidden X

Use u=r−α′, e and Δ as in THREE_SHORT, with r the hidden X baseline capacity. Thus

    u=β+R+e+Δ·[m≠h and the hidden X is not h].

For u≥3 after a marker answer, give the hidden X deficit α′+1 and split a+1 first units evenly over the hidden Y. Its first entry u−1 dominates the marker and both shares. This fails the first maximum. With the marker hidden and fourth Y, reply zero and take u−1,1,2 on hidden X,Y,m to fail, or u,0,2 to pass.

For u≤2 run short_two.py. The solve and hidden comparisons and corresponding passing assignments are those of THREE_SHORT. Use q=3 and Δ=1,2, with t₀ as above. For m=h we have w′≥2, and for ordinary m we have w′≥1, so the prescribed marker answers are stable. The extension to larger q increases the first threshold by two and the second by three. Add one first unit to each of the two queried X positions and leave all other first entries fixed, increasing either maximum by at most its threshold increase. For Δ beyond two the minimum must be the marker or hidden X. Increasing p alone then has the same threshold changes, so the same extension applies. Ordinary capacities beyond baseline lift by adding their increases to the corresponding witness row as in SHORT, keeping the charge fixed.

All six exceptional hidden-marker comparisons have β=0 and h in Y. Give the fourth Y one first unit. For a pass use u+1,0,0 on hidden X,Y,m, replacing h by m in the second witness. The gain in capacity is at least one.

* For Δ=1, h is the hidden Y. At baseline use 1,0,u to fail. The three hidden second entries are q,q,q−R since u=1+e+R. The queried Y entries are p,q and the charge is at most one. The maximum is p+2q<V=2p+q.
* For Δ=2, e=R=0 and u=2. Use 1,1,1 to fail. The four remaining first entries including the fourth Y are all one, whereas the threshold needs another two after the queried X.

The replacement witnesses survive ordinary capacity increases, as the omitted h and the marker stay fixed.

## Plans and root test

The ordinary probe above is independent of any strict passes. If a strict v=1 occurs then every triple A∪{j} with j in P has margin p−2, since x_k=2. The interior routine checks all tied-suffix invariant feasible and low families passing the ordinary probe with P={3,4,5}. In each case containing those three low triples the full family is exactly those triples. Every canonical pass therefore has A in its first witness. Type − is excluded by low status. A type + projection omitting a member of A would admit substitution by another tied position, producing a feasible triple missing that member of A. Hence its true first witness also contains A. Every other strict pass must have the same A by the same three-triple argument, and the endpoint requires a different tied suffix. Leave A unread on all passes.

Otherwise use the original projected plans and endpoint check in SHORT. The root exclusion from CHARGE still holds. In the all-X-queried failure, any shared-only pass would require an endpoint with p≥q+2, whereas α≤q and α>p−2. In the strict v=1 case already handled above the root exclusion is unnecessary.

## Replay

Run the original lowtotal.py and short.py and the supplementary python -B short_two.py with the original helpers. The supplementary run checks 171 asked-marker cases and 57 hidden-marker cases, including three replacements of each exceptional kind. The tied-suffix enumeration gives 11 patterns, three with the required interior triples, and zero exceptions.
