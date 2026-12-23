# Removing the extra minimum-capacity restriction from SHORT.md

Assume p>q and 4≤L<q with B=p+q. Then D≤4 implies B₂≤5. Use SHORT.md and its finite computation, with the following changes. The projected state enumeration, endpoint proof, sufficient plans and root filters are unchanged.

## Low threshold

For U≤3L+3 use LOWTOTAL.md and its program. The changes to the numerical bounds are as follows. With δ=3L+3−U and g=floor(δ/3)+1 a feasible second triple has

    0≤β≤3L+3−δ−c₄−c₅≤3L+3−δ−2p≤L−1−δ.

Consequently δ≤L−1 and p≤(3L+3−δ)/2. Then

    2(q−g+1)−K≥q+L−p−2δ/3≥(L−1)/2−δ/6>0.

Also q−g≥1 and K+1≤4(q−g). A hard triple needs δ+g≤L−1, hence 4g≤L+2, giving b=L−g+1≥g and b+1≤q. For its extra reporting position j one has

    x_j+β≤3L+2−δ−c₅−q+g≤L−1−δ+g≤L.

These prove all bounds used by the easy and hard probes and the outside-pair proof there. Nothing in that finite enumeration requires B<p+q once these inequalities have been established.

## An adjusted first X reply

Assume U≥3L+4. Use the SHORT probe except on the first X question u. Before the marker has been queried prescribe

    y_u=R=max(0,c_u−U+2L+3).

If the marker was already queried with reply t, cap R at w−a, where a=L−t. If it is queried afterwards, prescribe t=max(t₀,L−w+R) instead. Thus in either order

    α′=α−R,  w′=w−R,  t=max(t₀,L−w′),  a=L−t≤w′.

The equality for t in the capped case follows since the cap keeps w′≥a. This uses only previously simulated roles and known capacities. In the ordinary preliminary probe the sole marker h and its answer can still be simulated without querying a new ordinary colour.

The two X companions of u have combined capacity at least p+q≥2L+3. Hence R≤α, and if R>0 then R≤2L+3−p≤L+1 by α≤p when m=h and α≤q otherwise. The charged first value reaches L+1 by the threshold bound. With no cap binding we have U−x_u−1≥2L+2, so the two companion positions can absorb α′+1 second units while keeping both first entries at least L+1.

For a hidden marker no cap binds. The two-X homogeneous proof and the mixed proof with fourth X therefore use α′+1 on the two available X, with a positive deficit on the hidden one when needed. The two-Y homogeneous proof finishes y(X)=α by charging the last X only α′. For α≤q all second entries in X remain at most q. For α>q, necessarily m=h, both deficits are at most α and the first charge at most q. In the β=0 case at most one of them can improve a reduced Y entry. This proves the identical marker rules.

## Mixed leaves after a marker response

Use the passing and failing deficit formulas of SHORT with w′ and α′ in place of w and α. These deficits are additional to R at u. A leaf with two hidden X and no binding cap has already been justified. If the cap binds then α′≤w′=a. For this leaf it suffices to keep both hidden X first entries at least N=max(t,a+1). The two capacities sum at least 2L+3, or 2L+4 for m=h. If N=t their available deficit is at least 2a+3. If N=a+1 it is at least a+1 because 3a≤2L when m≠h and 3a≤2L+1 when m=h. Here a≤ceil(L/2) and a≤floor(L/2)+1 respectively. This accommodates α′+1.

For a repeated Y the single-X first failure uses the same bound T₀. If w′<L−t₀ then the hidden first value after α′+1 is at least q−w′−1≥L−w′=t and t≥ceil((a+1)/2), so this first failure always works. In the other cases D=r−w′ is increased by R. In particular the second failure requires β+R≤T₀ and the separate charged second entry is dominated by all Y entries. Indeed R≤T₀ and Y entries reach q−ceil((T₀+1)/2)≥T₀, also for the exceptional split 1,1. The ordinary-marker comparison c_m=b+D in SHORT becomes c_m=b+D−R, only improving the bound. When D=t and β=0 the same two-unit split works, since w′≤w and y_m≤b. For the marker h the original bounds only improve.

## Mixed leaves with hidden marker and fourth Y

Use r,b as before and D=r−w′, u=r−α′=D+β in the notation of that leaf. The symbol u here denotes a number, distinct from the earlier query index. The hidden first sum at fourth answer z is still u+L−z. Both first-failure constructions apply since L+1≤q. In the interval constructions the hidden second sum is now W−R, where W=p+q+b−L. Use lower bound max(0,H−R) and the same upper bounds as before. The lower and upper sum comparisons remain valid. For the two-hidden comparison the sum of the two is at most W−H as before. For the one-hidden comparison the charged second entry cannot displace either queried Y since R+β≤u≤floor((L+2)/2)≤q. The zero-hidden comparison follows from the same upper bounds on the extra X entries. In the last case b=q and p−q≥L−2 the argument again gives β=0. Now c_m=q+D−R≥p, so the failing second value at m only decreases and the passing replacement of h still works.

In these arguments reducing an ordinary capacity to baseline for a mixed calculation means keeping R fixed. The charged queried position itself may be kept at its actual capacity throughout. Its second value R is fixed and its first entry reaches L+1. The two-X argument uses the actual combined capacity instead of reducing either of the two available positions.

## Root test

At a root requiring the SHORT exclusion distribute α in X so that each first entry reaches L+1, and one nonroot entry reaches L+2. This is possible by U≥3L+4 and c_i≥p≥L+2. When two X remain hidden the larger donor can transfer to the remaining hidden outside entry. When one X remains hidden donate to the smaller of two hidden outside entries, at most floor(L/2). The first maximum drops by one in either case. For the all-X-queried failure there is no shared-only exception, because at least two eligible markers imply α≤q and nonlooseness gives p−L<α, ruling out p≥q+L.

## Replay

Use the original short.py and lowtotal.py from SHORT.md and LOWTOTAL.md. The numerical supplement python -B charged.py directly checks 149,110 charged baseline inputs, 149,110 repeated-Y failures and 298,220 hidden-marker comparisons. It also checks the repeated-X construction on 148,943 of those baseline inputs whose available capacity already suffices. The other inputs require the actual two-capacity inequality proved above. These sample counts do not replace the unbounded inequalities.
