# A charge at the first observed member of X

Use the notation and proofs in the two accompanying SPREAD notes with the changes below. For seven positive integer capacities we prove D≤4 implies B₂≤5 whenever

    p>q,  1≤L≤K,  L<q,  B=L+K<p+q,  U≥3L+4.

This is a paper proof with a finite Python check. Use [SPREAD](SPREAD.md) and its [endpoint supplement](SPREAD_ENDPOINT.md) for the unchanged parts. Here t=p+q−B. If no partition exists the predicate is constant. The proof does not require B>p. At B≤p a feasible marker m still has w≥0, and the uncharged mixed-leaf proof uses only t≥2 and w≥0 together with the stated capacity bounds.

## Reading the first batch

Report precisely the positions with first entry greater than L. All reports belong to X. There is at least one report since x(X)≥U>3L. Three and two reports use SPREAD unchanged, except that the bound ruling out two misses is discarded.

If u alone reports, then c_u+2L≥U. Each index v≤u together with any two other positions therefore attains the first capacity threshold. In particular, for every partition with v outside Y, every way of selecting its marker outside Y and different from v gives another feasible partition. The loop forming cand tests this implication using only the mandatory partitions m=6 as sources. A failure at v rules out every u≥v. For a specific candidate with sole report u in X, the code also checks the implication at the actual partition. It permits just the pairs within X or within Y. Either pair preserves both witnesses on redistributing its fixed sum. The test for a superset of optional groups still works since the mandatory sources never change and adding partitions only makes the required conclusions easier to find. Thus every actual report remains represented in the superset.

## Simulating a depth-four tree

Use the reduced partitions and the three reply colours of SPREAD. If m is seen before X, continue its original uncharged simulation. Otherwise on the first observed member u of X prescribe

    y_u=r=max(0,c_u−U+2L+3).

All later X replies are full and Y replies have x=0. For X={u,i,j}, r≤α since c_i+c_j≥p+q≥2L+3. In addition x_u≥L+1 since U≥3L+4. The charge is determined entirely by the index and the reply history. When m is first queried the charge has already been determined, taking it as zero if no X was queried. For a mixed hidden triple with m unasked, the first three questions include some X unless the state was already dropped. In all cases the marker reply can be chosen consistently as follows.

For r=0 use SPREAD for t≥2 or SPREAD_ENDPOINT for t=1. The endpoint proof only needs p≥q+1, L≤q−1. In its last case b≥1 since either m=h and p−1−ceil(L/2)≥1, or H=0 with even L and q−1−L/2≥1. If m and two X remain hidden use the separate proof below even when r=0.

For r>0 replace α,w,B,K in the mixed-leaf simulation by

    α₀=α−r,  w₀=w−r,  B₀=B−r,  K₀=K−r.

In particular α₀+β=w₀, and the total deficits d,f on unread ordinary entries now satisfy x_m=L−α₀+d−f. The two cutoffs for the marker reply become L+c_m−p ≤ 2v ≤ n+L−w₀−1. Their difference is n+p−B₀−1≥1. The upper bound is at least 2(L−w₀) since n≥L+1, and is positive since n−w₀≥2. When c_m−p>L choose v=L and omit the lower cutoff, as w₀<q−L and n≥q. Otherwise the lower cutoff is at most 2L. This proves existence in the same interval [max(0,L−w₀),L] and requires no comparison of K₀ and L.

With a=L−v and b=w₀−a take d=max(0,α₀−a), f=max(0,a−α₀) until one colour is exhausted. For mixed hidden i in X and j in Y, the usual simultaneous increase gives d′+f′≤w₀+2≤n, d′≤α₀+1 and f′≤a+1. If α₀≤b then x_i≥v and x_i≥f′, and the charged x_u≥L+1≥f′,v. Thus X still maximizes with sum U−1. If α₀>b then f′≤a and y_j≥p−a≥c_m−v. Also y_j≥d′ and y_j≥r since r+a≤w<p. Thus Y maximizes with sum V−1.

For a hidden marker and two X, the first three replies on a surviving state already include the sole observed X member u, since otherwise all three Y were read. Put x_m=L and distribute α−r on hidden X for a pass. For failure put x_m=L+1 and distribute α−r+1 on them leaving each first entry at least L+1. This fits because

    c_i+c_j−α+r=U−c_u+r≥2L+3.

The first maximum is U−1. This excludes the same orientation in the preliminary six-position probe. In that probe m=h is fixed, so a marker question gives a known reply given the earlier colours, and can simply be skipped.

For a hidden marker and two Y, the fourth question completes X on a surviving state. Put the remaining α−r on the last X member i. Both other X members have first entries exceeding L, so neither can be replaced by the outside concentration of L units while retaining U. All second entries on X are at most α. The ineligible-position argument of SPREAD follows verbatim with y_i≤α in place of equality.

Finally the independent first-question argument in SPREAD uses U≥3L+4 directly and a larger nonroot capacity at least p≥L+2. It does not use the simulated replies. This covers every use of the former three-capacity hypothesis.

## Replay

Run python -B dynamic.py here. The helper files are majority.py, visible.py and check_small_slack.py. The accompanying SPREAD.md and SPREAD_ENDPOINT.md are references for the unchanged arguments only. The present check adds the single-report cases to the program used in those notes.

The completed run returned 1,376 families, 479 preliminary families, 104 expanded families, 9,568 patterns, 3,470 residual patterns, 364 order-compatible patterns, 3,522 loose choices, 32 tie checks and zero exceptions.
