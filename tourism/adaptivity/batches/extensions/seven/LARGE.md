# The boundary with one slack at least 2q

Assume p>q≥3, B=L+K=p+q, both slacks at least q and at least one at least 2q. With the notation of EDGE.md, D≤4 implies B₂≤5 without a capacity cutoff. This is a paper proof with a standard-library finite check. It uses EDGE.md and STRICT_INTERSECTION.md, including the interior strict-pass argument. No low-threshold computation is needed.

## Forced structure of an endpoint

Take the orientation of the first exceptional case in STRICT_INTERSECTION, so K≥2q. We allow L>K when both slacks are at least 2q. In this orientation an endpoint has

    X=A∪{k},    S−X=C∪{m},    c_m=p,
    x_h=0,   x_m=L,   y_m=K−q,   x_k>L,   y_k=K−q+1.

A and C are full in their respective rows. The first triple X and the second C∪{k} are tight. Write α=c(X)−U=K−q+1. In particular c_k≥p+2. Each such assignment is a pass with unique intersecting maximizing triples.

Every successful depth-four tree must query exactly X∪{m} on this pass. To see this consider any three hidden positions.

* A member of A can send a first unit to any member of C or to h or m, reducing the first maximum by one since p≥L+q. With k instead, send a second unit from k to this A member, reducing the second maximum by one. The runner-up m can only tie the reduced second value.
* A member of C paired with k can receive a first unit from k, reducing the first maximum by one. Paired with m it can receive a first unit from m, reducing the second maximum by one since the new y_m only ties y_k and c_C at each C position is at least p≥y_k+2.
* The triple {k,m,h} allows a first unit from k to h, reducing the first maximum by one.

Consequently only C∪{h} may remain unread. These three positions have first values zero. Two endpoint passes requiring different query sets cannot agree on the intersection of these sets, as the first query outside the intersection would have to be correct on both.

Fix j in C. We first have c_k>c_j. Equality would allow swapping k and j to make two indistinguishable passes on the intersection just described. If c_j>c_k, use j in place of k with the same first entry and increase its second entry by c_j−c_k. Put k in C, fill its second entry and change h,m to first values 1,L−1. Totals are preserved and both witnesses remain tight. The new shared entry has first value at least L and second value at least K−q+2, strictly exceeding both omissions in both rows. This contradicts the interior lemma, since 2≤L−1≤p−2.

Now take i in A. Equality c_i=c_j again contradicts the forced query sets by swapping i and j. If c_i<c_j, exchange their roles and subtract c_j−c_i from x_k, adding it to y_k. The new first entry at k is

    c_k−c_j+c_i−(K−q+1) ≥ 1+p−(K−q+1)=L.

Again choose first values 1,L−1 at h,m to get the same interior contradiction. Thus every capacity in X strictly exceeds every capacity in C, and hence exceeds p. If a member of C has capacity p, swap it with m. The two required query sets differ but their common answers on X agree, also impossible.

It follows that X is the unique largest-capacity ordinary triple, P={m} is a singleton, and F minus the low family consists exactly of X. The opposite endpoint would require some triple with α=K−1, which exceeds K−q+1 for q≥3. The two orientations therefore cannot occur in the same problem. If both slacks are at least 2q choose the orientation with the displayed endpoint when present. Otherwise orient with K≥2q, as the reverse endpoint is then impossible.

## Adaptation of the necessary probe

Since p≥2q a pass implies both thresholds exceed 3q. Indeed each row outside its maximizing triple consumes at least zero and the other threshold is at most the three largest capacities. Thus U,V≥c₄+c₅+c₆+q−B=c₄+c₅≥2p.

Use the compulsory replacements from EDGE. The contradiction there is interior, with h,m having first entries 1,L−1. In particular it is valid even when endpoint passes are allowed. The same holds after reversing the rows.

Keep the EDGE charges. As α≤p and α−r≥2p−2q−1 whenever r>0, a positive charge is possible only at p=2q and then r=1, α=p and β=0. The symmetric statement holds for s. Thus r+s≤1. For mixed hidden leaves without charges use v=0. We have a=L≥3, b=K−q≥q≥3, a≥v and b≥q−v. With a positive charge L=q and K=2q. Choose v=1, giving a,b≥1 and satisfying both doubled cutoffs. The mixed-deficit proof of EDGE applies unchanged. The choice depends only on the charges already made at the time h is queried.

For h and two hidden X members and X not high, take f=max(s,L−q+1)=L−q+1. Answer the last Y with f−s, put x_h=q, and require every first X entry to be at least t=max(q,f). The already queried X entry is at least t since r≤1 and p≥2q, p−f=K−1. The two hidden deficits must total α−r+1≥1. When f≤q their available capacity above t suffices by U−x_u−1≥2q as in EDGE. When f>q their combined capacity above t is at least 2(p−f)=2(K−1)≥K≥α−r+1. Thus the same failure and one-unit passing transfer apply. The reversed case is identical.

## Sufficient plan

Disjoint passes are treated by EDGE. Type − is impossible since 2(q−v)>K is impossible. Type + is impossible when L≥2q. Thus if L>K no disjoint noncanonical type arises.

For the additional endpoint state use X, m and side −, so a read of h separates it from type +. Its certified unread pairs are those in A, those in C∪{h}, and {m,h}. The last pair preserves the two tight intersecting witnesses. Each endpoint has x(X) entries strictly larger than L and every projected state's x(S−X) total is at most L. Hence on any shared first report the endpoint's X intersection is contained in every other state's X intersection. The same capacity argument as in EDGE bounds the difference by one, since y(X)=K−q+1≤K and x(S−X)=L.

In the difference tests an endpoint may only be the smaller state. It is neither low nor high. Every larger state's difference entry has the same x_i≤L at the endpoint, and β_endpoint=L−1 bounds x_i unless i=m. The comparison for a read of h and c_i>p still holds, since x_i≤L−v at the endpoint with v=0 and every coexisting larger state is canonical. These facts justify all unchanged compatibility tests in large.py.

## Replay

Run python -B large.py with majority.py and check_small_slack.py unchanged from EDGE. All indices are zero-based. The finite check uses the same compulsory replacements as EDGE and adds all three possible choices of k whenever the necessary endpoint structure holds.
The full run gave 1,376 families, 933 preliminary survivors, 23,630 orientations, 1,738 plans and zero exceptions.
