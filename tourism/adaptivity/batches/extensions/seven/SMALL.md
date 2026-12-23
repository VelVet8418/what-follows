# Remaining boundary cases for q at least three

Use EDGE.md and its finite check with the following changes. These give the same conclusion for

    (q,L,K) = (3,3,4), (3,3,5), (3,4,4), (3,4,5), (3,5,5), (4,4,5),
    p=L+K−q.

Thus with LARGE.md and EDGE.md the implication D≤4 ⇒ B₂≤5 holds at B=p+q for p>q≥3 and q≤L≤K, without a capacity cutoff.

## Lower thresholds

Use M,N and U as in the lower-threshold paragraph of EDGE. If U≤3q, a pass needs U≥2p, leaving only p=q+1. Use the easy and hard triples of LOWTOTAL with the original g. We have β≤U−2p≤q−2, improved by one for a triple containing h since its complement has four ordinary members.

A hard triple requires q=4, M=4, N=5, U=12, g=2, since δ=3M+3−U≥3 and β≥g. Here b=3, e=2 and all the hard-triple estimates in EDGE hold, including N<2(q−g+1)=6. Every other case has only easy triples. In these cases every witness member has second entry at least three, even at h by the improved bound, and in the easy failing probe every witness member still has at least two. Thus use the report y_i≥3 and split N+1 evenly over the four outside positions, each part at most two. At most one outside position reports since N≤5. This proves the same premises used by lowtotal.py.

## Mixed leaves

Assume U,V≥3q+1. Keep the necessary simulation in EDGE, except for one possible extra unit on the third ordinary question, described below. Use v₀=floor(q/2) without charges. Now a=L−v₀≥v₀, b=K−q+v₀≥q−v₀ and a,b≥2. Once r+s>0 use the charged choices in EDGE. The arithmetic checks of small.py cover the six slack pairs, the two margins and every allowed charge pair. In particular the charged comparisons may use max(q,p−r) as a lower bound for the charged X first entry and max(q,p−s) for the charged Y second entry.

Only e=2 with min(a,b)=2 needs further care. In this case α=b, β=a, the two required total deficits are b+1,a+1, and neither colour has been charged. If the repeated colour has total deficit at least four, use the usual split. Otherwise suppose Y repeats, with total deficit three and a=2. Exchange rows for X repeating with total deficit three. Both maxima on the prescribed triples are short by one before the subtraction.

* When h was asked in the first three questions, four ordinary positions are available, including the fourth question whose answer is still free. If three are Y, split the Y deficit as 1,1,1. Then all Y second entries are at least p−1=b+1, dominating both the X deficits and q−v₀. If two are Y and two X, split both totals as evenly as possible. The largest shares are at most a and b respectively for Y and X, so both comparisons hold. In either case subtract a unit of each colour at hidden positions to obtain the matching pass.
* Otherwise three ordinary positions are available, two Y and one X. Split Y as 2,1. If either Y capacity exceeds p put two there, making every Y second entry at least p−1=b+1 as above. If the X capacity exceeds p its first entry is at least p+1−(b+1)=2, dominating both Y first entries and v₀. Either comparison proves failure. The hidden positions of both colours have positive shares.

The remaining situation would leave exactly three ordinary positions all of capacity p after three ordinary queries, with h still unasked. Prevent it by the following modification. On the third ordinary question with h still unasked, compute the ordinary charges including the proposed reply. If these are zero, the remaining three capacities are p, both colours remain, min(L−v₀,K−q+v₀)=2 and α=K−q+v₀, charge one unit on this third question in its own colour. This rule uses only the colours already simulated through that question. Indeed the number of unasked X members is known, and all have capacity p, determining α. Thus the binary simulation still applies.

Both margins are at least two here, and the charged entry at least p−1≥q. The usual mixed proof now has r+s=1 and e≤1. If instead two X and h remain hidden, the proof of EDGE is unchanged. When the charged position is the sole queried X, decreasing its first entry can only improve U−x_u−1≥2q. When it is Y, the answer s=1 fits f=max(s,L−q+1). The same argument applies in reverse.

This exhausts the changed leaves. Projections, strict intersections and sufficient plans are exactly those of EDGE. Run python -B small.py for the 93 numerical checks, and reuse edge.py and lowtotal.py unchanged.
