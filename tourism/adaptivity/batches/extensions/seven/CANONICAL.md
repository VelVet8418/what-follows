# Omitting the smallest capacity

Use the seven-position model and the notation of README.md. Write p for the sixth-largest capacity, q for the seventh, B=L+K, h for the last position, and S for the other six in decreasing capacity order. In this note p≥3, L,K≥1 and q≤B<p+q. A canonical pass means one admitting disjoint witnessing triples X,Y on S. Assume every pass is canonical. Then D≤4 implies B₂≤5.

This assumption is automatic in the unbounded range

    B=p+E,     0≤E<q,     min(L,K)≥q+E.

Indeed witnesses cannot meet since their union would omit capacity at least p+q. If they omit an ordinary position m, all outside-witness entries except the two entries at m have total at most B−c_m≤E. Thus x_m≥L−E≥q and y_m≥K−E≥q. Replace h by m in the witness containing h. More generally it suffices to check all feasible partitions omitting an ordinary m. If h is in the first witness, it suffices that c(Y)−V≤L−q, since y(Y)≥V gives x(Y)≤c(Y)−V≤L−q. Replacing h by m gives first sum R−x(Y)−x_h≥R−L=U and leaves Y unchanged. For h in the second witness use c(X)−U≤K−q.

## Canonical states

Let W=B−q<p. For X a triple in S, put α=c(X)−U. Its complementary triple Y has c(Y)−V=W−α. The possible X are exactly the family F with 0≤α≤W. Given t=x_h put a=L−t and b=K−q+t. Any t with 0≤t≤q and a,b≥0 works for every member of F. The requirements on the two deficits d=y(X), f=x(Y) are

    0≤d≤α,    0≤f≤W−α,    d−f=α−a.

These imply d≤b and f≤a. The smallest solution d=max(0,α−a), f=max(0,a−α) always works. Each deficit fits at one arbitrary position of the correct colour. Ordinary positions are strictly ordered by first entries because every X value is at least p−b>a and every Y value is at most a. Thus observing h and some ordinary positions identifies their colours on a pass.

Write low for the states α≤K−q and high for α≥K. These are disjoint. Two ordinary positions of one colour are always safe to leave unread, since their combined sum stays fixed. A Y position and h are safe for a low state, since d+y_h≤α+q≤K and X is unchanged. An X position and h are safe for a high state by row exchange.

## Necessary probe

Pad an adaptive tree to four distinct queries. Answer ordinary X full and ordinary Y zero until either colour is exhausted, using a common t at h when queried. Whenever both colours have unasked members the above realization supports these answers. A prefix of three ordinary questions exhausting one colour may stop immediately. The fourth question is chosen before its answer.

A hidden triple with both ordinary colours is impossible. First suppose W≤p−2. Use the smallest solution and place d and f on hidden i in X and j in Y. Increase them together by min(α−d,W−α−f)+1, transferring that many first units from i to j. The resulting d',f' have sum at most W+2≤p, so the transfer fits and x_i≥x_j afterwards. All other ordinary X remain full and ordinary Y zero. Any canonical witness must consist of the three largest ordinary first entries and must strictly separate the two colours. Thus no different partition can rescue the failed original margin.

For W=p−1 the same proof works if α≠b since the two original margins differ by α−b and d'+f'≤W+1. If h is hidden choose t with α≠b after the last question is selected. The interval [max(0,q−K),min(q,L)] has at least two integers since W,L,K,q are positive. Otherwise fix a common t with a,b≥1. Such a t exists because W≥2 and each of L,K is positive. Explicitly, max(0,q−K+1)≤t≤min(q,L−1). When α=b take d=α and f=W−α=a, both positive. Of three hidden ordinary positions one colour repeats. Put its deficit on one member and transfer one unit across a pair involving the other member instead. The deficits on this crossing pair after transfer total at most W+1=p. The unchanged third hidden entry is still strictly on its own side of the original cut and the crossing pair cannot reverse order. More precisely every X first entry remains at least every Y first entry. The only changed comparison between the recipient and an unchanged X, or the donor and an unchanged Y, uses deficits totalling at most W+1. Hence no changed partition can pass.

If h and two ordinary Y remain hidden after three mixed initial ordinary replies, the last question completes X. If α>K−q, choose t=min(q,L), d=min(α,b), f=a−α+d. Put d at the last X and f at one hidden Y. This passes. Transfer t first units from h to the other hidden Y. At t'=0 a canonical pass would need all X first entries strictly above L. Every original Y has at most L, forcing the original partition, yet d+q>K. This proves low is necessary. The opposite orientation requires high.

The recursion probes in check_small_slack.py therefore applies. With three ordinary positions free it may stop when every surviving state is monochromatic there. This covers the case of a third reply exhausting a colour. Otherwise it may continue with a fourth ordinary position, a relaxation if h was already asked. With two ordinary positions free it must have their common colour and the corresponding low or high condition in each state.

## Two batches without reading h first

First try asking h and at most three ordinary positions, finding two unread ordinary positions of equal colour in every state matching the observed ordinary colours. For the remaining cases try at most four ordinary questions without h. For any fixed answer vector the compatible intersections of X with the asked set form either a single set or two sets differing by exactly one index.

Indeed two incomparable sets would force opposite strict orders on two observed first entries. If two comparable intersections differ by at least two indices, those positions together have second sum at most K in the larger state and first sum at most L in the smaller state. Their total capacity is at least 2p>B, impossible.

Suppose the larger intersection comes from X and the smaller from Z, differing at i. Then X cannot be low since y_i≤K−q and x_i≤L would give c_i≤W. Similarly Z cannot be high. Moreover

    c_i ≤ α_X + W−α_Z,       c(Z)−c(X minus i) ≤ W.

Thus the first two sorted indices of Z cannot both be at most the corresponding indices of X minus i, since the third capacity of Z is at least p>W. For each pair of possible intersections the program retains the union of endpoints of every compatible pair of states. Every state in a genuine two-intersection answer group has such a partner. The singleton case is tested separately. A common safe pair in each retained union permits asking all other positions in batch two. The existence of a passing completion then forces every completion to pass.

## Reproduction

Run python -B canonical.py in this directory. It uses check_small_slack.py only. The family of ordinary triples is a difference of nested componentwise ideals, high is a restricted ideal, and low the relative complement of a restricted ideal. Enumerating all these choices covers the numerical families. The run gave 933 preliminary families, 144 requiring orientations, 1,852 surviving orientations, 118 cases needing the extra comparison of sorted indices and zero exceptions.

The canonical assumption must still be checked. In particular this does not resolve every case with B≥2q or the possibility B≥p+q of overlapping witnesses.
