# Review of the long-prefix two-batch argument

20 December 2026 · Independent AI reading of [the frozen draft](read.md), backed by [a finite check](check_long.py). No peer review or machine proof is implied.

**Verdict.** I found no counterexample to either the inequality or the stated rule for the second batch. The argument is convincing under the integer threshold convention and the previously established prefix bound. My main requests are to state that convention, scope one local assertion and specify when two adaptive replies become irrevocable. This review concerns the long-prefix argument. It does not cover a separate short-prefix theorem.

Reviewed LF-normalized SHA-256
`087c2f548d85d9ed39b3e5c44c8f89eac5a5e78364530768b1f41328e5781f86`

## Points to clarify before circulation

1. **Lines 7–13 and 41.** Specify integral $R,U,V$ and $0\le R\le\sum_i c_i$. Alternatively replace each real threshold by its ceiling before any argument. Crossing an arbitrary real threshold need not put the old peak at $U-1$. For instance a move from peak 3 to 4 crosses 3.5. With integer thresholds every newly successful witness gains exactly one.
2. **Lines 79–83.** Continue explicitly under $q\le r-1$ and $u>0$. Then $l\ge u>0$ and balancing gives the lower bound $T$ on all companions. The condition $u>0$ by itself would allow $q=r,l=0$. In the overlap case of line 91 the shared large companion separately supplies the missing donor. There is no need to appeal to that assertion for disjoint $A,Y$ with $q=r$.
3. **Lines 162–164 and 204–218.** In §3 the last-reply reduction is made *before* responding at block count $m_0$, only if neither special has yet been queried including the present query. In §4 the first tail query fixes the tail assignment for all subsequent tail queries. At exactly $m_0-1$ previous queries in $M$, no prior tail query means the penultimate reply was $T$, leaving $q$ hidden. This is why increasing it is legal. Making those timing facts explicit helps avoid a reading that revises an observed answer.
4. **Line 291.** Keeping $F$ fixed is needed for the witness exclusion in lines 293–297. In the auxiliary normal configuration of line 291 the value at a member of $F$ may change if it was the only smallest companion and $t>s$. Only the candidate set $Y$ must survive that exchange. State that “keep” refers to the initial assignment in this paragraph. In the actual exclusion argument the new failure preserves $F$ exactly.

## Stress points in the reasoning

- **Which witnesses survive?** A second-row witness at failure need not initially omit $i$. Replacing it with a spare works because $i$ is outside $E$, leaving at most $h+k-2$ occupied positions of $E$. A chosen witness omitting $i$ then survives the exchanges and balancing. Later uniqueness concerns that retained witness. It does not presume the entire history of the original transfer was unchanged.
- **Rule II at the two last positions.** When $j$ has been seen and all ordinary entries are zero, returning $z-1$ releases the required unit. Otherwise a positive last ordinary entry supplies it. In both cases the failed peak remains exactly $U-1$. When there is no ordinary entry and a movable companion remains, the draft switches to the dedicated $g=0$ arguments. I found no use of the unrestricted rule there.
- **Unique witness with synchronized companions.** In §5 the two candidate companion sets admit a common allocation on their intersection because the minimum of the two displayed upper bounds is at least $|I|T_*$. A question in their symmetric difference forces a choice excluding that queried position. If no such question has occurred, an exclusive companion is still hidden whichever choice is made. The independent block can therefore exhaust without exposing every donor by depth $g+h$. The hidden zero is a separate position.
- **Capacity gaps after returning to the original transfer.** Equation (7) is strongest for the smallest permitted $F$. The overlap in line 297 leaves at least $g+|F\cap Y|$ spare positions after filling all companions. One such position suffices for $J\le s$. This avoids assigning extra mass to the challenger. In the exceptional $s=1$ case the argument needs the exclusion for a smaller $F$ when a fixed value of one is donated. Only the retained members of $F$ are used afterward.
- **Returning the answer.** On a branch with a compatible transfer, the case $e=0,\rho>0$ cannot simply be reduced to $x_p\ge T$. A replacement by $p$ can matter. The residual total $T+J$ forces $x_w\ge T$, hence $w=b$, and the replacement test uses known entries. On the other branches the absence of a compatible transfer makes asking $b$ sufficient by connectivity. This analysis requires only one compatible transfer chosen per initial answer.

## A family exercising the external-companion exception

Let $2\le h\le k$, $g\ge0$, $b\ge2$. Take $k$ columns of capacity $b+2$ (the set $W$), then $h+g$ of capacity $b$, then one column of capacity one. Set

$$
R=U=b(h-1)+1,\qquad V=k(b+2)-1.
$$

The first row must have support at most $h$. The second must use $W$, since a replacement loses at least two units of capacity. Equivalently $x(W)\le1$. Query all $h+g$ columns of capacity $b$. If at least two units remain, a passing row would have exactly two remaining, one in $W$ and one in the tail. The queried mass $b(h-1)-1>b(h-2)$ would require at least $h-1$ additional positive positions. If zero or one unit remains, the support size is known and $x(W)\le1$.

At the last capacity-$b$ column $p$, fill $h-2$ earlier capacity-$b$ positions, put one unit in $W$, and leave all other earlier positions zero. The pair $(x_p,x_{\rm tail})=(b-1,1)$ fails while $(b,0)$ passes. Thus $P=h+k+g$ and the known prefix bound gives $D=h+g$. The external companion at $W$ has $e=s=K=1$, $J=0$, and $t=b-1$. This includes $s<t$ whenever $b>2$. The exception is a real case even for large ranks.

## Finite check

Run `python -B check_long.py` with the frozen draft beside the script. The program imports no project solver. It enumerates integer rows in lexicographic order, detects the shortest sufficient prefix at adjacent changes of label, and tests the existence of a depth-$P-r$ tree by recursively partitioning surviving rows on every possible coordinate. In critical cases it rejects depth $P-r-1$, inspects every decision-changing boundary transfer, and computes the common witnesses from actual failures. For every common choice of $b$, it partitions all feasible rows by the exact two-batch transcript and checks that each terminal group has one label.

| Cases | Parameter settings | Long prefix | Critical | Boundary moves | Omission choices | Terminal groups |
|---|---:|---:|---:|---:|---:|---:|
| Grid | 40,240 | 4,618 | 29 | 64 | 59 | 2,143 |
| Additional selected instances | 13 | 13 | 13 | 90 | 43 | 84,666 |

The grid uses 5–8 columns, sorted positive capacities at most 6, total at most 14, $1\le R\le\lfloor\sum c_i/2\rfloor$ and all ordered ranks at least two with $h+k<m$. Each row test is represented by its minimum attainable peak and one above each attainable peak below the maximum. A permanently failing row gives $P=0$. Different parameter settings can yield identical decisions. Terminal groups are counted separately for each instance and omission.

The selected cases extend through $(h,k)=(4,4)$ and include $g=2$, a positive reserve, two tail positions, an external companion and both orientations. For $(5,4,4,2,1)$, $R=8$, $h=k=2$, $U=V=7$, both orientations occur. The script checks implications for encountered boundary transfers and the final branch rule. It does not replay every adversarial contradiction or validate the earlier prefix theorem in general.
