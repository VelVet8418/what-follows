# Endpoint supplement to SPREAD

Use the definitions, code, and count in SPREAD.md. This note proves the same conclusion D≤4 implies B₂≤5 in the endpoint range

    p>q≥2,    B=p+q−1,    1≤L<q,    p≥2L+2.

Only the mixed hidden case of the necessary simulation changes. Indeed t=1 and p+t≥2L+3, the ordinary deficit fits as c_i≥w+1, and all uses of p+t in the other cases are unchanged.

Keep the reduced simulation, so either m=h with n=p, w=p−1, or h in X with n=q, w=q−1−H where H=c_m−p≥0. Put v=floor(L/2) if m=h. Otherwise choose v=min(L,ceil((L+H)/2)). Put a=L−v, b=w−a. These are nonnegative because L≤q−1, and when H>L we have a=0. All Y capacities are at least p. In every state x_m=v is the common queried marker reply.

With i in X and j in Y hidden, use the same two deficits d,f and increase them together as in SPREAD. The resulting d',f' sum to at most w+2, and at most w+1 if α≠b. Each fits individually since each is at most w+1≤n. In the unequal case both crossing comparisons hold. If α<b, then d'=α+1≤b, so x_i≥n−b≥v because n−b=1+a for m=h and 1+H+a otherwise. The maximum on X fails. If α>b we have f'=β+1≤a and y_j≥p−a≥c_m−v. This uses p≥q+1 when m=h, or 2v≥L+H in the second case. The latter inequality is only needed for H≤L since α>b excludes a=0. Thus Y fails.

For α=b we have d'=b+1 and f'=a+1. We treat three cases.

* When m differs from h and H≥1, d'+f'≤n. If 2v≤L+H then x_i≥H+a≥v and X fails. Otherwise y_j≥p−a−1≥c_m−v and Y fails.
* When m differs from h, H=0 and L is odd, v=a+1. We still have y_j≥p−a−1≥c_m−v and y_j≥d' since d'+f'=q+1≤p. Thus Y fails.
* It remains to treat m=h (either parity of L), or m≠h with H=0 and L even. In both cases n−d'=a, a≥v, a≥1, b≥1 and d'+f'=n+1. If m was asked, one hidden colour repeats. With two X split d' as b and 1 on them. Their first entries are at least a+1, as large as f' and v. With two Y split f' as a and 1, so the smallest X entry a dominates all outside entries. In both cases X still maximizes and falls short.

If m itself remains hidden in the last case, the fourth question k is ordinary and can take an extra unit of deficit in both completions. If k belongs to X, the passing completion uses d=b with one unit at k and b−1 at i, f=0 and x_m=L. For failure use d'=b+1 with one at k and b at i, f'=a+1 at j and x_m=v. All X entries are at least a+1, and X fails. If k belongs to Y use a pass with d=b at i, f=1 at k and x_m=L−1. For failure use d'=b+1 at i, f'=a+1 with one at k and a at j, and x_m=v. Every X entry is at least a, and X fails. In both cases all first three replies remain saturated. This exhausts the mixed cases without requiring any change to the program.
