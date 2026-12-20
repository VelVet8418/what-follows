# Can every destination have a sharper peak when the national curve flattens?

Yes. Identical published totals can also be consistent with every destination improving. A different question has a short mathematical certificate. **When do the totals force at least one local peak share to increase?**

This note treats monthly visitor-nights as an example of an additive count. A higher peak share means more concentration in the busiest month. Its implications for staffing, revenue, crowding or resident welfare require separate evidence. All numerical examples are synthetic.

## 1. Two histories, identical reports

Use the following twelve monthly offsets, in calendar order.

$$
d=(6,4,2,-1,-3,-5,-6,-4,-2,1,3,5).
$$

Read $31+2d$ as a row whose entry in month $j$ is $31+2d_j$. Consider two destinations with the following possible records.

| Period and history | Destination A | Destination B | Published monthly totals |
|---|---|---|---|
| Baseline, both histories | $31+2d$ | $31+2d$ | $62+4d$ |
| Current, history I | $31+5d$ | $31-3d$ | $62+2d$ |
| Current, history II | $31+d$ | $31+d$ | $62+2d$ |

Each destination records 372 visitor-nights in each period. Every cell is a positive integer. Each row and each aggregate has a unique peak. Both histories have the **same complete baseline**, current annual totals by destination and current monthly totals across destinations.

| Peak share | Baseline | Current I | Current II |
|---|---:|---:|---:|
| A | 43/372 | 61/372 | 37/372 |
| B | 43/372 | 49/372 | 37/372 |
| Aggregate | 43/372 | 37/372 | 37/372 |

In history I, A peaks in January and B in July. Those peaks partly cancel in the aggregate. In history II, both local peaks shrink.

This reversal holds for every $k=1,\ldots,11$ when concentration is measured by the share in the $k$ largest months, chosen separately for each row. To see this, $d$ and $-d$ have the same sorted entries. Every proper prefix of the decreasing rearrangement of $d$ has strictly positive sum. Thus the top-$k$ share of $31+td$ increases strictly with $|t|$. Dividing the aggregate rows by two gives the same calculation. The sorted cumulative shares also imply the same strict directions for the usual unweighted monthly Gini and the sum of squared monthly shares. The selected months need not be consecutive.

## 2. Exactly what is observed?

There are $n$ destinations and $m$ months. The unknown current table $X=(x_{ij})$ has nonnegative cells. It has published row sums $r_i>0$ and column sums $c_j\ge0$ with common total $N$. Assume no other restrictions on current cells. Define

$$
p_i(X)=\frac{\max_j x_{ij}}{r_i},\qquad
q_i=\text{baseline peak share of destination }i.
$$

A destination has a higher peak share if $p_i(X)>q_i$. Equality counts as no increase. The results in Sections 3–5 require known $q_i$ or externally specified thresholds. They allow changes in local annual totals.

**If only the margins of both periods are known**, the baseline thresholds are themselves unknown. In the divisible-mass model, each period admits the table $x_{ij}=r_i c_j/N$ using that period's margins. Every row then has the aggregate monthly profile. A decline in aggregate peak share therefore admits a simultaneous decline everywhere. This argument carries over to counts whenever the two product tables are integral. Rounding them independently can break the margins.

## 3. A certificate that some local peak must increase

Sort the current column totals so that $c_{(1)}\ge\cdots\ge c_{(m)}$ and write $C_k=\sum_{j=1}^k c_{(j)}$. Set the local monthly caps to $a_i=r_iq_i$ for divisible mass or $a_i=\lfloor r_iq_i\rfloor$ for exact integer counts with integral margins. Use exact fractions for reported ratios when available.

**Cut criterion.** A compatible table in which every destination stays at or below its baseline peak share exists if and only if

$$
C_k\ \le\ B_k=\sum_{i=1}^n\min(r_i,k a_i)
\qquad (k=1,\ldots,m).
$$

A single $k$ with $C_k>B_k$ certifies that **every** compatible table has **some** increase. Record the $k$ largest months, their sum and the capped row contributions. Include $k=m$ because rounding a cap down can make a row infeasible on its own.

**Proof.** Each row can put at most $\min(r_i,k a_i)$ in any $k$ months, giving necessity. For sufficiency, build a flow network with arcs from the source to each row of capacity $r_i$, from row $i$ to every month of capacity $a_i$, and from month $j$ to the sink of capacity $c_j$. A flow of value $N$ fills every margin.

Fix the months $S$ on the sink side of a cut, with $|S|=k$. Months outside $S$ contribute $N-\sum_{j\in S}c_j$ to the cut. Placing each row on its cheaper side contributes $\min(r_i,k a_i)$. The cheapest cut with $k$ such months has capacity $N-C_k+B_k$. For $k=0$ the capacity is $N$. The max-flow min-cut theorem gives the claim, and integral capacities admit an integral maximum flow. This is a specialization of classical network-flow feasibility. The numerical test takes $O(m\log m+nm)$ arithmetic operations without constructing a table.

**Can we guarantee no increase anywhere?** This requires every compatible table to pass. For each row the largest possible cell is $\min(r_i,c_{(1)})$. It is attainable by assigning that amount to the row and a largest month, then filling the remaining margins freely. Thus the guarantee holds exactly when $\min(r_i,c_{(1)})\le a_i$ for every $i$. Between these two guarantees, some compatible tables have no increases and others have at least one.

**Can we identify a particular destination?** Row $i$ must increase exactly when the cut criterion fails after setting every other row's cap to its annual total. The row that increases may otherwise depend on the hidden table.

## 4. How many increases are unavoidable?

For a set $U$ of destinations allowed to exceed their caps, remove their caps and leave the others unchanged. This raises $B_k$ by $\sum_{i\in U}(r_i-k a_i)_+$, where $(z)_+=\max(z,0)$. The sharp minimum number of increases over all compatible tables is

$$
H=\min_{U\subseteq\{1,\ldots,n\}}
\left\{|U|\ \middle|\
\sum_{i\in U}(r_i-k a_i)_+\ge C_k-B_k
\ \text{for every }k\right\}.
$$

Indeed, the actual increase set of any table passes the test. Conversely, for any passing set the cut criterion constructs a table with increases confined to that set. The same $U$ must work for every $k$.

### A lower national peak can still force two local increases

For four periods, consider this baseline table and two possible current tables. Annual totals are unchanged.

| Destination | Baseline | Current A | Current B |
|---|---|---|---|
| 1 | 30, 25, 25, 20 | 3, 72, 18, 7 | 20, 30, 30, 20 |
| 2 | 18, 18, 17, 17 | 29, 35, 3, 3 | 3, 58, 6, 3 |
| 3 | 18, 18, 17, 17 | 18, 18, 18, 16 | 27, 37, 3, 3 |
| 4 | 90, 4, 3, 3 | 90, 4, 3, 3 | 90, 4, 3, 3 |
| **Totals** | **156, 65, 62, 57** | **140, 129, 42, 29** | **140, 129, 42, 29** |

The national peak share falls from $156/340$ to $140/340$. Baseline caps are $(30,18,18,90)$. Only two cuts have positive deficits.

| $k$ | $C_k$ | $B_k$ | Deficit | Gains from relaxing rows 1, 2, 3, 4 individually |
|---:|---:|---:|---:|---|
| 2 | 269 | 232 | 37 | 40, 34, 34, 0 |
| 3 | 311 | 298 | 13 | 10, 16, 16, 0 |

Only row 1 can cover the first deficit alone. Only row 2 or 3 can cover the second alone. No single row suffices. Current A has exactly two increases, so $H=2$. Current B and the version of A with rows 2 and 3 exchanged show that **no named destination** has to increase. Repeating every column three times produces twelve months with the same conclusion, using cuts $k=6,9$.

This example is a decline in the largest monthly share. The two largest months jointly take a larger share. The distinction matters. When regional annual weights are unchanged and *all* sorted cumulative shares of the aggregate decline weakly, the divisible-mass model always admits a table where all local sorted cumulative shares decline weakly as well. Section 6 gives the proof.

## 5. A sharp bound on the largest increase

For divisible mass define the signed quantity

$$
\delta_*=\min_X\max_i \big(p_i(X)-q_i\big).
$$

When $\delta_*>0$, some destination must increase by at least that many share points on a 0–1 scale. When it is negative, all destinations can improve by at least $-\delta_*$ simultaneously.

Order rows so that $q_1\le\cdots\le q_n$. Let $R_h=\sum_{i=1}^h r_i$ and $Q_h=\sum_{i=1}^h r_iq_i$. Then

$$
\delta_*=\max_{\substack{1\le k\le m\\1\le h\le n}}
\left(\frac{1}{k}-\frac{Q_h}{R_h}
-\frac{N-C_k}{k R_h}\right).
$$

**Proof.** A candidate tolerance $\delta$ replaces cap $a_i$ by $r_i(q_i+\delta)$. The cut criterion can be rewritten as

$$
\sum_i r_i[1-k(q_i+\delta)]_+\le N-C_k.
$$

Since the $q_i$ are sorted, the strictly positive summands form a prefix. The left side is the maximum of zero and all untruncated prefix sums. Solving the resulting inequalities for $\delta$ gives the formula. The $k=m,h=1$ term guarantees $q_i+\delta\ge1/m$ for every row at the optimum. A maximizing pair $(k,h)$ certifies the lower bound and a feasible flow at that tolerance certifies attainability.

For integer counts, use the cut criterion with $\lfloor r_i(q_i+\delta)\rfloor$ at trial tolerances. The exact optimum is among $s/r_i-q_i$ for integers $\lceil r_i/m\rceil\le s\le r_i$. The divisible formula alone can understate this optimum.

## 6. Beyond a single peak

### 6.1 A fixed number of busiest months

[Eurostat's regional seasonality indicator](https://ec.europa.eu/eurostat/statistics-explained/index.php?title=Tourism_statistics_-_seasonality_at_regional_level) uses the annual share of nights in the two busiest months. More generally, fix $1\le h<m$. Let $Q_i$ be the allowed **amount** in destination $i$'s $h$ largest months combined, so $0\le Q_i\le r_i$. For example, multiply its baseline top-$h$ share by its current annual total.

**Fixed-rank criterion for divisible mass.** A compatible table respecting these caps exists exactly when

$$
C_k\le\sum_i \min(r_i,kQ_i/h)\qquad (k=h,\ldots,m).
$$

Necessity follows because the average of the $k$ largest entries of a row cannot exceed the average of its $h$ largest for $k\ge h$. For sufficiency we give a constructive proof.

For any row $x$, the sum of its $h$ largest entries is $\min_{z\ge0}\{hz+\sum_j(x_j-z)_+\}$. Every $z$ gives an upper bound and the $h$-th largest entry gives equality. Fix thresholds $0\le z_i\le Q_i/h$. Give each row direct arcs to each month with capacity $z_i$, plus a private overflow node fed by that row with capacity $Q_i-hz_i$ and connected to every month with unlimited capacity. This routes exactly the rows with $\sum_j(x_{ij}-z_i)_+\le Q_i-hz_i$. The cut calculation in Section 3 now gives

$$
C_k\le\sum_i\min\big(r_i,Q_i+(k-h)z_i\big)
\qquad(k=1,\ldots,m).
$$

Indeed, for any nonempty set of sink-side months, every overflow node must be on the sink side of a finite cut.

It remains to choose one set of thresholds that works for every cut. Put $S=\sum_i Q_i$, $d_i=r_i-Q_i$ and

$$
t=\max_{h<k\le m}\frac{(C_k-S)_+}{k-h}.
$$

The proposed criterion gives $C_h\le S$ and $t\le\sum_{i:d_i>0} Q_i/h$. Choose $\alpha\ge0$ so that $z_i=\min(Q_i/h,\alpha d_i)$ sum to $t$. This is possible by continuity up to saturation.

- For $k<h$, the decreasing order of the columns gives $(S-C_k)/(h-k)\ge t$ by comparing the averages before and after rank $h$. The cut bound is $S-(h-k)t$.
- The cut at $h$ holds by assumption.
- For $k>h$, write $u=k-h$. If $u\alpha\le1$, the cut bound is $S+ut\ge C_k$. If $u\alpha>1$, each $\min(d_i,u z_i)$ equals $\min(d_i,u Q_i/h)$, so the bound is exactly the one in the proposed criterion.

This proves sufficiency. The minimum-count formula in Section 4 also extends to this setting by using $a_i=Q_i/h$ and only ranks $k\ge h$. A relaxed row gets $Q_i=r_i$.

For the signed tolerance in Section 5, let $q_i$ now denote baseline top-$h$ shares and sort by these shares. Write $R_b=\sum_{i\le b}r_i$ and $W_b=\sum_{i\le b}r_i q_i$. Substituting $Q_i=r_i\min(1,q_i+\delta)$ into the fixed-rank criterion and repeating the prefix argument gives

$$
\delta_*^{(h)}=\max_{\substack{h\le k\le m\\1\le b\le n}}
\left(\frac{h}{k}-\frac{W_b}{R_b}-\frac{h(N-C_k)}{kR_b}\right).
$$

**Integer warning.** The simplified criterion can fail for counts. With $h=2$, take two rows of total 7, both with cap 4, and column totals $(5,3,3,3)$. Two copies of $(2.5,1.5,1.5,1.5)$ work for divisible mass. For an integer row of total 7, a largest cell of at least 3 would force the top two to sum to at least 5. Hence the first column can total at most 4. The baseline cap is attainable, for instance with $(2,2,2,1)$. For integer margins and caps, the earlier cut test **with integer thresholds** $z_i$ is exact by the order-statistic identity and flow integrality.

### 6.2 All ranks at once

Let $b_i(k)$ be the baseline share in destination $i$'s $k$ largest months, with $b_i(0)=0$ and $b_i(m)=1$. The following criterion concerns **all** these local shares simultaneously. In the divisible-mass model, a current table with no increase at any rank in any row exists exactly when

$$
C_k\le\sum_i r_i b_i(k)\qquad(k=1,\ldots,m).
$$

**Proof.** Necessity follows by summing over the same set of $k$ months in each row. For sufficiency define the decreasing row $z_{ij}=r_i[b_i(j)-b_i(j-1)]$ and $s=\sum_i z_i$. The inequalities say that $c$ is majorized by $s$. The Hardy–Littlewood–Pólya theorem gives a doubly stochastic matrix $D$ with $c=sD$. Set $X_i=z_iD$. Its column sums are $c$, and each row is majorized by its baseline profile scaled to its current total. This proves sufficiency.

If annual destination weights are unchanged and the normalized current aggregate is majorized by the normalized baseline aggregate, the inequalities follow from necessity applied to the baseline and a common rescaling. Equivalently, one may mix the actual baseline rows by the same doubly stochastic matrix after rescaling.

**Counts.** The same test is exact if the $z_{ij}$ and $c_j$ are integral, as when each destination's annual total is unchanged. To see why, put $z_{i,m+1}=0$ and $w_{i\ell}=z_{i\ell}-z_{i,\ell+1}$. Replace row $i$ in the Section 3 network with rows indexed by $\ell$, each with supply $\ell w_{i\ell}$ and per-month cap $w_{i\ell}$. Their combined contribution to a $k$-month cut is

$$
\sum_{\ell=1}^m\min(k,\ell)w_{i\ell}
=\sum_{j=1}^k z_{ij}=r_i b_i(k).
$$

An integral flow exists by the cut criterion. Adding the resulting rows for each $i$ gives the required integer table. When scaled profiles are fractional, this argument gives no integrality guarantee.

## 7. Scope and research directions

- The model needs additive, consistently defined margins covering the same destinations and months. Unique people who visit several destinations can be double-counted. Monthly totals also reflect month length. Daily rates, consecutive peak seasons and capacity utilization ask different questions.
- Survey estimates printed as integers need not be exact counts. Rounding, suppression and sampling error need explicit uncertainty sets. A failure of exact balance may reflect reporting practice. For a robust conclusion, the certificate must survive all admissible reports.
- Known closures, cell bounds and published subregional totals change the feasible set. The sorted cut test may cease to be sufficient. A flow with the actual allowed arcs and capacities can still handle many such cases.
- A tractable benchmark is to report a feasible table with $H$ increases and a verifiable argument that $H-1$ is impossible. The conflict between two cuts in Section 4 illustrates why checking each rank independently can be too optimistic. Useful extensions include compact certificates for large instances and determining which additional releases narrow the bounds the most.

## 8. Connections to prior work

Spatial compensation in tourism and ecological inference from aggregate data have long histories. This note applies classical flow and majorization results to a specific partial-information question. It makes no claim of priority.

- Duncan, O. D., and Davis, B. (1953). [An Alternative to Ecological Correlation](https://doi.org/10.2307/2088122). *American Sociological Review*, 18(6), 665–666. An early treatment of bounds from aggregate observations.
- Ford, L. R., and Fulkerson, D. R. (1956). [Maximal Flow Through a Network](https://doi.org/10.4153/CJM-1956-045-5). *Canadian Journal of Mathematics*, 8, 399–404. Gale, D. (1957). [A theorem on flows in networks](https://doi.org/10.2140/pjm.1957.7.1073). *Pacific Journal of Mathematics*, 7(2), 1073–1082. The network foundation for Sections 3–5.
- Ogryczak, W., and Tamir, A. (2003). [Minimizing the sum of the k largest functions in linear time](https://doi.org/10.1016/S0020-0190(02)00370-8). *Information Processing Letters*, 85(3), 117–122. Background on the top-rank optimization in Section 6.1.
- Marshall, A. W., Olkin, I., and Arnold, B. C. (2011). [Inequalities: Theory of Majorization and Its Applications](https://doi.org/10.1007/978-0-387-68276-1), 2nd ed., Springer. The matrix characterization used in Section 6.
- Fernández-Morales, A. (2003). [Decomposing seasonal concentration](https://doi.org/10.1016/S0160-7383(03)00090-2). *Annals of Tourism Research*, 30(4), 942–956. Grossi, L., and Mussini, M. (2021). [Seasonality in tourist flows: Decomposing and testing changes in seasonal concentration](https://doi.org/10.1016/j.tourman.2021.104289). *Tourism Management*, 84, 104289. Background on decomposition and changes in tourism seasonality.
- Viera-González, J. M., and Hernández-Martín, R. (2025, online). [Multiscale perspectives on the seasonality of tourism flows in Spain and spatial compensation](https://doi.org/10.1007/s10037-025-00251-1). *Review of Regional Research*. Studies spatial compensation using a Gini decomposition across geographic scales. Here the observable margins are fixed and the hidden local profiles range over all compatible tables.
