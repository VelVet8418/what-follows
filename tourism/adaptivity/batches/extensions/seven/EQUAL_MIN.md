# Both slacks equal the unique minimum

Use the setting of ENDPOINT.md with minimum capacity q at index 6 and second minimum p>q. We prove

    L=K=q,  D≤4  imply  B₂≤5.

This is a mathematical argument with a finite Python implication check and no Lean certificate. The argument below assumes q≥3. For smaller q with q<p≤2q run equal_small.py. This is the same reduction as ENDPOINT_TWO.md with L=K=q, B=2q and C=B+2. The two fixed last capacities are p,q, all preceding tail capacities range from p to C−1, and all n from 0 through 5 are tried. When p>2q, the smallest position alone can be omitted, and every ordinary capacity is at least 2q+1. The proof below also works in that case for q=1,2, since the only mixed exception would require two capacities q+1, and no other step needs q≥3.

## Partitions and reporting

Two witnessing triples are disjoint since p+q>2q. Write X,Y for them, m for the marker and c_m=q+g. Then α=c(X)−U, β=c(Y)−V satisfy α+β=q−g. These nonnegative margins suffice for feasibility, by saturating X and Y and setting x_m=q−α. The ordinary deficits d=y(X), f=x(Y) satisfy

    d≤α,  f≤β,  x_m=q−α+d−f.

Use the majority report of MAJORITY.md. At most one ordinary position is misclassified, because the sum of capacities of two positions exceeds 2q. For an X error at i, x_m≥g+y_i≥x_i. Also 2x_m≥2g+c_i>q+g since either g>0 or c_i>q. The old marker therefore reports X and can replace i. The opposite error uses the exchanged inequality. These reports and same-colour safe pairs allow the ordinary plan of MAJORITY.md.

Call X special if it omits index 6 and α=0. In that case every outside pair is safe. All X entries are full, and after any redistribution outside X, taking 6 as marker gives second slack cost y_6≤q. The same assertion holds for Y.

## Mixed hidden leaves

Use the saturated ordinary probe from ENDPOINT.md. When m is asked, grant its identity and whether X contains 6. The common answer is as follows. If m=6 put t=x_m=ceil(q/2). If m≠6 exchange rows in the following calculation so that 6 belongs to X and put t=floor(c_m/2). In the original orientation the answer therefore depends only on the reported information.

Set a=q−t, b=t−g, so a+b=q−g. With hidden i in X and j in Y set d=max(0,α−a) and f=max(0,a−α), realizing these amounts on i,j. Change the completion as in ENDPOINT.md by transferring min(α−d,β−f)+1 first units from i to j. Then

    d'≤α+1, f'≤β+1, d'+f'≤q−g+2−|α−b|.

All unchanged ordinary entries are full on X and zero on Y.

Suppose g>0 and 6 belongs to X. We have c_j≥q+1 and c_i≥q. If α<b then d'=α+1, d'+f'≤q and x_i≥q−b=c_m−t≥t. If α>b then f'=β+1≤a, so y_j≥q+1−a=t+1≥c_m−t. Thus the indicated row fails in either case. At α=b, d'=b+1 and f'=a+1. For even c_m, y_j≥t=c_m−t and d'+f'≤q+1≤c_j, so Y fails. For odd c_m, x_i≥t and Y still fails if c_j>q+1. If c_i>q or g≥2 then x_i≥x_j and X fails. Otherwise c_i=q, g=1, c_j=q+1, c_m=q+1 odd. In this exceptional case q=2t, α=t−1, β=t. The passing and failing completions below will cover it.

Suppose g=0. Both ordinary capacities exceed q. If α<b then d'=α+1, d'+f'≤q+1 and x_i≥q+1−t≥t. If α>b then f'=β+1≤a and y_j≥q+1−a≥q−t. For α=b we have d'=t+1 and f'=a+1. If c_i>q+1 then x_i≥a+1≥t and X fails. If c_j>q+1 then y_j≥t+1≥q−t and Y fails. The exception has c_i=c_j=q+1, c_m=q, α=t, β=a.

In both exceptional cases the amounts d',f' fit, with sum q+2−g. If m was asked, one colour repeats among the hidden positions. In the g=0 case with two hidden X split d' as t and 1, or with two hidden Y split f' as a and 1. The split colour still maximizes its row and fails. In the g=1 case with two hidden X, split d' as t−1 and 1, assigning t−1 at i. Both hidden X then have first value at least t+1 since t≥2. With two hidden Y split f' as t and 1, so their second values are at least t+1. In each case this merely redistributes the failing completion, leaving the passing one and queried values fixed.

If m is hidden, both exceptions give the three hidden capacities q,q+1,q+1 in some order. Write k for the fourth question. Suppose k is in X and put y_k=1. The two asked X positions are large since all minimum positions are hidden. A pass uses d=α with the remaining deficit on i, f=0 and x_m=q. The hidden first total is c_i+q−α+1. To fail, distribute this total so that every hidden first value is at most c_i−α. This is possible if q+1≤2(c_i−α) and c_i−α≤q. For g=0, c_i−α=q+1−ceil(q/2). For g=1, c_i−α=t+1. The inequalities hold in both cases. The two asked X values are at least q, so the maximum is at most U−1. For k in Y exchange the rows and use c_j−β. Its value is q+1−floor(q/2) for g=0 and t+1 for g=1, so the same inequalities hold. All these exceptional margins are positive in the range under consideration.

## Homogeneous hidden leaves and root test

If m and two Y remain hidden, the fourth question completes X on any surviving path. Place all deficit α on that last X. Take d=α, f=0, x_m=q. Concentrating those q first units instead at another hidden j is feasible as an assignment. If j is not an eligible marker, c(J minus j)<V where J denotes the complement of X. Any second witness must contain j because all second entries on X are at most q, and all three on J minus j are at least q. Disjointness forces X as first witness since its entries are positive and sum exactly to U, while all remaining available first entries are zero. Positivity follows since if 6 belongs to X then α≤q−1, and otherwise all X capacities exceed q. A zero first entry in J can serve as marker only if its capacity plus α is at most q, requiring X special. Thus outside the special case every hidden position must be eligible. Exchange rows for the other orientation.

We only need the root restriction for nonspecial X excluding 6, with at least two markers and a nonsmallest eligible marker m that cannot replace some nonroot i in X. Place α at i in the second row. Then x_i>c_m≥q+1 and the other X first entries exceed q. Set z_j=c_j−q−1+α outside X. Here α≥1, so all z are nonnegative and at most one is zero. If their sum is at least q, the root argument in MAJORITY.md applies verbatim with L=q. Indeed any three of them have positive sum exceeding their minimum, and one of any three is eligible. With two hidden X, the forbidden-swap position can donate since it has at least q+2. With one hidden X, choose one of two hidden outside positions with at most q−1. The resulting contradiction proves sum z<q. Therefore all four outside positions are eligible and every outside pair is safe by the sum test. The reverse root argument is identical.

## Enumerating the special triples

The ordinary six-position preliminary probe is valid since with m=6 the marker answer does not depend on X. Full states, order closure and plans use MAJORITY.md. For the additional special sets observe the following.

* If X is special, every feasible componentwise later triple must have the same capacity sum, so it too is special. Such a later triple cannot contain 6 by unique minimality. For two comparable special triples, each matched pair of indices has equal capacities, forcing symmetry on the full intervening interval.
* If m is a marker anywhere in the family, then c_m≤2q. For a special X, replacing i in X by an earlier m outside X increases the capacity sum by at most 2q−(q+1)<q. The resulting triple must be feasible with marker 6, since that marker admits the whole interval of first sums from U through U+q.
* Complementary triples on the first six cannot both be special, since their margins sum to q.

Enumerate all subsets satisfying these necessary conditions separately in both rows. First use the union of all possible special sets in the necessary probe as a relaxation. For surviving families try every pair of special sets, then apply the root restriction above. The plan test grants all outside pairs for special and root-forced triples and all same-colour ordinary pairs otherwise, using the two possible reports for a marker. The verified runs use only the Python standard library.

    python -B equal_min.py
    python -B equal_small.py

The main run gives 933 preliminary families, 516 expanded families, 207,296 patterns, 15,352 order-compatible, 1,764 reaching the special-set enumeration after the relaxed probe, 382 surviving special-set choices and no exceptions. The small run covers (q,p)=(1,2),(2,3),(2,4), with six large-position counts apiece and no exceptions. The expected counts are checked by verify.py.
