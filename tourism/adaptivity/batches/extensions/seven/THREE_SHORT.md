# Unequal smallest capacities and L=3

Assume p>q≥4, L=3, K=p+q−3. Use SHORT.md and CHARGE.md with the following mixed-leaf changes. This proves D≤4 implies B₂≤5. The only computation beyond those two notes is python -B three.py.

The low threshold proof still works with L=3. The strict intersection proof uses the single interior choice v=1. Moving from v=2 or 3 preserves strictness since x_k≥3 and y_k≥p. At the endpoint p≥q+3 the bound p≥y_k+2 holds with equality. The charge and the two homogeneous proofs are unchanged.

Set the marker baseline t₀=1 for m=h, and t₀=2 for m≠h. The actual reply remains t=max(t₀,L−w′) after any charge R already made. Use the same cap if the first X follows the marker. For a repeated X after the marker reply, a binding cap leaves at most a+1 additional deficit to place. For m=h two capacities at least 5 suffice with a≤2. For m≠h they sum to at least 9 with a≤1. With no binding cap or when m is hidden use the CHARGE argument directly.

## A single hidden X

Let r be the baseline capacity of that position, p unless it is h. Write e=c_m−p for m ordinary and zero for m=h, Δ=p−q, and

    u=r−α′=β+R+e+Δ·[m≠h and the hidden X is not h].

When m is queried and u≥3 take the first failure d=α′+1, f=a+1, splitting f over the hidden Y. The resulting hidden X entry u−1 reaches t and the largest share, except possibly at t=3. But t=3 forces w′=0, hence u=r≥4. When m is hidden and Y is fourth, u≥3 permits a first failure with fourth Y zero and hidden first entries u−1,2,2. The pass takes u,0,3 at the same positions.

For u≤2, three.py checks every nonnegative e,β,R and every location of h with these bounds. Use q=4, Δ=1 or 2. Larger q at fixed Δ increases all capacities and α by one per step. Add one first unit at each queried X, leaving the hidden X first value fixed. The first maximum increases by at most two and the second by at most three, precisely the threshold increases. If Δ>2 is possible then h is the hidden X or the marker. Increase p with q fixed and make the same changes. All Y capacities increase by one, the first threshold by two and the second by three. These extensions keep the chosen replies feasible. In particular w′≥2 on the checked inputs, so t=t₀ whenever fixed. Ordinary capacity increases beyond the baseline lift as in SHORT.md.

The code indexes X by 0,1,2 and Y by 3,4,5 with marker 6. These are roles before sorting, not the global capacity indices. In solve the fixed charge is at 0. The fourth question can be the marker, the second queried X at 1 or the queried Y at 3. For its extra X deficit d₄ or Y deficit f₄ the bounds are d₄≤min(α′,w′−a), f₄≤min(β,a). They guarantee a pass by taking d=max(d₄,α′−a+f₄), f=max(f₄,a−α′+d₄) in addition to the charge. In hidden the fourth question is Y at 4, and the pass takes d=α′ and f equal to its reply. Both routines enumerate all distributions on the remaining hidden positions for a failure, comparing the actual top-three sums.

Three hidden-marker cases with h the hidden Y and β=0 use the final replacement of SHORT.md. Here Δ≤D=u≤2 and c_m≥p. Give the fourth Y one first unit, use 2,0,D on hidden X,Y,m to fail and D+2,0,0 to pass by replacing h with m. The charged second value R≤2 cannot displace the two queried Y.

## A four-position tie

The remaining residues have Δ=1 and R=e=0. The fourth question is m or Y. If h is the hidden X or marker then β=2, and if h is a remaining Y then β=1. The first three answers are two full X and one zero Y. All four remaining capacities are q,p,p,p at baseline. One extra unit on any of the three ordinary positions resolves the comparisons by the increased-capacity checks in three.py, except as follows.

When h is the hidden Y, m is ordinary and the fourth Y has increased capacity, give the fourth Y two first units. The hidden values 1,1,1 fail the second maximum since their second entries are at most q and the fourth second entry reaches q. The values 3,0,0 pass by taking m in place of h. This uses β=1 and c_m=p=q+1.

At exact baseline, alter the third answer. This is valid even when it changes the fourth index. Before alteration the hidden four first entries total 5, the first threshold needs a further 2, and the second needs 2p−2. If the third query was X give it one second unit. For any fourth index give it first value 1. The four values (1,3,1,1) pass and (1,2,2,1) fail the first maximum. At least two ordinary positions retain first value 1 in the pass. If the third query was Y instead give it one first unit. Give any fourth index first value 1. For a pass distribute the remaining 0,1,2 with a zero and a one at ordinary positions among the four. The four values (1,1,1,1) fail the first maximum. Every earlier answer is retained.

The finite run has 171 asked-marker and 57 hidden-marker tests, 17 increased-capacity checks, three replacement cases and four residues of each fourth-question role handled as above. The family, endpoint and root calculations are unchanged.
