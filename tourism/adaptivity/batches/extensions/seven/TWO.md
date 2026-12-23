# Repeated minimum and first slack two

Assume p=q≥6, L=2 and K=2q−2. Then D≤4 implies B₂≤5. Use the notation and finite pattern construction of ONE.md. This is a paper proof with a standard-library Python check, without a Lean certificate. FINITE.md covers q=3,4,5 and BALANCED.md covers q=2.

## Probe for disjoint states

As before the disjoint states are precisely (X,m) with α=c(X)−U≥0 and β=s−g_m≥0, where s=q−α, g_j=c_j−q, J=T minus X and Y=J minus m. For a pass with these witnesses,

    D₀=x(J)≤2,    y(X)=α−2+D₀,    x(Y)≤β.

Give the marker answer 2, ordinary Y answers zero and X answers full except for three second units on the first queried X when s≤2. This shift fits α≥q−2. Allow the probe to see the role and the label s≤2 versus s≥3. Drop a state when either ordinary colour is exhausted before question four.

With a hidden X and a hidden Y complete y(X)=α by putting the remainder on a hidden X. There is at least one queried X since at most two are hidden. Every X first entry is at least 3. Move one first unit from a hidden X to a hidden Y. This lowers the first maximum. With the marker and two X hidden split the remaining deficit of at most q−3 evenly over the hidden X. Each starts at least at 4, so donation to the marker again lowers the maximum.

With the marker and two Y hidden the fourth question must be X. Put the remaining second deficit on that query. For s=0,1 the two positive deficits on X are 3 and q−s−3. Every X entry is at least 3 and X is forced. Redistribute the two outside first units among the three hidden positions. Concentration at m passes. No shared first witness X can occur because two members have positive deficits. Thus a redistribution passes exactly when some j in J has x_j≥2−s+g_j. For s=0 a split 1+1 always fails. For s=1 all hidden positions must be eligible by concentration, and two hidden nonminima are impossible by splitting between them. For s≥2 grant this leaf without restriction.

## Root exclusions

If s=0 and at least two minima are in J, or s=1 and exactly two minima are in J, the root cannot lie in X. Prescribe y(X)=q−s balanced over all three positions, giving positive deficits and first entries at least 4. Let k be the first question in J.

For s=0 answer zero at k. Concentrate both outside units at another minimum to pass, or split them among two remaining positions to fail. For s=1 and k minimum answer zero. Concentration at the other minimum passes and splitting between the two nonminima fails. For s=1 and k nonminimum answer one. Put the other unit on a minimum to pass and on the other nonminimum to fail. The failures follow from the marker inequality above. If not all X were queried in the pass, a hidden X can donate one first unit to any hidden outside position, which exists because the root is in X. The first maximum decreases.

For the reverse restriction take Y all nonminimum, with β=0 or 1, and suppose the root lies in Y. Put β first units on a nonroot Y and zero on the others. Give the first outside query one second unit. Put q−2+β second units at a remaining minimum and split q−1−β evenly between the other two. This passes with that minimum as marker. Every outside second entry is at most q−1, and at most one exceeds q−2. If two Y remain hidden, use a hidden full Y as donor of a second unit to a hidden outside position. If one Y remains hidden, choose a hidden outside recipient at most q−2. In both cases the second maximum falls, since every Y starts at least at q and a donor starting at q leaves q−1 with all outside entries at most q−1.

If all Y are asked, redistribute the remaining 2q−3 outside second units with each at most q−3, possible since q≥6. Y is then forced. No marker can have first entry at most 2. A shared-only representation requires a shared first entry at least 2, impossible on Y. As in ONE.md β is read as s of the complementary X at marker 6.

## Shared-only passes

Let A,B be the full first-exclusive and second-exclusive pairs, i the shared position and H=A∪{i}. The omissions are minima with first total 2. Absence of disjoint witnesses implies x_i≥2 and y_i≥q. Balance the omitted first entries to 1 and 1, retaining the witnesses and keeping both shared entries strictly above the corresponding omitted entries. In this balanced pass H must be fully queried.

Indeed, a hidden A can donate a first unit to any hidden non-A. Donation to i lowers the second maximum, and any other donation lowers the first. A hidden i with a hidden B allows a second unit from B to i, lowering the first maximum. If i is hidden with both omissions, donate a first unit from i to one omission when x_i≥3, or a second unit from i when y_i≥q+1. The only residue is (x_i,y_i)=(2,q).

In that residue the fourth question would be exclusive. For a fourth A give it one second unit. The hidden first entries (3,2,0), in order i followed by the omissions, pass using the zero omission as second witness member. The entries (2,2,1) fail the first maximum. For a fourth B give it one first unit. The entries (1,2,0) pass and (1,1,1) fail the first maximum. Each pair agrees on all four questions. This proves the mandatory queries even in the residue.

A nonminimum B hidden with a positive omission could donate a second unit to it at a loss. Hence at least three positions outside H are minima, since otherwise either choice of the sole outside query leaves a nonminimum B with a positive omission. With three outside minima the sole outside query must be the nonminimum B. No A can be minimum. With three outside minima, a first minimum query can be treated as an outside 1 by symmetry, forcing a fifth query. With four outside minima treat the first two minimum queries as outside zeroes. Thus H consists of nonminima. These conclusions about capacities and the root hold also for the original pass, by applying the balanced argument to the same A,B,i. If no disjoint states exist, any pair of minima is safe, since redistributing two units within the minima uses at most two omissions.

We next exclude y_i=q. Here H is a disjoint state X with s=0 for any outside minimum marker. The root exclusion forces the root outside H. If there are three outside minima the root must be the nonminimum B. With four outside minima choose the root as a B in the balanced pass. In either case answer zero. The next question must be in H since all three H questions are mandatory. But choose a different outside minimum as marker for the disjoint state X=H. In the probe its first reply is the same zero. After a second question in X, neither colour can be exhausted in the first three questions. Every fourth-question outcome is forbidden by the probe, since at least one question has already occurred in each colour and s=0. This contradiction uses identical actual answers through the first question, independent of the extra role information used in the abstract probe.

## Plan check and replay

Report first entries 0,1,2 literally, and larger entries by 4 for y≥q or 3 otherwise. Use the same safe pairs as in ONE.md, with slack 2. Within X only one entry can be at most 2 since two such deficits would total at least 2q−4>q. Its value h at i satisfies h≥2+s+g_i−D₀. If a minimum j lies outside X then X′=X−i+j has s′=s+g_i≤h, hence is itself feasible by choosing i as marker. This is the additional small-entry check in strategy. An X report 4 forces s=0, D₀=2 and the entire deficit q at that position. In that case any pair of outside minima is safe since redistributing both units on minima gives a shared witness at the deficit position, taking two minima as omissions.

For clarity, the marker with a Y position j is safe if its value is zero or x(Y)<β. It is also safe if j is eligible and D₀−x_j≤1, or if j is minimum and D₀−x_j≤s+1. After the potentially harmful move from m to j these bounds make j a marker. When h≤2−D₀+x_m exchanging i and m gives a second first witness and their own pair is safe by opposite directions of transfer. All other pair arguments of ONE.md apply.

For a shared-only pass we have proved y_i>q, so H cannot itself be a disjoint state. Put F=A plus an outside minimum. Then c(F)=U+q−x_i≤U+q−2. Any disjoint triple componentwise later than F has s≥2, strictly larger if it contains at least two minima since A is nonminimum. If x_i=2 then F is feasible with s=2 and a remaining minimum marker. The shared-only rows use these checks, the bound c(H)>U+q, the root restriction and the safe pairs inside A, inside the minima, and among zeroes.

Run python -B two.py in this directory. The family, suffix and label enumeration follows ONE.md with high labels 0,1,2 and a single low label for s≥3. On the low label the outside-vector bound is permissive since D₀≤2, and no X first entry can be small. The preliminary probe ignores the marker-only restrictions. The refined probe uses the rules above. The run covers 4,560 ordered patterns, 5,218 preliminary survivors, 901 potential cases, 8,823 label choices, four rooted cases and three final plan checks. Zero exceptions remain.
