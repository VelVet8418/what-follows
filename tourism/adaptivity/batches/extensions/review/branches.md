# Two batches for rank three · independent AI check

20 December 2026 · [Reviewed snapshot](RANK_THREE.md) · [Finite checks](check_review.py)

SHA-256 of the UTF-8, LF snapshot
`1cefaf29b594dd178cc824b07e7646b221259cc05f76c844b9ce89a8903c8fa7`

**Finding.** I found no gap in the argument for $B_2\le D+2$ under the stated integer, deterministic, whole-column model. I concentrated on Sections 4–6 and traced their dependencies in Sections 1–3. This AI-assisted check provides neither human peer review nor formal verification. I make no claim about priority or sharpness.

## What the earlier sections must deliver

The recipient and the two companions at failure have sum $U-1$. Replacing a smallest of these entries shows why every other entry is at most $s$. In the second list rule, one question short of the required count, a queried donor leaves two places in the pool. They can carry $t$ and the last positive list entry, or $t$ and one if the donor already paid for that one. With the donor hidden, one pool entry and the donor suffice. The choice of completion must precede the answer that distinguishes them. The empty list with movable companions is treated separately.

For the later use of normalization it matters that the resulting $W$ witnesses the second row **at the original failure**. Swapping a shared companion out of a triple leaves the triple's indices unchanged. The only membership substitutions after choosing a witness omitting the recipient remove original second-row zeros. Shared companions still present with positive second-row value are excluded by the separate reply argument. Hence an initially disjoint triple stays available, and large companions in Section 3 retain their positions.

Two timing details checked in Sections 2–3 are important. In the fixed-role uniqueness argument, if neither special place has been asked by the indicated question, all ordinary replies and the donor have appeared. The current reply can pay the unit, since it is the donor or the last positive ordinary entry whenever payment is needed. In the $J>K$ argument, the first tail question arriving after exactly $m_0-1$ pool queries finds the ordinary value $q$ still hidden. A tail question before the penultimate pool query leads to a different order with $T$ last. Neither adjustment rewrites an earlier answer.

## Section 4

* The enlarged pool has $m_0+1$ places. At depth $m_0+k$, one hidden place leaves at most $k$ questions outside, and none hidden leaves at most $k-1$. Giving the positive value of $W$ first preserves a hidden zero in both cases. With two hidden places the pool itself supplies the zero. The depth lower bound uses the same counts after subtracting one from both pool size and depth. If $g=0$, only two questions need answers for that lower bound.
* Once the tail is small, $r$ is constant for a fixed row naming. An eligible replacement from $G$ would violate (2), even at equal capacities. Thus $W$ lies among the first five. At $t_*$ the other two of those five have enough joint capacity, each at least $T_*$. If $Q>2T_*$ and the two candidate pairs share $a$, then $Q-\min(c_a,Q-T_*)=\max(Q-c_a,T_*)$ fits either partner. Before the first query in the symmetric difference, replies on the first five are common to both choices. The independent list uses neither pair. Once its $n$ queries have been made, observing both chosen companions would take at least three outside queries, including the omitted member. At most two are available. The hidden donor may drop from $T_*$ to $t_*$ because every non-role entry remains at most $t_*$.
* The uniqueness conclusion concerns the normalized triple for each row naming. The argument needs no uniqueness of the original companions. Two triples in five columns intersect, so one omitted column works before any answers are known.
* For $p=6$, the first of $\{p,w\}$ cannot be last in the enlarged pool. The exceptional history consists of both members of $B$ and one tail question, in any order. If $r=t$, the inequalities $r\le J\le K\le t$ force $J=K=t$ and $c(L)=1$. **On seeing the third question, before replying**, give one in this history. The two earlier zeros stand. All pool positions are hidden, so reduce the reserved value to $t-1$. The witnessing triple then carries at most $t$ first-row units. Moving one from $T$ back to this reduced entry leaves the first-row peak $U-1$. This wording would remove a possible ambiguity in “adjust the third reply.”

## Sections 5–6

For a proposed triple avoiding $A_0$ there are $g+d_0$ spare positions in $E$ outside it and $A_0$. The normalized companion values fit, including the old $t$ if a smallest value changes places with it. Equation (1) requires only $r$ units on the proposed triple. This gives (8). To exclude a triple meeting $A_0$, the two-largest bound forces at least one positive second-row contribution from $A_0$. After the replacements the union of the two companions and the triple has size at most four. The spare position for $J$ therefore exists even at $p=6$. The reconstructed failing row has total $(U-1)+1+J=R$. Its shared companions have positive second-row values, so normalization would retain this very triple, contradicting uniqueness.

For $d_0>0$ and $s\ge2$, filling the ordinary positions up to $s-1$ permits a hidden companion to donate even when it starts at $s$. The shortage case adds just one elsewhere, still at most $s-1$. The instruction to put a positive value on $W$ first should include the external companion itself when it lies there. Every position of $W$ has room for it. For $s=1$ and $d_0+J>K$, the last ordinary entry is zero. When all of $N$ is exposed, a queried tail unit uses the only possible outside question, leaving the sole fixed companion hidden. If that donor equals one, the extension of (8) is essential. For $r=1$, a single replacement retains a positive entry of $W$ and two replacements already lose two capacity units.

The last step fixes **one** compatible transfer, then considers **every** feasible completion of the first answers. If $W$ witnesses and $x_p<T$, then

$$
T_3(x)\le x(A_0)+t+d_0s=U-1.
$$

To see this even for $x_p<s$, increase $x_p$ to $t$ for an upper bound. The fixed companions and this new entry dominate the other entries, each at most $s$. For $x_p\ge T$, the residual mass proves success in both surviving cases. The only other way to pass is $d_0=0$, $r>0$ and the replacement of $b$ by $p$. Indeed a replacement of $w$ forces $x_w\ge T+J-(J-c(L))-c(L)=T$. Every member of $W$ except $b$ was observed at a value at most $s$, so $w=b$. With no compatible transfer, asking $b$ works by connectivity.

A local example shows why the replacement test matters. Take $c=(3,3,3,2,2,2,1)$, $(R,U,V)=(6,5,8)$, $W=\{1,2,3\}$, $b=1$ and $p=6$. The failure $(1,0,0,2,1,1,1)$ passes after moving one unit from column seven to six. On the same first replies, $(2,0,0,2,1,0,1)$ passes with $x_p=0<T=2$. Its second row reaches eight on $\{2,3,6\}$ and only seven on $W$. This illustrates the local branch test without assuming a depth-three tree for this example.

## Reproduction and limits

Run `python -B check_review.py` in this folder. The script uses the standard library. It checks both totals, capacities, opposite decisions and hidden transfer endpoints. Comparing the reply at every common ordered prefix tests whether answers could depend on later queries.

| Local argument | Parameter choices | Ordered histories |
|---|---:|---:|
| Direct depth bound | 40 | 7,560 |
| Small tail | 40 | 37,800 |
| Common triple | 8 | 7,560 |
| Capacity gap at $p=6$ | 110 | 28,140 |
| External companions | 104 | 183,288 |
| Total | 302 | 264,348 |

The exceptional third reply occurred 90 times. Separate checks covered 1,074 completions of 120 constructed first replies, including ten successes using only the alternate witness. For the project's $h=k=q=3$ matching example, all 34,499 feasible rows were tested for each of the three choices of $b$. Of 6,471 first-reply groups, six needed $p$ under the proposed rule. All tests passed.

These local templates exercise reply rules under their immediate hypotheses. Some deliberately violate the conclusions being proved by contradiction. The program does not compute $D$, exhaust arbitrary parameters, or check the derivation of the five-column lower example.
