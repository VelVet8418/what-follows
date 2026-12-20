# Check of the two-batch bound and the order of replies

*Separate AI-assisted reading of a project proof draft. This is an internal check, with no external peer review.*

**Verdict.** I find the proof valid for the deterministic integer problem stated in *CHALLENGE.md*. It establishes $B_2\le D+1$ and the stronger assertion about either omitted column in the difficult prefix case. I found no unresolved mathematical gap. The wording about which passing completion is chosen deserves care, especially in Section 3. The suggestions below preserve the argument.

I reviewed the frozen [received draft](BATCH_PROOF.received.md) on 20 December 2026. Its SHA-256 is

    dc808e9add000ad8468fe8b847071dac834661bdaca033699ef00e9c3b7dfd7b

Line numbers below refer to that copy. I checked the mathematical argument independently against the stated model, including the distinction between a sufficient prefix and an optimal fixed set. I did not run Lean, consult the web or use the general bound as a premise. The finite transcript checks at the end supplement the proof review. They provide no formal certification.

## 1. Quantifiers and lower-bound conventions

The public data and cost model match the challenge. Integer entries justify replacing the strict caps by $U=u+1$ and $V=v+1$. Exchanging rows preserves costs since either row value determines the whole queried column. The argument makes no positivity assumption on either cap. An actual change from failing to passing in a row will itself force a positive threshold in that row.

Let $p$ denote the shortest sufficient prefix in any fixed nonincreasing capacity order. Asking $m-1$ columns always suffices. Hence $p\le m-1$ and $L$ is nonempty. No equality between $p$ and the minimum fixed-list size is needed. A deterministic tree of depth at most two already has a two-batch implementation. Outside this case and $p\le D+1$, one has $D\ge3$ and $p\ge D+2\ge5$.

Here is the quantifier check for the reply rules. Repeated questions can be answered from memory. Fix any adaptive learner and suppose the replies are functions of the history and current index. If every resulting transcript of $d$ distinct queries has a yes and a no completion, each shorter transcript does too. Extend by arbitrary further distinct indices and restrict the resulting completions. This forces depth at least $d+1$. For a rule on an active set, the same reasoning applies to the subsequence there if all other revealed entries are fixed consistently. A decision to use one completion at the next query may depend on that query and prior replies. A later unit move may change only unqueried entries. I checked both points in the cases below.

## 2. Boundary transfer, original witness and normalization

**Lines 37–71.** Connectivity follows by decreasing the integer distance to a target row by two at each move. Insufficiency of $E$ gives a changing transfer in its complement. Sufficiency of $E\cup\{p\}$ excludes a changing transfer within $L$. A passing first-row pair must contain the increasing coordinate and omit the decreasing one, as no other pair improved. Its previous sum was exactly $U-1$. Replacing the smaller entry by a larger outside entry would have passed already. Thus $1\le d\le s=\min(\alpha,t)$, including ties.

When both rows fail, interchanging the rows exchanges the two endpoints' roles and permits $c_i\le c_j$. With $e=|E\cap\{a,h\}|$, the active set has size $p+1-e$. All initial listed replies fit even at $i$. Of the last two positions at most one has capacity below $c_j$, and both can hold $t+1$. The first split reproduces the failing multiset and the second preserves both witnesses. This costs at least $p-e$ queries, enough unless $e=2$. In that case $a,h$ are distinct members of $E$. When $\alpha\le c_i$ the first query in the enlarged set fixes the new companion. When $\alpha>c_i$, the last critical reply from the prescribed passing split is needed only if all $p-2$ queries have been internal. Then $a,h$ remain hidden. Since $\alpha-1\ge t+1$ and $x_h+1\le t+1\le c_h$, the proposed move drops the peak to $U-1$. There is no dependence on a future question.

**Lines 75–106.** The replacement for $i$ in the second-row witness exists since $|E|\ge4$, and its complementary value is at least $c_i-t$. There are at least two active list positions, even when $p=5$. A donor queried early receives a value determined solely by whether the prepared list has a positive entry. If the donor remains hidden, the ordinary residual sum is $t+d$. If it was queried, the residual is $t+r$ for a positive last entry $r$ or $t+1$ for a zero list. In each case the prescribed passing split has one entry $t+1$ and all other noncompanion entries at most $s$. The two splits fit and the donor's first-row value never exceeds $d$, including when the donor is in the witness.

A movable companion consumes the first internal non-donor query, which must have occurred by the relevant horizon even if the donor was first. For a large companion, the extra move uses two hidden coordinates only when the full query allowance was spent in the active set. If $Y$ meets the complement of $E$, then either $n\ge p-1$ or $n=p-2$ with $a\in E\setminus Y$ and exactly one member of $Y$ in $E$. These counts justify the exclusion.

For $Y=\{a,h\}$, $\alpha>t$ and $x_h=0$, after the companion loses a unit there are entries $t+1$ and $\alpha-1\ge t$ with all others at most $t$. This covers $\alpha=t+1$ as well. For $x_h>0$ and $\alpha<c_a$, the move from $h$ to $a$ preserves the complementary sum on $Y$ and raises the first-row pair sum to $U$. When $\alpha=c_a$, replacing the zero complementary value is harmless. The remaining overlap allows the companion exchange because $x_g\le\alpha\le t<c_g$. The exchange can only increase the complementary sum on the original witness.

**Lines 110–136.** An outside companion can be moved into $E$ without touching the witness. The endpoint exchange fits because $c_p\ge c_\ell$ and the smaller position can hold $d\le t$. If the two original first-row pair values must be reordered, the companion in $E$ has capacity at least $c_p$, and the new recipient at $p$ needs at most the previous passing value. The transformed parameter $t$ is the original $s$. The pair retained as $W$ already witnessed the original failing table, including when a new companion was selected. This last fact is necessary in Section 6.

From now on $g=p-4\ge1$, $n=g+1=p-3$, $T=t+1$. The list rule plus either companion argument gives $D\ge n+1=p-2$, hence equality under the working assumption. Each tail coordinate has effective capacity $\min(c_\ell,t)$, so allowing a unit back into $L$ is equivalent to its total being at most $H-1$. Both members of $W$ can individually hold $t$. The available integer totals in $G,L,W$ are intervals starting at zero with respective maxima $gt,H-1,\min(K,2t)$ when $K\ge0$. This proves both directions of (1).

## 3. Upper bound on $K$ and the final two positions

**Lines 142–165.** If $r=\min(J,K,2t)\ge T$, equation (1) gives $0\le J-r\le gt+H-1$. A split of $r$ into two entries at most $t$ and the new split $(T,r-T)$ both fit, with $r-T\le t-1$. The new split changes a specified failing list completion to a passing table while preserving the witness sum.

For the movable companion the choice of the failing split is postponed until the $(n+1)$st active query. If a question went elsewhere, only the ordinary ambiguity is required. For a large companion the potential timing problem occurs at the $n$th active query. The following decisions are online within the overall horizon of $n+1$.

| History when the $n$th active query arrives | Choice and remaining ambiguity |
| --- | --- |
| One earlier query in $W$ | Choose the passing list completion. Both $a$ and the other member of $W$ are hidden. |
| One earlier outside query away from $W$ | Choose the failing list completion. Both splits on $W$ remain possible. |
| No earlier outside query | Choose the failing list completion. If the final query is away from $W$, retain both splits. If it is in $W$, give $T$ there and use $r-T$ at the other member. |

In the last row a move from $a$ to the unqueried member gives $\alpha-1\ge T$ and $r-T+1\le t$. A final query inside the active set also falls under the case away from $W$ and gets the committed value. If $n$ active queries are never reached, the list rule suffices. This proves $\min(J,K)\le t$.

If $K\ge T$ now, $J\le t$ fits in one member of $G$. Including a member of $W$ in the list is legitimate even though the original list rule excluded witnesses. Its new first-row entry is at most $T$ in every specified passing completion, and the other member stays zero. Thus the witness survives. The movable companion adds the needed question, or the large one transfers a unit to the fixed zero. This gives $K\le t$.

**Lines 167–189.** Put $r=\max(0,J-gt-H+1)$. At least one feasible pair exists, so $r\le K\le t$. Consequently $c(W)\ge V+r$ suffices as well as being necessary in (1). If there are two feasible pairs, two can be found sharing a member by using a maximum-capacity member. Write the pairs as $\{b,u\}$ and $\{b,v\}$, reserving $d$ for the original donor value. Both pairs allow $x_b=r$ when their other first-row entry is zero.

Let $\varepsilon=1$ for the movable companion and $0$ otherwise. The active set $S=M\cup\{j\}$ has size $k+1$, where $k=n+1+\varepsilon=g+2+\varepsilon$. Stop after $k-1=g+1+\varepsilon$ distinct queries in $S$, leaving two positions.

* If $u$ or $v$ was queried, its first occurrence fixed a zero witness position. After removing that occurrence and the optional companion, exactly $g=n-1$ ordinary list-and-donor queries have occurred. The optional companion was indeed assigned since at most two of the $k-1$ queries were the reservation and donor, and $g\ge1$. The ordinary ambiguity applies, even if both $u$ and $v$ were queried.
* If neither was queried, the queried positions are precisely the donor and all $g+\varepsilon$ other positions. The original passing assignment outside the optional companion has the $g$ listed entries, donor $d-1$ and residual $T$ on the two candidates. With a zero list the donor already answered $d-1$. With a positive list it would answer $d$, leaving residual $T-1$ before the adjustment. Reduce the current reply by one. This current index is either the donor with $d\ge1$ or the final listed position with positive value. It cannot be the optional companion because there is at least one ordinary listed position. The condition is known as soon as the index of the $(k-1)$st active query is received. Earlier replies remain intact. The remaining sum is $T$, and $(0,T)$ passes while $(1,t)$ fails since the largest first-row pair is then $\alpha+t=U-1$.

This yields $k$ forced queries. For a large companion $k=n+1$, the extra step is required only if all $k$ queries were internal. Use the displayed passing split, leaving every entry except $a$ at most $T$. The hidden move $a\to b$ is feasible because $r+1\le T\le c_b$. Its new first-row peak is $(\alpha-1)+T=U-1$. For a movable companion $k=n+2$ already. The extension of uniqueness to all of $E$ in the movable case follows by choosing a companion outside a three-member union, valid even for $|E|=4$.

**Implementation caution.** The word “the” in “the passing completion” at line 187 matters. An arbitrary passing completion can put more than $T$ at a hidden position. For example take $g=2$, $t=2$, $\alpha=4$, $T=3$, $r=0$, the ordinary list $(2,2)$ and donor value one. Use capacities $(c_b,c_v,c_u,c_a,c_p,c_{g_1},c_j)=(9,7,6,4,3,3,1)$ and $(R,U,V)=(11,7,15)$. The active replies $v=0,p=2,j=1$ admit the prescribed passing values $(x_{g_1},x_u)=(3,1)$. The move $a\to b$ then fails as required. They also admit $(0,4)$, which still passes after that move. This example distinguishes two implementations of the local reply rule. The draft uses the former and needs no change in its logic.

## 4. The failure criterion and the timed replies for $J>K$

**Lines 195–207.** With $x(W)=K+1$ the complementary sum on $W$ is $V-1$. If the second row passed, moving a unit from $p$ to a tail position with room would give an actual boundary transfer. The resulting first row fails at exactly $U-1$. The second row must still pass by Section 1. Every witness selected at that endpoint differs from $W$ since $x(W)$ stayed fixed. For $\alpha>t$ the retained companion is $a$ unless the overlap already gave a contradiction. For $\alpha=t$ the companion can change and uniqueness over all of $E$ is available. Thus in either case the new witness is impossible.

If the large entry $T$ is at $i\ne p$ and the entry at $p$ is $z\le T$, moving $T$ to $p$ exchanges the complementary pair

$$
(c_i-T,c_p-z)\quad\longrightarrow\quad(c_i-z,c_p-T).
$$

The maximum cannot decrease since $c_i\ge c_p$ and $z\le T$. The sum stays constant. The best pair using neither affected position stays unchanged, the one using both retains its sum, and the best using one cannot decrease. Thus a failure after this exchange implies a failure before it. A displaced movable companion is eligible at its new position by $c_i\ge T\ge\alpha$, and (1) is unchanged. This verifies the direction of the comparison needed for the criterion.

**Lines 209–245.** From $1\le\delta\le gt+H-1$, choosing $h=\max(1,\delta-gt+1)$ gives $1\le h\le\min(H,\delta)$ and $0\le r=\delta-h\le gt-1$. Hence the final prepared value $q$ can be chosen below $t$, even for $g=t=1$. The first tail allocation has a removable unit.

Use $k=n+\varepsilon$, with the same convention for $\varepsilon$. The horizon is $k+1-\varepsilon$. Here is an equivalent rule using only past observations. At query number $k-1$ in $M$, give $q$ if $L$ has already appeared and $T$ otherwise. On the first query in $L$, choose the lower tail allocation precisely when exactly $k-1$ indices of $M$ have already been queried. In that event $T$ was already given and the remaining $q$ is still hidden, so raise it by one. In all other cases use the higher allocation. This includes the case in which the last query in $M$ never occurs. When completing a history with no prior tail query use the higher allocation. The total assigned outside $\alpha,T$ is always $K+h+r=J$. The first and second replies in $W$ are $K,0$.

| Number asked in $M$ | Remaining possibilities and verified move |
| --- | --- |
| At most $k-2$ | Both special positions are hidden. The adjustment has not occurred. Transfer $T\to q$ so that both become at most $t$. |
| $k-1$, with $T$ hidden | An early tail query consumed at least one of at most $2-\varepsilon$ outside queries. A hidden zero of $W$ remains. Give it a unit from $T$. |
| $k-1$, with the last small entry hidden and a separate companion hidden | Give that entry one unit from $\alpha$. Even after the adjustment the recipient ends at most $T$ and the companion remains at least $T$. |
| $k-1$, with the last small entry hidden in all other cases | After allowing for the separate companion if needed, at most one outside query remains. Without a tail query move a hidden tail unit to a hidden zero in $W$. With a tail query the adjustment occurred and $W$ is untouched, so give it one unit from $q+1$. |
| $k$, with a separate companion hidden | At most one outside query occurred. Move a unit from the companion to the hidden zero of $W$. |
| $k$, in all other cases | The outside budget is exhausted by the separate companion if present. Both $W,L$ are untouched. Move one unit of the positive tail allocation to $W$. |

The transfers into $W$ from the tail or from $q+1$ yield $x(W)=K+1$ and $x(L)=h-1\le H-1$, with all non-role entries at most $t$. They use the failure criterion. The other moves directly fail the first-row test. The counts exhaust all histories, including when the penultimate internal query is the very first one. This proves $0\le J\le K\le t$.

## 5. Tail capacities, orientation and a common witness

**Lines 250–270.** A tail column of capacity at least $T$ allows an enlarged pool of size $n+1+\varepsilon$. Besides $\alpha,T$ there are $g+1\ge2$ ordinary spots, so using one for $J$ still leaves the final zero before $T$. With at least two hidden, the move from $T$ to that zero works. With one hidden, at most one outside question was asked, leaving a hidden zero in $W$. With none hidden, a separate large companion must exist and be hidden. All these changes decrease the peak enough. Hence every $c_\ell\le t$ on $L$. In the orientation calculation, $K-J\ge0$ and the capacity slacks of the roles are nonnegative. Also $c(G)\ge c_p$ and $c(L)\ge1$, so $S-V\ge c_p+1$. Reversing the rows in a different normal configuration would force this same quantity to be at most $c_p-1$.

**Lines 272–287.** Since $J\le t\le gt$ and $H\ge1$, feasibility for a fixed eligible companion reduces to $c(W)\ge V$. If either member of $W$ had capacity no larger than a member of $G$, replacing it would violate uniqueness. Thus both members strictly dominate $G$, leaving only the companion as a possible further earlier index. This puts every witness in the first three positions despite ties.

Two distinct witnesses must overlap and each must contain the other's companion, else uniqueness for that companion is violated. Taking the larger $t$ and thus the smaller $\alpha$ works for both because the entries fit and $J\le t$. In the large-companion case the first query among $a,a'$ gets zero and the second gets $\alpha$. The rule remains valid if the first of them is queried after the active list has been committed to a passing completion. With at least $n$ active queries among $n+1$ total queries, at most one of $a,a',b$ is visible. A hidden $\alpha$ and a hidden zero therefore remain, and their one-unit transfer gives opposite decisions. With fewer active queries use the original list ambiguity. The witness is common to all configurations.

## 6. The two batches and the last case split

**Lines 291–305.** After asking $E\setminus\{b\}$, consistency with some boundary transfer is a test on the observed entries and public parameters. It can be evaluated by finite enumeration without additional questions. If none exists, observing $b$ leaves a connected fiber on $\{p\}\cup L$ with no changing internal move, so the decision is determined. Otherwise use the original symbols of a consistent transfer. Its recipient must be $p$ since $c_\ell\le s<t+1$ for every $\ell\in L$. The original witness satisfies $x(W)\le K\le s$ at the failing table.

**Lines 307–320.** If $a\in O=E\setminus W$, its entry was observed. Normalization retained its index because any overlap swap that changed it would have left it in $W$. Among pairs omitting $a$, only $W$ can have capacity sum at least $V$. For a pair using $p$ or $L$, its capacity sum is at most that of the largest member of $W$ and any member of the nonempty $G$, which falls short by (5).

If a pair using $a$ could witness with $x_a=\alpha$, choose $h$ maximizing capacity in $E\setminus\{a\}$. The proposed auxiliary row at lines 313–318 uses distinct places, has sum $\alpha+t+1+J=R$, and fits because $J\le s$, $c_\ell\ge1$. Its first peak is $U-1$ before the transfer from $\ell$ to $p$. The pair $\{a,h\}$ passes the second test at both endpoints. For $\alpha>t$ Section 2 excludes the overlap with $x_h=0$. For $\alpha\le t$ exchanging the companion produces a normal witness containing $a$, contrary to the common $W$. Therefore the second test is exactly $x(W)\le K$ on this branch. If true, all entries outside $\{a,p\}$ are at most $s$. The first test then requires $x_p\ge t+1$, which conversely leaves at most $J\le K$ outside $\{a,p\}$. The branch is determined by $p$ alone.

**Lines 322–342.** If $a\in W\cup L$, then $\alpha=s$ by the original witness bound or the tail capacity bound. Each member of $O$ can hold the normalized companion value $t$ since $c_p\ge t+1$, and (1) holds for all these choices. To bound a given member of $O$ against the largest member of $W$, use another member of $O$ as companion. There are at least two in $O$. This proves that only $W$ has capacity sum at least $V$ anywhere.

For $\alpha\ge2$ the $p-3\ge2$ ordinary positions in $M$ can absorb $J\le\alpha\le2(\alpha-1)$. If the companion came from $W$ then $K=\alpha$ by both bounds on $x(W)$. Assigning $\alpha$ at the first queried member of $W$ leaves a hidden zero whenever at most one has been queried. With at least two hidden positions in $M$, moving a unit from its last one to another gives peak at most $t+\alpha$. With one hidden, the same bound follows by moving to the hidden zero of $W$. With none hidden all outside positions remain unseen. Moving a unit from $\alpha$ to a zero leaves every entry except $t+1$ at most $\alpha-1$, including the recipient since $\alpha\ge2$.

For $\alpha=1$ and $J=K\in\{0,1\}$, put the $K$ units on a fixed member of $W$ and the tail unit at a fixed positive-capacity member of $L$. With at least two hidden positions in $M$ the proposed internal move destroys the first witness. With one or none, the candidate recipient in $W$ has capacity at least $t+1\ge2$ and holds at most one. The move raises $x(W)$ to $K+1$, so the second test fails. The only remaining integer option is $(\alpha,J,K)=(1,0,1)$. On a passing branch every entry away from $p$ is then at most one. Conversely $x_p\ge t+1$ and $R=t+2$ leave at most one unit outside $p$, enough for both tests to pass. The branch again depends only on the answer at $p$.

These auxiliary adversaries are global lower bounds on $D$. They do not need to preserve the actual first-batch transcript. The final branch rule does preserve it. Either choice of $b$ gives the advertised total of at most $p-1=D+1$ questions.

## 7. Reproducible finite checks and editorial suggestions

Run **python -B check_orders.py** in this directory with assertions enabled. The [checker](check_orders.py) uses standard Python only. The [recorded output](check_orders.txt) was obtained with Python 3.12.4 in one process.

| Check | Parameters | Ordered histories checked |
| --- | ---: | ---: |
| Section 3, through $k-1$ active queries | 255 | 188,700 |
| Section 3, large companion and one additional active query | Included above | 25,800 |
| Section 4, through all $n+1$ queries | 246 | 190,440 |

For Section 3 I used $g,t\in\{1,2,3\}$, $\alpha\in\{t,t+1,t+2\}$, positive and zero lists, donor values $1,t$, and all admissible $r$ for the chosen lists. I enumerated all ordered active histories at the stated lengths, all final feasible splits at the two hidden positions, and the two specific splits used by the proof. The inactive coordinates are common to both completions through $k-1$ active queries. The two-candidate case occurred 9,890 times, including 1,800 reductions of the donor reply and 6,430 reductions of the final ordinary reply. The other 1,660 had a zero list. Both possible next active queries were checked for each large-companion history.

For Section 4 I used $g\in\{1,2\}$, $t\in\{1,2,3\}$, the same companion choices, $K\in\{0,t\}$, one or two tail coordinates, and both extremes of the prepared ordinary total. I checked every ordered query history of the target length for those fixtures. In these fixtures the second-row witness is unique by capacity alone. This isolates the timing argument. It leaves the general failure criterion to the proof at the start of Section 4 above. The fixtures test local implications and make no assumption that the contradictory configurations satisfy $D=p-2$.

I recommend three small wording edits.

1. At lines 175–187 rename the candidates $u,v$ or $w_1,w_2$ to distinguish the index currently named $d$ from the donor value $d$.
2. At line 187 specify “use the displayed passing split, in which every entry other than $a$ is at most $T$.” The implementation example above explains why.
3. At line 254 write “if at least two places in $M$ remain hidden.” At line 231 one can equivalently use the condition “at the first query in $L$, exactly $k-1$ queries in $M$ have occurred.” This makes the online timing explicit.
