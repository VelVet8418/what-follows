# Review of the rank-three two-batch argument

20 December 2026 · AI-assisted mathematical check · [Snapshot](RANK_THREE.md)

The snapshot has SHA-256 `1cefaf29b594dd178cc824b07e7646b221259cc05f76c844b9ce89a8903c8fa7`. This report records an independent AI check. It carries no peer-review status and makes no priority claim.

**Assessment.** I found no counterexample or unresolved logical gap in the argument for $B_2\le D+2$. I checked the quantifiers and timing in Sections 1–4 most closely. I also traced how the original, potentially unnormalized transfer enters Sections 5–6. The argument leaves open whether the loss can reach two.

## What a reply rule must prove

Set $d=p-3=g+3$. A contradiction requires one rule producing replies from the queries seen so far, with two opposite completions after **every** ordered sequence of $d$ distinct queries. This also covers shorter sequences by extension. The hidden positions and the two completions may depend on the entire sequence. The reply to its first query must already be the same across all continuations of that query. The same constraint applies at every later prefix.

I used the following checks.

### 1. Boundary transfers and lists

* At failure the chosen first-row triple has sum $U-1$. Every entry outside it is bounded by its minimum $s$, including $1\le d_{\rm donor}\le s$. The endpoint capacities under the joint-failure rule suffice because only the original recipient can be smaller than the donor capacity.
* If the ordinary list has length $a\ge1$ and there are $u$ movable companions, the last ambiguous local prefix has $a+u$ replies. At least $a+u-1\ge u$ are in $M$, so all movable roles are filled. If the donor was asked, the remaining mass is $t$ plus the last positive entry, or $t+1$ when the list is zero. In the latter case the reply at the donor already saved one unit. This derivation would fail for $a=0,u>0$. The draft treats those cases separately.
* For $r\le2$, if $N=p-r-k$ still falls short of $p-2$, put $q=r+k-2$. At least $q$ eligible donors and $q$ eligible recipients lie outside the rule. After committing on its $N$th query at most $q-1$ outside positions were seen through depth $d$. The balancing step ensures both companion values are at least the current $t+1$ whenever needed. This matters when the increased outside entry reaches $t+1$.
* For $r=3$ with two large companions and an overlap, there are $k+1$ exclusive witness members and two possible donors, including shared companions. If only the shared companion is large, the sign of the entries on $Y\setminus A$ determines which completion to commit to. Those entries are fixed in advance. Replacing a shared column of second-row value zero preserves a witness at the **original** failure, since each removed column had value zero there. This fact is needed again in Section 3.

### 2. Witness mass and uniqueness

The two splits of the witness total agree in their first reply $a$. With two large companions, if two witness questions precede the local commitment, the standard split and success suffice. If the second witness question follows a commitment to failure, reply $T$ on that question and reserve $b-1$ for the last member. In both cases the budget has then hidden both large companions. The extra transfer uses the still unqueried witness member.

In the proof of (2), the eligible triples range over $E$ with fixed large positions removed. For $g\ge1$ consider the first $m_0$ local queries in $M'\cup\{j\}$. If a special member was asked, erase its reserved zero to obtain $m_0-1$ ordinary-rule replies. Otherwise the two special places are exactly the missing ones. A positive ordinary list makes the last local reply either the positive donor or the last positive list entry. Lowering that reply now leaves total $T$ on the missing places. With a zero list the donor already paid the unit. In the passing assignment give zero to whichever special member is asked first. No earlier reply changes. For $g=0$ the first of two special positions cannot be last in $M'$, so the reservation of $T$ works directly.

### 3. The failure criterion and the first tail query

In (3), undoing a successful transfer would produce a boundary failure where $W$ cannot witness the second row. Normalization preserves the fixed large positions and the minimum $t$. Its resulting witness already worked at that failure, so (2) would have two distinct eligible triples. Swapping $T$ back to $p$ preserves the sum of the two affected second-row entries and weakly increases their maximum. This covers all possible intersections of a witnessing triple with the swap.

For $g\ge1$ count $M$ questions **before** the first tail query. Below $m_0-1$ the penultimate $M$ reply is $q$. At exactly $m_0-1$ it has already been $T$, so raising the hidden $q$ is legal. At $m_0$ both entries are visible and no adjustment occurs. At depth $d$ the identity $d_W+d_L=m_0-d_M+\eta$ is exact. With $d_M=m_0-1$ and $\eta=0$, there is precisely one outside question in $W\cup L$. When the last ordinary entry is hidden, both subcases leave tail total $h-1$ in the completion invoking (3).

### 4. Common omission and the capacity gap

The comparison at $t_*$ is valid because $3t\le U-1$ and $t<c_p$. For each original $W$, the best two remaining capacities can accommodate the new companion sum and each is at least $T_*$. When pairs differ, the first query in their symmetric difference fixes a witness member, leaving a hidden companion after at most two questions among the first five. The shared companion value, if needed, is fixed before this choice. This proves uniqueness **per row naming**. Two such triples in the same five positions intersect, giving a first batch independent of all answers.

For (6) at $p=6$, the final exceptional distribution has two queries in $B$ and one in $L$. If $r=t$, then $t=r=J$ and $c(L)=1$. The third query identifies this distribution before its reply is given. Its increase to one is paid by lowering the still hidden $r$. The witness total stays at most $r$ even if the third query lies in $B$.

### 5–6. From one transfer to the full branch

The bound on the two largest capacities outside $A_0$ forces a positive second-row contribution from $A_0$ in any proposed witness meeting it. After zero contributors are removed, the overlap leaves space for both the $d_0$ replacements and one position holding $J$. The resulting transfer contradicts uniqueness for that row naming. For the exceptional $s=1,r=1$ transfer in Section 5, a single replacement loses at least one in capacity and retains at least one of two first-row ones. Two replacements lose at least two.

The second batch is selected by existence of any consistent boundary transfer. One such transfer fixes the notation for the **whole** branch. In the case $d_0=0$, $x_p<T$ and $r>0$, a witness replacing $w$ by $p$ forces $x_w\ge T$ from the total outside $A$. All observed members of $W$ are at most $s<T$, so $w=b$. The test therefore uses only observed entries after the reply at $p$.

## Reproduction and scope

Run the following with standard Python 3.10 or newer in this directory.

```text
python -B check_timing.py
python -B five.py
```

[The timing check](check_timing.py) constructs opposite tables independently at each ordered leaf, evaluates both peak tests directly, and compares inherited answers across sibling subtrees. It passed 65 small cases and 249,690 ordered leaves. These cover joint failure, the witness splits, the two special positions in (2), the first tail query, competing companion pairs and the $p=6$ capacity gap. The inputs are local tests of the proposed rules. They need not realize the global extremal hypothesis. The tests provide finite evidence only. I did not mechanize the argument or exhaust arbitrary capacities or role sets.

[The five-column check](five.py) uses $c=(4,3,3,2,1)$, $R=4$, $U=4$, $V=8$ with inclusive thresholds. There are 48 feasible first rows and 26 successes. Direct minimax gives sequential costs $(4,3,3,4,4)$ by first column. All 31 proper first lists have optimal worst-case total cost four. Thus $D=3$ and $B_2=F=4$.

**Suggested clarifications.** In (2) explicitly write $W\subset E$ and specify that zero goes to the first special position queried in the passing allocation. In the $r=t$ exception to (6), record $c(L)=1$. Give the five-column parameters alongside the closing lower-bound example.
