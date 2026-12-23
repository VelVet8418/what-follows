# Six columns cost at most one extra query · 六列只需多备一问

**两组各取前三。** 已知每列合计和第一行总数，允许所有满足合计的非负整数表。六列时，无论容量有多大，最优两批成本 $B_2$ 和最优逐次成本 $D$ 都满足 $D\le B_2\le D+1$。例如[六列合成账](ROUNDS.md)逐问四次、两批五次，所以上界可达。

## Scope

[Transfers.Six.gap](formal/SixGap.lean) allows arbitrary natural capacities, a natural first-row total and arbitrary integer caps. It includes zero capacities, tied columns and empty feasible slices. Each question discloses the entire column. Both deterministic lists may have repeated entries. The length counts each entry. The second list may depend on the complete first reply. Inclusive cutoffs $U,V$ use strict caps $U-1,V-1$ in `voteN`.

For depth at most two, use singleton lists. At depth at least four five fixed columns suffice by subtraction. The remaining case has depth three. A zero column can be skipped together with one unknown column. A tie among non-root capacities is covered by [TwoRoots](formal/TwoRoots.lean). The root itself may tie another position.

1. **One threshold at or above the whole row.** An excessive cutoff makes the decision constant. At equality a passing row has at most three positive entries. [SupportSix](formal/SupportSix.lean) bounds the excess along accepting paths. [SixPositive](formal/SixPositive.lean) handles positive replies, and [SixTightTree](formal/SixTightTree.lean) gives the fixed triple after a zero root reply. [SixTight](formal/SixTight.lean) includes the exchanged rows and boundary cases.
2. **Both slacks positive.** Write $L=R-U$ and $K=S-V$. Passing means that each row has a complementary triple whose sum is at most its slack. [StrictJump](formal/StrictJump.lean) classifies adjacent changes, [StrictActive](formal/StrictActive.lean) limits the deciding positions, and [StrictFixed](formal/StrictFixed.lean) returns the required fixed continuation. [SixGap](formal/SixGap.lean) combines both regimes.

[The dimension theorem](formal/ThreeBySize.lean) gives the best uniform allowance for all positive capacities at every size except seven. It is zero up to four columns, one at five and six, and two from eight on. A [seven-column counterexample](SEVEN_PROGRESS.md) would have depth exactly four, with both cutoffs strictly below the row totals.

Run `python -B tools/check.py --track proofs --proofs-only --lean lean` from the repository root. Optional synthetic tests from this directory are `python -B check_jump.py 5` and `python -B verify_exact.py 8`. They exercise adjacent cells and the tight first-row case separately. The theorem has no search cutoff.
