# Can a draft order guarantee fairness before the rankings arrive?

Three people, six goods. Each person picks their favourite remaining good when called. With scores 6 down to 1, **ABCCBA** guarantees that nobody prefers someone else's bundle after the removal of any one of its goods. This is envy-freeness up to any good (EFX). **ABCABC** fails even under a common ranking. C gets $4+1=5$, while A can retain a good worth 6 to C.

Change the scoring scales and an entire class of schedules can stop working. If A and B use `100,64,40,30,20,10` and C uses `10,9,8,7,6,5`, **ABBCCA** works. Exactly six words work for every ranking in this synthetic example. None gives everyone one pick per round.

[Proof note](proof.md) · [Paper and proposed reduction](../notes/draft/drafts.tex) · [Lean proof map](FORMAL.md) · [Sources and attribution](sources.md)

## Run locally

Use a standard Python 3.10 or later interpreter in this folder. No packages, network, account or solver are required.

```sh
python rank_drafts.py 3 1,2,3,3,2,1
python rank_drafts.py 3 1,2,3,1,2,3
python rank_drafts.py 3 1,2,2,3,3,1 --scores "100,64,40,30,20,10/100,64,40,30,20,10/10,9,8,7,6,5"
python rank_drafts.py 3 1,2,3,2,3
```

Labels start at 1. A score row runs from the best rank to the worst. Separate agents with `/`. Enter integer or decimal scores on the command line. For exact rational inputs in Python, use integers or `fractions.Fraction` objects. Omitting the score option chooses positive Borda.

The first run returns `universal: true` and reports 24 labelled universal orders. The second returns a failing ranking. The third accepts the agent-specific example. The fourth reproduces the violation in [Anholcer et al., Example 2.6](https://arxiv.org/abs/2611.41596v1). Agent 3 ranks goods in order 2, 1, 3, 4, 5 and everyone else prefers the smaller number. The draft still takes goods in numerical order. Agent 3 gets goods 3 and 5 worth 4 altogether. After removing good 4 from agent 2, agent 3 values good 2 at 5.

## What is guaranteed?

- The position test takes $n\ge2$ agents and $n<m\le2n$ goods. Each agent has a fixed, strictly decreasing row of positive scores. For $m\ge n+2$, at most $s=2n-m$ rows may fail $a_2+a_3>a_1$. For $m=n+1$ there is no such condition. The word is fixed before rankings arrive, every pick is sincere and every ordered pair is compared. Inputs outside this domain raise an error in `classify`. They may still admit a universal word.
- For a common row the program counts the universal words and constructs one whenever any exists. The count and construction are unavailable for heterogeneous rows in this interface.
- The Python function `worst_arc(word, i, j, row, h=1)` allows general lengths and any strictly decreasing positive row of the observer. It returns the largest signed violation for one ordered pair and a realizing ranking. A positive value witnesses failure. A word is universal at budget one precisely when every ordered pair has a nonpositive value.
- Rankings describe preferences in the model. These statements give no guarantee about manipulation, interpersonal utility, satisfaction after a real booking or groups with linked preferences.

**Cost of the checks.** With validated rows, grouping turns and deciding the position conditions takes $O(m+n)$ operations. The Python classifier also validates $nm$ scores and can spend $O(m^2)$ operations replaying a failure. The Lean Boolean implementation scans up to $nm$ labels. For $k=m-n$, `count_words` tries every partner for the exempt agent and can use $O(k^3)$ score comparisons. The paper's alternative product uses $O(k)$ score comparisons, excluding validation and large-integer arithmetic.

## Reproduce the checks

Run these commands in `fairness/` with Python 3.10 or newer. They use only the standard library. The examples and test inputs are synthetic. Finite comparisons can expose errors in proofs or programs, but cannot prove the general claims.

```sh
python -B test_rank_drafts.py
python -B checks/check.py
python -B checks/heterogeneous.py
python -B checks/recount.py
python -B checks/independent_checks.py
python -B checks/verify_reduction.py
python -B checks/two_types.py
```

- [Unit tests](test_rank_drafts.py) compare the position test with the separate dynamic program, replay violations and check counts against recursive pairings and the shifted-Borda formula. The [unit test log](test_results.txt) includes 28 cases at the exceptional-row boundary.
- [Three-agent check](checks/check.py) exhausts eligible observer rankings and compares the accepted set of words at lengths 5 and 6 to the Borda classification. It obtains 6 and 24 labelled words.
- [Heterogeneous check](checks/heterogeneous.py) evaluates admissible observer rankings and single deletions, stopping at the first violation. It checks [177,692 combinations](checks/heterogeneous.txt) across 20 tables in which every row satisfies $a_2+a_3>a_1$. Its internal labels start at zero.
- [Borda recount](checks/recount.py) uses Equation (2.1) of Anholcer et al., traversing all words up to renaming once every agent is present. At the two specified lengths an absent agent necessarily fails. The [recorded counts](checks/counts.txt) include all 1,323,652 such classes for six agents and twelve goods. This check relies on their formula.
- [Direct play](checks/independent_checks.py) fixes the observer's ranking and branches over all remaining goods on other turns. Any path is realizable by ranking each agent's picks first in pick order, as in [Remark 2.4](https://arxiv.org/abs/2611.41596v1). The test compares 120 tiny cases against full profiles and 14,583 defects against the dynamic program and replayed rankings. It also tests 45,162 additional words and 1,878 common-row counts, including 528 noninteger shifts.
- [Proposed reduction](checks/verify_reduction.py) compares indexed numerical solutions with all eligible labelled pairings on 3,613 balanced inputs, using Theorem 1. Three cases also enumerate admissible observer rankings for all 729 words apiece. The separate direct-play script covers nine inputs and 330,596 words, rejecting failures under common rankings first. Only the proposed proof in Appendix A argues strong NP-completeness.
- [Two-type construction](checks/two_types.py) tests 114 instances against direct play. It also compares exhaustive colourings and the exchange path on 17,477 ordered graph pairs each with and without the two-round restriction. Filtering to cross-round edges can produce duplicate graphs.

See the [additional test log](checks/comparisons.txt) for the last three commands and the optional solver comparison.

## Optional construction for two types

Section 5 of the paper groups agents by the pairs of interior turns they can accept. Under Theorem 1, at most two such groups allow a polynomial-time construction by weighted matching. The default checks use exhaustive matching on tiny graphs. This small example needs only the standard library.

```python
from checks.two_types import find_two_type_word, small_extremes

hard = (100, 64, 40, 30, 20, 10)
easy = (10, 9, 8, 7, 6, 5)
rows = (hard, hard, easy)
print(find_two_type_word(rows, solver=small_extremes))  # (1, 2, 2, 3, 3, 1)
print(find_two_type_word(rows, two_rounds=True, solver=small_extremes))  # None
```

For the polynomial implementation, omit `solver=small_extremes` in an environment with [NetworkX](https://networkx.org/documentation/stable/reference/algorithms/generated/networkx.algorithms.matching.max_weight_matching.html) installed. Run `python -B checks/two_types.py --networkx` to compare the weighted solver with enumeration. Tested with NetworkX 3.4.2. This extension is independent of the main command-line interface.

## Ways to contribute

1. Try to break Theorem 1. Include the full word, score rows, ranking profile, targeted agents and removed good. The supplied replay code assumes the goods have been relabelled by the order in which they are taken.
2. Independently check the interleaving argument in [the proof note](proof.md), Lemma 4, or in the paper, Theorem 5. An enumeration yielding a larger defect would refute it.
3. Add examples in which a common ranking conceals a violation, or a simple two-round order fails despite the existence of another universal word.

## Scope and reuse

This AI-assisted paper is for independent review. The two positive-Borda classifications have a [prior public proof](sources.md). No publication priority or external peer review is claimed. [Lean](FORMAL.md) checks the position criterion, the sharp bound on exceptional rows (`Sharp.sharpness`), the six-word example and both Borda structures. The general word counts, dynamic program, two-type construction, proposed complexity reduction and Python programs remain outside that formalization.

The [repository MIT licence](../LICENSE) covers the project's software and associated documentation. The linked publications and optional third-party packages retain their own terms.
