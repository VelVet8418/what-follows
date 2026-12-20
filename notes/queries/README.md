# How many questions can adaptivity save?

What Follows? project · Working paper v0.2 · 20 December 2026

AI-assisted research for independent review. Not peer reviewed. No claim of priority.

[Read the paper](../../docs/assets/adaptive-questions.pdf) · [Edit the source](queries.tex) · [Run the numerical checks](check_queries.py)

The domestic and foreign peak pairs in the published Saarland table share August. A reader who knows the table can certify both rises with three months. A procedure with only the margins may have to disclose eleven. To measure the value of adaptation, compare the worst-case cost of a fixed list with the worst-case cost of a decision tree.

| Instance | Evidence | Adaptive D | Two batches B₂ | Fixed F |
|---|---:|---:|---:|---:|
| Saarland, 2025 | 3 for the published table | 11 | 11 | 11 |
| Seven synthetic months | 2 at worst | 3 | 3 | 5 |
| Five synthetic months | 2 at worst | 3 | 4 | 4 |

For any two peak lengths at least two and below the number of positive columns, their maximum p bounds the saving F − D. Even a prefix in descending order of column total costs at most D + p. For each ordered rank pair, examples attain the bound at every size at least 3p + 1. Every question returns a full exact column, and every nonnegative integer table with the stated margins is allowed.

For two peak months in each row, one follow-up list always suffices to get within one question of a fully adaptive tree. The bound B₂ ≤ D + 1 is sharp at every size m ≥ 5. The proof identifies a common pair of columns for the case where the shortest sufficient prefix costs two more than a tree. Omit either member from the first P − 1 columns, then ask that member or column P according to the first answers.

**Project question.** When each row uses its three largest entries, is the largest possible value of B₂ − D one, two or three? Section 17 gives a five-column example with a gap of one. A larger example, a stronger upper bound or an earlier reference would help. We make no claim about the question’s status in the literature.

## Read or reproduce

The standalone source uses pdfLaTeX, New PX, Helvetica, TikZ and an inline bibliography. It needs no external figures, shell escape, bibliography program or network access. Run the following from this directory with a full TeX Live installation. The delivered PDF was built with TeX Live 2026.

```sh
pdflatex -no-shell-escape -halt-on-error -jobname=adaptive-questions queries.tex
pdflatex -no-shell-escape -halt-on-error -jobname=adaptive-questions queries.tex
python -B check_queries.py
```

The Python program needs only the standard library in Python 3.10 or later. Offline inputs are the four residence rows and the parameters of the synthetic examples. It imports no project solver. To compare the rows, their sums and the aggregate series with the current Eurostat service, optionally run `python -B check_queries.py --live`. Later changes or flags can cause that comparison to fail.

- Section 3 and the checker cover all 4,096 subsets of the published answers. Exactly 515 certify the decision. These include all 512 supersets of June, July and August and three further eleven-month sets. The four inclusion-minimal certificates are the triple and those three sets. Each excluded set admits an explicit alternative obtained by transferring 7,714 domestic or 11,650 foreign nights. The checker independently minimizes each row peak by filling the hidden row as evenly as capacities permit, then tests the transfers. It also checks both worst-case completions for all 660 choices of first month and hidden pair.
- Sections 4 and 5 give a direct adversary for the sharpness examples. Every feasible row in this family has at least a positive entries, where a is the smaller peak length. Any a positive entries certify a decision. If their sum exhausts the row, check the other row on the unique completion. Otherwise the first row already fails.
- Sections 6–8 prove the universal prefix bound. Section 8.2 includes a numerical example of the change of endpoint roles, checked in the program.
- Section 9 gives a family with B₂ = D + 1 at every size m ≥ 5. Sections 10–15 prove the matching upper bound. The seven-month example shows how to choose the follow-up. The proof explains why the two positions used to reach the other row's threshold can be chosen consistently across changes at the prefix boundary.
- Section 16 constructs a two-batch plan from the margins and thresholds when both ranks are two and P ≥ 5. A polynomial-time transfer test on the current branch determines which column to ask. The algorithm does not require the optimal tree depth as input. Its running time bound is per input, without enumerating all possible histories. Appendix A gives the transfer test, including the contribution of already disclosed columns.
- Section 17 uses ranks three with capacities (4,3,3,2,1), first-row total R = 4 and strict caps u = 3, v = 7. The checker tests the printed tree, all 21 directed transfers, their symmetric versions and extensions of the shorter first lists. The largest certificate requires three observations in this example.
- Appendix B distinguishes direct enumeration, structural checks and replay of the reply rules. Appendix C records the scope of the formal statements and the references.

The finite solver labels each complete first row by the two peak tests. It groups rows by observed answers to compute fixed costs and certificates. Its tree recursion retains the surviving rows, tries every informative next query and minimizes the largest child depth plus one. For inputs of at most seven columns it also tries all potentially improving first lists and computes each residual fixed cost by direct enumeration.

| Capacities | Ranks | Feasible | Passing | F | Prefix P | D | B₂ enumerated | Largest C |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| 3,2,2,1 | 2,2 | 14 | 8 | 2 | 3 | 2 | 2 | 2 |
| 4,3,3,2,1 | 2,2 | 66 | 7 | 4 | 4 | 3 | 4 | 2 |
| 4,3,3,2,1 | 3,3 | 48 | 26 | 4 | 4 | 3 | 4 | 3 |
| 4,3,3,2,2,1,1 | 2,2 | 334 | 3 | 5 | 5 | 3 | 3 | 2 |
| 4,3,3,3,2,2,2,1,1,1 | 2,3 | 2,291 | 6 | 7 | 7 | 4 | — | 2 |
| 6,4,4,4,3,3,3,1,1,1 | 3,3 | 34,499 | 4 | 7 | 7 | 4 | — | 3 |

## Formal statements and wider checks

The following names refer to the companion sources in the [What Follows? project](https://github.com/VelVet8418/what-follows). The paper and the standalone checker above work without a checkout. To reproduce the proofs use the project instructions for Lean 4.37.1. The general-rank and two-peak developments have separate module trees.

| Claim | Source module and main declaration |
|---|---|
| Transfer graph for an arbitrary decision | `Transfers.lean` · `Transfers.fixed_list_minimum` |
| Two-peak upper bound and sharpness at m ≥ 7 | `Bound.lean` · `Transfers.two_peak_optima` and `Sharpness.lean` · `Transfers.best_two_peak_constant` |
| Two-peak example family, including certificates and baseline | `SevenMonths.lean` · `Adaptive.family_exact`, `Adaptive.shares_on_every_table` |
| General ranks and any nonincreasing capacity order | `RankBound.lean` · `Transfers.rank_optima` |
| Matching fixed and adaptive budgets for both rank orders | `RankSharp.lean` · `Transfers.matching_ranks`, `Transfers.best_rank_constant` |
| General construction including maximum certificate size a | `RankCertificates.lean` · `Transfers.matching_measures`, `Transfers.Match.certificate_max`, `Transfers.Match.passing_exact` |
| One follow-up for ranks two and the choice of omitted column | `BatchBound.lean` · `Transfers.two_batch_optima`, `Transfers.two_batch_boundary` |
| Sharp two-batch loss at each dimension | `BatchSharp.lean` · `Transfers.sharp_two_batches`, `Transfers.best_two_batch_constant` |
| All five costs in the sharp fixed-list family at any rank pair | `BatchFamily.lean` · `Transfers.matching_two_batches` |
| Published Saarland certificates for every subset | `Certificates.lean` · `Saarland.certifies_iff` |
| Saarland worst case and a fixed eleven-query plan | `WorstCase.lean` · `Saarland.WorstCase.optimal` |

The general construction in the paper proves its adaptive lower bound directly. The formal proof of that minimum uses the general gap theorem and the fixed-list minimum. The [two-batch Lean guide](../../tourism/adaptivity/batches/formal/FORMAL.md) and [sharpness guide](../../tourism/adaptivity/batches/formal/SHARP.md) map the proofs to the modules and list the build order. The [polynomial-time construction](../../tourism/adaptivity/batches/BATCH_PLAN.md) in Section 16 and the test in Appendix A use paper arguments. Formal statements about Saarland treat the input counts as given.

For the larger finite checks, run the following in the project's `tourism/adaptivity` directory.

```sh
python -B verify_queries.py
python -B verify_sharp_replies.py
python -B -m unittest -v test_frontier
```

The first program checks positive capacity multisets with 3–8 columns, total at most 12, positive row totals and all ranks from two up to one less than the dimension. For each row it uses every attainable peak and one below the minimum as representative caps. The 50,044 equal-rank and 125,078 unequal-rank settings share underlying tables. The second program replays 21,584 terminal orders and 24,853 prefixes on eleven selected examples. It checks consistent replies on common prefixes and constructs opposite completions. These tests support inspection of the argument. They cannot prove the universal theorem.

## Two-batch checks

The [mathematical argument](../../tourism/adaptivity/batches/BATCH_PROOF.md) and [replay notes](../../tourism/adaptivity/batches/REPLAY.md) are companions to Sections 10–15. The standalone checker here tests the last-reply adjustment of Section 12.3 and verifies the proposed plan on all 334 seven-month rows for both choices of the omitted member. It enumerates the normal configurations and computes every branch's transfer graph directly. For first answers (4,0,0), (0,3,0) and (4,0,2) to A,C,G₁, the algorithm asks G₂, asks B and stops respectively. The wider checks below use only the Python standard library and rely on assertions. Run them from `tourism/adaptivity/batches` without Python optimization.

```sh
python -B check_structural.py 6 7 5
python -B check_structural.py 7 6 5
python -B check_structural.py 7 5 6
python -B check_structural.py 8 5 6
python -B check_replies.py
```

The structural script takes the number of columns, maximum capacity and required shortest prefix length P. It selects parameters with that P and D ≤ P − 2, verifies the common pair and both choices of omission, and checks the other restrictions proved in the paper. Different settings may define the same decision.

| Columns | Max. capacity | P | Capacity vectors | Selected settings | Configurations | Boundary transfers |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 7 | 5 | 924 | 1,051 | 2,245 | 3,724 |
| 7 | 6 | 5 | 792 | 401 | 824 | 2,854 |
| 7 | 5 | 6 | 330 | 103 | 290 | 417 |
| 8 | 5 | 6 | 495 | 116 | 327 | 1,019 |

The two reply rules in Sections 12.3 and 13.3 were checked on 282 and 954 generated examples respectively. They cover 137,520 and 704,160 ordered lists of questions. For each example the program requires identical answers on every common prefix and verifies both completions against the original margins and two peak tests. These experiments check specific steps in the proof, with the mathematical argument covering arbitrary sizes and capacities.

## Record of primary sources

Sources were checked on 20 December 2026. The literature reading was targeted. Each citation supports the specific context below.

1. **Eurostat data.** [Dataset DOI](https://doi.org/10.2908/TOUR_OCC_NIN2M) and [filtered JSON-stat response](https://ec.europa.eu/eurostat/api/dissemination/statistics/1.0/data/tour_occ_nin2m?lang=en&geo=DEC0&time=2024&time=2025&nace_r2=I551-I553&unit=NR). The service reported an update on 20 October 2026 at 23:00 +0200. The query selects Saarland (DEC0), frequency A, 2024 and 2025, unit NR, I551–I553, residence groups DOM, FOR and TOTAL, and TOTAL plus M01–M12. All 78 values agreed, with no flags. The project's wider derivative `eu27.csv` has SHA-256 `e87aac0a85436e2e1eaee8b8c7f0843c30cbc882a399df4b1bd6ac0c31627712`. The checker can be used without that file.
2. **Eurostat indicator.** [Tourism statistics – seasonality at regional level](https://ec.europa.eu/eurostat/statistics-explained/index.php?title=Tourism_statistics_-_seasonality_at_regional_level). The definition before Map 1 specifies the two busiest months' share of annual nights. Map 1 cites the same dataset. The study uses each residence group's own busiest months. The masking experiment and all changes and hypothetical reallocations are project calculations. Counts describe guest-nights, and do not establish visitor numbers, congestion or statistical significance.
3. **Dafni, Filmus, Lifshitz, Lindzey and Vinyals.** [Full preprint, Section 3, paragraph before 3.2](https://arxiv.org/html/2010.07405v1) and [ITCS 2021 extended abstract](https://doi.org/10.4230/LIPIcs.ITCS.2021.87). The weight-one example distinguishes short certificates from linear deterministic depth. The full argument is in the longer version.
4. **Canonne and Gur.** [Preprint, Definition 4.2](https://arxiv.org/html/1702.05678v1) and [CCC 2017 proceedings](https://doi.org/10.4230/LIPIcs.CCC.2017.27). Their convention allows k + 1 rounds for k stages of adaptation. Here the query returns one whole count column and the strategy must always be correct.
5. **Byramji.** [Preprint, introduction and Section 2](https://arxiv.org/html/2211.16402v1) and [journal DOI](https://doi.org/10.1016/j.disc.2024.113954), bibliographic details checked against [Crossref](https://api.crossref.org/works/10.1016/j.disc.2024.113954). The comparison concerns deterministic queries on a fixed Hamming-weight domain. Expanding each capacity into binary coordinates would change the query model.

The paper builds on the project's notes `QUESTIONS.md`, `WORST_CASE.md`, `ADAPTIVITY.md`, `SHARP_BOUND.md`, `CHALLENGE.md` and `FRONTIER_METHODS.md`. AI assistance was used in mathematical development, drafting, proof review, code and typesetting. Two AI readings of an earlier two-batch argument informed the exposition. The text and original diagrams are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), attributed to What Follows? contributors. The checker uses the project's MIT license. Data and third-party works retain their source terms.
