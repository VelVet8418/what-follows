# Verification guide

A passing run means that the chosen computations completed and the stored results matched their tests. Source reliability, novelty and the practical value of the assumptions still require judgment.

## Synthetic round and two-batch benchmarks

Run from the repository root. The browser replay uses Node.js. The Python data checks use only the standard library and need no network. The final command needs the Lean version in [lean-toolchain](lean-toolchain).

~~~sh
node tests/rounds.js
python -B tourism/adaptivity/batches/extensions/check_rounds.py --full
python -B tourism/adaptivity/batches/extensions/ladder_intervals.py --full
python -B tourism/adaptivity/batches/extensions/ladder_counts.py
python -B tourism/adaptivity/batches/extensions/check_release.py --full
python -B tourism/adaptivity/batches/extensions/strict_rows.py
python -B tourism/adaptivity/batches/extensions/strict_material.py
python -B tourism/adaptivity/batches/extensions/strict_family.py --full --jobs 3
python -B tourism/adaptivity/batches/extensions/check_round_data.py --extreme --jobs 2
python -B tourism/adaptivity/batches/extensions/check_decisions.py --full
python -B tourism/adaptivity/batches/extensions/check_graph_scores.py
python -B tourism/adaptivity/batches/extensions/check_shift_scores.py
python -B tourism/adaptivity/batches/extensions/check_repeat.py
python -B tools/check.py --track proofs --proofs-only --lean lean
~~~

The default `tools/check.py` run checks both sets of search layers, the [individual bounded-capacity records](tourism/adaptivity/batches/extensions/data/capacity/) and a replay sample. To recompute one vector with a C11 compiler, run `python -B tourism/adaptivity/batches/extensions/check_capacity.py --vector 9 7 7 6 3 2 2 1`. It also recomputes the row counts in [the nine-column family](tourism/adaptivity/batches/extensions/LADDER.md). Use `ladder_intervals.py --full` for the game on all 2,618 representatives. The full repository run includes this check. Lean verifies the interval transfer for expressions meeting the stated conditions. The `--full` run adds all two-batch hits, all next-question labels, the 648 original scores, 288 graph variants and two runs of 320 observations with two letter maps. The [repeat comparison](tourism/adaptivity/batches/extensions/REPEAT.md) covers 80 cases. Replaying all round witnesses and the seven-column reductions takes longer. Use the separate commands below for those.

The [round guide](tourism/adaptivity/batches/extensions/ROUNDS.md) separates the formal costs from the first-query enumeration. The [data dictionary](tourism/adaptivity/batches/extensions/data/) explains overlapping search grids. Replaying positive instances does not rerun the negative grids.

An [optional C11 comparison](tourism/adaptivity/batches/extensions/TERMINAL.md) checks the formulas for two or three unread positions. From the extensions directory use `python -B check_terminal.py 8 --jobs 3` for 57,172,500 local states. The corresponding test at 15 takes much longer. These tests are separate from the repository's Python checks.

Use `check_round_data.py --full --jobs 4` in [the extensions directory](tourism/adaptivity/batches/extensions/) to replay all 993 grid cases. Use `check_ladder.py --full --jobs 4` in that directory for all 144 constructed cases, including the 12 shared with the grid. The default checks verify all 75,757 round-search vectors. To run a single vector with a C11 compiler, try `python -B tourism/adaptivity/batches/extensions/check_round_vectors.py --vector 6 6 5 4 4 3 3 2 1`. The [search protocol](tourism/adaptivity/batches/extensions/ROUND_GRIDS.md) explains how to rebuild a layer with a C11 compiler. The [model protocol](tourism/adaptivity/batches/extensions/DECISIONS.md) separates the offline calculations from inference.

The [seven-column paper arguments](tourism/adaptivity/batches/extensions/seven/) have a separate finite check. From the root run `python -B tourism/adaptivity/batches/extensions/seven/verify.py --jobs 3` with Python 3.12. It runs 38 checks. Add `--regression` to run only the four additional numerical samples. The largest small-capacity check can take tens of minutes. Mathematical review of the reductions remains necessary.

## Local checks

At the repository root with Python 3.10+:

| Command | Scope |
|---|---|
| `python -B tools/check.py` | Frozen source fingerprint, tourism screen and counterexamples, shorter paper checks, allocation tests, disclosure tests, literature audit, web export freshness and static files |
| `python -B tools/check.py --full` | Also run the slow enumerations and extra independent algorithms |
| `python -B tools/check.py --track fairness --full` | One track in isolation. Other names are `tourism`, `proofs` (the question model), `disclosure`, `evidence`. |
| `python -B tools/check.py --proofs-only` | Compile the Lean modules in dependency order with the pinned Lean version |
| `python -B tools/check.py --full --lean` | Run both suites. Supply a local binary with `--lean /path/to/lean` if needed. |
| `python -B tools/export.py --check` | Check the static datasets and English text edition against their sources |
| `python -B tools/relay.py --list` | List the [five open proof targets](PROOFS.md). Run `python -B tools/relay.py P01 --fresh` to compile a statement. Supply `--check FILE` for a trusted proof submission. |
| `python -B tests/relay.py --lean lean` | Exercise the CLI in a temporary copy with a toy proposition. This test proves no research claim. |

The base checks use the standard library. The source check scans each selected Lean file, including comments, for proof placeholders, native decisions and axiom declarations before running the computations. Only a run with Lean compiles the proofs. On Windows, `py -3` can replace `python`. Lean 4.37.1 is pinned in [lean-toolchain](lean-toolchain). If you use elan, install the pinned release before an offline run. Proof checks use only the Lean distribution and local modules. They write intermediate files to a temporary directory. A separate matching comparison, `python -B fairness/checks/two_types.py --networkx`, can use NetworkX 3.4.2.

## What is proved and what is measured

| Result | Machine-checked scope | Other evidence |
|---|---|---|
| Saarland | [Saarland.lean](tourism/Saarland.lean) checks numerical hypotheses, the two-group cut, July's necessity among single questions for some rise, and the shortest proof of both rises for the published table. | [Certificates](tourism/Certificates.lean) and [worst-case depth](tourism/WorstCase.lean) check the exact criterion for every subset and optimal worst-case depth eleven. The [count of 515](tourism/CERTIFICATES.md) follows by counting subsets. [Sensitivity](tourism/sensitivity/) is computational. |
| One August | [Ardennes](tourism/portfolio/FORMAL.md) covers the published splits and fixed cost for BE34, 2021–22. [AdaptiveBelgium](tourism/portfolio/ADAPTIVE.md) checks that ten adaptive questions cannot suffice in general for those margins. | [All comparisons](tourism/portfolio/), [group identification and sample sensitivity](tourism/portfolio/review/REVIEW.md) and [fixed lists](tourism/portfolio/FIXED.md) use exact computation. The 81 comparisons are a count on this extract. |
| Hilton | [Hilton.lean](disclosure/hotel/FORMAL.md) checks the reconciliation model and its conditional bounds at the stated precision. | [Source review](disclosure/hotel/review/REVIEW.md) checks the issuer’s definitions and reported totals independently of those implications. |
| Questions chosen in advance | [Transfers.lean](tourism/adaptivity/TRANSFERS.md) characterizes fixed lists by transfers and their minimum by equivalence classes. | [Adaptivity note](tourism/adaptivity/ADAPTIVITY.md) distinguishes worst-case and table-specific costs. |
| Example family | [SevenMonths.lean](tourism/adaptivity/SEVEN.md) checks exact fixed, adaptive and certificate budgets for every member, including the seven-month example. | The example is synthetic. [The uniform upper bound](tourism/adaptivity/FORMAL.md) and [best possible constant](tourism/adaptivity/SHARPNESS.md) have separate Lean proofs. |
| Different peak lengths | [RankBound](tourism/adaptivity/general/RankBound.lean) proves the ordered-prefix bound for any way of breaking capacity ties. [RankSharp](tourism/adaptivity/general/RankSharp.lean) proves the best constant at each size from $3p+1$ on. | [RankCertificates](tourism/adaptivity/general/RankCertificates.lean) checks the certificate cost on those examples. [Working paper](notes/queries/) gives paper arguments and a separate finite solver. |
| Shorter matching family | [Compact](tourism/adaptivity/batches/compact/FORMAL.md) attains the saving at every size from $h+k+1$ on. [Small](tourism/adaptivity/batches/compact/small/FORMAL.md) includes the exact maximum for two busiest months. | [Lean proof of necessity](tourism/adaptivity/batches/dimension/formal/FORMAL.md). The [dimension argument](tourism/adaptivity/batches/dimension/DIMENSION.md) separates a fixed list from a sorted prefix. |
| Three busiest months | [TriBound](tourism/adaptivity/batches/triple/FORMAL.md) covers the two-batch upper bound $D+2$. [NineExact](tourism/adaptivity/batches/triple/nine/NineExact.lean) proves the four optimal costs and sharpness from nine on using [GapSharp](tourism/adaptivity/batches/triple/lower/FORMAL.md) for the larger sizes. | A [nine-column check](tourism/adaptivity/batches/triple/nine/) uses projections, explicit reply partitions and transfers. [Other finite checks](tourism/adaptivity/batches/gap/CHECKS.md) include a ten-column minimax calculation and tests of a larger family. |
| Sorted order versus fixed choice | [AtSumMain](tourism/adaptivity/batches/dimension/prefix/PREFIX.md) gives $P=D+\max(h,k)$ and $F=D$ at $m=h+k$. | Sorting can be costly even when a better fixed choice is optimal. |
| Unequal peaks | [RouteThirteen](tourism/adaptivity/batches/ordered/FORMAL.md) gives $D=6$ and $B_2=F=P=9$ on 13 columns. The general formal implication assumes its stated capacity and path hypotheses. | [Tree construction](tourism/adaptivity/batches/gap/UNEQUAL_RANKS.md) includes written steps for producing a family. |
| Arbitrary peaks | The [short-prefix result](tourism/adaptivity/batches/higher/formal/SHORT_FORMAL.md) covers $P<h+k$. The [general written argument](tourism/adaptivity/batches/higher/README.md) also covers long prefixes. | Separate AI reviews and Python checks for [long](tourism/adaptivity/batches/higher_review/REVIEW.md) and [short](tourism/adaptivity/batches/short_review/REVIEW.md) prefixes and an [exact-total case](tourism/adaptivity/batches/exact/REVIEW.md). |
| Snowbound inn | [InnCriterion](tourism/adaptivity/batches/higher/inn/InnCriterion.lean) covers universal integer sharing, translated floors, a three-slip obstruction and its repair. | [Finite checks and sources](tourism/adaptivity/batches/higher/inn/) separate the synthetic rows, Gurvich's Boolean characterization and the [open P01 statement](PROOFS.md). |
| Two batches, two peaks per row | [Lean guide](tourism/adaptivity/batches/formal/FORMAL.md) covers the one-query upper bound. [Sharpness](tourism/adaptivity/batches/formal/SHARP.md) checks zero loss up to four columns and attainable loss one from five on. | The [explicit construction](tourism/adaptivity/batches/BATCH_PLAN.md) and its time bound are separate from the Lean statements. Run `python -B tourism/adaptivity/frontier.py --input tourism/adaptivity/five.json --depth --two-rounds` for fixed 4, adaptive 3, two batches 4. |
| Ticket allocation | [Proof map](fairness/FORMAL.md) covers sincere play, the heterogeneous position test, exceptional rows, sharpness, the example and the Borda structures. | Counts, the general dynamic program, two-type construction and candidate complexity argument are separate. |
| Sales tables | [Disclosure.lean](disclosure/Disclosure.lean) checks the specified bounds and witnesses. [Minimum.lean](disclosure/Minimum.lean) proves the two minimum fixed counts for the 2–6 point scenario. | [Further cut arguments](disclosure/CUTS.md) and the interpretation of the annual report have different support. |

A Lean statement has a formal domain. Read the definitions of feasible rows, valuations, directions and query menus before using the result. The checker prints axiom dependencies for selected results. Standard principles can include `propext`, `Classical.choice` and `Quot.sound`. A source scan for unfinished proofs is an additional diagnostic. The Lean kernel is the proof checker.

## Source audits and rebuilds

* [Eurostat](tourism/README.md) gives the URL, frozen extract, row tests and digests. A source recheck accepts a local JSON-stat file. The live cube may have changed.
* [Twelve starting months](tourism/calendar/) recomputes window coverage, exact signs and peak dates. It uses a common set of three-year spans. Compare both choices of reference year.
* [Independent title cards](docs/review.html) use separate files for titles and AI readings. [The offline reader](evidence/audit/compare.py) compares one completed progress export and can check a partial file without revealing the project labels.
* [Corporate reporting](disclosure/README.md) describes optional checks against SEC inline XBRL HTML files. The offline tests use reported totals and synthetic examples.
* [The literature audit](evidence/audit/README.md) can replay the search from a local archive of the 47 response pages. Without those pages it verifies the retained fields and the sampling protocol. It cannot recover every excluded title.
* [One August, two possible increases](notes/records/) gives the paper, exhibit checks and links to the portfolio verification. `python -B notes/records/check_records.py` audits the selection counts, thresholds, tabulated summaries and 720 exchanges. The `--full --track tourism` checks separately recalculate the portfolio minima.
* [Tourism manuscript](notes/peak/README.md) contains compilation instructions. For [the picking-order manuscript](notes/draft/drafts.tex) run `pdflatex -no-shell-escape -halt-on-error drafts.tex` twice in its directory. Inspect the PDF and compare mathematical claims with any changed proof code before copying it into the site. PDF timestamps can vary.
* [Questions manuscript](notes/queries/) documents the two compilations and its source checks. [Twelve bilingual claims](evidence/claims/) spell out which outside passage and which project argument support each statement.
* [Drawing programs](art/README.md) regenerate the original train scene. The [catalogue](docs/photos/catalog.json) supplies individual source and licence links for photographs. Attribution and date checks are separate from original-camera-file authentication.

The optional `python -B tests/certify.py` uses Node 18+ to compare the browser engine with Python on all 4,096 disclosure sets for each of 13 inputs, including boundary cases, exact large-integer thresholds and selected counterexamples.

Two further Node 18+ comparisons use the Python standard library. Run `python -B tests/calendar.py` for 128,304 series comparisons across 891 spans, twelve months, two alignments, two definitions and three series. Run `python -B tests/letters.py` to check 224 first requests and all 14,251 possible first replies across four synthetic ledgers.

For the two-sided decisions run `node tests/both.js --full` to compare 4,653,056 sets of disclosures with the portfolio, plus tiny enumerated tables and constructed examples. Run `node tests/august.js` for 561,715 integer splits of August and the ten-question responses. Run `python -B tests/hotel.py` for all 23 × 540 paired fee allocations and the smaller model after applying the notes. These programs check separate implementations. They do not authenticate the original data.

The [ten-column supplement](notes/sharp/) includes an independent projection checker. Run `node tests/ten.js` for 24,452 rows, all 1,024 first lists, and 59,049 disjoint first/second list choices using the hardest first reply. The browser shows the 848 first lists of size at most six. The script also checks which entries the sequential strategy reads.

Run `node tests/thirteen.js` to check the [thirteen-column challenge](https://velvet8418.github.io/what-follows/six.html?lang=en#thirteen). It fixes F and G first with zero home counts. For each of the 5,448 possible second lists of up to seven distinct new columns over the three books, the test checks a passing and a failing allocation related by one exchange. This includes 990 lists of exactly seven columns. Add `--full` to enumerate all 17,181,292 feasible rows across the books, recount the 41, 36 and 31 passes and check that each exhibited sequential, two-letter and fixed strategy always decides correctly. These checks concern finite examples. The lower bound over arbitrary first letters comes from Lean.

For the [family with two columns of capacity three](tourism/adaptivity/batches/gap/TWO_GATES.md), [GatesExact](tourism/adaptivity/batches/gap/gates/GatesExact.lean) checks all four optimal costs. For every common rank $r\ge3$, loss $e$ with $1\le e\le r-1$ is attainable at every size $m\ge3r-2+e$. The full loss $r-1$ is attained from $4r-3$ on. [Proof map and thirteen-column examples](tourism/adaptivity/batches/gap/gates/). This is a construction. The uniform upper bound at larger ranks still depends on a written argument. In the full proofs track, [changing transfers](tourism/adaptivity/batches/gap/check_two_gates.py) test 17 cases and [reply counts](tourism/adaptivity/batches/gap/count_transcripts.py) compute all four costs separately for 14 of them. The row counts are computational.

The default run also checks every minimum certificate, all unresolved first replies after three questions and all passing transcripts of the [three-batch strategy](tourism/adaptivity/batches/extensions/STRICT_EIGHT.md). A second program reconstructs the sequential tree and the lower-bound witnesses. The four StrictEight modules verify the exact costs and the three-batch rule. The two minimum capacities in that note depend on finite exclusions.

For the [three-parameter family](tourism/adaptivity/batches/extensions/STRICT_FAMILY.md), the default run checks the affine forms and all 13 representatives. `--full` checks all 108 direct tests. Lean proves the transfer from matching positive tables and the four-column certificate result for arbitrary parameters. The complete list of forms, the partition into classes and the game solutions use Python.

Run `python -B tourism/adaptivity/batches/extensions/check_nine.py` for the synthetic nine-column witness. This is also part of the default proofs track. The check includes the five-query paths on all 11,234 feasible rows and a common defeating reply for each of the 466 first sets of at most six columns.

The [seven- to nine-column deletion grids](tourism/adaptivity/batches/extensions/CHECKS.md#can-we-simply-delete-a-month) vary the margins and thresholds on submultisets of the synthetic ten-column example. The full run checks both the transfer-based search and a separate replay by explicit reply partitions. The larger capacity grids have their own commands in the linked note. The minimum dimension remains open here.

The optional [browser suite](tests/browser.py) uses Playwright for Python and its browser binaries. After installing Playwright and the desired browsers, run `python -B tests/browser.py` for a temporary loopback server. Use `--motion --pages index` to exercise the train ride, `--engine webkit` or `--engine firefox` for another rendering engine, and `--sizes 390:844:zh 1280:800:en` for specific viewports and languages. `--base https://velvet8418.github.io/what-follows/` tests the published site over the network. Browser tests avoid posting anything to external services.

For integration work, check the website in both languages with keyboard navigation, on a narrow viewport and with reduced motion. Run the visitor experiments at the stated boundary values. No step in the offline mathematical checks submits data, publishes a result or contacts a web service.
