# Verification guide

A passing run means that the chosen computations completed and the stored results matched their tests. Source reliability, novelty and the practical value of the assumptions still require judgment.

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

The base checks use the standard library. On Windows, `py -3` can replace `python`. Lean 4.37.1 is pinned in [lean-toolchain](lean-toolchain). If you use elan, install the pinned release before an offline run. Proof checks use only the Lean distribution and local modules. They write intermediate files to a temporary directory. A separate matching comparison, `python -B fairness/checks/two_types.py --networkx`, can use NetworkX 3.4.2.

## What is proved and what is measured

| Result | Machine-checked scope | Other evidence |
|---|---|---|
| Saarland | [Saarland.lean](tourism/Saarland.lean) checks numerical hypotheses, the two-group cut, July's necessity among single questions for some rise, and the shortest proof of both rises for the published table. | [Certificates](tourism/Certificates.lean) and [worst-case depth](tourism/WorstCase.lean) check the exact criterion for every subset and optimal worst-case depth eleven. The [count of 515](tourism/CERTIFICATES.md) follows by counting subsets. [Sensitivity](tourism/sensitivity/) is computational. |
| Questions chosen in advance | [Transfers.lean](tourism/adaptivity/TRANSFERS.md) characterizes fixed lists by transfers and their minimum by equivalence classes. | [Adaptivity note](tourism/adaptivity/ADAPTIVITY.md) distinguishes worst-case and table-specific costs. |
| Example family | [SevenMonths.lean](tourism/adaptivity/SEVEN.md) checks exact fixed, adaptive and certificate budgets for every member, including the seven-month example. | The example is synthetic. [The uniform upper bound](tourism/adaptivity/FORMAL.md) and [best possible constant](tourism/adaptivity/SHARPNESS.md) have separate Lean proofs. |
| Different peak lengths | [RankBound](tourism/adaptivity/general/RankBound.lean) proves the ordered-prefix bound for any way of breaking capacity ties. [RankSharp](tourism/adaptivity/general/RankSharp.lean) proves the best constant at each size from $3p+1$ on. | [RankCertificates](tourism/adaptivity/general/RankCertificates.lean) checks the certificate cost on those examples. [Working paper](notes/queries/) gives paper arguments and a separate finite solver. |
| Two batches | [Lean guide](tourism/adaptivity/batches/formal/FORMAL.md) covers the one-query upper bound. [Sharpness](tourism/adaptivity/batches/formal/SHARP.md) checks zero loss up to four columns and attainable loss one from five on. | The [explicit construction](tourism/adaptivity/batches/BATCH_PLAN.md) and its time bound are separate from the Lean statements. Run `python -B tourism/adaptivity/frontier.py --input tourism/adaptivity/five.json --depth --two-rounds` for fixed 4, adaptive 3, two batches 4. |
| Ticket allocation | [Proof map](fairness/FORMAL.md) covers sincere play, the heterogeneous position test, exceptional rows, sharpness, the example and the Borda structures. | Counts, the general dynamic program, two-type construction and candidate complexity argument are separate. |
| Sales tables | [Disclosure.lean](disclosure/Disclosure.lean) checks the specified bounds and witnesses. [Minimum.lean](disclosure/Minimum.lean) proves the two minimum fixed counts for the 2–6 point scenario. | [Further cut arguments](disclosure/CUTS.md) and the interpretation of the annual report have different support. |

A Lean statement has a formal domain. Read the definitions of feasible rows, valuations, directions and query menus before using the result. The checker prints axiom dependencies for selected results. Standard principles can include `propext`, `Classical.choice` and `Quot.sound`. A source scan for unfinished proofs is an additional diagnostic. The Lean kernel is the proof checker.

## Source audits and rebuilds

* [Eurostat](tourism/README.md) gives the URL, frozen extract, row tests and digests. A source recheck accepts a local JSON-stat file. The live cube may have changed.
* [Twelve starting months](tourism/calendar/) recomputes window coverage, exact signs and peak dates. It uses a common set of three-year spans. Compare both choices of reference year.
* [Independent title cards](docs/review.html) use separate files for titles and AI readings. [The offline reader](evidence/audit/compare.py) compares one completed progress export and can check a partial file without revealing the project labels.
* [Corporate reporting](disclosure/README.md) describes optional checks against SEC inline XBRL HTML files. The offline tests use reported totals and synthetic examples.
* [The literature audit](evidence/audit/README.md) can replay the search from a local archive of the 47 response pages. Without those pages it verifies the retained fields and the sampling protocol. It cannot recover every excluded title.
* [Tourism manuscript](notes/peak/README.md) contains compilation instructions. For [the picking-order manuscript](notes/draft/drafts.tex) run `pdflatex -no-shell-escape -halt-on-error drafts.tex` twice in its directory. Inspect the PDF and compare mathematical claims with any changed proof code before copying it into the site. PDF timestamps can vary.
* [Questions manuscript](notes/queries/) documents the two compilations and its source checks. [Twelve bilingual claims](evidence/claims/) spell out which outside passage and which project argument support each statement.
* [Drawing programs](art/README.md) regenerate the original train scene. The [catalogue](docs/photos/catalog.json) supplies individual source and licence links for photographs. Attribution and date checks are separate from original-camera-file authentication.

The optional `python -B tests/certify.py` uses Node 18+ to compare the browser engine with Python on all 4,096 disclosure sets for each of 13 inputs, including boundary cases, exact large-integer thresholds and selected counterexamples.

Two further Node 18+ comparisons use the Python standard library. Run `python -B tests/calendar.py` for 128,304 series comparisons across 891 spans, twelve months, two alignments, two definitions and three series. Run `python -B tests/letters.py` to check 192 first requests and all 12,213 possible first replies across three synthetic ledgers.

The optional [browser suite](tests/browser.py) uses Playwright for Python and its browser binaries. After installing Playwright and the desired browsers, run `python -B tests/browser.py` for a temporary loopback server. Use `--motion --pages index` to exercise the train ride, `--engine webkit` or `--engine firefox` for another rendering engine, and `--sizes 390:844:zh 1280:800:en` for specific viewports and languages. `--base https://velvet8418.github.io/what-follows/` tests the published site over the network. Browser tests avoid posting anything to external services.

For integration work, check the website in both languages with keyboard navigation, on a narrow viewport and with reduced motion. Run the visitor experiments at the stated boundary values. No step in the offline mathematical checks submits data, publishes a result or contacts a web service.
