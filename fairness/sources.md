# Sources and scope of the priority check

Checked on 20 December 2026. An open question in the November preprint has a subsequent public proof. A search confined to journal citations would miss it.

| Source | What was checked | Relevance |
|---|---|---|
| [Anholcer, Bartkowiak, Bosek and Grytczuk, arXiv 2611.41596v1](https://arxiv.org/abs/2611.41596v1), 30 Nov 2026 | [Full text](https://arxiv.org/html/2611.41596v1), Sections 2, 4, 6 and 8 | Conjecture 4.4 covers two lengths for $n\ge3$. Problem 8.2 asks about the even length. Propositions 4.2 and 4.3 construct families and count the even family. Corollary 6.2(a,b) gives bounds on bundle sizes and late picks. |
| [Matthew-Eucaristo, public proof](https://github.com/Matthew-Eucaristo/universal-efx-draft-classification/blob/36b2eeab0c863586008695284b27a53d326cb607/proof.tex), commit dated 1 Dec 2026 | Read the theorem and the proof for both lengths in the source. [Maintained version](https://github.com/Matthew-Eucaristo/math-problems/tree/main/problems/universal-efx-draft-classification) | Establishes the two positive-Borda classifications using the earlier count and position bounds. This already supplies a public derivation, independent of the separate Zenodo record. |
| [Anholcer et al., arXiv 2612.02800v1](https://arxiv.org/abs/2612.02800v1), 1 Dec 2026 | [Follow-up text](https://arxiv.org/html/2612.02800v1) | Treats paths, deletion budgets, repeated rounds and further graph questions with Borda scores. |
| [Zixuan He, OpenAlex abstract](https://api.openalex.org/works/W7242395652), 3 Dec 2026 | Reconstructed the indexed abstract. Both [first](https://zenodo.org/records/24767333) and [later](https://zenodo.org/records/24873673) record pages showed removal notices. | The abstract claims both classifications. The corresponding full proof was unavailable. The removal itself gives no mathematical verdict. |
| [Vamshi Jandhyala, Optimal picking orders for any number of agents under Borda scoring](https://hexagonmath.org/2612.03477) | Abstract and references, including a linked [Lean development](https://github.com/jvvk/mathematics/tree/round-robin-borda-v2/round-robin-borda) | Maximizes expected total welfare under independent uniform rankings. Universal EFX asks for a condition on every ranking profile. |

The date of a commit records a version. It cannot by itself establish the first date a proof was publicly accessible.

## Dependencies of the arguments

- Anholcer et al., Lemmas 2.1 and 2.3, give the realization argument and chronological score bound. Remark 2.4 underlies the independent play-tree check. Example 2.6 supplies the word `12323` and the failing observer ranking. Theorem 2.7 gives a linear-time formula per ordered pair with a nonempty target for positive Borda. The paper adapts its target-sorting step to arbitrary strictly decreasing positive rows.
- The two-type argument uses [Edmonds' weighted matching algorithm](https://doi.org/10.6028/jres.069B.013). The optional [NetworkX implementation](https://networkx.org/documentation/stable/reference/algorithms/generated/networkx.algorithms.matching.max_weight_matching.html) maximizes cardinality first, then weight. Maximizing the number of edges acceptable to B in a perfect matching minimizes the number forced to use A.
- The proposed reduction in [Appendix A](../notes/draft/drafts.tex) uses Numerical Matching with Target Sums. [Varma, Theorem 16](https://arxiv.org/html/1510.00958v2#Thmtheorem16), states the problem and its strong NP-completeness, citing Garey and Johnson (1979). The input has indexed positive integers. Equal values remain separate choices. This source supplies the starting problem. The reduction to picking orders is a separate argument for review.

## Reproducible search leads

- [OpenAlex works citing the original preprint](https://api.openalex.org/works?filter=cites:W7241997532) returned three indexed works at the time of the check. The GitHub proof appeared in a separate search.
- [arXiv query for universal orders and EFX](https://export.arxiv.org/api/query?search_query=abs%3A%22universal%22%20AND%20abs%3A%22EFX%22&sortBy=submittedDate&sortOrder=descending).
- [GitHub repositories mentioning the preprint in their README](https://github.com/search?q=%222611.41596%22+in%3Areadme&type=repositories). Related searches included positive-Borda, Borda with EFX, and Lean formalizations.
- [OpenAlex keyword search for picking orders and EFX](https://api.openalex.org/works?search=%22picking%20orders%22%20%22EFX%22). Further queries paired picking sequences with scoring vectors, or drafts with Borda and envy.

## Boundary of the literature claim

The cited Borda proofs derive results for the fixed common scores from the number of goods down to 1. Theorem 4.5 of the original paper quantifies over all nonnegative additive valuations and all tie-breaking choices. The present question fixes a score row for each person, then varies the ranking associated with that row. The search is incomplete. It cannot establish priority for the heterogeneous criterion, word counts, dynamic program, two-type construction or proposed complexity reduction. These extensions require independent review.

No third-party paper or externally authored implementation is bundled here. For attribution and an exact account of the hypotheses, see [proof.md](proof.md).
