# Which sentence supports this claim? · 从一句话回到原文

There are three separate collections. Each has a different purpose.

| Collection | What is recorded | What remains to check |
|---|---|---|
| [20 selected readings](review.json) | Five per track, with passage locations, bilingual summaries and a proposed question | Check context in the source and whether the question already has an answer |
| [2,676 OpenAlex records](works.json) | Title, year, type, DOI if present, indexed flags, query IDs, topic and keyword tags | Determine topical fit, current version and findings in the full text |
| [100 sampled titles](audit/README.md) | 25 per track with AI-assisted preliminary judgments and reasons | Blind human reassessment and disagreements |

[在官网检索](https://velvet8418.github.io/what-follows/library.html) · [笔记出处和核验范围](reading.md) · [抽查方法和误收例子](audit/README.md)

这三个集合独立取材。20 条阅读笔记中 17 条核对了全文中的相关段落，3 条只引作者摘要。和大索引规范题名相同的只有 5 条，其中一条的版本不同。索引还包括勘误、数据集和书评。不能把 2,676 个作品编号当成 2,676 项独立研究，也不能用一个低频词证明学术空白。

## How the screen was made

On 20 December 2026, 17 retained title queries in the [OpenAlex Works API](https://developers.openalex.org/) gave 3,708 hits across 47 result pages. The pipeline groups by OpenAlex Work ID. The 3,571 distinct IDs include 895 exclusions. There were 814 failures of a topic-specific English regular expression, 75 formatting failures and six cases involving pollen or radon removed after exploratory inspection. This is a versioned exploratory query set. Other trial searches were not included. No query hit the ten-page safety limit in this snapshot.

[queries.json](queries.json) records the query phrases, first-page URLs, counts and page digests. Numeric query IDs are stable and nonconsecutive. [excluded.json](excluded.json) records the query IDs and reason for each exclusion. Only selected fields are redistributed. The original API response pages are not included. [summary.json](summary.json) gives the counts. [scan.py](scan.py) contains the exact rules. Metadata from [OpenAlex](https://openalex.org/) is available under [CC0](https://creativecommons.org/publicdomain/zero/1.0/). No article full texts are bundled.

1. The date filter runs through 20 December 2026. The words in the 17 queries reflect this project's starting questions and are predominantly English.
2. After ID deduplication we reject records marked retracted, empty titles, titles longer than 300 characters and strings containing markup delimiters or a URL pattern. We require a topic-specific match for at least one query that retrieved the record. A final rule removes the six observed off-topic hits.
3. Each selected work receives zero or more keyword families from its **title alone**. Counts across columns overlap. Neither a match nor an empty cell describes a study's method with certainty.
4. The index has 2,543 distinct normalized titles, 2,028 records with a DOI and 1,358 with an open-access flag. An identifier and a flag do not guarantee current access. For example, the record behind [W7242395652](https://openalex.org/W7242395652) had a removal notice at the original source. See the [scope record](../fairness/sources.md). The snapshot preserves its metadata and the website flags it.

The [audit](audit/README.md) records publication types, duplicate titles, selection errors and exclusions. An unanchored substring can make a biological title look like corporate reporting. Relevant non-English titles can be dropped. No systematic coverage, individual paper quality, field-wide rate or novelty conclusion follows.

## Checking the closest prior results

A [second search](queries/NEIGHBORS.md) went beyond the title screen. Its [24 query records](queries/queries.tsv) include slice juntas, value queries and uncertainty exploration. The fixed-list characterization can be recovered by grouping bits in prior slice arguments. Rank-dependent bounds for other query and benchmark choices also predate this project. Cite those distinctions when describing the proof track. A [tourism comparison](../tourism/portfolio/review/REVIEW.md) looks separately at seasonality, disclosure control and partial identification. The searches support specific comparisons with the works checked. They cannot certify novelty.

## Run offline

At repository root, use Python 3.10 or later.

```sh
python -B evidence/scan.py
python -B evidence/audit/sample.py
python -B evidence/audit/sample.py --draw
```

The default scripts verify snapshot consistency, recompute included tags and counts, and check the sampling protocol. They cannot recreate a rejected title that was not retained. With the archived pages available locally use `python -B evidence/audit/sample.py --pages path/to/pages`. A live request can change as OpenAlex adds or merges records. For a fresh comparison use `python -B evidence/scan.py --new scratch/fresh` from a checkout with network access, subject to [current API access and usage limits](https://developers.openalex.org/). The destination must be new. Use `--pages` with `--new` to build from existing local pages without any network calls.

## Turn a lead into a test

Start with one decision and list the information the decision maker has. Identify a source sentence and specify its assumptions, unit and date. Write down what would contradict the claim. Search neighbouring terms, another language and later versions. Report the closest result even if it answers the proposed question in full. Bring the passage locator and any remaining difference to the [discussion](https://github.com/VelVet8418/what-follows/discussions).
