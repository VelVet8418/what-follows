# What can a short list of monthly figures establish?

Editorial and computational review of a retrospective Eurostat exercise · 20 December 2026
AI-assisted internal review. The same AI contributor worked on earlier checks. This is neither external peer review nor an official Eurostat analysis.

## Recommended result for the paper

Of 1,136 same-code comparisons between adjacent calendar years, 1,004 answered **no** to the question “Did both residence groups’ shares of nights in their own two busiest months rise?” In **81 of those 1,004 comparisons** (8.1%), every shortest set of monthly answers ruled out a joint increase while permitting each group to increase in a different feasible table. Naming a specific group whose share could not have risen required one more month in 79 cases and two more in two cases.

The 81 comparisons involve **54 regional codes in 18 countries** and have **266** shortest sets of months between them. In another 62 comparisons some shortest sets rely on incompatibility and others identify a group. In total, 143 comparisons have at least one shortest set relying on incompatibility, amounting to 463 such sets. One comparison may have several equally short explanations. Counting sets would overweight cases with many ties.

This is a statement about which published figures suffice to justify a claim. For a regional briefing, the answer to “Did both shares rise?” can require less evidence than an account naming a group. A shorter certificate assumes the analyst has already seen the data. It cannot establish savings in survey effort, reduced disclosure risk, or an effect of tourism policy.

## Cohort and timing

[Eurostat’s regional indicator](https://ec.europa.eu/eurostat/statistics-explained/index.php?title=Tourism_statistics_-_seasonality_at_regional_level) uses the two busiest months’ share of annual nights. The project applies that definition separately to domestic and foreign residents, allowing different months across groups and years. Residence means residence inside or outside the **reporting country**. The unit is a guest-night in covered tourist accommodation, NACE Rev. 2 groups 55.1–55.3. The observations include holiday accommodation and campsites. They do not count visitors or all travel.

The [source cube](https://doi.org/10.2908/TOUR_OCC_NIN2M) uses an annual time index plus a month dimension. [Eurostat metadata](https://ec.europa.eu/eurostat/cache/metadata/en/tour_occ_esms.htm), §§3.1, 3.4, 3.6, 15 and 17, describes regional monthly counts from reference year 2020, annual transmission, national reporting thresholds, geographic breaks and revisions. An ending year of 2022 compares January–December 2021 with January–December 2022. The exercise assumes current annual group totals are already available. A July answer in this setting cannot be interpreted as a forecast available in July.

The archived extract contains 249 four-character EU codes. All appear in at least one of the official [2021](https://gisco-services.ec.europa.eu/distribution/v2/nuts/nuts-2021-units.json) and [2024](https://gisco-services.ec.europa.eu/distribution/v2/nuts/nuts-2024-units.json) GISCO inventories. The two versions account for 242 and 244 of these codes respectively. [NUTS revisions](https://ec.europa.eu/eurostat/web/nuts/history) matter. The 2023 counts for each of NL31/NL35 and NL33/NL36 match across all three series and all thirteen fields. The earlier and later comparisons use different codes. The Portuguese codes PT16–PT18 and PT19/PT1A–PT1D also occupy different periods. The analysis never joins across codes. Equal code strings do not verify unchanged boundaries or methods.

| Filter, applied in order | Comparisons remaining |
|---|---:|
| 249 codes × five possible end years, 2021–25 | 1,245 |
| Exclude 35 missing one or more required rows | 1,210 |
| Exclude 19 with blank counts, all also flagged | 1,191 |
| Exclude 55 complete pairs with flags | 1,136 |

Equivalently, the 1,210 present pairs include 74 flagged pairs. The complete cases span 245 codes and all 27 countries across the period. FRY1, FRY2, FRY3 and FRY5 have no eligible comparisons. Four-character codes index statistical areas, including some covering entire countries. Avoid describing a balanced panel of 245 distinct jurisdictions. The exclusion rule discards flags including [estimates and low reliability](https://ec.europa.eu/eurostat/api/dissemination/sdmx/3.0/structure/codelist/ESTAT/OBS_STATUS?format=tsv) as well as [confidential entries](https://ec.europa.eu/eurostat/api/dissemination/sdmx/3.0/structure/codelist/ESTAT/CONF_STATUS?format=tsv). Do not infer that every blank was confidential. The exercise hides cells of already complete tables.

## Post hoc checks on composition

“Joint required” means every shortest no certificate depends on incompatibility. “Totals suffice” counts negative comparisons requiring zero extra months.

| Ending year or restriction | Comparisons | No | Joint required | Totals suffice |
|---|---:|---:|---:|---:|
| 2021 | 211 | 186 | 8 | 45 |
| 2022 | 212 | 212 | 13 | 112 |
| 2023 | 234 | 231 | 18 | 8 |
| 2024 | 239 | 176 | 19 | 1 |
| 2025 | 240 | 199 | 23 | 1 |
| All five years combined | 1,136 | 1,004 | 81 | 167 |
| Codes with five eligible comparisons | 1,030 | 917 | 70 | 163 |
| Ending in 2024 or 2025 | 479 | 375 | 42 | 2 |
| Both restrictions | 412 | 327 | 34 | 2 |

The last three rows overlap the main sample. The complete five-comparison subset has 206 codes across 24 countries. The joint result persists in each restriction, while **157 of the 167** cases resolved by totals alone end in 2021 or 2022. Report the latter concentration. Do not infer a stable annual frequency, a trend or a pandemic effect. Neighbouring comparisons share a year of data. Comparisons have equal weight regardless of destination size.

## Published work and scope of the contribution

The strongest defensible contribution is the exact comparison between certifying a negative conjunction and certifying a named failure, evaluated on a specified release of regional data. The sources checked below give precedents for its components. I found no matching empirical analysis among them. This targeted review does not establish priority.

| Publication and evidence checked | Relevant overlap and limit |
|---|---|
| Fernández-Morales, Cisneros-Martínez and McCabe (2016), [*Tourism Management* 56, 172–190](https://doi.org/10.1016/j.tourman.2016.04.004), [RePEc abstract](https://ideas.repec.org/a/eee/touman/v56y2016icp172-190.html) | Decomposes regional seasonality by origin and travel motivation using the Gini index. Disaggregation for management already has a substantial precedent. |
| Szajt (2022), [*Two-tier seasonal concentration of tourism in the European Union*](https://doi.org/10.24917/20833296.181.13), Crossref abstract | Uses Eurostat nights, two visitor categories and changes in seasonal concentration at country level in 1990–2018. The paper’s terminology for origin should not replace Eurostat's residence definition here. |
| Ružić and Gavrić (2026), [*Tourism and Hospitality* 7, 231](https://doi.org/10.3390/tourhosp7080231), Crossref abstract | Particularly close data setting. A balanced 2020–24 panel covers 61 Mediterranean EU NUTS 2 regions. The outcome is annual Gini concentration and the analysis investigates associated factors. |
| Dobra and Fienberg (2000), [*PNAS* 97, 11885–11892](https://doi.org/10.1073/pnas.97.22.11885), Crossref abstract | Bounds feasible cell counts under fixed margins for disclosure limitation. Here the object being bounded is a joint Boolean decision on two ranked sums. Individual attainable bounds can refer to different tables. |
| Fischetti and Salazar (1999), [*Mathematical Programming* 84, 283–312](https://doi.org/10.1007/s10107980022a), publisher metadata only | Two-dimensional cell suppression is established optimization territory. The accessible record supports this topic comparison only. The current exercise takes truthful columns from a fully published table to support an inference. |
| Jiang, King, Schmaltz and Tanner (2020), [*Political Analysis* 28, 65–86](https://doi.org/10.1017/pan.2019.19), Crossref abstract | Ecological regression with partial identification uses bounds with contextual assumptions and tests them on known tables. The present uncertainty set uses only arithmetic compatibility. No model of individual behaviour is estimated. |
| Dafni et al. (2021), [ITCS 87](https://doi.org/10.4230/LIPIcs.ITCS.2021.87), [long version, §2.2](https://arxiv.org/html/2010.07405v1#S2.SS2), passage checked | Minimum evidence at a particular input is the established input-specific certificate concept. Distinguish this from the maximum certificate size over all inputs. |
| Byramji (2024), [*Discrete Mathematics* 347, 113954](https://doi.org/10.1016/j.disc.2024.113954), [preprint, introduction](https://arxiv.org/html/2211.16402v1#S1), passage checked | Studies deterministic coordinate queries under fixed Hamming weight. Here each answer gives a bounded monthly count and determines its complementary count. One bit and one monthly count generally have different costs. |

[Search log](search.tsv) records the first pages of 18 Crossref queries on 20 December 2026. Dafni et al. was also followed from Byramji. Publication records and abstracts differ in depth. A claim of exhaustive novelty would require broader indexing and citation tracing.

## Reproduce

Run `python -B audit_series.py PATH_TO_TOURISM` with the project's tourism directory containing `eu27.csv` and `portfolio/portfolio.csv`. The [checker](audit_series.py) verifies both file hashes before reading them. To repeat the code inventory comparison, save both GISCO JSON files under their original names and append their directory as the second argument.

The checker reconstructs the cohort, compares peak shares by exact integer products and finds zero ties against the prior year. It enumerates all hidden witness pairs for negative comparisons, testing separate feasibility and joint capacity. It rechecks 466,607 subsets at the reported minimum and one below, plus larger subsets through the first specific failure where needed. Sufficiency persists on revealing more months. This proves minimality for the negative comparisons within the stipulated integer model. This script does not re-solve positive minima or fixed lists. Those have separate project checks. The 81-case result is computational. The proof for the Belgian example applies to one comparison.
