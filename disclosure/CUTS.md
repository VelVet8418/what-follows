# Which sets of sales figures always settle the sign?

Apple already states in Item 7 that iPhone net sales fell in Greater China in FY2025. For the [masking exercise](MINIMAL.md), set that direction aside and retain the printed margins, positive integer cells in millions of US dollars, the 12 other increases and the illustrative 2–6 percentage point model, including the comparisons with each other region. Restrict each plan to one of the two exact, non-target cell menus. The tables used below are synthetic.

**Every fixed plan that always determines the sign also determines the exact change.** There are two smallest sets of changes and four smallest sets of annual figures. These counts ignore order. They count sets of positions, without reference to the answers received.

| Choice | Four non-target positions |
|---|---|
| iPhone row | Americas, Europe, Japan and Rest of Asia Pacific |
| Greater China column | Mac, iPad, Wearables/Home/Accessories and Services |

For changes, take either choice once. For annual figures, choose independently for each of FY2024 and FY2025. For example, measuring the iPhone row in FY2024 and the Greater China column in FY2025 works. The minima are four changes and eight annual figures.

## A test for any fixed plan

Build a bipartite graph with a vertex for each product category and each segment. A cell is an edge. Remove the target edge between iPhone and Greater China, then remove every observed edge.

- For changes, use one graph. The row and column sums of the change table are differences of the published sums.
- For annual figures, use one graph per year, removing only that year's observations from each.

The plan works for **every** feasible pair exactly when iPhone and Greater China are disconnected in each required graph.

**Sufficiency.** Take the connected component containing iPhone. Add the published row sums inside it and subtract the published column sums inside it. Edges internal to the component cancel. Among crossing edges, each leaving a row in the component counts positively and each entering a column in the component counts negatively. Every crossing edge except the target is observed. Subtract their signed contributions. The remainder is the target, with coefficient +1. For annual figures, do this twice and subtract the FY2024 result from the FY2025 result.

**Necessity for this model.** Start with the feasible tie `2024_base` and `2025_flat` from [apple.json](apple.json). If the two vertices remain connected, take a simple path between them. Closing it with the target makes an even cycle. Add and subtract one alternately around the cycle in one year. The opposite move reverses all signs. Every row and column sum stays fixed. Choose the year with the surviving path for annual figures, or FY2025 for changes. The two moves give opposite target directions while preserving every requested answer, including agreement with the original tie on those positions.

The extra constraints matter here. [cut_plans.py](cut_plans.py) checks every simple path and both signs in each year against the model, including positivity, the other increases and all share restrictions. A path with `k` intermediate rows and `k` intermediate columns is specified by two ordered lists of distinct vertices chosen from four on each side. For `k = 1, 2, 3, 4` the path counts are 16, 144, 576 and 576. All 1,312 paths admit all four moves. In another model a binding constraint might block the moves. At the five-point cap the sign is already determined without additional observations.

## Why these are the only smallest choices

There are 16 three-edge paths, one for each pairing of an additional product and an additional segment. Each position on the target row or column meets four such paths. Every other eligible position meets one. Four observations can cover all 16 only if all four meet four paths each, with no overlap. A position on the target row and one on the target column share a path, so a mix cannot work at size four. Either entire choice in the table disconnects the endpoints. With annual figures this argument applies separately in both years.

The same **worst-case counts** apply to deterministic adaptive plans. Follow a plan on the tie. If a path remains when the plan stops, the two signed moves give the same answers to every question on that run. By induction the plan asks the same questions and returns the same answer in both worlds. It must err in one. Thus even on the tie it must disconnect the endpoints, and the fixed plans above attain the lower bounds. Some other answers may permit earlier stopping.

## Recheck offline

Place [cut_plans.py](cut_plans.py), [verify.py](verify.py) and [apple.json](apple.json) together. With Python 3.10 or later, run

```sh
python -B cut_plans.py
```

The script checks 5,248 signed moves and compares reachability with explicit path coverage for all 12,951 subsets of up to four of the 24 eligible positions. The graph criterion, classification of smallest sets and adaptive argument are extensions proved here in prose. [Minimum.lean](Minimum.lean) covers the fixed-plan minimum counts.
