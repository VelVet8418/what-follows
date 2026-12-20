# How many additional sales figures would settle the direction?

**The actual FY2025 filing already answers the question in words.** [Apple's Form 10-K, Item 7, p. 22](https://www.sec.gov/Archives/edgar/data/320193/000032019325000079/aapl-20250927.htm) says Greater China iPhone net sales fell. No additional figure is needed to read that statement.

Consider a different reporting design. Set aside that direction, keep the [published margins and specified assumptions](README.md), and ask which *other* figures would always suffice to decide whether Greater China iPhone sales rose, fell or stayed flat. The minimum depends on what counts as one figure.

| Allowed addition | Minimum count | A sufficient choice |
|---|---:|---|
| One exact amount for a single other product–segment cell in **one** fiscal year | **8** | iPhone sales in the four other regions for FY2024 and FY2025 |
| One exact FY2025 minus FY2024 change for a single other product–segment cell | **4** | Changes in iPhone sales in the four other regions |

These are minimum counts for a fixed choice that must work for **every** feasible pair of tables. A particular set of values might settle the sign sooner.

## Assumptions

Use five sales categories, five reportable segments and integer millions of US dollars. Each year matches the worldwide product totals and segment totals. The working model further requires positive cells, the 12 other increases from Item 7, and the illustrative 2–6 percentage point share test in [the case description](README.md). These percentages are modeling choices. The annual report gives no numerical range for “moderately higher.”

Select the requested cells before seeing their values. Exclude the target cell, its change, yes/no answers, grouped summaries and combinations of cells. Count one number for one year as one annual amount. A change covers two years in one number. Apply the two menus separately.

## Why these counts are sufficient

Worldwide iPhone sales rose by 8,403 million dollars. Subtracting the four other regions' iPhone changes gives the exact change in Greater China. Eight annual amounts give those same four changes by subtraction.

## Why fewer cannot guarantee success

Start with the two positive tables labeled `2024_base` and `2025_flat` in [apple.json](apple.json). Each has 36,000 in the target cell. This is a synthetic tie.

Pair each other category with a distinct other region.

| Partner category | Partner segment |
|---|---|
| Mac | Americas |
| iPad | Europe |
| Wearables, Home and Accessories | Japan |
| Services | Rest of Asia Pacific |

For one partner, take the following four entries in one year and add the displayed changes. The reverse move negates all four signs.

| | Greater China | Partner segment |
|---|---:|---:|
| iPhone | +1 | −1 |
| Partner category | −1 | +1 |

All four row and column sums stay fixed. The [program](minimal_disclosure.py) checks both moves in each year for every partner. All 16 results satisfy positivity, the published margins, the other directions and the share test. Modifying FY2025 changes the target growth by the displayed sign. Modifying FY2024 changes it by the opposite sign. Each pair of moves therefore gives one rise and one fall.

A plan that distinguishes these two possibilities must observe at least one of the three changed **non-target** cells. The four rectangles share only the excluded target. Their groups of three permissible observations are disjoint.

- **Annual amounts.** A move in a given year leaves the other year untouched. Each of four disjoint groups needs an observation in each year. This gives eight disjoint requirements.
- **Changes.** Restrict the moves to FY2025. A change at a cell outside a given group is identical in both alternatives. Four disjoint groups therefore require at least four changes.

The same counts hold if only the published sums are imposed. Removing the extra restrictions preserves every counterexample, and the row identity still works. Tightening the illustrative cap to five points is different. The [bounds](README.md) then imply a fall without any extra figures. Allowing an explicit statement of the direction also changes the question.

## Run the example

Use Python 3.10 or newer from this directory. No network connection or extra packages are needed.

```sh
python -B minimal_disclosure.py
```

Among other checks, the program constructs two possibilities with the same three iPhone changes in the Americas, Europe and Japan, respectively +2,865, +3,142 and +1,394. Greater China's change is −1 in one and +1 in the other. The Rest of Asia Pacific absorbs the difference. The script also exhibits two tables with seven identical annual observations and opposite signs.

## Extension to other tables

For two periods on an `m × n` grid let `k = min(m − 1, n − 1)`. Suppose a feasible pair has equal target cells and admits both unit moves in either period for each of `k` rectangles sharing only the target. Then exactly `2k` annual amounts or `k` changes suffice under the same menus. The proof above gives the lower bounds. The remaining cells of the shorter target row or column give the upper bounds. The existence of those moves must be checked in each application. Structural zeros, active caps and different definitions across years can invalidate the premise.

This argument builds on familiar table moves and graph connectivity. For background on two-dimensional tables, see [Kao (1996)](https://doi.org/10.1137/S0895480193243274). The numerical certification here concerns a specific public reporting example and the stated question menus.

## Check the two minimum counts in Lean

[Disclosure.lean](Disclosure.lean) defines the tables, the 12 increases and the exact integer inequalities for the share assumptions. [Minimum.lean](Minimum.lean) imports that module. It proves that every successful fixed list has at least the stated length and constructs a successful list of that length for each menu. The final results are `Disclosure.Minimum.minimum_levels` and `Disclosure.Minimum.minimum_changes`.

With Lean 4.37.1 on the search path, run the following in PowerShell from this directory.

```powershell
lean -o Disclosure.olean Disclosure.lean
$env:LEAN_PATH = (Get-Location).Path
lean Minimum.lean
```

In a POSIX shell the corresponding commands are

```sh
lean -o Disclosure.olean Disclosure.lean
LEAN_PATH=. lean Minimum.lean
```

The Lean files use the standard library and the transcribed FY2024 and FY2025 amounts. The source document checks are separate in [verify.py](verify.py). The general extension above is a mathematical argument. The two machine-checked minima concern the specified Apple example.
