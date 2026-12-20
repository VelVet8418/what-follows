# Can choosing the next month save a question?

**Eleven monthly answers are necessary in the worst case, even with adaptive questions.** This is a result for the fixed 2022 margins in Belgium’s Province of Luxembourg (BE34), with the 2021 table held fixed. It concerns deterministic strategies that must always return the correct answer.

The [published July answer](README.md) alone rules out an increase in both groups’ top-two shares. A strategy asking July first can therefore stop immediately on those data. On other feasible tables, the very same first question can lead to ten more questions. The minimum certificate size for the published answer is 1, while the optimal worst-case costs for [fixed lists](FORMAL.md) and adaptive strategies are both 11.

## A pair of tables separated by one night

Each question reveals the foreign count for one month. Subtracting it from the known combined count gives the domestic count. In this example a rise takes at least 791,647 domestic or 629,304 foreign guest-nights in the respective group’s own best pair of months.

Here is a family of hypothetical foreign rows. Either July or August can be H, with the other called L. Either April or May can be C. The month J must differ from H, L and C.

| Month | Foreign guest-nights |
|---|---:|
| H | 549,303 |
| L and C | 17,933 each |
| J | 80,000 |
| Other eight months | 66,000 each |

These counts sum to 1,193,169 and fit every monthly capacity. Domestic guests have at least (561,714 − 17,933) + (273,330 − 17,933) = **799,178** nights in L and C. The foreign peak in H and J is **629,303**, one short.

Move one foreign night from any month outside H and J to either H or J. Move one domestic night in reverse. Domestic guests retain at least 799,178 nights in L and C. The foreign peak reaches 629,304. Both rows now pass. The issue is how to keep the two changed months unobserved when the analyst chooses each new question after hearing earlier answers.

## How to answer ten questions

For the first nine questions, give 549,303 to the first summer month asked among July and August and 17,933 to the other. Give 17,933 to the first of April and May asked. Give 66,000 everywhere else. A repeated question receives the same answer. These are partial answers. J will be chosen from the months still unasked.

When the last question arrives, include it when assigning the first summer and spring roles. If neither member of a pair has been asked, either ordering works. There are two cases.

1. **H has been asked.** At least two months remain hidden. Choose a hidden J outside L and C. If C is hidden, the other spring month is also hidden and works as J. Otherwise at most L needs to be avoided. Transfer one night from another hidden month to J.
2. **H has not been asked.** Both summer months remain hidden. Choose J outside H, L and C among the at least three months still unasked *before* the last question. If C had yet to be asked, both spring months were available then. Otherwise at most the two summer months need to be avoided. J may be the last month asked, in which case answer 80,000. Transfer one night from L to H.

In both cases the two completed tables give exactly the same ordered questions and answers, yet require opposite verdicts. A deterministic strategy cannot succeed on both. Early stopping is covered by the same construction, with an unused final question if needed. Eleven questions suffice by asking January through November and recovering December from the annual total.

## Formal check

[AdaptiveBelgium.lean](AdaptiveBelgium.lean) imports [Ardennes.lean](Ardennes.lean). The theorem `opposite_transcript` gives the two feasible rows for any decision tree of depth at most ten. The theorem `optimal` combines the lower bound with an explicit eleven-question strategy. Both allow repeated questions and strategies that stop early.

Use Lean 4.37.1 and its bundled `Std`. From this directory compile the dependency first, then put its output directory on Lean’s search path for the second command. For example, in a POSIX shell run

~~~sh
lean -j1 -t0 -DwarningAsError=true -o Ardennes.olean Ardennes.lean
LEAN_PATH=. lean -j1 -t0 -DwarningAsError=true AdaptiveBelgium.lean
~~~

The public theorems’ `#print axioms` checks reported only subsets of Lean’s standard `propext`, `Classical.choice` and `Quot.sound`. The argument concerns this one comparison and exact worst-case correctness. It gives no average cost or result about strategies allowed to err.
