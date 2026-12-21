# One ledger for overlapping reports · 雪夜小旅店

[Open the fictional inn](https://velvet8418.github.io/what-follows/inn.html?lang=en) · [中文互动](https://velvet8418.github.io/what-follows/inn.html) · [Lean](InnCriterion.lean) · [Finite checks](check_inn.py) · [Proof relay](../../../../../PROOFS.md)

## Four nights

**Synthetic example.** One occupied room for one night is one room-night. Every night has at least one occupied room. Friday through Monday have capacities $(4,2,3,4)$. Each slip records exactly eight room-nights over three distinct nights. Occupancies on a shared night must agree, even when two slips were drawn up separately.

| Slip | Friday | Saturday | Sunday | Monday |
|---|:---:|:---:|:---:|:---:|
| A | ✓ | ✓ | ✓ | |
| B | | ✓ | ✓ | ✓ |
| C | ✓ | | ✓ | ✓ |

Each pair works. In weekday order try $(3,2,3,3)$ for AB, $(3,2,3,2)$ for AC and $(2,2,3,3)$ for BC. There are three ledgers per pair. All three equalities together force Friday, Saturday and Monday to agree. Each would be at most two and Sunday at most three, so each slip would total at most seven. Equivalently, once AB hold, C has at least nine. Raise Saturday's capacity to three. The unique joint solution becomes $(3,3,2,3)$.

**为什么两张总能对上？** 两张等长的表，各自都能在上下限内填到同一总数。先给每晚放入共同下限。两张表还缺同样多，就把能放的尽量放在交集里。若交集已满，两边各自剩余的容量都足够补完，而且此时两边互不重叠。这是 [P01](../formal/community/AllocationTarget.lean) 的纸面思路。三张表的反例没有推翻这道两表题。

## Universal sharing

Fix a finite family of reports on a finite set of positions. Let $c$ be a vector of nonnegative integer capacities and $n$ a nonnegative integer demand. Write $x(E)$ for the sum on report $E$. The **universal** question asks whether the following holds for *every* $c,n$.

$$
(\forall E,\ c(E)\ge n)\quad\Longrightarrow\quad
\exists x\text{ integral},\quad 0\le x\le c,\quad \forall E,\ x(E)=n.
$$

A transversal meets every report. It is minimal if removing any of its elements would destroy this property. It is exact if it meets each report in exactly one position.

**Allocation criterion.** Universal sharing holds exactly when every minimal transversal is exact.

* Necessity. Use a minimal transversal's indicator as $c$ and set $n=1$. Any admissible solution is binary. Its support is a transversal contained in the first, hence must be the whole of it. Each report must meet it exactly once.
* Sufficiency. For positive demand the positions with positive capacity meet every report. Shrink this set to a minimal transversal. Its indicator uses one unit on each report. Subtract it coordinatewise. Every report retains capacity at least $n-1$. Repeat until the demand is zero, then add the indicators. The zero case uses the all-zero row.

To restore a vector of nonnegative floors $l\le c$, apply this argument to $c-l$. It gives totals $l(E)+n$. Equal-length reports with one common floor $t$ have the same initial sum $|E|t$. Distinct residual demands would require a different argument. A pair of reports always satisfies the criterion. A minimal transversal either consists of one common position or takes one exclusive position on each side. The case of an empty report forces residual demand zero. In the three-slip example, Friday and Monday form a minimal transversal meeting C twice. Failure of the universal property permits some individual instances to work, including the Saturday repair.

## Where the 1977 criterion enters

Consider a nonempty family of distinct nonempty sets with no set strictly containing another. Restrict the variables to their union. Define the monotone Boolean function

$$
f(z)=\bigvee_E\ \bigwedge_{i\in E} z_i.
$$

The minterms are precisely the reports. The maxterms, viewed as minimal sets of positions forced to zero to make $f$ false, are precisely the minimal transversals. **Gurvich's criterion** now identifies exact intersection with a formula built from AND and OR using each variable once. This describes the report pattern. It gives no query budget for a decision tree. With containments, dropping a redundant Boolean term could remove a required equality, so keep the no-containment condition for this translation.

* V. A. Gurvich, [Unrepeated Boolean functions](https://zbmath.org/3545568), *Uspekhi Mat. Nauk* 32, issue 1 (193), 1977, 183–184, in Russian. This English title follows the bibliographic record Zbl 0349.94046. The paper is also cited as *On repetition-free Boolean functions*. The next two full texts give the criterion in English.
* M. Karchmer, N. Linial, I. Newman, M. Saks and A. Wigderson, [Combinatorial characterization of read-once formulae](https://www.cs.huji.ac.il/~nati/PAPERS/read_once.pdf), *Discrete Mathematics* 114 (1993), 275–282. Theorem 1.1 gives another proof and explicitly restricts attention to essential variables. Claim 2.4 identifies the blocker with the maxterms. See also Theorem 2.6.
* A. Kozachinskiy, [Recognizing Read-Once Functions from Depth-Three Formulas](https://arxiv.org/abs/1802.03815v2), 2018, Theorem 1 on p. 2 and reference 5. See Section 2 for the minterm and maxterm convention.

On 21 December 2026 we checked the 1977 bibliographic record and the statements in the 1993 and 2018 texts. The cited result is the Boolean characterization. The short integer argument above supplies the link to one shared ledger. We have not established the earliest source for that formulation. Earlier equivalent formulations are welcome. This AI-assisted note has no independent human review on record.

## What was checked

[InnCriterion.lean](InnCriterion.lean) proves `Transfers.Inn.allocation_criterion` for finite lists of reports using natural-number coordinates and minimal binary covers. Lists count multiplicity. For the set interpretation take each position at most once per report. `with_floors` shifts a common residual demand. `third_report` gives the lower bound nine conditional on AB. `repair` checks the repaired equations and uniqueness under the two inner capacity bounds. The Boolean classification above is cited separately. None of these declarations closes the [five relay targets](../formal/community/) or verifies the entire [long-prefix argument](../LONG_PREFIX.md).

```sh
python -B tourism/adaptivity/batches/higher/inn/check_inn.py --full
python -B tools/check.py --track proofs --proofs-only
```

The Python check enumerates 96 and 144 ledgers before and after the repair. It also compares three tests on all 2,223 nonempty families of distinct, equal-size nonempty subsets on one through five labelled positions, including unused positions. For each fixed ground size and rank it enumerates capacities from zero to two per cell, all bounded integer rows and common positive demands through the largest report capacity. Zero is automatic. It separately enumerates minimal transversals and builds AND/OR trees on disjoint supports. The three tests agree, with 335 families passing. The finite counts alone give no conclusion for larger inputs.
