# Two questions saved with strictly positive observations

The [two-month bound](ADAPTIVITY.md) is sharp even when all baseline and observed counts are positive, annual group totals stay fixed, and the aggregate peak share falls. As in the Saarland masking experiment, all **nonnegative** integer completions of the current margins are allowed. Positivity here describes the supplied tables and does not add a restriction on the hidden cells.

## A seven-month reversal

| Row | Baseline | Observed | Annual total | Baseline peak | Observed peak |
|---|---|---|---:|---:|---:|
| First | 14, 14, 2, 1, 1, 1, 1 | 1, 16, 13, 1, 1, 1, 1 | 34 | 28 | 29 |
| Second | 14, 14, 5, 5, 5, 6, 6 | 22, 1, 4, 10, 10, 4, 4 | 55 | 28 | 32 |
| Combined | 28, 28, 7, 6, 6, 7, 7 | 23, 17, 17, 11, 11, 5, 5 | 89 | 56 | 40 |

The first two rows both gain peak share. The combined share falls. Disclosing columns 2 and 3 certifies the observed decision. A fixed list for all completions needs five columns. Two batches or a fully adaptive strategy need three in the worst case.

## An arbitrarily long family

Let $q\ge2$ and $K=q+3$. Use totals

$$
c=(4K+3,\ 3K+2,\ 3K+2,\ \underbrace{2K+1,\ldots,2K+1}_{q},\ K,\ K).
$$

Write $A,B,C$ for the first three positions and $G$ for the $q$ candidates of total $2K+1$. Use $R=6K+4$, $S=K(2K+1)$ and $u=v=5K+3$. A decision is positive exactly when

$$
x_B+x_C>u\quad\text{or}\quad x_A+x_g>u\text{ for some }g\in G.
$$

Indeed a first-row pair can exceed $u$ only on $B,C$, on $A$ with a candidate, or on $A$ with $B$ or $C$. For the last possibility, say $A,B$, the two corresponding second-row counts sum to at most $2K+1$. A second-row pair involving either position then contributes at most $(2K+1)+(3K+2)=v$. The same bound applies to any other pair, so the second row fails. Conversely, a first-row pair above $u$ leaves at most $K$ units in all other positions. If the pair is $B,C$, the complement on $A$ and any candidate reaches at least $5K+4$. If it is $A,g$, the complement on $B,C$ reaches at least $5K+4$.

The [transfer classes](ADAPTIVITY.md) are $\{B,C\}$, the two final columns together and singletons elsewhere. The displayed decision rule excludes internal edges in the two pairs. To see all the other edges use these passing rows, with unlisted entries zero.

* Take $x_A=K$, $x_B=3K+2$, $x_C=2K+2$. Moving one unit from $B$ or $C$ to any position outside the pair gives failure.
* Take $x_A=4K+3$, $x_g=K+1$ and $x_B=K$. Moving one unit from $A$ or $g$ to a different candidate or to either final column gives failure. For an edge from $A$ to a particular candidate choose $g$ different from it.

Thus $F=q+3$. Ask $A$ first. If $x_A\le K$, only the pair $B,C$ can work. Otherwise that pair is impossible and it suffices to ask the $q$ candidates. This gives $B_2\le q+1$. The sharp two-month bound $F-D\le2$ gives $D=B_2=q+1$.

For strictly positive baseline tables start both rows with $\lceil u/2\rceil,\lfloor u/2\rfloor$. In the $K$ remaining positions use a two and $K-1$ ones in the first row. In the second use three copies of $2K-5$ and $K-3$ copies of $2K-4$. These tails fit below the two leading entries and give the stated row totals. The aggregate peak falls from $10K+6$ to $7K+5$. In the current table put $3K+1,2K+3$ at $B,C$ in the first row and one everywhere else. Its complement is positive and the displayed pair exceeds $u$. The table at the top uses $q=2$.

For the small example save the following object as `positive.json` and run `python -B frontier.py --input positive.json --two-rounds`. The program verifies the two-batch cost, fixed cost and certificate. The lower bound on $D$ uses the two-month theorem.

~~~json
{"c":[23,17,17,11,11,5,5],"R":34,"u":28,"v":28,"x":[1,16,13,1,1,1,1]}
~~~
