# Lean Binary Excedance

[中文首页](README.md) · [Proofs](PROOFS.md) · [Lean modules](SequenceProofs/README.md) · [![Verify Lean proofs](https://github.com/moonkizuato/lean-binary-excedance/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/moonkizuato/lean-binary-excedance/actions/workflows/verify.yml)

Which permutations have a prescribed set of positions $i$ with $\pi(i)>i$? This project encodes that set as a binary word. It connects the resulting counts to interpolation, Stirling numbers and the coefficients of a family of sparse polynomials.

## Unimodular word bases and first arrivals

The [word-basis directory](word-bases/README.md) contains twenty-two anonymous drafts, seventeen offline readers and a standalone project with 5,332 named Lean theorems, including 4,497 in WordBases. For two adjacent weights and at most one zero per word, the first increment is unbounded at fixed heavy count precisely from four heavy rows onwards. Other results include a rational golden-ratio lower bound and an exact local multiplicity theorem. The global upper bounds are paper arguments.

[![Verify word bases](https://github.com/moonkizuato/lean-binary-excedance/actions/workflows/word-bases.yml/badge.svg?branch=main)](https://github.com/moonkizuato/lean-binary-excedance/actions/workflows/word-bases.yml) · [Replication guide](word-bases/notes/REPLICATION.md) · [Displaced reflection](word-bases/output/pdf/displaced-reflection.pdf) · [Local six-checker replay](word-bases/evidence/replay.log) · [Download ZIP](https://github.com/moonkizuato/lean-binary-excedance/archive/refs/heads/main.zip)

The [weighted sum-fiber problem](word-bases/output/pdf/marked-cuts.pdf) has two thresholds. The vector of twos attains the best exponential rate from about 0.697814 and maximizes every length from about 0.855600. Open `word-bases/marked.html` after extraction to compare ordered representations.

[Counting three-point exceptions](word-bases/output/pdf/count-prediction.pdf) studies the running count at the second support transition. Rounding a square-root trend plus a constant gives limiting hit rate at most $40/93$, attained exactly for shifts in $[17/18,19/18]$. For retrospective perfect fits at minimum total variation, a period-62 table resolves half-integers. The first endpoint excluding all shorter periods is 675,580,128. See the [main theorems](word-bases/lean/WordBases/FoldMixtureTheorem.lean), [period cutoff](word-bases/lean/WordBases/FoldMixtureDeadline.lean) and [offline reader](word-bases/predict.html).

[Two grid points](word-bases/output/pdf/two-grid-points.pdf) locates a common advance of the support transitions. For each fixed $K\ge2$ and almost all lengths $n$, exactly two weights $j/(n-1)$ lie strictly between each actual transition and its forecast at ranks 2 through $K$. The [main theorem](word-bases/lean/WordBases/FoldAdvanceTheorem.lean) gives a simultaneous bound. At rank two the [count and inverse](word-bases/lean/WordBases/FoldAdvanceInverse.lean) locate three-point exceptions exactly from length 675,000,001. See the [offline reader](word-bases/grid.html).

[A cubic length bound](word-bases/output/pdf/cubic-switches.pdf) guarantees consecutive transitions of the winning support size from two sites to $K+2$ sites whenever $n-1\ge [32(K+2)]^3$. At length $10^{12}+1$ this gives at least 310 transitions. See the [main theorem](word-bases/lean/WordBases/FoldGrowingTheorem.lean), [inverse formula](word-bases/lean/WordBases/FoldGrowingRoot.lean) and [offline reader](word-bases/cubic.html).

[Frequency and fluctuations](word-bases/output/pdf/early-frequency.pdf) counts lengths with an extra change of the four-site winner between the true and predicted second switches. They have natural density $16/81$. The count and its inverse each take one integer square root. The normalized error has the same uniform limit in both classes. See the [joint law](word-bases/lean/WordBases/FoldFrequencyTheorem.lean), [proof of inversion](word-bases/lean/WordBases/FoldFrequencySelect.lean) and [offline reader](word-bases/frequency.html).

[Gap switches](word-bases/output/pdf/gap-switches.pdf) gives the weight of each change between four-site winners. For $n\ge675\,000\,001$, [two integer square roots](word-bases/lean/WordBases/FoldOrbitInteger.lean) recover their outer gaps at the actual and nominal second support switches. Compare lengths $10^{12}$ and $10^{12}+1$ in the [offline reader](word-bases/gaps.html) to see the extra change before the nominal weight.

[Four-site maximizers](word-bases/output/pdf/four-sites.pdf) identifies every winner near the second support switch. On $0<z\le10^{-4}$ and $6.749\le(n-1)z^2\le6.751$, at most four candidate vectors suffice. Nearest-integer rounding can select the wrong outer gap. See the [classification](word-bases/lean/WordBases/FoldQuartetMaximum.lean), [error bounds](word-bases/lean/WordBases/FoldQuartetSeries.lean) and [offline reader](word-bases/quartet.html).

[A common shift](word-bases/output/pdf/transition-shift.pdf) gives the next term at the support switches. Put $N=n-1$. From the second switch onward the advance is $2/N+O_r(N^{-3/2})$ at each fixed rank. At the first switch the coefficient is $2+2/\sqrt3$. See the [formal bound](word-bases/lean/WordBases/FoldShiftedRate.lean) and [offline reader](word-bases/motion.html).

[Successive support sizes](word-bases/output/pdf/support-switches.pdf) proves that every [fixed initial sequence](word-bases/lean/WordBases/FoldDiluteSequence.lean) of support sizes occurs at every sufficiently large length, with a [quantitative bound](word-bases/lean/WordBases/FoldDiluteTheorem.lean) on each transition weight. The [offline reader](word-bases/switches.html) also shows why short strips can skip sizes. At length eight the sequence is 2, 4, 8.

[The first change of maximizer](word-bases/output/pdf/sparse-ends.pdf) gives the [last optimal length](word-bases/lean/WordBases/FoldEndsCutoff.lean) of the two-site vector at small weights. Lean identifies [all maximizers](word-bases/lean/WordBases/FoldEndsWindow.lean) for $0<z\le1/512$, $n\ge3$ and $(n-1)z^2\le11/2$. Try the [offline reader](word-bases/ends.html) at $1/1231$ for an exact tie at length 8,272,323.

Lean proves both binomial-moment maxima, the [finite threshold and equality cases](word-bases/lean/WordBases/FoldPeakThreshold.lean), and the [unique three-site winner below it](word-bases/lean/WordBases/FoldPeakThreePeak.lean). The [real growth limit](word-bases/lean/WordBases/FoldSpaceLimit.lean) and [spacing transitions](word-bases/lean/WordBases/FoldSpacePhases.lean) hold at all positive weights. Between the thresholds the [maximum-to-twos ratio](word-bases/lean/WordBases/FoldPeakComparison.lean) is bounded uniformly in length.

Unzip the project and open `word-bases/golden.html` to select a width-305 example by rank. The extension workflow checks the manifest, finite tests, compiled environment and one full Lean export replay. The root workflow verifies the original project.

## Sharp Gram determinants

For a word $w$, let $E(w)$ count permutations with exactly the prescribed strict excedances. Let $v^*$ reverse and complement $v$. Among families of $k\ge2$ canonical words (empty or starting with 1) with maximum Hamming weight exactly $r\ge k-1$, the least positive determinant of $(E(x_a x_b^*))$ is

$$
\left(\prod_{i=0}^{k-2}i!(i+1)!\right)
\sum_{i=k-1}^{r}i!(i+1)!\,S(r+1,i+1)^2,
$$

where $S$ denotes Stirling numbers of the second kind. Word lengths are unrestricted. If $r<k-1$, every determinant vanishes. The [proof and examples](SHARP.md) explain the [minimum](Sharp/Attainment.lean), [all equality cases](Sharp/Equality.lean), [integral diagonalization](Sharp/Smith.lean) and a separate [reconstruction result for positive weights](Sharp/Probes.lean). For two words of maximum weight 5, the unique minimizing pair consists of the empty word and `11111`, with determinant 1,441,922.

## A small example

For $n=12=(1100)_2$, the polynomial in [A329369, formula 10](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A329/A329369.seq#L53-L55) is $7+12X+12X^3$. Its nonzero exponents come from the prefixes of lengths 0, 1 and 2. To find the coefficient of $X$ alone, split the word as `11` followed by `00`. Reverse and complement the two suffix bits to get `11`. The prefix contributes a factor of 4 and [A379817](https://oeis.org/A379817) contributes the entry 3 in row 3, column 1. Their product is 12.

[The factorization](PROOFS.md#11-pairing-binary-words) also gives the greatest common divisor and sum as the suffix varies. The [coefficient proof](SequenceProofs/TagShape.lean) concerns the nonzero list $(7,12,12)$. Inserting a zero at degree 2 would invalidate log-concavity.

## Two corrections to A380971

Both formulas in the [source snapshot](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A380/A380971.seq#L5-L9) fail for some inputs. Write $w(i)$ for the number of ones in the binary expansion of $i$.

| Formula | The printed equality holds exactly when | Correction on the entire stated domain |
|---|---|---|
| First, $m,k\ge 0$ | $m=0$ | Use $w(k)+1$ ones in the reference word. |
| Second, $0\le k<n$ | $n=k+1$ | Change the filter from $w(i)\le k+1$ to $w(i)\ge k+1$. |

The [two Lean statements](SequenceProofs/A380971.lean) quantify over all solutions of the defining recurrences. [Existence and uniqueness](SequenceProofs/SourcePolynomials.lean) are proved separately. Olivier Roland and Codex gave [written proofs of both corrections](https://github.com/IntelligentRebel/open-math-agents/blob/d74e56cee621817102b890039feda21848285d71/publications/roland-codex/kurkov-en.pdf) and [Lean proofs of the two counterexamples](https://github.com/IntelligentRebel/open-math-agents/blob/d74e56cee621817102b890039feda21848285d71/publications/roland-codex/A380971.lean#L78-L91) in November 2026. Our [derivation](PROOFS.md#12-two-corrections-to-a380971) also classifies the exact range of each printed identity and the sign of its error elsewhere.

## Reproduce the checks

Use Git, [elan](https://github.com/leanprover/elan) and Python 3.10 or later. Run the following from the repository root. The first build downloads dependencies. [CI](.github/workflows/verify.yml) shows how to fetch only the mathlib imports used here.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
python3 audit_environment.py
python3 replay.py --all
python3 verify.py
python3 verify_extensions.py
python3 verify_gram.py
python3 verify_gram_cycles.py
```

- [Audit.lean](Audit.lean) prints the types and axiom reports for 155 selected statements. The compiled audit checks 835 named theorems and lemmas across both libraries, including 56 private helpers. It rejects project axioms, proof placeholders and axiom dependencies outside `propext`, `Classical.choice` and `Quot.sound`.
- The replay script exports the transitive dependencies of those theorems. Six checkers read the same export. Omit `--all` for the standard Lean kernel alone.
- The four numerical checks use only the Python standard library. They run without OEIS downloads. The optional `--tables` checks use [separately obtained reference data](VERIFICATION.md#oeis-原始数据).

## Scope and attribution

The [proof notes](PROOFS.md#sources-and-scope) and [prior-work comparison in Chinese](PRIOR_WORK.md) distinguish known results, corrected statements and additional identities. The [one-missing-bit question](https://mathoverflow.net/questions/434911/) already has a [written proof](https://github.com/xinjieyua/dyadic-sequence-notes/blob/3f2c639ab2e6dda2bae07336d54c1234042a96f3/mathoverflow-434911.pdf). A conjecture label can remain after a proof appears. This AI-assisted formalization makes no claim of priority.

[Zixuan He](https://doi.org/10.5281/zenodo.25120614) proves A329369 (8–10) and the four formulas of A379817 in Theorems 2.1, 3.1 and 4.1 and the discussion after Theorem 3.1. The [source notes](PROOFS.md#sources-and-scope) describe the conventions and earlier matrix representation.

For A329369 (9–10) and the reversed A379817 array, the odd update includes parent row zero. [Boundary](SequenceProofs/Boundary.lean) explains why that initial row matters. Kernel checks validate formal statements. The correspondence with the original questions requires separate review.

The [MIT license](LICENSE) covers the original code. OEIS entries and other third-party material retain their respective terms and attribution. See the [OEIS license](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/LICENSE) and [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
