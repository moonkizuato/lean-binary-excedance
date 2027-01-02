# Replicating the word-basis results

Start in the extracted `word-bases` directory. The [paper](../output/pdf/word-bases.pdf) is an anonymous research draft. The full directory includes upstream code attribution. Use the PDF alone if the reader should receive an anonymous copy. The [offline explorer](../index.html) runs directly from a local file.

The [eight-page companion](../output/pdf/one-or-two.pdf) treats one and two solutions under a per-word zero bound. The [twelve-page proof](../output/pdf/three-solutions.pdf) includes those cases and classifies three solutions at every width and offset. The [classification reader](../few.html) and [catalogue reader](../single.html) are also standalone local files.

The [fixed-multiplicity paper](../output/pdf/fixed-multiplicity.pdf) treats arbitrary fixed counts and classifies changes through eight. The [offline reader](../fixed.html) shows a ninth set, computes its determinant, and gives profile counts through width 10,000.

The [two-layer note](../output/pdf/adjacent-layers.pdf) contains two classifications, a marked bijection and two sampling limits. The [interpolation note](../output/pdf/interpolation.pdf) supplies the arbitrary-row completion criterion used for one light row. The fifth [offline reader](../path.html) implements the bijection in both directions, the complete one-light list and an integer interpolation solver. A [worked example in Chinese](path.md) uses the same nine words as page 12 of the two-layer note.

The [first-arrivals paper](../output/pdf/first-arrivals.pdf) studies the initial increase in the number of unordered bases when the offset moves from zero to one. The [density paper](../output/pdf/arrival-density.pdf) compares the increase to the initial number. Use the [interactive reader](../shift.html) to change a cut, recompute both determinants, select a construction by rank, or read an exact signed count. The [Chinese introduction](shift.md) explains the worked examples.

The [displaced-reflection paper](../output/pdf/displaced-reflection.pdf) constructs a family of first arrivals at unbounded odd widths. The [light-row paper](../output/pdf/light-cutoff.pdf) supplies a computable cutoff for any fixed budget of light rows. The [concentration paper](../output/pdf/pascal-concentration.pdf) separates exact local counting from an asymptotic argument using an external dimension theorem. Try the [seventh reader](../golden.html) or the [Chinese walkthrough](golden.md). These anonymous drafts make no priority claim.

[Marked cuts](../output/pdf/marked-cuts.pdf) proves simultaneous moment maxima and the threshold for optimality at every length. [Spacing and growth](../output/pdf/spacing-rates.pdf) gives the exact exponential growth of the largest sum fiber, including the spacing transitions, stability and an application to even Pascal widths. Try the [eighth reader](../marked.html) or its [Chinese guide](marked.md). These are local fibers. The exact global growth of first arrivals is open in this work.

[The first change of maximizer](../output/pdf/sparse-ends.pdf) treats the opposite end of the weight range. Try the [ninth reader](../ends.html) at $1/1000$ and then at $1/1231$. Adding one site changes the winners in the first example. The second reaches an exact tie at length 8,272,323. The [Chinese guide](sparse-ends.md) starts with a five-site calculation.

[A common shift](../output/pdf/transition-shift.pdf) gives the next term in the transition weight. The [eleventh reader](../motion.html) lets you resolve a first switch by integer comparisons and inspect sufficient lengths for the later ones. The [Chinese guide](transition-shift.md) explains the scale of the remainder.

[Successive support sizes](../output/pdf/support-switches.pdf) treats further changes. Start with the [tenth reader](../switches.html) at length eight and switch to the joint limit at $27/4$. The [Chinese guide](support-switches.md) separates the finite short-strip calculations from the asymptotic theorem.

[Four-site maximizers](../output/pdf/four-sites.pdf) locates the four nonzero entries around the second switch. The [twelfth reader](../quartet.html) compares possible gaps by exact arithmetic. Try the rounding example from the [Chinese guide](four-sites.md).

[Gap switches](../output/pdf/gap-switches.pdf) counts every change of the winning gap within the stated window. The [thirteenth reader](../gaps.html) jumps to a change by its label. See the [Chinese guide](gap-switches.md) for details.

[Frequency and fluctuations](../output/pdf/early-frequency.pdf) gives a density of $16/81$ for the early gap change. The [fourteenth reader](../frequency.html) counts lengths and finds the length at any given rank within its input bounds. See the [Chinese guide](early-frequency.md).

[A cubic length bound](../output/pdf/cubic-switches.pdf) proves consecutive support transitions through a rank growing as the cube root of the length. Use the [fifteenth reader](../cubic.html) to locate the guaranteed switches. The [Chinese guide](cubic-switches.md) includes the near-boundary example.

[Two grid points](../output/pdf/two-grid-points.pdf) locates the transitions on the reciprocal grid. The [sixteenth reader](../grid.html) displays the strict endpoints and lets you invert the rank-two exception count. See the [Chinese guide](two-grid-points.md).

[Predicting the count](../output/pdf/count-prediction.pdf) gives a sharp error law and a minimum variation problem for the three-point exceptions. The [seventeenth reader](../predict.html) compares samples with limiting predictions. See the [Chinese guide](count-prediction.md).

## What each check establishes

| Claim | How to check it | Scope |
|---|---|---|
| Predicting the count | [Main results](../lean/WordBases/FoldMixtureTheorem.lean), [minimax](../lean/WordBases/FoldMixtureMinimax.lean), [period cutoff](../lean/WordBases/FoldMixtureDeadline.lean) | Distribution, optimal rounding, moving corrections and the least total variation for a perfect fit. |
| Two grid points | [Advance](../lean/WordBases/FoldAdvanceTheorem.lean), [exceptions](../lean/WordBases/FoldAdvanceSharp.lean), [discrepancy](../lean/WordBases/FoldAdvanceLimits.lean) | A common advance at growing ranks, a simultaneous grid law and exact rank-two arithmetic. |
| Cubic support bound | [Growing prefix](../lean/WordBases/FoldGrowingTheorem.lean), [inversion](../lean/WordBases/FoldGrowingRoot.lean), [example](../lean/WordBases/FoldGrowingTrillion.lean) | Simultaneous support switches and a uniform location estimate when $n-1\ge[32(K+2)]^3$. |
| Frequency and fluctuations | [Counting](../lean/WordBases/FoldFrequencyExact.lean), [selection](../lean/WordBases/FoldFrequencySelect.lean), [joint law](../lean/WordBases/FoldFrequencyTheorem.lean) | Exact prefix counts and inverse, natural density, sharp extrema and conditional uniform limits for the centered discrepancy. |
| Gap switches | [Schedule](../lean/WordBases/FoldOrbitSchedule.lean), [integer endpoints](../lean/WordBases/FoldOrbitInteger.lean), [early changes](../lean/WordBases/FoldOrbitTheorem.lean) | Exact change counts, the two neighboring winners at each tie and an arithmetic criterion for the extra change before the nominal weight. |
| Four-site maximizers | [Score](../lean/WordBases/FoldQuartetMass.lean), [classification](../lean/WordBases/FoldQuartetMaximum.lean), [series](../lean/WordBases/FoldQuartetSeries.lean) | All winners in the stated window, the second switch for every length from 675,000,001 and explicit errors at the first two switches. |
| The first correction | [Uniform mass estimate](../lean/WordBases/FoldShiftedUniform.lean), [error bound](../lean/WordBases/FoldShiftedRate.lean), [support sizes](../lean/WordBases/FoldShiftedTheorem.lean) | Each fixed limiting junction eventually selects the larger of the two sizes. The leading advance is common from the second switch onward. |
| Successive support sizes | [Transition](../lean/WordBases/FoldDiluteSwitch.lean), [all fixed ranks](../lean/WordBases/FoldDiluteSequence.lean), [rate](../lean/WordBases/FoldDiluteTheorem.lean) | Every fixed initial segment occurs at all sufficiently large lengths. A transition has two support sizes, possibly with several vectors of one size. |
| First change of maximizer | [Window](../lean/WordBases/FoldEndsWindow.lean), [last length](../lean/WordBases/FoldEndsCutoff.lean), [fixed length](../lean/WordBases/FoldEndsTransition.lean) | For $0<z\le1/512$ and $n\ge3$, all winners are known when $(n-1)z^2\le11/2$. Beyond this window the two-site vector loses. At each $n\ge1{,}429{,}155$ the first crossing is unique over positive real weights. |
| Marked cuts and cells | [FoldMomentCells](../lean/WordBases/FoldMomentCells.lean), [FoldMomentHeight](../lean/WordBases/FoldMomentHeight.lean), [FoldMomentTilt](../lean/WordBases/FoldMomentTilt.lean), [FoldMomentExamples](../lean/WordBases/FoldMomentExamples.lean) | Lean proves both moment maxima, the cleared rational tilt at or above one and the obstruction at length three. |
| All positive real weights | [Limit](../lean/WordBases/FoldSpaceLimit.lean), [transitions](../lean/WordBases/FoldSpacePhases.lean), [single spacing](../lean/WordBases/FoldSpacePivot.lean) | Lean proves the sharp exponential rate with constants at every length, the real nth-root limit and the complete classification of spacings. |
| All finite lengths | [Exact threshold](../lean/WordBases/FoldPeakThreshold.lean), [three sites](../lean/WordBases/FoldPeakThreePeak.lean), [relative loss](../lean/WordBases/FoldPeakComparison.lean) | Lean proves the necessary and sufficient condition, uniqueness and tie at the threshold, the three-site winner below it, and the threshold for a bounded ratio. |
| Structure | [Scalar checks](../checks/marked_threshold.py), [transfer checks](../checks/spacing.py) | Stability, the periodic leading term, the small-weight expansion and the improved even-width estimate have paper proofs. The maximizers at arbitrary lengths below the finite threshold have no full classification here. |
| First arrivals at large widths | [GoldenLimit](../lean/WordBases/GoldenLimit.lean), [LightCutoff](../lean/WordBases/LightCutoff.lean), [LightDyadic](../lean/WordBases/LightDyadic.lean) | Rational lower bounds and explicit cutoff at bounded light count |
| Folded blocks | [FoldPairMaximum](../lean/WordBases/FoldPairMaximum.lean), [FoldPairAtom](../lean/WordBases/FoldPairAtom.lean) | Exact local maxima and a weighted comparison |
| Two adjacent weights at any offset | [ShiftGaps](../lean/WordBases/ShiftGaps.lean), [ShiftSingle](../lean/WordBases/ShiftSingle.lean), [ShiftDoubleAll](../lean/WordBases/ShiftDoubleAll.lean) | Lean proves the bordered determinant and exact stability for one or two heavy rows. |
| First increment for two adjacent weights | [ShiftCount](../lean/WordBases/ShiftCount.lean), [ShiftTripleWords](../lean/WordBases/ShiftTripleWords.lean), [ShiftThreshold](../lean/WordBases/ShiftThreshold.lean) | Lean proves the signed-sum test, the only exception at three heavy rows, and simultaneous unboundedness beginning at four. The limit estimates of the density paper are paper arguments. |
| Degree at most the size of the integer node set | [SpareCutoff](../lean/WordBases/SpareCutoff.lean), [SpareSystem](../lean/WordBases/SpareSystem.lean), [SpareSharp](../lean/WordBases/SpareSharp.lean) | Lean proves the diameter criterion, the complementary equations at every degree and arbitrarily large exceptions at the next degree. The cokernel isomorphism and the explicit index formula are paper arguments. |
| One light row at any offset | [EdgeAll](../lean/WordBases/EdgeAll.lean), [SpareRigidity](../lean/WordBases/SpareRigidity.lean) | Complete list and count, including the boundary heights. No extra computation premise. |
| Adjacent heights at offset zero | [PathCount](../lean/WordBases/PathCount.lean), [PathTail](../lean/WordBases/PathTail.lean), [PathCorrespondence](../lean/WordBases/PathCorrespondence.lean), [PathRefined](../lean/WordBases/PathRefined.lean) | Lean proofs of the distribution, singular count, bijection and direction statistic. Generating functions and limits are proved on paper. At positive offsets the initial unit count is a lower bound. |
| Uniform stability at bounded initial count | [SmallLimit](../lean/WordBases/SmallLimit.lean), [FactorSlices](../lean/WordBases/FactorSlices.lean) | Unconditional Lean results for sets and the first-cut recurrence. |
| Exactly eight initial sets with later growth | [NineExact](../lean/WordBases/NineExact.lean), [SmallChanges](../lean/WordBases/SmallChanges.lean), [first](../checks/fixed.py) and [second](../checks/fixed_again.py) computations | The example is unconditional in Lean. Necessity uses the local computation as an explicit premise. |
| Eventual polynomial times $2^n$ and the law of the piece locations | [Pages 8–14](../output/pdf/fixed-multiplicity.pdf) | Mathematical proofs in the paper. |
| One and two solutions with at most one zero per word | [SingleUnique](../lean/WordBases/SingleUnique.lean), [SingleTwo](../lean/WordBases/SingleTwo.lean), [FewStable](../lean/WordBases/FewStable.lean) | Lean proofs for every feasible width and offset. General slot bounds are proved in the short paper. |
| Three solutions with at most one zero per word | [SingleThree](../lean/WordBases/SingleThree.lean), [ThreeCount](../lean/WordBases/ThreeCount.lean), [ThreeStable](../lean/WordBases/ThreeStable.lean) | Unconditional Lean proofs for the equivalence, the lists on long pieces, the profile counts and stability. Exact counts on the four short pieces use a separate finite enumeration. |
| Change of coordinates and the complete small lists | [Coordinates](../lean/WordBases/Coordinates.lean), [Triples](../lean/WordBases/Triples.lean), [Sizes](../lean/WordBases/Sizes.lean) | Universal Lean proofs, including the five-stage triple computation. |
| The 130 examples and the equal-weight sublist | [Four](../lean/WordBases/Four.lean), [Count](../lean/WordBases/Count.lean) | Distinct unordered sets. The lower bounds do not depend on a census. |
| Exactly 21 equal-weight sets at arity four | [Transfer](../lean/WordBases/Transfer.lean), [Certificate](../lean/WordBases/Certificate.lean) and the separate run below | The theorem `WordBases.uniform_four` has the explicit premise `WordBases.Large.finiteCheck = true`. The program ran and returned true. |
| Equal-weight and independent-parameter constructions | [Uniform](../lean/WordBases/Uniform.lean), [Join](../lean/WordBases/Join.lean) | All larger arities. The proofs do not depend on a census. |
| Finiteness at arity four | Paper pp. 3, 6 and the two modular enumerations | Uses the multiplicative-group theorem cited in the paper. |
| Completeness through 10^498 bits per word | Paper pp. 6–7, 11–13 and the finite checks | Uses elementary comparisons and rational intervals. The real logarithmic estimate is unnecessary for this bound. |
| Reduction beyond that bound | Paper pp. 10–12 and the coefficient tables | The analytic argument needs mathematical review. The residual equation remains open. |
| Feasibility, aligned words and Catalan count | [Runs](../lean/WordBases/Runs.lean), [Factorial](../lean/WordBases/Factorial.lean), [Catalan](../lean/WordBases/Catalan.lean) | Theorems 13 and 14. All arities, without the census premise. |
| Rigid profiles and one-row witnesses | [Tail](../lean/WordBases/Tail.lean), [Tiles](../lean/WordBases/Tiles.lean), [Fibonacci](../lean/WordBases/Fibonacci.lean), [Rigidity](../lean/WordBases/Rigidity.lean), [Spectrum](../lean/WordBases/Spectrum.lean) | Theorems 15 and 16. The m+1 cutoff decides uniqueness only. |
| The multiplicity gap and sharp witness thresholds | [Multiplicity](../lean/WordBases/Multiplicity.lean), [Seeds](../lean/WordBases/Seeds.lean), [Forced](../lean/WordBases/Forced.lean), [Gap](../lean/WordBases/Gap.lean), [SixProfiles](../lean/WordBases/SixProfiles.lean) | Theorems 18 and 19. Counts use extended naturals to include infinity. There is no census premise. |
| Products of terminal triples | [Products](../lean/WordBases/Products.lean) | Corollary 20, including the two numerical lower bounds on page 24. |
| Aligned and repeated final runs | [Allotment](../lean/WordBases/Allotment.lean), [Aligned](../lean/WordBases/Aligned.lean), [Outside](../lean/WordBases/Outside.lean) | Formula $A(b)$ on p. 19. With weight profile $(1,2,2,5,5,5)$ exactly two sets have distinct final runs. The lower bound of 40 with a repeated final run is attained exactly by Theorem 28. |
| A fixed-profile degree bound | Paper p. 25 | Theorem 21 uses shortening and the small-arity results. The finite column also uses Theorem 26. |
| Infinite certificates and an interior occurrence | [Rays](../lean/WordBases/Rays.lean), [Cover](../lean/WordBases/Cover.lean), [Insertion](../lean/WordBases/Insertion.lean) | Proposition 23 and the single-interval infinity implication of Theorem 22. Multiple intervals and the injective product are proved in the paper. |
| Density one | [Density](../lean/WordBases/Density.lean) | Theorem 24. The exponential inequality, the threshold and the vanishing exceptional fraction have integer statements. |
| Linear growth in the number of parameters | Paper pp. 29–30 and [packing.py](../checks/packing.py) | Theorem 25 uses a renewal argument. The script checks the finite linear equations and the rational rates. |
| Projected triples | [NoMotion](../lean/WordBases/NoMotion.lean), [GapBudget](../lean/WordBases/GapBudget.lean) and pp. 31–44 | Theorem 26 uses an all-height kernel argument plus the reduction on pp. 3 and 25. Theorem 27 uses finite computations. |
| Two lengths of the first gap | [GapTwins](../lean/WordBases/GapTwins.lean), [GapDichotomy](../lean/WordBases/GapDichotomy.lean), [Completion](../lean/WordBases/Completion.lean), [ZeroHeights](../lean/WordBases/ZeroHeights.lean) | Theorem 26A, Lemma 26B and Corollary 26C give the exact first case, an integer criterion, and necessary conditions for the other case. |
| A zero at height at least 28 | [PairRange](../lean/WordBases/PairRange.lean) and [OddHeights](../lean/WordBases/OddHeights.lean) | Theorem 26D. The kernel checks all ten finite branches and the reduction from unbounded words. |
| Height eight | [OuterList](../lean/WordBases/OuterList.lean), [NineExcess](../lean/WordBases/NineExcess.lean) | Theorem 27 and Corollary 32. The final 201 exclusions are kernel checked. The intermediate enumeration is external. |
| Two short full words and the two-zero equal triples | [NearLists](../lean/WordBases/NearLists.lean), [SecondLists](../lean/WordBases/SecondLists.lean), [ZeroProducts](../lean/WordBases/ZeroProducts.lean) | Theorems 38 and 40, Corollary 39 and the repeated product. No finite cover premise. |
| Position of the first zero and stability | [FirstZero](../lean/WordBases/FirstZero.lean), [SingleStable](../lean/WordBases/SingleStable.lean), [SingleJump](../lean/WordBases/SingleJump.lean) | Theorems 41 and 42 and strict growth. The counts in Proposition 43 use additional external enumeration. |
| Exponential growth and cap limits | [Threshold](../lean/WordBases/Threshold.lean), [Schedules](../lean/WordBases/Schedules.lean), [LeadingTerm](../lean/WordBases/LeadingTerm.lean), [SliceLaw](../lean/WordBases/SliceLaw.lean) | Theorems 33, 35, 37 and Proposition 36. The formal results use rational comparisons and integer error inequalities. See the paper for the limit arguments, Corollary 34 and probability ratios. |
| Short profiles | [ShortCount](../lean/WordBases/ShortCount.lean), [ShortFinite](../lean/WordBases/ShortFinite.lean) | Theorem 29. The count is unconditional. The finiteness statement uses two explicit inputs. |
| Constructive count | [VisibleCount](../lean/WordBases/VisibleCount.lean), [VisibleError](../lean/WordBases/VisibleError.lean) | Theorem 30. The lower bound and exact integer error estimate use only kernel results. |
| Completeness | [VisibleExact](../lean/WordBases/VisibleExact.lean), [VisibleSharp](../lean/WordBases/VisibleSharp.lean) | Theorem 31 and Corollary 32. Lean proves the bounded equivalence, the variant for all large caps and the conditional formulas. |
| Four six-word catalogues | [ExactSix](../lean/WordBases/ExactSix.lean), [Chart](../lean/WordBases/Chart.lean), [FourLists](../lean/WordBases/FourLists.lean) | Theorem 28. The two lists ending in 5, 5, 5 use `Window.cleared = true`. Those ending in 4, 5, 5 use `Window.checkedMix = true`. |
| Prefix replacement and six-row construction | [Moments](../lean/WordBases/Moments.lean), [Prefix](../lean/WordBases/Prefix.lean), [Six](../lean/WordBases/Six.lean), [Growth](../lean/WordBases/Growth.lean) | Theorems 9 and 10 and the bounds on page 15. |
| Quasi-polynomial growth and degree bounds | Paper pp. 16–18, 22 and numerical checks | Theorems 11 and 17 and the specific simultaneous edits on p. 21 use paper proofs. |

A weight is a Hamming weight. Decimal codes always denote ordinary binary expansions, with 0 for the empty word. A signed sieve record fixes an orientation. Reordering rows may change the determinant sign. The catalogues count sets.

## 1. Check the distributed data

Use Python 3.10 or newer. These forty-five commands require only its standard library.

```sh
python -B checks/verify.py
python -B checks/test_evidence.py
python -B checks/growth.py
python -B checks/profiles.py
python -B checks/thresholds.py
python -B checks/directions.py
python -B checks/packing.py
python -B checks/top_three.py
python -B checks/short_pieces.py
python -B checks/seven.py
python -B checks/eight.py
python -B checks/boundary.py
python -B checks/odd_paths.py
python -B checks/short_words.py
python -B checks/single.py
python -B checks/few.py
python -B checks/three.py
python -B checks/slots.py
python -B checks/nine.py
python -B checks/fixed.py
python -B checks/fixed_again.py
python -B checks/fixed_counts.py
python -B checks/paths.py
python -B checks/interpolation.py
python -B checks/shift.py
python -B checks/shift_raw.py
python -B checks/shift_threshold.py
python -B checks/shift_counts.py
python -B checks/golden.py
python -B checks/sparse.py
python -B checks/concentration.py
python -B checks/marked.py
python -B checks/marked_threshold.py
python -B checks/finite_tilt.py
python -B checks/spacing.py
python -B checks/spacing_certificates.py
python -B checks/sparse_ends.py
python -B checks/support_switches.py
python -B checks/transition_shift.py
python -B checks/four_sites.py
python -B checks/gap_switches.py
python -B checks/early_frequency.py
python -B checks/cubic_switches.py
python -B checks/two_grid_points.py
python -B checks/count_prediction.py
```

The verifier reads [209 signed records](../evidence/reduced.txt), checks the saved [Lean output](../evidence/lean-census.log), and reads the lists in the Lean sources. It verifies 146 Gram determinants by direct permutation counting with a subset dynamic program. The independent tests also enumerate all permutations through order seven. They reject missing or duplicate records, an altered sign, a false or missing Boolean result and a malformed lifting certificate.

The verifier expands the determinants in the 79 records with free gaps twice, once by block paths and once by direct symbolic volume. It checks the [nine shapes](../evidence/nine.csv), the [34-term residual equation](../evidence/remaining.csv), 560 period lifts and a rational spacing certificate. The [recorded run](../evidence/checks.log) prints both integers in the rational approximation. No long word at the cutoff needs to be materialized.

[growth.py](../checks/growth.py) recalculates the six-row cofactors and all 4,754 members of the displayed construction through 100 bits. It also tests the two-row argument, 169,911 five-row candidates up to length five, and selected consequences of Lemma 12. See the [growth log](../evidence/growth.log).

[profiles.py](../checks/profiles.py) independently enumerates all trailing-run choices through arity eight, checks 2,055 sorted weight profiles and evaluates both signed determinants for 4,449 local variants. Its [CSV table](../evidence/profiles.csv) records positions starting at zero. The codes for the alternative words correspond in order to those positions. The last two counts describe potentially overlapping subfamilies. To write a separate copy, pass `--output local-table.csv` with a fresh destination. See the [profile log](../evidence/profiles.log).

The profile theorem is independent of all programs enumerating four-row residues. The corresponding statements are `Runs.profile_iff`, `Tiles.isolated_iff`, `Profiles.second`, `Profiles.cutoff_iff` and `Profiles.sharp`. Theorems 15 and 16 treat unrestricted word lengths. A second witness need only change a single word of the aligned reference. This gives a way to disprove uniqueness with short words even when the entire solution set is infinite.

[thresholds.py](../checks/thresholds.py) takes triples from the Lean catalogue and forms Cartesian products at the ends of long pieces. It records 21,488 baseline sets over the 2,055 profiles through arity eight. The [threshold table](../evidence/thresholds.csv) labels the three classes as `1`, `6` and `7+`. The column `first_seven_max_bits` gives actual lengths of the baseline witnesses, sorted and truncated at seven. These are upper bounds on the best lengths in general. To compute each signature, sort the decimal words of each set numerically, join with spaces, then sort the resulting ASCII strings lexicographically. Join with LF without a final newline and take SHA-256. The browser test independently compares all 2,055 signatures. See the [threshold log](../evidence/thresholds.log).

The formal statements `Multiplicity.gap`, `Multiplicity.six_iff`, `Multiplicity.six_count` and `Multiplicity.seven_count` refer to unrestricted profile fibers. For the first seven thresholds `Multiplicity.threshold` gives the uniform excesses 0, 1, 1, 1, 2, 3, 5. The triple in `Multiplicity.sharp` proves that the last six excesses cannot uniformly be reduced. Theorem `Multiplicity.blocks_bound` gives the product bound. Its recursive function `score` drops one weight at a time and subtracts one from those remaining. A leading triple (1,2,2) contributes 6 and (2,2,2) contributes 7. Every such triple ends a long piece and the next two windows contribute 1. The formal proof joins collections or restores an initial row. The bounds `forty_two` and `twelve_example` specialize this result to the two profiles on p. 24.

### Reflection, bounded light rows and local concentration

All three programs compare with saved evidence by default. Their optional `--write` argument regenerates tables in place. Use a working copy for that purpose.

- [golden.py](../checks/golden.py) confirms the [305 height counts](../evidence/golden-heights.csv) by a first-cell recurrence. It checks 6,227 small strips, 200 parameter choices, 288 column operations and the inverse code on all 1,411 minimal-height examples plus 283 other samples. At heights 11, 91 and 191 it forms the original 305 rows by the word recurrence, applies an invertible integer change of columns and checks the determinant by fraction-free elimination. The seven [reference keys](../evidence/golden-witnesses.json) have decimal string ordinals. Read the large counts as exact integers.
- [sparse.py](../checks/sparse.py) recomputes [the cutoff bit lengths](../evidence/sparse-bits.csv), tests primitive signed relations and checks 149,584 strips. Its [fifteen bands](../evidence/sparse-bands.csv) certify a separate elementary estimate by integer products. The certificate has value strictly between 2.2296 and 2.2297. This calculation is independent of the sharper analytic estimate.
- [concentration.py](../checks/concentration.py) reverses 139,068 padding operations and verifies signed score corrections. It checks [rational atomic masses](../evidence/concentration-blocks.csv), [complete addition fibers](../evidence/concentration-fibers.csv) through length seven, 271 continuation states and 75 budget rows. These are finite tests. They do not check the dimension theorem or the passage to the limit.

- [marked.py](../checks/marked.py) checks all common and total binomial moments through length 8 by forming ordered pairs directly. Run `python -B checks/marked.py --native` with g++ to rebuild the [C++17 counter](../checks/marked.cpp) and match all eleven rows of [marked-moments.csv](../evidence/marked-moments.csv) through length 10. This covers 53,582,856 ordered pairs and 4,327,527 distinct targets counted by length. The two columns at 4/5 use the common denominator 5 raised to twice the length.
- [marked_threshold.py](../checks/marked_threshold.py) verifies the [integer coefficients](../evidence/marked-threshold.csv) of 63 strict comparisons after translating the weight by 17/20, and one exact factorization at the root. The [second check](../evidence/marked-active.csv) clips the two lag parameters as explained on page 17 and enumerates 360 states. It is independent of the proof by induction on pages 8 through 13.
- [finite_tilt.py](../checks/finite_tilt.py) tests the entire length-three comparison below the threshold. It compares 24 other targets against $(3,0,3)$ throughout $(0,1)$ by substituting $z=X/(1+X)$ and clearing denominators. It also checks 26,561 differences from $17/20$ up and 11,406 ratios at the slider weights. See [the log](../evidence/finite-tilt.log). For an exact example run `python -B checks/finite_tilt.py --weight 4/5`. The output gives the maxima, ratios and winning vectors for lengths one through six.
- [spacing.py](../checks/spacing.py) checks the support of the local matrices, the end conditions of the periodic construction and all 26,570 nonempty sum fibers through length seven. In [the rates](../evidence/spacing-rates.csv) and [transition points](../evidence/spacing-crossings.csv) divide integer endpoints by 10^12. The first table isolates the maximizing spacing with integer comparisons to its neighbors. The second brackets the first 32 transitions by a separate polynomial.
- [spacing_certificates.py](../checks/spacing_certificates.py) matches both tables against the 20 [Lean samples](../lean/WordBases/FoldSpaceSamples.lean) and 32 [Lean crossings](../lean/WordBases/FoldSpaceTables.lean). It checks the finer denominator $10^{21}$ used for each crossing and retests all rate endpoints by a single spacing. See the [transcript](../evidence/spacing-certificates.log). To check another proposed bound run `python -B checks/spacing_certificates.py --trial 1/2 1.1`. The arguments are the weight and the trial base. Both are read as exact fractions.

**Finite-length proofs.** The [marked cuts paper](../output/pdf/marked-cuts.pdf) maps statements to files on page 16. In `Spacing.FiniteTilt`, [all_suffixes](../lean/WordBases/FoldPeakInduction.lean) combines the [lag classification](../lean/WordBases/FoldPeakLagTwo.lean) with [eight estimates](../lean/WordBases/FoldPeakRowStarts.lean) for the interval from $r$ through one. [Theorem A](../lean/WordBases/FoldPeakThreshold.lean) then uses the binomial moments above one and a strict counterexample below $r$. The [threshold polynomial](../lean/WordBases/FoldPeakCritical.lean) changes sign between 0.855599677167352 and 0.855599677167353. For $z>0$, the maximum-to-twos ratio is bounded uniformly in length exactly from the first spacing transition onwards. The [middle interval](../lean/WordBases/FoldPeakSynthesis.lean) includes that first transition and excludes $r$.

**Proof map for the real limit.** In the namespace `WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing`, [mass_flow](../lean/WordBases/FoldSpacePaths.lean) links ordered pairs to endpoint transitions. The [finite Schur test](../lean/WordBases/FoldSpaceSchur.lean) and [positive weights](../lean/WordBases/FoldSpaceWeights.lean) bound the energy of each nonzero digit in [transfer_norm](../lean/WordBases/FoldSpaceTransfer.lean). At weights at least one, `maximum_high` and `unique_high` use all binomial moments. In the other direction [attain](../lean/WordBases/FoldSpaceAllLengths.lean) pads a periodic construction to every length, including the short initial segment.

The [ordered-field criterion](../lean/WordBases/FoldSpaceCriterion.lean) uses the explicit hypothesis that the natural numbers are unbounded. Its conclusion remains unchanged if the upper bound allows an arbitrary constant prefactor. [one_inequality](../lean/WordBases/FoldSpacePivot.lean) chooses the test index from the trial base alone. For $b=1.1$ that index is 9. At $z=1/2$ the maximizing spacing for the actual rate is 8. Theorem 1 uses [a finite maximum](../lean/WordBases/FoldSpaceFiniteMass.lean), [a finite search](../lean/WordBases/FoldSpaceMaximum.lean) and [real roots](../lean/WordBases/FoldSpaceRoots.lean). Its declarations are `spacing_formula`, `two_sided` and `nth_root_limit`. The last gives an epsilon definition of convergence. Theorem 2 uses [crossing existence](../lean/WordBases/FoldSpaceContinuity.lean), [transition weights](../lean/WordBases/FoldSpaceTransitions.lean) and the statements `phase`, `exactly_two`, `first_value` and `threshold_limit`. Pages 12–15 of the growth paper give the algebra and proof boundaries.

The Lean statements `table_rates` and `switch_ranges` prove the real intervals, uniqueness for the sampled weights and exactly two optimal spacings at each listed transition. The proof uses kernel reduction of natural numbers. The separate Python checks compare the rendered rows and integer witnesses with their Lean source. The browser performs its own integer arithmetic for the full set of slider values.

Within `WordBases.Pieces.WindowPoly.Path.Shift`, the additional audit covers 58 declarations in `Golden`, 70 in `Sparse` and 185 in `Collision`, including 96 under `Collision.Moment`. In particular `Golden.golden` quantifies over rational approximants with integer arithmetic, `Sparse.necessary_dyadic` gives a necessary inequality and `Collision.maximum` proves uniqueness of the maximizing sum vector. No Lean result in this package asserts the global upper bound or the value of the growth rate.

### The two-site cutoff

Run `python -B checks/sparse_ends.py --weight 1/1000 --length 5457796`. The last optimal length of the two-site vector is 5,457,795. The next length has two reflected three-site winners. Run `python -B checks/sparse_ends.py --length 1429155` for a signed interval of width $10^{-18}$ around the critical weight. Without arguments the [program](../checks/sparse_ends.py) checks every row of [the table](../evidence/sparse-ends.csv). The columns are the reduced weight, last length, three scaled differences, the two middle indices at the successor and a tie bit. Read all integer columns without floating point conversion.

The [log](../evidence/sparse-ends.log) covers 1,140,573 ordered pairs through length eight, 1,799 comparisons of two cutoff algorithms and 64 exact ties. The scan of denominators 512 through one million is finite. No search is needed in the Lean proofs. [The odd-length classification](../lean/WordBases/FoldEndsOdd.lean) gives all rational ties with the two-site vector at $0<z\le1/512$ for odd lengths at least three. [The even case](../lean/WordBases/FoldEndsClassification.lean) reduces to an integer equation. We do not decide the existence of a rational tie at even lengths.

The 48 `FoldEnds` files add 228 named results. See page 20 of the [paper](../output/pdf/sparse-ends.pdf) for declaration names. [Positions](../lean/WordBases/FoldEndsPositions.lean) evaluates the loss from moving either endpoint inward. [Three sites](../lean/WordBases/FoldEndsFirstThree.lean) and [larger supports](../lean/WordBases/FoldEndsMany.lean) give the complete list in the window. [Expansion](../lean/WordBases/FoldEndsExpansion.lean) bounds the remainder in the two-term last-length formula by $1<R<14/3$.

### Predicting the count

The [paper](../output/pdf/count-prediction.pdf), [Chinese guide](count-prediction.md) and [offline reader](../predict.html) start with the cumulative count $C(n)$ of three-point exceptions from $675000001$ through $n$. Give each length one vote. With $T_n=31\sqrt{27(n-1)}/27-155000$, the [limit distribution](../lean/WordBases/FoldMixtureUniform.lean) of $27(C(n)-T_n)$ is an equal mixture of 27 uniform intervals. Its distribution function approximates the empirical one with a uniform error of order $M^{-1/2}$ and a [matching subsequence](../lean/WordBases/FoldMixtureSharp.lean).

Rounding $T_n+z$ gives limiting hit rate at most $40/93$. Equality holds [exactly on a closed interval](../lean/WordBases/FoldMixtureOptimal.lean). The [variation estimate](../lean/WordBases/FoldMixtureMoving.lean) also bounds the gain for a correction chosen separately for each sample. For retrospective perfect fits see [the harmonic correction](../lean/WordBases/FoldMixtureExpansion.lean) and [the period criterion](../lean/WordBases/FoldMixturePeriods.lean). The endpoint 675,580,128 is the first that rules out every shorter period than 62 at minimum variation.

~~~sh
python -B checks/count_prediction.py --length 1000000000000 --shift 35/36 --cut 18
python -B checks/count_prediction.py --period 46
~~~

The [default run](../evidence/count-prediction.log) checks the [length table](../evidence/predict-lengths.csv), [shifts](../evidence/predict-shifts.csv), [strict thresholds and atoms](../evidence/predict-cuts.csv) and [period conflicts](../evidence/predict-periods.csv). Cost bounds are outward rounded in millionths. For a trillion as endpoint, the signed histogram agrees with a direct sum over 5,810,955 constant intervals. An independent sum over 2,530,576 complete cells and the final partial cell fits inside the cost enclosure. Pages 30–34 describe these additional arithmetic checks. The fast algorithms and numerical examples there are outside the Lean proofs.

### Two grid points

The [paper](../output/pdf/two-grid-points.pdf), [Chinese guide](two-grid-points.md) and [offline reader](../grid.html) use $N=n-1$. For $r\ge2$ and $N\ge[32(r+2)]^3$ the [uniform estimate](../lean/WordBases/FoldAdvanceTheorem.lean) bounds $N(N(s_r-\tau_{n,r})-2)^2$ strictly by $192(r+2)^5$. At $n=10^{12}+1$ the old test at $z=0.000029$ leaves two sizes. The [new bounds](../lean/WordBases/FoldAdvanceTrillion.lean) force 310 occupied sites.

Count integers $j$ strictly between $N\tau_{n,r}$ and $Ns_r$. Under [separation](../lean/WordBases/FoldAdvanceExamples.lean) there are two. Without separation use the directional tests or, for $r=2$ and $n\ge675000001$, the [exact cutoff](../lean/WordBases/FoldAdvanceInteger.lean). The [exception count](../lean/WordBases/FoldAdvanceExact.lean) starts at this length. It has [direct inversion](../lean/WordBases/FoldAdvanceInverse.lean) and its scaled discrepancy has [limit set](../lean/WordBases/FoldAdvanceLimits.lean) $[-26,80]$.

~~~sh
python -B checks/two_grid_points.py --length 1000000000001 --rank 50
python -B checks/two_grid_points.py --length 1000000000001 --rank 309 --weight 29/1000000
python -B checks/two_grid_points.py --ordinal 1000000000000
~~~

The [default run](../evidence/two-grid-points.log) compares 262,144 direct score differences over consecutive lengths and checks the height polynomials at 130 lengths. It sums the individual blocks to $10^{12}$, validates 4,096 inverse queries, 3,183 discrepancy returns, 259 bisections and 40 band endpoints or neighbors. The [lengths](../evidence/grid-lengths.csv) store the scaled discrepancy rounded down in units of $10^{-12}$. In the [switch table](../evidence/grid-switches.csv) divide the two strict numerators by the denominator. The possible and certain ranges run through the same final index, with empty ranges allowed. The [ordinal table](../evidence/grid-ordinals.csv) uses one-based indices. All input decisions use integers or exact fractions.

### Cubic support bound

The [paper](../output/pdf/cubic-switches.pdf) gives a length condition for a growing sequence of consecutive winning ranks. See the [Chinese guide](cubic-switches.md) or open [the reader](../cubic.html). For $n\ge 2$, the certified prefix has length $\max(0,\lfloor\sqrt[3]{n-1}/32\rfloor-2)$. This is a lower bound on the actual number of consecutive transitions. The theorem does not assert optimality of the constant or exponent.

At $n=10^{12}+1$ the prefix includes 310 switches. At $z=0.0000290135$ all maximizing vectors have 311 nonzero sites. The [weight tests](../lean/WordBases/FoldGrowingTests.lean) are sufficient, so an unresolved weight does not establish a tie. The [interval after the final switch](../lean/WordBases/FoldGrowingPlateau.lean) also certifies the next rank there. The [relative estimate](../lean/WordBases/FoldGrowingEnvelope.lean) is uniform for $128z\le1$ and $32((n-1)z^2+1)z\le1$ with $z>0$.

~~~sh
python -B checks/cubic_switches.py --length 1000000000001 --rank 310
python -B checks/cubic_switches.py --length 1000000000001 --weight 58027/2000000000
~~~

By default the [program](../checks/cubic_switches.py) checks the [length table](../evidence/cubic-lengths.csv), the [weight intervals](../evidence/cubic-switches.csv), 4096 inverse queries and 512 minimal-length brackets for the stated condition. Each switch is strictly between the two numerators divided by the listed denominator. Scores on the test patterns are computed by an integer interval transfer and checked under reversal and half-weight scaling. The two ratios are truncated to fifteen decimal places. At rank one the pattern fields are empty. The same transfer is checked against direct enumeration of all pairs through length eight. See [the log](../evidence/cubic-switches.log). These tests verify the calculations on sampled inputs. The Lean proof covers all lengths in the theorem. The interval implementation and grid searches are supplementary. Weight queries use at most 4096 certified switches. The length formula has no such rank cap.

### Frequency and fluctuations

The [paper](../output/pdf/early-frequency.pdf) counts lengths with a gap change strictly between the true and predicted second support switches. Open the [reader](../frequency.html) or the [Chinese guide](early-frequency.md). Start at length $675\,000\,001$ and let $C(n)$ count the selected lengths through $n$. The [exact count](../lean/WordBases/FoldFrequencyExact.lean) and its [inverse](../lean/WordBases/FoldFrequencySelect.lean) each use one integer square root. Rank one is $675\,023\,749$. Rank $10^{12}$ is $5\,063\,170\,598\,826$.

The natural density is $16/81$. With $\rho(n)=4\sqrt{n/27}$, define $Y(n)=(81C(n)-16n+10\,801\,080\,027)/\rho(n)$. The [limiting law](../lean/WordBases/FoldFrequencyTheorem.lean) of the switch indicator and $Y$ is the product of a Bernoulli law and the uniform law on $[35,57]$. The [conditional estimates](../lean/WordBases/FoldFrequencyConditional.lean) work for every cut in that interval once $n\ge2\,025\,000\,000$. The [set of limit values](../lean/WordBases/FoldFrequencyCluster.lean) is unchanged if one requires simultaneous approximation by consecutive unselected and selected lengths. The 25 modules add 155 audited theorems.

```sh
python -B checks/early_frequency.py --upto 1000000000000
python -B checks/early_frequency.py --nth 1000000000000
python -B checks/early_frequency.py --range 675023749 675063748
python -B checks/early_frequency.py --cell 20002
python -B checks/early_frequency.py --distribution 1000000000 1/2
```

The [program](../checks/early_frequency.py) checks the [length table](../evidence/early-frequency.csv) and [distribution table](../evidence/early-distribution.csv) by default. It directly sums the original progression inequalities through $10^{12}$, checks 210,001 consecutive lengths against the earlier endpoint formula, tests 6,958 boundary inputs and 2,712 ranks, and compares 54 threshold counts with direct enumeration. See the [log](../evidence/early-frequency.log). The normalized values in the length table are truncated to twelve decimals. The reader truncates to six. Distribution queries compare squared integers and stop at $10^{10}$ to bound the running time. The formal statements have no such upper limit.

### Gap switches

In the [reader](../gaps.html) compare lengths $10^{12}$ and $10^{12}+1$. Both have 19 changes after the nominal weight $s=\sqrt{27/(4(n-1))}$ and before $(n-1)z^2=6.751$. Only the latter also changes between the actual support switch $\tau$ and $s$. The positions of the four nonzero entries are $0,k,n-1-k,n-1$, with values $k,n-k,n-k,k$. A change raises $k$ by one.

For $n\ge675\,000\,001$ the [endpoint theorem](../lean/WordBases/FoldOrbitTheorem.lean) gives a unique four-site winner at each of $\tau,s$. A three-site winner is still present at $\tau$. The outer gaps are $\lfloor(n+2-d)/3\rfloor$, using $d=\lfloor(b+\sqrt{1728n+c})/54\rfloor$ with $(b,c)=(89,4465)$ at $\tau$ and $(57,1305)$ at $s$. Their difference counts the early changes. It is either zero or one. The [block criterion](../lean/WordBases/FoldOrbitBlocks.lean) uses only congruences and inequalities.

A tie of neighboring gaps has [irrational squared weight](../lean/WordBases/FoldOrbitSquare.lean). All rational scaled endpoints in the [paper](../output/pdf/gap-switches.pdf) therefore avoid these ties. For a fixed subinterval of $[6.75,6.751]$, the count grows as the square root of length with [explicit error](../lean/WordBases/FoldOrbitScale.lean) below $1.0001$ once $n\ge675\,100\,001$. The 31 modules add 171 audited theorems.

```sh
python -B checks/gap_switches.py --length 1000000000001
python -B checks/gap_switches.py --arc 1000000000001 27/4 6751/1000
python -B checks/gap_switches.py --move 675054001 225011333
```

The [program](../checks/gap_switches.py) uses exact rational and quadratic-field comparisons, evaluates the original scores and checks adjacent decimal ticks. Its default [run](../evidence/gap-switches.log) tests 6,061 boundary lengths, 2,030 lengths from two families, 512 scaled subintervals and the [endpoint table](../evidence/gap-switches.csv). The [browser test](../checks/test_gaps.cjs) checks the same table and additional inputs. To typeset the [source](gap-switches.tex), use the commands below.

### Four-site maximizers

Open the [paper](../output/pdf/four-sites.pdf) or [reader](../quartet.html) at the rounding example. Take $n=675\,054\,001$ and $z=5/50002$. The outer gap from the continuous estimate ends in $.4$ and the unique winner takes the next integer. At the same length two different four-site vectors tie at a slightly smaller weight. The [Chinese guide](four-sites.md) gives both examples.

Write $N=n-1$ and $t=z^2$. On $0<z\le10^{-4}$, $6.749\le Nt\le6.751$, the [classification](../lean/WordBases/FoldQuartetMaximum.lean) keeps just the central three-site vector and its reflection, together with two symmetric four-site candidates. At sites $0,k,N-k,N$ these have entries $k,n-k,n-k,k$. Test $k=\lfloor(n-2/z)/3\rfloor$ and its successor using the [quadratic difference](../lean/WordBases/FoldQuartetTest.lean). Compare the better score with the three-site score, retaining every equality. The [second switch](../lean/WordBases/FoldQuartetSecond.lean) lies strictly between $Nt=6.749$ and $Nt=6.75$ for every $n\ge675\,000\,001$. The [remainder estimates](../lean/WordBases/FoldQuartetSeries.lean) and [limits](../lean/WordBases/FoldQuartetLimits.lean) treat the first two switches. The 41 modules add 171 audited theorems.

The [integer checks](../checks/four_sites.py) compare direct enumeration of 1,140,500 ordered pairs with a transfer calculation through length 8. All 1,140 triples of positive gaps through length 21 are tested against the four-site formula. The [table](../evidence/quartet-roots.csv) encloses 18 second switches on decimal grids. Divide each endpoint integer by ten to the stated power. The program recomputes both gap candidates at each endpoint. See the [transcript](../evidence/four-sites.log). The two specific numerical examples above are independent checks of the general theorem.

```text
python -B checks/four_sites.py --value 675054001 5 50002
python -B checks/four_sites.py --second 675000001
```

### How far the switches move

Use the [paper](../output/pdf/transition-shift.pdf) together with the [reader](../motion.html). At $n=8\,272\,323$ the first switch is exactly $1/1231$. The reader defaults to that length and enlarges the difference between the corrected approximation and the exact switch.

Let $N=n-1$, $s=\sqrt{\gamma_r/N}$, and $\Delta=N(s-\tau_{n,r})$. For each fixed $r$, the [advance](../lean/WordBases/FoldShiftedRate.lean) differs from $a_r$ by at most a rank-dependent constant times $s$ eventually. Here $a_1=2+2/\sqrt3$ and $a_r=2$ for $r\ge2$. The [support test](../lean/WordBases/FoldShiftedChoice.lean) at $z=s-\lambda/N$ is uniform over bounded $\lambda$ separated by a fixed positive distance from $a_r$. At the first switch the [sharp bound](../lean/WordBases/FoldShiftedSharp.lean) gives $1<(a_1-\Delta)/s<4$ for $n\ge1\,429\,155$. The last limit on page 15, originally derived on paper from these inequalities, is now [formalized](../lean/WordBases/FoldQuartetLimits.lean). The 35 new modules audit 130 declarations under `WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction`.

Run the [script](../checks/transition_shift.py) to reproduce [the checks](../evidence/transition-shift.log). The [first table](../evidence/shift-first.csv) stores integer numerators with denominator ten raised to the listed power. The [second table](../evidence/shift-powers.csv) gives sufficient exponents $L$ at four precisions $d$. Each $n\ge2^L+1$ passes the tests on page 18 and gives $|\Delta-2|<10^{-d}$. These are conservative lengths. Each preceding exponent fails at least one of the same tests. Use the following commands for individual inputs.

```sh
python -B checks/transition_shift.py --first 8272323
python -B checks/transition_shift.py --rank 2 --places 60
```

### Successive support sizes

Open the [paper](../output/pdf/support-switches.pdf) at page 2 for the quantifiers. Each prescribed finite list of initial ranks occurs at every sufficiently large length. A rank $r$ winner has $r+1$ positive sites. The [joint limit](../lean/WordBases/FoldDiluteLimit.lean) uses $X=(n-1)z^2$ as $z$ tends to zero. A [half-weight comparison](../lean/WordBases/FoldDiluteHalf.lean) and [one-sided monotonicity](../lean/WordBases/FoldDiluteMonotone.lean) prevent a return to smaller support sizes. The [finite segment theorem](../lean/WordBases/FoldDiluteSequence.lean) gives the exact intervals. The [rate estimate](../lean/WordBases/FoldDiluteTheorem.lean) bounds the difference from $\sqrt{\gamma_r/(n-1)}$ by $C_r/(n-1)$ for every fixed rank eventually. For every $n\ge 7\cdot10^{26}+1$, the [second transition](../lean/WordBases/FoldDiluteExplicit.lean) lies between $6.7499$ and $6.7501$ in the scaled variable. This length is sufficient. The 34 new modules contribute 159 audited results.

Run the [script](../checks/support_switches.py) without arguments to reproduce [the log](../evidence/support-switches.log) and verify [the diagram](../evidence/support-switches.csv). For each length in 2 through 8, the CSV records successive winning polynomials. A row lists all vectors with that polynomial, separated by vertical bars. The coefficient list starts with the coefficient of $z^2$. The last two columns bracket the next crossing in trillionths. At the exact crossing the two neighboring rows win simultaneously. The final row of a given length has no following crossing.

The independent calculation exhausts 1,140,573 ordered pairs. It uses exact substitutions to certify 23,820 inequalities over intervals covering the full positive axis. The proposed list from four samples must pass those tests. A regression fixture hides a winner between samples and requires the verifier to reject the proposal. This small-length computation is separate from the Lean proof. Page 18 gives the method.

Try the following optional arguments. The first gives the unique winner at length eight. The second gives two active sizes in the limiting envelope. The third gives a sufficient length for a finite transition in an interval of scaled radius $10^{-4}$ by the test on page 16. No large vector is constructed.

```sh
python -B checks/support_switches.py --finite 8 13/20
python -B checks/support_switches.py --limit 27/4
python -B checks/support_switches.py --rank 2 --radius 1/10000
```

### First arrivals and their relative frequency

These four checks concern adjacent weights and at most one zero in each word. The namespace for the new formal statements is `WordBases.Pieces.WindowPoly.Path.Shift`. In `added 0 q k` the width is $q+k+1$ and the heavy count is $k+1$. Page 22 of the classification paper gives the declaration names. In particular `RangeFamily.threshold` proves the exact threshold at four heavy rows and `RangeFamily.common_width` supplies simultaneous lower bounds. These results concern the first step. General offsets are covered by the determinant reduction and the stability theorems for one and two heavy rows.

- [shift.py](../checks/shift.py) checks the [43 interval certificates](../evidence/shift-fences.csv), the prime lists and two finite searches in the proof for three heavy rows. It generates every one of the 831,402 mirror examples at width 65, checking the score and the inverse. It checks three of these by the original recurrence. The [certificate](../evidence/shift-certificate.json) includes their ranks starting at one.
- [shift_raw.py](../checks/shift_raw.py) compares the original and bordered determinants on 4,184,818 unordered sets for $N\le10$, $m\le5$, $N+m\le12$. It appends a one to each old word and subtracts the resulting sets literally. See [counts](../evidence/shift-raw.csv) and [all six arrivals](../evidence/shift-raw.json). The full test can take several minutes. Use `--quick` to stop at $N+m\le9$.
- [shift_threshold.py](../checks/shift_threshold.py) tests the constructions leading to the simultaneous lower bound. For $s=1,2,3$ it runs all 663,609 choices of the indicated family over $5\le H\le 6s+5$ at width $84s+41$. For $s=27$ it checks two four-row ratios and 2,296 additional examples. The [record](../evidence/shift-threshold.json) keeps construction sizes separate from exact counts.
- [shift_counts.py](../checks/shift_counts.py) checks all 528 rows of the [signed census](../evidence/shift-counts.csv), directly visits 5,702,870 chains through width 16 and checks the slack encodings, defect bounds and selected endpoint translations on 46,356 chains through width 11. These finite checks support inspection of the paper arguments. They do not verify their asymptotic conclusions.

To regenerate both complete signed counts through width 32, make `g++` and `rustc` available on the search path and run the following command. The [saved log](../evidence/shift-counts.log) includes this option.

```sh
python -B checks/shift_counts.py --native
```

The [C++17 counter](../checks/shift.cpp) uses the interval crossing a fixed position. The [Rust 2021 counter](../checks/shift.rs) splits by cuts after summation by parts. The driver compiles in a temporary directory, enables overflow checks in Rust and compares each output to the CSV after newline normalization. The counts cover 27,777,890,035,255 candidate chains by grouping partial lists, with 75,505 unit scores. The totals are computational data. The formal constructions and theorems do not depend on this table.

### Integer interpolation and adjacent layers

[interpolation.py](../checks/interpolation.py) evaluates each original binomial evaluation matrix at degrees $N-1$ and $N$ on every normalized set through diameter 14. It also translates the nodes to a signed grid. The [CSV](../evidence/interpolation.csv) covers 16,384 sets and 294,912 minor determinants. Among the 16,278 sets wider than $N$, 272 survive both endpoint size inequalities. The script tests the stronger product obstruction and checks the complementary index formula against 101,764 further maximal minors across 2,305 choices of point set and degree through diameter nine. [Its log](../evidence/interpolation.log) includes three-hole examples. Additional sparse tests have larger diameters.

[paths.py](../checks/paths.py) applies the bit recurrence, followed by integer elimination. It reconstructs every [histogram row](../evidence/path-histogram.csv) for widths 1 through 11. A blank gap index marks the zero level. The [summary](../evidence/path-lists.json) also covers 43,906 contractions through chain size ten in an independent enumeration by domain and image, the one-light profile at all heights through width eight and offsets zero to four, and the six-row counterexample at offset one. Compare the [log](../evidence/paths.log). Positive offsets require separate treatment. The first list of 65 sets persists, and one more set appears. The figure 66 is the result of finite enumeration.

Both programs compare their evidence by default. Use `--write` only in a working copy to regenerate the CSV and JSON files. Selected paper matrices and binary strings are read back from the TeX source by [test_evidence.py](../checks/test_evidence.py). The 346 regression tests also include exact coefficient checks of the rational series, numerical comparisons at selected large widths, and invalid inputs. These checks do not by themselves prove any limiting assertion.

The rank enumeration of partial injective contractions has a published form in [Ahmed et al., Theorem 2.4](https://doi.org/10.55016/ojs/cdm.v19i2.62669), with totals [A094864](https://oeis.org/A094864). Distinguish this known enumeration from its realization by determinant levels. The two papers include the precise scope of formalization and references.

### Four complete lists at arity six

The cut after the first three positions splits the determinant. The first minor has 6 or 7 solutions. For the second, shifting the weight-two triples by appending `111` gives 6 or 7 solutions. Weights 4, 5, 5 admit two more. These are the sets with decimal codes 39, 31, 91 and 39, 31, 155. The full counts are as follows. Each entry counts sets whose longest word has at most the indicated number of bits.

| Profile | 6 | 7 | 8 | 9 | 10 | 11 | No limit |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 2 2 / 5 5 5 | 6 | 24 | 30 | 36 | 36 | 42 | 42 |
| 1 2 2 / 4 5 5 | 30 | 42 | 48 | 48 | 48 | 48 | 48 |
| 2 2 2 / 5 5 5 | 6 | 24 | 35 | 42 | 42 | 49 | 49 |
| 2 2 2 / 4 5 5 | 30 | 42 | 56 | 56 | 56 | 56 | 56 |

Every count is zero below six bits. In [exact-six.csv](../evidence/exact-six.csv) the sets within each profile are sorted by longest word length and then by their tuples of decimal codes. Each tuple is ordered by weight and then by code. Both determinant signs refer to this order. The last field is one when the six final run lengths are distinct. In the order above there are 2, 4, 1 and 2 such sets.

[CheckFortyTwo.lean](../lean/CheckFortyTwo.lean) runs two finite tests at height five. Test A starts with a word missing the common suffix and ends with no possible classes. Test B allows the lighter first word. It ends with twelve classes, ten with the common suffix and two isolated extras. The ten classes may still have free gap coordinates. Stripping the suffix and applying the full triple theorem accounts for them. These are residue classes, so counting them as solutions would give a wrong answer.

[Python](../checks/top_three.py) uses ordinary polynomial coefficients. It compares all twelve stages and both Boolean values with the [Lean log](../evidence/lean-six.log), rebuilds the four lists and checks the determinants. It uses exact integers. The optional [C++17 implementation](../checks/top_three.cpp) uses block coordinates and splits composite moduli into coprime factors. Its stage counts must match. The second height is also checked by the descent calculation below. See the [full run](../evidence/top-three.log).

```sh
python -B checks/top_three.py --cpp --height-six
python -B checks/top_three.py --write local-six.csv
```

The first command invokes `g++` in a temporary directory. Without `--cpp` no compiler is required. The second command requires an unused filename. To run C++ separately, use `g++ -std=c++17 -O3 checks/top_three.cpp -o top-three` and run `./top-three` and `./top-three --height-six`. Each invocation prints the header and twelve stage counts for one height.

The two Boolean premises do not require the four-row census or the multiplicative-group theorem. Theorem 26 uses the latter to pass from infinitely many triples to a ray. The proof on pp. 31–33 then needs no computation or height limit. [NoSlide](../lean/WordBases/NoSlide.lean) retains the earlier residue argument through height seven as a separate check.

### One-bit descent at heights six and seven

To recompute every stage use the second command. Both programs run from the initial zero pattern, sequentially. Each uses up to six worker threads in this example. The first command needs only the Python standard library.

```sh
python -B checks/seven.py
python -B checks/seven.py --both --threads 6 --native
```

[seven.py](../checks/seven.py) checks the stage partitions, scalar periods, initial restrictions, first-stage counts, exact last determinants and all entries in [DescentList](../lean/WordBases/DescentList.lean). The default run does not enumerate the intermediate stages. Use `--cpp` or `--rust` to request just one. The driver builds executables in a temporary directory using C++17 and Rust 2021 with scoped threads and `std::array::from_fn`. It accepts `CXX` and `RUSTC` as compiler paths. Omit `--native` to disable tuning for the local CPU. [Full run](../evidence/seven.log).

The [C++ program](../checks/seven.cpp) uses descending block coordinates, applies the divisibility rule at the first zero and enumerates lifts with a mixed-radix counter. The [Rust program](../checks/seven.rs) tests primitivity directly, powers ordinary coefficient matrices, and recursively extends individual rows. The signs for equal and mixed triples in Rust are respectively −1 and +1. The block sign is +1 for both. Composite moduli may be split into coprime factors. In particular step 10 uses 29539 and 234253. The three-term dot product at the first factor is below 2^32. Signed determinants for second factors use 64-bit temporaries with magnitude below 3 × 10^18.

In the [stage table](../evidence/seven-stages.csv), `visited` counts the Cartesian product before imposing the determinant and, at step one, the final-gap restriction. The first-zero test has already been applied. For each survivor start a 64-bit accumulator at 1 and replace it by 4099 times itself plus the gap plus 1, in forward order over the three rows. `checksum` sums these values modulo 2^64. The comparison includes all counts and every [step-ten triple](../evidence/seven-classes.csv). Each of the three gap columns is in forward order. The lighter row has a dummy initial zero. Remove it before reversing the row for Lean.

[DescentGrid](../lean/WordBases/DescentGrid.lean) proves the two period checks at cutoff 5 and the reduction for unbounded gaps. A representative 4 at cutoff 4 would have two children, 4 and 2164. None occurs in the step-ten list. Thus that list covers all targets at cutoff 5 passing the first ten tests. This finite coverage is the **external** hypothesis `WordBases.Window.Descent.Cover`. The kernel checks the 19 last tests in `final_check`. Under that hypothesis [DescentWords](../lean/WordBases/DescentWords.lean) proves `common_one` and [TerminalSets](../lean/WordBases/TerminalSets.lean) proves the exact image and count identities at every cutoff. [EightExcess](../lean/WordBases/EightExcess.lean) combines the two separate height-five Boolean checks with coverage and the count at size four for any common cap at least 13.

### Extending the descent to height eight

[Eight](../checks/eight.py) reads [all 256 original batch transcripts](../evidence/eight-batches.txt), recomputes the first stage and compares the [ledger](../evidence/eight-stages.csv) and [ordered final triples](../evidence/eight-classes.csv) with exact integer arithmetic and the Lean list. The key lines of the input have the form `=== cpp 0 128 ===`, with zero-based batch indices. The two runs were partitioned after step three. Statistics of the first three steps are common to each batch, so add only later stages and reduce the checksum modulo $2^{64}$. The totals under `visited` are full Cartesian products before the determinant tests. Both programs can discard a whole group without evaluating each member individually.

At step ten the 4 mixed and 197 equal candidates contain no gap 4. The cutoff increase therefore needs no extra lift for the surviving classes. Exactly 52 equal candidates remain after the modulus 2592. All fail modulus 2161. The last step is performed by the Python driver with integer determinants. [OuterList](../lean/WordBases/OuterList.lean) uses the Lean kernel to verify all 201 exclusions directly at modulus 5601312 and reduce unbounded targets to the premise `Window.Descent.Cover8`. The premise is that the signed classes passing the earlier tests are on the list. A list check cannot establish that premise.

```sh
python -B checks/eight.py
python -B checks/eight.py --both --parts 16 --threads 8 --native --resume local-eight
```

The second command rebuilds both [C++17](../checks/eight.cpp) and [Rust 2021](../checks/eight.rs) programs. It can take hours. With `--both`, the programs run sequentially. Use separate invocations with `--cpp` and `--rust` to run them concurrently. The distributed [repeat run](../evidence/eight-recheck.log) used 16 new batches per program, with eight threads each, and a new scratch directory. After an interruption, the programs reused 9 completed C++ batches and 8 Rust batches. The [32 new raw batches](../evidence/eight-repeat.txt) are read independently by the tests and compared with the original 256. All four enumerations give the same combined counts, checksums and lists. For a fresh search omit `--resume` or give it an unused path. A restart from the same path reuses locally completed batches if the source and build command match. Omit `--native` for a portable build. No temporary executables or installed dependencies are included. The [quick run](../evidence/eight.log) alone reads the intermediate steps from disk.

Both searches split the expensive products in steps six and seven by determinant changes modulo 25 and 27. The old period fixes the rows modulo 5 and 9, respectively. Two changes have product zero modulo the new prime power. The C++ program combines digit changes in block coordinates. The Rust program classifies each lifted row separately in ordinary coordinates. Page 44 explains why these groupings preserve all solutions. The kernels do not check the external programs.


### Local triples and short profiles

Sort the weights and cut after every index at which the weight equals the index. In a short profile only the first piece may have four rows. Every other piece has at most three. The equivalent sliding-window description is `Pieces.Short`. Theorem 26 rules out infinitely many solutions for each three-row piece at its own column offset, even beyond the range of the finite sieve. The formal algebra uses ordinary leading coefficients. Here is a map through namespace `WordBases.Window`.

1. [Leading](../lean/WordBases/Leading.lean) establishes the change of signs and both transitions. [Unchanged](../lean/WordBases/Unchanged.lean) and [OddLead](../lean/WordBases/OddLead.lean) constrain full-weight rows.
2. [AreaStep](../lean/WordBases/AreaStep.lean) and [MovingPair](../lean/WordBases/MovingPair.lean) prove the two-coordinate determinant estimate and classify all states needed in the argument.
3. [NoMotion](../lean/WordBases/NoMotion.lean) proves `no_slide_all`. It excludes equality of the two signed units required by a moving first gap. [GapBudget](../lean/WordBases/GapBudget.lean) bounds its length when a unit occurs. Two admissible gaps would be 0 and 1, or 1 and 2, with a shortened determinant of absolute value three. The pair 0 and 1 occurs at every height by appending ones to the triples (3,6,10) and (5,6,10).
4. [GapTwins](../lean/WordBases/GapTwins.lean) and [GapDichotomy](../lean/WordBases/GapDichotomy.lean) prove that the first pair is unique up to the stated suffix and the order of the fixed rows. For the pair 1 and 2, the remaining word must start with `110` and have another zero at a height congruent to 7 modulo 12. The normal test in [Completion](../lean/WordBases/Completion.lean) is exact for integer rows. Its use on prefixes in [ThirdTrace](../lean/WordBases/ThirdTrace.lean) gives necessary conditions on words. The existence of the second pair is open.
5. [PairRange](../lean/WordBases/PairRange.lean) proves that such a pair would require another zero at height at least 28 in the moving word, regardless of the heights of the zeros in the two fixed words. The implication does not need either external descent computation.

[CutProduct](../lean/WordBases/CutProduct.lean) proves exact multiplication at the cut with and without a length cap. [Visible](../lean/WordBases/Visible.lean) uses the uniqueness of the sorted profile to add across disjoint classes without counting row permutations. [VisibleSeeds](../lean/WordBases/VisibleSeeds.lean) and [VisibleBlocks](../lean/WordBases/VisibleBlocks.lean) supply the initial and local lower bounds. The latter require only the displayed examples. The count of witnesses has recurrence coefficients 1, 1 and 15. The count of profiles has coefficients 1, 1 and 2.

For $m\ge4$, `Pieces.tight_iff` equates tightness at a fixed bound $L\ge m+5$ with tightness at size four and the exact local totals 15 at offsets 2 through $m-3$. The two local counts must then be 7 and 8 by `choices_iff`. The statement `all_caps` quantifies over all sufficiently large length bounds. The unrestricted interpretation follows since any missing set has a finite maximum word length. The older `excess_counts` uses three local totals as explicit hypotheses. The statement `eight_excess` derives four local totals at a common cap from the height-five tests and `Descent.Cover`. It retains the size-four count as a hypothesis. The extension `nine_excess` also uses `Descent.Cover8` and holds for caps at least 14. The unrestricted formula `total_nine` uses the same four computation premises and the cardinality of all four-word bases.

[short_pieces.py](../checks/short_pieces.py) regenerates [25,972 sets](../evidence/short-lists.csv), the [counts through 20](../evidence/short-counts.csv) and the [table by length](../evidence/short-lengths.csv). Use `python -B checks/short_pieces.py --write new-directory` to keep a separate copy. The program checks both determinants for each set, then independently counts by profile and cutoff using products of local catalogues. The six-row slice with the four profiles above must reproduce all 195 sets. Word order in the new file is increasing decimal code, while `exact-six.csv` uses increasing weight then code. Compare sets before comparing signed determinants. The stored ranks use shorter last pieces first, then prefix rank, then the seven equal, six inherited mixed and two additional mixed choices. The browser recovers every listed row from its rank and tests samples up to arity 20. See the [program output](../evidence/short-pieces.log).

For each of arities 5 through 9 the lists are complete on short profiles through $10^{498}$ bits per word by Theorems 8, 27 and 31. The formulas $176+\delta,546+2\delta,2672+18\delta,5858+35\delta,16720+83\delta$ count their unrestricted versions, where $\delta=|\mathcal B_4|-130$. They do not count other profiles.

### What the ten exclusions prove

Theorem 26D is a statement about two lengths of the same first gap with the rest of the words fixed. It gives no upper bound of 15 on all three-row endings at heights 9 through 27. The formal theorems are `WordBases.Window.late_zero` and `WordBases.Window.gap_through_27`.

* [OddPath](../lean/WordBases/OddPath.lean) extracts an odd primitive fixed row. Its first zero has height two, and all its later zeros have heights 0 or 2 modulo 6. [OddBounds](../lean/WordBases/OddBounds.lean) bounds its two coordinate ratios.
* [OddHeights](../lean/WordBases/OddHeights.lean) checks the closure of the ten lists under all admissible extensions through 27. The entries are the heights of the zeros in the moving suffix after its initial `110`. No limit on the number of repetitions is assumed.
* [OddSearch](../lean/WordBases/OddSearch.lean) specifies the reverse search for an odd fixed row. [OddWalk](../lean/WordBases/OddWalk.lean) and [OddPlanes](../lean/WordBases/OddPlanes.lean) prove its soundness. The threshold 64 for a high last step is independent of the recursion budget of 64. A step above the threshold is ruled out by an inequality for every such height. A branch at the depth limit makes the checker return false.
* [OddShortCases](../lean/WordBases/OddShortCases.lean), [OddRepeated](../lean/WordBases/OddRepeated.lean) and [OddLast](../lean/WordBases/OddLast.lean) check every finite exclusion with `decide +kernel`. [The Python program](../checks/odd_paths.py) evaluates explicit matrix products on the four corners of each rectangle. It regenerates the [reported counts](../evidence/odd-paths.log) on pp. 38–39 without supplying a premise to Lean.

### Two short words and four equal triples

The restrictions in these results differ. [NearLists](../lean/WordBases/NearLists.lean) allows one arbitrary word and requires two full words with at most one zero. The nine solutions split into four equal and five mixed triples. The cumulative total at the shortest nonempty cap is six. [ThinLists](../lean/WordBases/ThinLists.lean) proves that this gives the entire local coefficient at that cap, hence the unconditional last step of the length recurrence.

[SecondShape](../lean/WordBases/SecondShape.lean) and [SecondCases](../lean/WordBases/SecondCases.lean) handle the equal case when each word has up to two zeros. [QuadraticGap](../lean/WordBases/QuadraticGap.lean) bounds the only difficult determinant by splitting integer offsets around a quadratic in the height difference. Its 304-input remainder uses `decide +kernel`. [SecondLists](../lean/WordBases/SecondLists.lean) proves the exact four-set equality at all heights. [ZeroProducts](../lean/WordBases/ZeroProducts.lean) gives the power law for repeated blocks. The generating polynomial on page 58 is the direct weighted product of those four local choices.

The [independent Python calculation](../checks/short_words.py) uses coefficient arrays to check the sign cases and the two pivot identities, enumerates the finite remainder, and independently computes literal solutions from the B recurrence through height ten. For the nine-set test it bounds the arbitrary third word by height plus five. Only this auxiliary check has that length restriction. See [short-words.log](../evidence/short-words.log).

### One zero per word at arbitrary width

[BlockPolynomial](../lean/WordBases/BlockPolynomial.lean) works at any offset. [FirstZero](../lean/WordBases/FirstZero.lean) gives a necessary divisibility condition for the first zero regardless of subsequent bits. [SingleStable](../lean/WordBases/SingleStable.lean) proves equality of the later sets with the image of the earlier set, under the one-zero restriction. [SingleJump](../lean/WordBases/SingleJump.lean) verifies a strict increase at width five without using the enumerator.

Run both full searches from the extracted root with a C++17 compiler and Rust 2021.

```sh
python -B checks/single.py --both --native
```

The [C++ program](../checks/single.cpp) orders labels by relative weight then zero height. Columns are bit masks over all candidates, reduced independently modulo two and three. The final test uses odd pivots and unsigned arithmetic modulo $2^{64}$. The [Rust program](../checks/single.rs) instead sorts on zero height then weight. It builds descending B rows at offset 840 directly from bits, projecting each remaining row over both small fields and using cross multiplication modulo $2^{31}-1$. At each step a new row is multiplied by the product of all earlier pivots. The product of those row factors is the denominator of the computed determinant, up to the sign of the pivot order. Cancelling the product of earlier pivots leaves the last pivot to compare with the preceding denominator. All cross-products, including the compensating square of the modulus, are below $2^{63}$.

The [Python driver](../checks/single.py) tests all reported sets against the exact [master list](../evidence/single-lists.csv). The Rust list at width eight contains an additional non-unit whose exact determinant is recorded on page 60. Every other row set passes exact Bareiss elimination. Run `single.py` without switches for the saved lists and an independent binary-span search through width six. See the [recorded run](../evidence/single.log) and [prefix counts](../evidence/single-work.csv). The different candidate orders give different intermediate counts. `depth_counts` includes the empty prefix, prefixes for which enough possible continuations remain, and final candidates before the last unit test. The Rust count also excludes zero pivots in the last field.

The [row dictionary](../evidence/single-pool.csv) numbers rows from zero. At width $n$, take its prefix of the size shown in [single-counts.csv](../evidence/single-counts.csv) and pad each ordinary row on the right with zeros to width $n$. A list record stores the width, the first offset, the sorted row IDs and the signed ordinary determinant in that order. The sign may differ from that of a B matrix. [single-arrivals.csv](../evidence/single-arrivals.csv) lists the first actual word codes for every set appearing after offset zero. [single-profiles.csv](../evidence/single-profiles.csv) aggregates the 2,055 relative weight lists across widths one through eight. These are counts with the one-zero restriction. The unrestricted profile census elsewhere in the supplement has a different purpose.

### One or two solutions at every offset

The [short paper](../output/pdf/one-or-two.pdf) and [local reader](../few.html) use at most one zero **in each word**, omit leading zeros, and count unordered sets of distinct words. Weights and indices start at zero. Rows are sorted by relative weight, and the actual weight of a row with label $(h,k)$ is $m+h$. Here $k$ counts ones before the only zero, with $k=0$ reserved for a pure word. At offset $m$, the columns start at $B_m$. The coefficients in the ordinary basis start at degree $m+1$.

- [SingleUnique](../lean/WordBases/SingleUnique.lean) and [SingleTwo](../lean/WordBases/SingleTwo.lean) characterize both classes in `WordBases.Pieces.WindowPoly`. [SingleProduct](../lean/WordBases/SingleProduct.lean) factors sets across a cut, with the right offset increased by the size of the left block. [FewStable](../lean/WordBases/FewStable.lean) gives the equality of sets after appending ones and the obstruction to a late arrival.
- [PascalGap](../lean/WordBases/PascalGap.lean), [SkippedMinor](../lean/WordBases/SkippedMinor.lean) and [LightMinor](../lean/WordBases/LightMinor.lean) establish the determinant bounds and the neighboring minor identity. [TwinCount](../lean/WordBases/TwinCount.lean) gives the entire two-set list for the exceptional piece of length at least four. [TwinThree](../lean/WordBases/TwinThree.lean) handles the four solutions at length three.
- [FlatCount](../lean/WordBases/FlatCount.lean) and [TwoCount](../lean/WordBases/TwoCount.lean) count profiles at arbitrary offsets. In `two_count` the argument `n` denotes width minus five. No catalogue or numerical cutoff enters these Lean results. The corollary counting all slot assignments, including the additional triple choices, is a paper proof. The browser's unranking procedure is tested separately.

```sh
python -B checks/few.py --profile 0 2 4 4 4 6 6 --offset 3
python -B checks/few.py --through 12
python -B checks/few.py --write local-counts.csv
```

The example reports up to three witnesses, including all witnesses for a profile in either small class. Without options [few.py](../checks/few.py) goes through width ten. The [extended run](../evidence/few-12.log) tests all 290,511 nonempty feasible profiles through width twelve. Its 861,039 witnesses all have unit ordinary determinant. Through width eight it also checks three determinants at offsets zero and seven, and compares the complete sets of labels for all 335 profiles in the two classes with the catalogue. The 12,869 tests of the consecutive and skipped minors use direct integer determinants. The final command writes the [formula table](../evidence/few-counts.csv) through width 64 to a new file.

### Three solutions at every offset

See the [twelve-page proof](../output/pdf/three-solutions.pdf) and [Chinese walkthrough](three.md). For an individual example start with the default in [few.html](../few.html), weight profile `2 2 5 5 5 5` and offset two. Read the light nodes as the number of ones before the zero plus one. Use node one for a pure word. The missing heavy nodes are those two light nodes shifted by three. The signed order-two determinant in the diagram can differ in sign from the full B determinant.

- [PascalSpan](../lean/WordBases/PascalSpan.lean) bounds the largest heavy node. [ScaledMinor](../lean/WordBases/ScaledMinor.lean) and [ThreeRows](../lean/WordBases/ThreeRows.lean) supply the divisibility tests. [TwoHoles](../lean/WordBases/TwoHoles.lean), [HoleVolume](../lean/WordBases/HoleVolume.lean) and [HoleBound](../lean/WordBases/HoleBound.lean) reduce the problem to the two missing indices. [FirstMatch](../lean/WordBases/FirstMatch.lean) and [SecondMatch](../lean/WordBases/SecondMatch.lean) test their possible values.
- [ThreeCount](../lean/WordBases/ThreeCount.lean) proves both complete lists for lengths at least six. [ThreeShort](../lean/WordBases/ThreeShort.lean) exhibits four witnesses apiece to exclude the pieces of lengths four and five. [ThreeShape](../lean/WordBases/ThreeShape.lean) and [SingleThree](../lean/WordBases/SingleThree.lean) give the shape obstruction and the equivalence `single_three_iff`. No enumeration premise is needed.
- [PrimeSlices](../lean/WordBases/PrimeSlices.lean) proves the first-cut recurrence `prime_sum` for any prime multiplicity, keeping the correct offset on the suffix. [ThreeHeads](../lean/WordBases/ThreeHeads.lean) specializes it. In [ThreeStable](../lean/WordBases/ThreeStable.lean) the argument `n` in `three_count` and `atMostThree_count` denotes width minus six. The theorem `three_stable` asserts equality of the *sets* obtained by appending ones. The contrapositive `late_needs_four` concerns the initial offset, even when some intermediate counts have increased.

```sh
python -B checks/three.py --profile 2 2 5 5 5 5 --offset 2
python -B checks/three.py --through 12
python -B checks/three.py --write new-three-tables
```

The example reports the count, marking lower bounds explicitly, and prints at most four witnesses. The [default audit](../evidence/three.log) visits every profile through ten rows. The [extended audit](../evidence/three-12.log) covers 290,511 profiles through twelve rows and 1,144,255 ordinary determinants. Through eight rows both runs compare the full labels of 359 profiles with at most three sets against the catalogue and check all 1,040 late arrivals for the necessary initial count. They evaluate 23,940 order-two tests through width 24, comparing 2,912 with full determinants and 595 volumes with direct determinants through width twelve. These numerical checks are separate from the proof.

The final command writes the [count table](../evidence/three-counts.csv) and all [26 short solutions](../evidence/three-short.csv) to a new directory. On the four short shapes the independent node cap is five at width four and six at width five. The 280 candidates include every possible node choice for every offset by the two bounds on pages 4–5. All units already occur at offset zero. The regression tests also generate words directly at offset two and check the four sets of answers using B determinants.

### Fixed multiplicity and the first change

For a quick check, open [fixed.html](../fixed.html) or run these commands at the package root. They use the same stored local solutions and the rational coefficient table.

```sh
python -B checks/fixed_counts.py --profile 1 4 4 4 7 7 7 7 --offset 1
python -B checks/fixed_counts.py --width 16
python -B checks/fixed_counts.py --width 16 --offset 1
```

The first query gives nine sets, one more than at offset zero. The new set has codes `5 31 47 62 255 383 447 507`. The columns labeled `Labels` in the command output count ones before the zero, using zero for a pure word. Add one for the node convention of the [22-page paper](../output/pdf/fixed-multiplicity.pdf). For initial counts above eight the query gives a lower bound. The last two commands count profiles. At width 16 the number with eight solutions changes from 40,353 to 40,225.

**Proof map.** All Lean names below are relative to `WordBases.Pieces.WindowPoly`.

- [NodeGrid](../lean/WordBases/NodeGrid.lean) and [SlotLower](../lean/WordBases/SlotLower.lean) give the row model and slot lower bound. [DegreeLower](../lean/WordBases/DegreeLower.lean) relates the slot product to the degree of the volume budget. [PascalSpan](../lean/WordBases/PascalSpan.lean), [Vacancy](../lean/WordBases/Vacancy.lean) and [ManyLights](../lean/WordBases/ManyLights.lean) supply the lower bounds and divisibility used in the reduction.
- [UniformDelay](../lean/WordBases/UniformDelay.lean) and [SmallLimit](../lean/WordBases/SmallLimit.lean) give equality of entire solution sets, under iterated appending of a final one. [FactorSlices](../lean/WordBases/FactorSlices.lean) proves `factor_sum` for every positive multiplicity. The suffix offset includes the length of the first piece. [StableFactors](../lean/WordBases/StableFactors.lean) gives the version at a stable offset.
- [SharpEight](../lean/WordBases/SharpEight.lean) proves `Eight.initial_list`. [NineExact](../lean/WordBases/NineExact.lean) proves `Nine.complete_list` at all positive offsets. [GrowingFamily](../lean/WordBases/GrowingFamily.lean) proves the construction with arbitrary strings of constant pieces. There is no computational premise in these statements.
- Read `SmallPieces` in [SmallChanges](../lean/WordBases/SmallChanges.lean) before using `sharp_if_small`, `growing_iff` or `eight_loss_formula`. This premise says that a whole profile with at most eight slot assignments and at most eight initial solutions stays constant in count or is the displayed seed. The two computations below establish this premise at the level of a computer-assisted paper proof. [NewtonGuard](../lean/WordBases/NewtonGuard.lean) proves sign lemmas, with the inputs still to be checked. Neither the general degree law nor the limit law on pages 12–14 has been fully formalized.

**Checking the enumeration.** The four commands at the end of the standard-library list have separate roles.

1. [nine.py](../checks/nine.py) regenerates [NineData](../lean/WordBases/NineData.lean) in memory, including all 91 modular obstructions, and compares the text. It also searches all 1,400 and 7,560 raw choices at offsets zero and one using B determinants. See the [run](../evidence/fixed-nine.log).
2. [fixed.py](../checks/fixed.py) generates 22 light prefixes by extending equal-weight groups. At each width below 256 it generates heavy nodes via holes. Partial volumes may prune by size. Divisibility is used only when testing a completed choice. For example, with prefix $(1,2)$ at width 5, a first hole at 2 has volume 6, which fails to divide 20. Adding a second hole at 3 gives volume 20. From width 256 onward the program verifies signs by forward differences with the degree bounds from pages 8–10. See the [first transcript](../evidence/fixed-census.log), [finite ledger](../evidence/fixed-finite.csv) and [tail ledger](../evidence/fixed-tail.csv).
3. [fixed_again.py](../checks/fixed_again.py) uses a separate implementation of the same mathematical reduction. It computes results before checking them against the saved lists. It uses primitive row quotients, consecutive minimal completions and an inverse Pascal transform of order $N$, leaving the outside heavy nodes as rows. From width 128 it constructs integer polynomials after clearing denominators. Three mixed signs require 157 additional integer evaluations. The [second transcript](../evidence/fixed-again.log) records the comparison of all 22 lists, 5,504 finite signatures and every unbounded interval. Its polynomial expansion uses no interpolation or numerical root finding.
4. [fixed_counts.py](../checks/fixed_counts.py) derives the [series](../evidence/fixed-series.json) from the [piece lists](../evidence/fixed-pieces.json). It checks every coefficient through 128 by direct convolution and tests each exact onset one step earlier. The [counts](../evidence/fixed-counts.csv) distinguish zero and positive offsets. The [run](../evidence/fixed-counts.log) compares 2,055 profiles through eight rows with the older complete catalogue. It also traverses all 23,713 profiles through ten rows and checks 28,940 witnesses in ordinary, B and T coordinates. These last checks verify individual solutions and totals against the recurrence.

The default commands check the distributed data without changing it. In a separate working copy, `--write` on `fixed.py` replaces the two ledgers and the piece lists. The same flag on `fixed_counts.py` replaces the rational series and the counts. Use the first before the second. A clean rerun must leave all five files byte-identical.

Each interval in the piece lists holds the inclusive first width and a sorted list of triples. The list applies until the next start, with the last interval unbounded. A triple consists of the arrival offset, ordered light nodes and the deficits $N-u$ for the holes $u$. With $b$ holes and $q$ light rows, recover the heavy nodes by deleting those holes from $1,\ldots,N-q+b$. For the finite signature serialize the whole list of triples as compact ASCII JSON, without spaces, followed by one LF, and hash with SHA-256. The tail digest uses one such line for each result in depth-first order, including the initial gap polynomial and each pruned prefix. The implementations compare the actual lists and their signatures. They have different pruning statistics.

### Independent slot check

[slots.py](../checks/slots.py) chooses a weight independently in each available slot, then replaces the exceptional lists at lengths three, four and five by their complete lists. It tests the result against the entire catalogue, with equality required wherever the local product is exact. Through width eight there are 659 such profiles with 3,107 solutions. The remaining profiles have certified lower bounds. The [transcript](../evidence/slots.log) includes 48,337 distinct witnesses in all, including the 3,107 above. Each line hashed for a given width consists of relative weights, decimal codes at offset zero and three signed determinants in the order ordinary, B, T. Within each field use one space between integers. Join the three fields with a vertical bar, sort lines lexicographically as ASCII and terminate each line with LF, including the last. Take SHA-256 separately for each width.

### Limit statements and the maximum length

Append one to all words of a local ending. The injection in [Persistence](../lean/WordBases/Persistence.lean) implies monotonicity when both offset and cap increase by one. Write $T$ for the supremum of the local counts and $A$ for the unrestricted number of four-word bases. The paper proves finiteness of each local count and of $A$. It leaves open whether $T=15$ and whether $A=130$.

[Schedules](../lean/WordBases/Schedules.lean) proves `along_three` for every sequence of caps at least the row count minus one. The bound by a constant times $3^m$ is equivalent to finiteness at size four and the uniform upper bound of 15 on the local counts. The integer formulation also covers the case of a hypothetical failure of finiteness at size four. [BaseError](../lean/WordBases/BaseError.lean) proves an energy identity for arbitrary initial count $A$. The predicate `AtRate` for a sequence $s$ and numerator $r$ says that for each positive integer $k$, eventually $k|180s_m-r3^m|\le 3^m$. This is equivalent to $s_m/3^m\to r/180$. With $T=15$ the unrestricted leading coefficient is $(A+42)/180$. If $T>15$, even the minimum cap grows faster than every constant times $3^m$.

[Boundary](../lean/WordBases/Boundary.lean) and [SliceLaw](../lean/WordBases/SliceLaw.lean) use $s_n=S_{n+i}(n+7)$, with the exponent indexed by $n$. To express a ratio at size $m=n+i$, divide the coefficient by $3^i$. Pages 52–53 give the transfer matrix rows and probability law. The distribution is unconditional for the displayed construction. It also holds for all short-profile bases if $T=15$, regardless of $A$. The existence of the correct absolute leading coefficient at one fixed cap offset would settle both open counts.

[Boundary verification](../checks/boundary.py) starts with actual word lengths from the small tables. It compares all 140 browser counts, recomputes all 25,972 listed maximum lengths, regenerates the two paper tables and checks the identity with several values of $A$. See the [output](../evidence/boundary.log). Finite examples illustrate the limits without assuming that the displayed bases exhaust the short profiles.

### Infinite families and profile counts

Each row of [rays.csv](../evidence/rays.csv) specifies one family. The first code is $2^{s+t}+r$ for the listed width $s$, suffix $r$ and any integer $t$ starting at zero. The other codes are listed in determinant order. The sorted weight column does not specify the row order for computing the sign. The Lean files [Ray5](../lean/WordBases/Ray5.lean) through [Ray11](../lean/WordBases/Ray11.lean) contain explicit right inverses at $t=0,2$. Only matrix products and the format predicates are decided computationally by the kernel. The proof in [Rays](../lean/WordBases/Rays.lean) extends each certificate to all natural parameters.

[generate_rays.py](../checks/generate_rays.py) uses exact rational elimination. The following commands regenerate sources in a separate directory, verify the resulting text in memory against the distributed sources, and recompute both profile tables. Supply unused filenames for the optional outputs.

```sh
python -B checks/generate_rays.py regenerated
python -B checks/directions.py --write local-directions.csv
python -B checks/packing.py --write local-packing.csv
```

Without `--write`, both programs compare against the stored CSV files. [directions.py](../checks/directions.py) verifies the signs of the shortened row and four stretched rows, the weight patterns, and the absence of nested terminal markers. Its [table](../evidence/directions.csv) uses only matches at the end of a piece. See the [terminal count derivation](terminal-counts.md) and [run](../evidence/directions.log). The terminal-only limiting fraction is smaller than one.

[packing.py](../checks/packing.py) uses multiset containment anywhere in the profile. It recursively extends only unmarked single pieces. In [packing.csv](../evidence/packing.csv), `end_marked` is included in `anywhere_marked`. The latter counts profiles proven infinite by this catalogue. The finite column counts short profiles by Theorem 29. For $n\ge5$ the recurrence is $D_n=D_{n-1}+D_{n-2}+2D_{n-3}$. The two last-piece triples are finite at all heights. Undecided profiles satisfy neither sufficient test. The last three columns concern single pieces only. A direct traversal through arity twelve checks the recursion. The counts from thirteen through twenty use the recursion. See the [run](../evidence/packing.log).

For disjoint intervals the explorer maximizes the number of displayed parameters by dynamic programming. The extra six-row rule of weight two uses Theorem 10. It adds no new covered profiles since its translated final five rows contain the marker $(2,2,3,4,4)$. It can increase the parameter count. The resulting number is a lower bound on the degree of the profile. The probabilistic argument uses a simpler left-to-right rule with the eight five-row markers and the same bonus.

### Reading the Lean density result

In the namespace `WordBases.Rays`, `exceptions m` consists of feasible sorted profiles with finite fiber and `infiniteProfiles m` consists of those with infinite fiber. Theorem `partition` relates them to `Profiles.actual`. Theorem `typical` gives $m C_m\le(m+1)|I_m|$ for $m\ge451$, where $I_m$ is the latter class. Theorem `density_one` says that for every natural $K$, eventually $K E_m\le C_m$. This proves convergence since $C_m>0$ and $K$ is arbitrary. No evaluation of the four-word census is used in this proof.

## 2. Regenerate the finite sieve

```sh
python -B checks/verify.py --cpp --rust
```

This compiles and runs [C++17](../checks/sieve4.cpp) and [Rust 2021](../checks/crosscheck.rs) in temporary directories. Supply `g++`, `clang++` or a compatible executable via `CXX`, plus `rustc`. The Rust run enables overflow checks. Either flag works on its own. Each implementation must reproduce the entire signed set. With neither flag, the program uses the supplied output. Adding `--uniform-only` skips the large-gap part of the calculation.

The expected split is 130 fixed records, 70 excluded by one maximal term and 9 requiring comparisons. The equal-weight subset has 21 fixed records and 16 exclusions. See [bases3.csv](../evidence/bases3.csv) and [bases4.csv](../evidence/bases4.csv) for the actual words. A spreadsheet may misinterpret the binary columns as decimal numbers. Import these columns as text.

## 3. Build the proofs and replay the export

The [toolchain](../lean/lean-toolchain) pins Lean 4.36.0. The [Lake manifest](../lean/lake-manifest.json) pins mathlib and its dependencies. A new installation needs network access for dependencies and a working Lean installation with Lake and Git. Binary cache downloads save build time. The archive intentionally excludes the dependency tree and build products.

```sh
cd lean
lake exe cache get
lake build
python -B replay.py --all
lake env leanchecker --fresh WordBases
lake env lean -DwarningAsError=true --run CheckProfiles.lean
```

The saved run built the project in a fresh directory with the matching dependency cache. [replay.py](../lean/replay.py) builds again, checks the audit statements with warnings treated as errors, inspects the compiled environment, and exports all named library theorems with their dependencies. [ExportRoots.lean](../lean/ExportRoots.lean) takes a file of names to avoid command-length limits. The export contained 5,332 named roots from 913 project modules, including 4,497 roots in `WordBases`. The only dependencies of axiom kind were `propext`, `Classical.choice` and `Quot.sound`. The six bundled checkers accepted the same export. The audit pairs 3,741 type checks with axiom reports. Of 5,332 theorem roots, 4,718 are public and 614 private. See the [replay transcript](../evidence/replay.log) and [fresh run](../evidence/fresh.log). The final exit-status line of the latter was recorded by the calling shell.

[CheckProfiles.lean](../lean/CheckProfiles.lean) is an optional separate computation. It visits every admissible profile through arity twelve, calculates the product with the same function used in Corollary 20, and counts the extra four-row examples. The [output](../evidence/lean-profiles.csv) contains 5,864,776 product choices and 64,008 additional examples. The regression suite checks each row against the independent recurrence below. This enumeration is not a premise of a formal theorem.

If a distribution lacks extra checker executables, omit `--all` for the default checker. That verifies fewer implementations. Both invocations leave the three explicit Boolean premises for separate evaluation.

## 4. Evaluate the three Boolean tests

Continue from the `lean` directory. The interpreter may take several minutes. Only continue if the Lean command exits successfully.

```sh
lake env lean -s65536 -DwarningAsError=true --run CheckFortyTwo.lean > ../six-local.log
lake env lean -s65536 --run CheckCensus.lean > ../census-local.log
cd ..
python -B checks/top_three.py --lean six-local.log --cpp
python -B checks/verify.py --lean-log census-local.log --cpp --rust
```

The six-word driver prints the height-five table and the two lines `cleared = true` and `checkedMix = true`. The two all-length statements are `WordBases.Window.all_lengths` and `WordBases.Window.mixed_lengths`. The comparators accept UTF-8 and BOM-marked UTF-16.

The four-word [program](../lean/CheckCensus.lean) enumerates the [fixed stages](../lean/WordBases/Census.lean), prints 37 signed residues and checks the closed Boolean expression. It finishes with `finiteCheck = true`. The comparator accepts UTF-8 and BOM-marked UTF-16 logs and matches all 37 signed records against the two enumerations. An interpreter result is separate evidence from the kernel-checked implication. The program does not insert an axiom into the library.

## 5. Rebuild the papers

The source is [word-bases.tex](word-bases.tex). Create a fresh working directory for the TeX layer. [compose.py](compose.py) adds the section headings, page numbers and outline. It expects exactly 61 pages. A fresh TeX setup may download packages.

```sh
mkdir paper-build
tectonic -X compile --untrusted --outdir paper-build notes/word-bases.tex
python -B notes/compose.py paper-build/word-bases.pdf paper-build/review.pdf
```

For the eight-page paper use [one-or-two.tex](one-or-two.tex) and [compose_few.py](compose_few.py) with the same working directory. The framing script also imports [compose.py](compose.py).

```sh
tectonic -X compile --untrusted --outdir paper-build notes/one-or-two.tex
python -B notes/compose_few.py paper-build/one-or-two.pdf paper-build/one-or-two-review.pdf
```

For the twelve-page paper use [three-solutions.tex](three-solutions.tex) and [compose_three.py](compose_three.py) from the same root.

```sh
tectonic -X compile --untrusted --outdir paper-build notes/three-solutions.tex
python -B notes/compose_three.py paper-build/three-solutions.pdf paper-build/three-solutions-review.pdf
```

For the twenty-two-page paper use [fixed-multiplicity.tex](fixed-multiplicity.tex) and [compose_fixed.py](compose_fixed.py).

```sh
tectonic -X compile --untrusted --outdir paper-build notes/fixed-multiplicity.tex
python -B notes/compose_fixed.py paper-build/fixed-multiplicity.pdf paper-build/fixed-multiplicity-review.pdf
```

For the two latest notes use [interpolation.tex](interpolation.tex), [adjacent-layers.tex](adjacent-layers.tex) and [compose_path.py](compose_path.py). Keep the raw filenames below, as they select the corresponding list of bookmarks.

```sh
tectonic -X compile --untrusted --outdir paper-build notes/interpolation.tex
python -B notes/compose_path.py paper-build/interpolation.pdf paper-build/interpolation-review.pdf
tectonic -X compile --untrusted --outdir paper-build notes/adjacent-layers.tex
python -B notes/compose_path.py paper-build/adjacent-layers.pdf paper-build/adjacent-layers-review.pdf
```

For the two offset papers use [first-arrivals.tex](first-arrivals.tex), [arrival-density.tex](arrival-density.tex) and [compose_shift.py](compose_shift.py). The filename stem selects the outline. Keep the two raw filenames as shown. The review copies have 22 and 16 pages respectively.

```sh
tectonic -X compile --untrusted --outdir paper-build notes/first-arrivals.tex
python -B notes/compose_shift.py paper-build/first-arrivals.pdf paper-build/first-arrivals-review.pdf
tectonic -X compile --untrusted --outdir paper-build notes/arrival-density.tex
python -B notes/compose_shift.py paper-build/arrival-density.pdf paper-build/arrival-density-review.pdf
```

Use [compose_golden.py](compose_golden.py) for the three papers on first-arrival growth. Use [compose_marked.py](compose_marked.py) for the three weighted sum-fiber papers. Each input name selects a page plan. Keep the raw TeX render and the composed review copy separate.

```sh
tectonic -X compile --untrusted --outdir paper-build notes/displaced-reflection.tex
python -B notes/compose_golden.py paper-build/displaced-reflection.pdf paper-build/displaced-reflection-review.pdf
tectonic -X compile --untrusted --outdir paper-build notes/light-cutoff.tex
python -B notes/compose_golden.py paper-build/light-cutoff.pdf paper-build/light-cutoff-review.pdf
tectonic -X compile --untrusted --outdir paper-build notes/pascal-concentration.tex
python -B notes/compose_golden.py paper-build/pascal-concentration.pdf paper-build/pascal-concentration-review.pdf
tectonic -X compile --outdir paper-build notes/marked-cuts.tex
python -B notes/compose_marked.py paper-build/marked-cuts.pdf paper-build/marked-cuts-review.pdf
tectonic -X compile --outdir paper-build notes/spacing-rates.tex
tectonic -X compile --outdir paper-build notes/sparse-ends.tex
python -B notes/compose_marked.py paper-build/spacing-rates.pdf paper-build/spacing-rates-review.pdf
python -B notes/compose_marked.py paper-build/sparse-ends.pdf paper-build/sparse-ends-review.pdf
tectonic -X compile --outdir paper-build notes/support-switches.tex
python -B notes/compose_marked.py paper-build/support-switches.pdf paper-build/support-switches-review.pdf
tectonic -X compile --untrusted --outdir paper-build notes/transition-shift.tex
python -B notes/compose_marked.py paper-build/transition-shift.pdf paper-build/transition-shift-review.pdf
tectonic -X compile --untrusted --outdir paper-build notes/four-sites.tex
python -B notes/compose_marked.py paper-build/four-sites.pdf paper-build/four-sites-review.pdf
tectonic -X compile --untrusted --outdir paper-build notes/gap-switches.tex
python -B notes/compose_marked.py paper-build/gap-switches.pdf paper-build/gap-switches-review.pdf
tectonic -X compile --untrusted --outdir paper-build notes/early-frequency.tex
python -B notes/compose_marked.py paper-build/early-frequency.pdf paper-build/early-frequency-review.pdf
tectonic -X compile --untrusted --outdir paper-build notes/cubic-switches.tex
python -B notes/compose_marked.py paper-build/cubic-switches.pdf paper-build/cubic-switches-review.pdf
tectonic -X compile --untrusted --outdir paper-build notes/two-grid-points.tex
python -B notes/compose_marked.py paper-build/two-grid-points.pdf paper-build/two-grid-points-review.pdf
tectonic -X compile --untrusted --outdir paper-build notes/count-prediction.tex
python -B notes/compose_marked.py paper-build/count-prediction.pdf paper-build/count-prediction-review.pdf
```

The build used Tectonic 0.17.0, Python 3.12, ReportLab 4.4.10 with its Vera fonts and pypdf 6.21.4. The paper can also be typeset with XeLaTeX in two passes if the page breaks are preserved. A rebuild can change metadata and font encoding. Check the visible pages and bookmark structure.

## 6. Optional browser regression test

The explorer itself needs only a modern browser with BigInt support. To run the optional [offline UI test](../checks/test_browser.cjs), make the Playwright Node.js module available to Node and use either its installed Chromium or a local Chromium-family executable selected by the environment variable `BROWSER_BIN`.

```sh
node checks/test_browser.cjs
node checks/test_browser.cjs --all-profiles
node checks/test_single.cjs
node checks/test_few.cjs
node checks/test_fixed.cjs
node checks/test_path.cjs
node checks/test_shift.cjs
node checks/test_golden.cjs
node checks/test_marked.cjs
node checks/test_ends.cjs
node checks/test_switches.cjs
node checks/test_motion.cjs
node checks/test_quartet.cjs
node checks/test_gaps.cjs
node checks/test_frequency.cjs
node checks/test_cubic.cjs
node checks/test_grid.cjs
node checks/test_predict.cjs
```

The [browser transcript](../evidence/browser.json) records the tested versions. The test compares both signed determinants for all 146 rows with the CSV data, verifies 164 parameter choices, checks eight viewport widths and exercises the input limits. The shorter test checks the entire 100-bit six-word subfamily and the supplied profile table. The optional `--all-profiles` flag additionally traverses every feasible profile through arity twelve and checks every combination of the displayed local replacements. Across arities one through twelve the full test covered 290,511 feasible profiles and 5,928,784 sets from the baseline construction. The 749,856 combinations of one-row switches form a subset. The baseline does not generally exhaust a profile. Separately the test checks the codes, binary strings, lengths, signs, trailing runs and chart controls for all 195 rows of the four complete lists. These add 12 and 14 sets to the baseline in the two mixed-ending cases. The explorer thus shows 21,514 sets through arity eight and 5,928,810 through arity twelve. The test also verifies the density display against the 20-row table, all 47 seed families, the four independent controls and one explicit inserted example per marked profile in the tested range. The browser log records the profile counts for this additional test separately. Allow several minutes for the full browser test. Network requests and page errors are treated as failures. The rank tests additionally compare the seven maximum-length filters with all unfiltered ranks through size nine. They check selected ranks at sizes ten through twenty and compare every filter count with the separate recurrence. These constructed sets overlap the other tables and must not be added to them.

An independent recurrence checks the totals. A first piece of size $k$ can be chosen in $C_{k-1}$ ways. The rest is an arbitrary shorter profile. For $k\ge3$ the first piece corresponds to a feasible list of size $k-1$ by dropping the final entry and subtracting one from the others. Its last triple is mixed exactly when the shortened list ends in a singleton, giving $C_{k-2}$ possibilities. The weight in the product recurrence is therefore $7C_{k-1}-C_{k-2}$ for a long piece, and one for each smaller piece. A profile with just one long piece of mixed type gets a seventh example from the four-row construction unless it already has exactly six solutions. The flanking pieces form two independent tilings. See `counts` in [thresholds.py](../checks/thresholds.py).

The third command runs the [one-zero catalogue](../single.html) directly from a local file. It compares all embedded row IDs against the CSV, reconstructs all 320,072 ordinary and B determinants in the browser, and compares every profile total and arrival count. It also checks the width-five jump, the pause at width six, the last arrival at width eight, inputs through offset 128, invalid filters and ten viewport sizes. See the [test](../checks/test_single.cjs) and [offline transcript](../evidence/single-browser.json).

The fourth command [checks the classification reader](../checks/test_few.cjs) offline. It compares the formula table through width 64 in JavaScript and Python, then unpacks every advertised offset-zero witness for all profiles through width eight. Counts, unique records and signed determinant digests must agree with the separate slot generator. It also checks the 26 short solutions and 162 reconstructions of the missing indices on the long pieces through width 32. The test exercises three matrices, invalid inputs, thirteen viewport sizes, a mock clipboard and a 32-row case at offset 64 where the group count is $9^{23}$. See the [saved browser results](../evidence/few-browser.json). Browser version numbers can vary. The fifth command [checks the fourth reader](../checks/test_fixed.cjs) on a local file with networking disabled. It compares all 2,055 profiles through eight rows, runs 5,013 direct B determinant checks, and verifies the counts through width 128. The [browser transcript](../evidence/fixed-browser.json) also records the viewport widths and any requests or errors.

The [sixth command](../checks/test_path.cjs) checks the fifth reader on five viewport widths. It runs 33,098 initial sets through width nine, tests 5,523 maps, evaluates 4,920 one-light examples, and compares all 1,067 histogram rows with the stored data. The script independently checks 2,305 indices by direct maximal minors. It exercises the integer solver on 37,009 inputs, including all normalized grids through diameter nine and deterministic samples through diameter 24. The [offline run](../evidence/path-browser.json) reports the maximum length of the returned coefficients, including minus signs, on this sample. No general size bound is claimed. The reader accepts widths through 18, offsets through 24 and interpolation diameters and degrees through 24. These limits apply to the interface.

The [seventh command](../checks/test_shift.cjs) runs the first-arrivals reader through 17,838 sets in 77 profiles and offset choices. It compares the six saved arrivals, reconstructs three mirror ranks and a width-41 example by raw determinants, checks 1,569 constructed keys, and reads all 528 rows back from the displayed tables. The [transcript](../evidence/shift-browser.json) records seven viewport widths and a test rank beyond the exact range of a JavaScript Number.

The [eighth command](../checks/test_golden.cjs) compares all 305 heights, seven saved examples and every ordinal at the smallest supported height. It checks 332,810 ordered pairs over both signs, all eight cutoff rows, 41 tilt values and ten screen widths. The [transcript](../evidence/golden-browser.json) records network requests and console errors.

The [ninth command](../checks/test_marked.cjs) checks 1,901 slider settings, 3,802 exact endpoint trials, 11,406 maximum-to-twos ratios, 24,276 ordered pairs and 4,873 nonempty targets across six lengths, including the shared-cut tie. It checks ten viewport widths without network access. See [the transcript](../evidence/marked-browser.json).

All seventeen HTML pages run locally without installing software or starting a server.

The [tenth command](../checks/test_ends.cjs) tests the ninth reader against all 20 saved rows. An independent length search using the unshifted masses checks 1,377 cutoffs, including inputs longer than 100 digits. The test checks 144 weight brackets, 100 exact odd ties and 13 viewport widths, including inputs outside the classification window. See [the transcript](../evidence/ends-browser.json).

The [eleventh command](../checks/test_switches.cjs) uses recursive first-tile choices to reconstruct every ordered pair at lengths 2 through 8. It checks all 17 rows, both sides of the ten crossings, 8,400 rational weights and 2,501 scaled inputs. It verifies all 62 sufficient lengths in the reader and checks that their immediate predecessors fail at least one of the same sufficient tests. See [the transcript](../evidence/switches-browser.json) for the 16 viewport widths.

The [twelfth command](../checks/test_motion.cjs) checks the eleventh reader by evaluating a centered polynomial independently of the product used on the page. It checks 326 root enclosures, 4,812 test weights, 124 sufficient bounds, eight rejected inputs, 17 viewport widths and all ten links. See [the transcript](../evidence/motion-browser.json).

The [thirteenth command](../checks/test_quartet.cjs) tests the twelfth reader at 20 viewport sizes. It verifies 18 switch enclosures, 2,412 rational weights, 768 switch searches, the two-gap tie, 12 rejected inputs and all ten links. See [the transcript](../evidence/quartet-browser.json).

The [fourteenth command](../checks/test_gaps.cjs) checks the thirteenth reader offline at 23 viewport widths. It compares 4,096 lengths, 24 certificate rows and 474 switch intervals, verifies all ten links and rejects 18 invalid entries. See [the transcript](../evidence/gaps-browser.json).

The [fifteenth command](../checks/test_frequency.cjs) checks the fourteenth reader offline at 25 viewport widths and six lengths per width. It verifies 4,096 lengths and 1,024 ranks by counting the original arithmetic progressions, compares 24 rows and 17 thresholds, checks eleven links and rejects 23 invalid entries. See [the transcript](../evidence/frequency-browser.json).

The [sixteenth command](../checks/test_cubic.cjs) exercises the fifteenth reader at 29 widths and six layouts per width. It checks 4,096 inverse queries, 262 brackets and 1,001 slider positions, compares 24 lengths and 22 sample intervals, checks twelve links and rejects 32 invalid entries. See [the transcript](../evidence/cubic-browser.json).

The [seventeenth command](../checks/test_grid.cjs) exercises the sixteenth reader at 32 widths and eight layouts per width. It verifies 4,096 inverse queries, 261 brackets, all 27 residues, 32,768 mesh decisions, 24 lengths, 24 sample intervals, 23 ordinals, twelve local links and rejection of 32 invalid entries. See [the transcript](../evidence/grid-browser.json).

The [eighteenth command](../checks/test_predict.cjs) exercises the seventeenth reader at 32 widths with eight layouts per width. It checks 25 lengths, both tie policies for 22 shifts, 60 rational cuts, 61 period conflicts, 2,048 roots, 2,048 signed floor sums, 533 threshold differences, 1,024 signed histogram differences, ten local links and rejection of 32 invalid entries. See [the transcript](../evidence/predict-browser.json).

## Scope and integrity

The companion project source corresponds to commit `05d672a8b849de4af0d914f521171c67adabe23b`. The new library, auxiliary drivers and paper are supplied here for local review. The [existing code license](../lean/LICENSE) retains the original attribution. Each anonymous PDF includes the AI assistance disclosure on its last page. No claim of historical priority or external peer review is made.

[SHA256SUMS.txt](../SHA256SUMS.txt) lists the distributed files except itself. Run `python -B checks/integrity.py` in the package root, or `sha256sum -c SHA256SUMS.txt` with a compatible utility. This checks the listed files for changes. It does not authenticate the publisher or check for extra files. Local rebuilds should go into separate output directories.
