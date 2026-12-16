# Lean modules

The entry points are [SequenceProofs.lean](../SequenceProofs.lean) and [Sharp.lean](../Sharp.lean). To inspect the statements and axiom dependencies, use [Audit.lean](../Audit.lean). The [English overview](../README_EN.md) gives the main results and reproduction commands. The [Chinese index](../README.md) follows the OEIS numbering and the [English notes](../PROOFS.md) follow the proofs.

The audit prints 155 selected public statements across both libraries. File-local helper theorems marked `private` are included in the compiled audit and the six-checker replay. The [pairing argument](../PROOFS.md#11-pairing-binary-words) and [A380971 corrections](../PROOFS.md#12-two-corrections-to-a380971) are available in English.

## Recommended paths

| Result | Read in this order |
|---|---|
| MathOverflow 434911 | [Problem and worked example](../MO434911.md) → [one missing bit](OneHole.lean) → [simpler coefficient](SingleGapFormula.lean) → [original recurrence](MO434911.lean) |
| Binary transforms | [Binary words](Binary.lean) → [Boolean inversion](Inversion.lean) → [permutation model](Permutations.lean) → [Lucas transform](Transform.lean) → [compressed sum](Compressed.lean) |
| Rook visits and Eulerian numbers | [Visit-order bijection](VisitOrder.lean) → [legal tours](RookTours.lean) and [zero bits](ZeroBits.lean) → [Eulerian recurrence](Eulerian.lean) |
| A379817 | [Trailing digits](Suffix.lean) → [triangle](Triangle.lean) → [falling factorials](FactorialBasis.lean) → [signed transform](Stirling.lean) → [interpolation](Interpolation.lean) → [normalization](A379817.lean) → [missing first row](Boundary.lean) |
| A373183 | [Polynomial kernel](RowPolynomial.lean) → [Pascal rule](A373183.lean) → [word action](WordAction.lean) → [reversed rows](Reversed.lean) → [edge](Edges.lean) |
| Padding correction | [Difference table](Difference.lean) → [concatenation](Concatenation.lean) → [two counterexample families](Correction.lean) → [classification](Classification.lean) → [related formulas](BitRecurrence.lean) |
| Two block sums | [Level recurrence](LevelTriangle.lean) and [power differences](PowerDifferences.lean) → [common expansion](BlockExpansion.lean) → [trailing blocks](TrailingBlocks.lean), [run lengths](RunLengths.lean), [leading blocks](LeadingBlocks.lean) and [boundary equivalence](LevelBoundary.lean) |
| A358612 | [Division-free rows](ExtendedStirling.lean) → [basis expansion](RisingExpansion.lean) → [coefficient formulas](StirlingCoefficients.lean) and [Stirling updates](WalkKernel.lean) |
| A329369 (10) | [Prefix paths](PrefixFlow.lean) → [first departure](SeedSplit.lean) → [prefix product](PrefixProduct.lean) → [ordered coefficients](TagCoefficients.lean) → [polynomial rows](TaggedRows.lean) → [exact support](TaggedAux.lean) |

## Further results

See [binary concatenation and polynomial coefficients](../MIRROR.md), [the two A380971 corrections](../A380971.md) and [the prior-work comparison](../PRIOR_WORK.md).

| Result | Read in this order |
|---|---|
| Weighted inner product and uniqueness | [Bit reversal with complement](MirrorWords.lean) → [adjoints](AdjointRows.lean) → [recovering the original row index](RowRecovery.lean) |
| Sharp Gram determinants | [Problem and proof](../SHARP.md) → [lower bound](../Sharp/Minimum.lean) → [equality](../Sharp/Equality.lean) → [attainment](../Sharp/Attainment.lean) |
| Two-word determinant | [Sum of squares and strictness](SpliceGap.lean) → [factorial bound and minimum cases](GapMinimum.lean) |
| A379817 | [Positive support and weighted log-concavity](RowShape.lean) · [sums over binary words](DyadicSum.lean) → [column sums](ColumnTotals.lean) |
| A329369 (10) | [Single coefficient](TagFactor.lean) → [greatest common divisor](PrefixDivisor.lean) → [block sum](ColumnTotals.lean) |
| Nonzero coefficients | [Prefix products](PrefixShape.lean) → [log-concavity with equality cases](TagShape.lean) → [maxima](TagPeaks.lean) → [two infinite families of ties](TagTies.lean) |
| A380971 definitions | [Arrays](A380971Rows.lean) → [polynomial existence and uniqueness](SourcePolynomials.lean) → [statements for all models](A380971.lean) |
| First formula | [Signed coordinates](SignedCoordinates.lean) → [shifted rows](ShiftedTriangle.lean) → [exact range](FirstRange.lean) · [reference value for A380944](ReferenceStirling.lean) |
| Second formula | [Sums by weight](WeightBlocks.lean) → [cutoff comparison](CutoffComparison.lean) · [A380179 double sum](A380179.lean) → [recurrence](TriangleRecurrence.lean) → [exact range](SecondRange.lean) |
| Signed arithmetic | [Integer row factors](SignedBoundary.lean) · [negative columns in MO 434911](SignedGap.lean) |
