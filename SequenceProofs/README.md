# Lean modules

The project entry point is [SequenceProofs.lean](../SequenceProofs.lean). To inspect the statements and axiom dependencies, use [Audit.lean](../Audit.lean). The [Chinese index](../README.md) follows the OEIS numbering and the [English notes](../PROOFS.md) follow the proofs.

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
