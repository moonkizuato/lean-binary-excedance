module

public import SequenceProofs.A380971
public import SequenceProofs.Boundary
public import SequenceProofs.Classification
public import SequenceProofs.ColumnTotals
public import SequenceProofs.Compressed
public import SequenceProofs.Eulerian
public import SequenceProofs.GapMinimum
public import SequenceProofs.LevelBoundary
public import SequenceProofs.MO434911
public import SequenceProofs.RookTours
public import SequenceProofs.RowShape
public import SequenceProofs.SignedBoundary
public import SequenceProofs.SignedGap
public import SequenceProofs.StirlingCoefficients
public import SequenceProofs.TagTies
public import SequenceProofs.TaggedAux
public import SequenceProofs.TrailingBlocks

/-!
# Binary words and excedance sets

Start with SequenceProofs.Permutations for the combinatorial model.
The two digit actions connect it to the exact permutation counts,
the normalized triangle, and the row polynomials of A373183.
A common finite-difference expansion treats the two block sums.
The weighted pairing connects interpolation and marked coefficients.
The A380971 module gives exact ranges and repairs of both printed sums.
See Audit.lean for the statements and axiom reports.
-/
