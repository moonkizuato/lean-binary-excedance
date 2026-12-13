import SequenceProofs

/-!
Run `lake env lean Audit.lean` after the build.
Each check prints the actual type from the compiled project.
-/

open SequenceProofs

#check a284005_binomial_transform
#print axioms a284005_binomial_transform

#check a329369_inverse_transform
#print axioms a329369_inverse_transform

#check width_independent
#print axioms width_independent

#check a357990_first_column
#print axioms a357990_first_column

#check a357990_eq_exactPoly
#print axioms a357990_eq_exactPoly

#check a329369_zero_bit_recurrence
#print axioms a329369_zero_bit_recurrence

#check a329369_aux
#print axioms a329369_aux

#check a329369_stirling
#print axioms a329369_stirling

#check a379817_unique_coefficients
#print axioms a379817_unique_coefficients

#check a379817_denominator
#print axioms a379817_denominator

#check denominator_ne_zero
#print axioms denominator_ne_zero

#check a379817_stirling_rows
#print axioms a379817_stirling_rows

#check a379817_reversed
#print axioms a379817_reversed

#check a379817_edges
#print axioms a379817_edges

#check aux_rules
#print axioms aux_rules

#check aux_firstRow
#print axioms aux_firstRow

#check diagonal_iff_firstRow
#print axioms diagonal_iff_firstRow

#check triangle_iff_firstRow
#print axioms triangle_iff_firstRow

#check restricted_rules_insufficient
#print axioms restricted_rules_insufficient

#check RowPoly.T_reversed
#print axioms RowPoly.T_reversed

#check RowPoly.d_first
#print axioms RowPoly.d_first

#check RowPoly.U_coeff
#print axioms RowPoly.U_coeff

#check RowPoly.not_formula5
#print axioms RowPoly.not_formula5

#check RowPoly.four_ne_two
#print axioms RowPoly.four_ne_two

#check RowPoly.empty_prefix_counterexamples
#print axioms RowPoly.empty_prefix_counterexamples

#check RowPoly.carry_counterexamples
#print axioms RowPoly.carry_counterexamples

#check RowPoly.a373183_corrected5
#print axioms RowPoly.a373183_corrected5

#check RowPoly.a373183_iff_of_fits
#print axioms RowPoly.a373183_iff_of_fits

#check RowPoly.a373183_conjecture9
#print axioms RowPoly.a373183_conjecture9
