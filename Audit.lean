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

#check Tours.all_orders
#print axioms Tours.all_orders

#check Tours.legal_visits
#print axioms Tours.legal_visits

#check Tours.a329369_rook
#print axioms Tours.a329369_rook

#check Compressed.compressed_sum
#print axioms Compressed.compressed_sum

#check Compressed.a329369_conjecture1
#print axioms Compressed.a329369_conjecture1

#check Eulerian.a329369_conjecture7
#print axioms Eulerian.a329369_conjecture7

#check RowPoly.a373183_conjecture1
#print axioms RowPoly.a373183_conjecture1

#check RowPoly.a373183_conjecture2
#print axioms RowPoly.a373183_conjecture2

#check RowPoly.a329369_formula6_counterexample
#print axioms RowPoly.a329369_formula6_counterexample

#check Blocks.W_rules
#print axioms Blocks.W_rules

#check Blocks.W_unique
#print axioms Blocks.W_unique

#check Blocks.L_last
#print axioms Blocks.L_last

#check Blocks.block_expansion
#print axioms Blocks.block_expansion

#check Blocks.decompose
#print axioms Blocks.decompose

#check Blocks.recover
#print axioms Blocks.recover

#check Blocks.R_rules
#print axioms Blocks.R_rules

#check Blocks.a373183_conjecture3
#print axioms Blocks.a373183_conjecture3

#check Blocks.a329369_conjecture8
#print axioms Blocks.a329369_conjecture8

#check RisingRows.a358612_rules
#print axioms RisingRows.a358612_rules

#check RisingRows.a358612_unique
#print axioms RisingRows.a358612_unique

#check RisingRows.numerator
#print axioms RisingRows.numerator

#check RisingRows.even
#print axioms RisingRows.even

#check RisingRows.a358612_edge
#print axioms RisingRows.a358612_edge

#check RisingRows.a358612_ones
#print axioms RisingRows.a358612_ones

#check RisingRows.a358612_trailing
#print axioms RisingRows.a358612_trailing

#check RisingRows.shifted_row
#print axioms RisingRows.shifted_row

#check RisingRows.a329369_conjecture4
#print axioms RisingRows.a329369_conjecture4

#check RisingRows.a329369_conjecture5
#print axioms RisingRows.a329369_conjecture5

#check RisingRows.a373183_conjecture7
#print axioms RisingRows.a373183_conjecture7

#check RisingRows.a373183_conjecture8
#print axioms RisingRows.a373183_conjecture8

#check Tags.b_rules
#print axioms Tags.b_rules

#check Tags.b_unique
#print axioms Tags.b_unique

#check Tags.c_empty
#print axioms Tags.c_empty

#check Tags.c_integer
#print axioms Tags.c_integer

#check Tags.pref_pos
#print axioms Tags.pref_pos

#check Tags.c_vanish
#print axioms Tags.c_vanish

#check Tags.b_expansion
#print axioms Tags.b_expansion

#check Tags.a329369_conjecture10
#print axioms Tags.a329369_conjecture10

#check Blocks.diagonal_iff_single
#print axioms Blocks.diagonal_iff_single

#check Blocks.block_iff_diagonal
#print axioms Blocks.block_iff_diagonal

#check RisingRows.missing_transition
#print axioms RisingRows.missing_transition

#check RisingRows.simplify_singleGapCoeff
#print axioms RisingRows.simplify_singleGapCoeff

#check RisingRows.shorter_evaluation
#print axioms RisingRows.shorter_evaluation

#check MO434911.model
#print axioms MO434911.model

#check MO434911.count_unique
#print axioms MO434911.count_unique

#check MO434911.original
#print axioms MO434911.original

#check MO434911.simplified
#print axioms MO434911.simplified
