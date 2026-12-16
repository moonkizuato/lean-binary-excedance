import SequenceProofs
import Sharp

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

#check Mirror.dual_twice
#print axioms Mirror.dual_twice

#check Mirror.a379817_splice
#print axioms Mirror.a379817_splice

#check Mirror.splice_comm
#print axioms Mirror.splice_comm

#check Mirror.a379817_projective
#print axioms Mirror.a379817_projective

#check Mirror.splice_squares
#print axioms Mirror.splice_squares

#check Mirror.weighted_bound
#print axioms Mirror.weighted_bound

#check Mirror.splice_strict
#print axioms Mirror.splice_strict

#check Mirror.splice_eq_iff
#print axioms Mirror.splice_eq_iff

#check Mirror.a379817_column_sum
#print axioms Mirror.a379817_column_sum

#check Tags.mass_closed
#print axioms Tags.mass_closed

#check Tags.a329369_a379817_factor
#print axioms Tags.a329369_a379817_factor

#check Tags.cutValue_spec
#print axioms Tags.cutValue_spec

#check Tags.unit_attained
#print axioms Tags.unit_attained

#check Tags.cut_gcd
#print axioms Tags.cut_gcd

#check Tags.tagged_block_sum
#print axioms Tags.tagged_block_sum

#check Tags.c_initial
#print axioms Tags.c_initial

#check Tags.tagged_log_concave
#print axioms Tags.tagged_log_concave

#check Tags.c_strict_iff
#print axioms Tags.c_strict_iff

#check Tags.gap_le_peak
#print axioms Tags.gap_le_peak

#check Tags.maxima_iff
#print axioms Tags.maxima_iff

#check Tags.increment_zero
#print axioms Tags.increment_zero

#check Tags.increment_one
#print axioms Tags.increment_one

#check Tags.lift_tie
#print axioms Tags.lift_tie

#check Tags.two_ones_peaks
#print axioms Tags.two_ones_peaks

#check Tags.three_ones_peaks
#print axioms Tags.three_ones_peaks

#check Kurkov.a380971_definitions
#print axioms Kurkov.a380971_definitions

#check Kurkov.polynomial_coeff
#print axioms Kurkov.polynomial_coeff

#check Kurkov.shifted_V
#print axioms Kurkov.shifted_V

#check Kurkov.shifted_count
#print axioms Kurkov.shifted_count

#check Kurkov.a380944_all_ones
#print axioms Kurkov.a380944_all_ones

#check Kurkov.first_source
#print axioms Kurkov.first_source

#check Kurkov.first_underestimate
#print axioms Kurkov.first_underestimate

#check Kurkov.a380179_diagonal
#print axioms Kurkov.a380179_diagonal

#check Kurkov.a380179_next
#print axioms Kurkov.a380179_next

#check Kurkov.a380179_signed
#print axioms Kurkov.a380179_signed

#check Kurkov.second_source
#print axioms Kurkov.second_source

#check Kurkov.second_strict
#print axioms Kurkov.second_strict

#check Kurkov.printed_failures
#print axioms Kurkov.printed_failures

#check Kurkov.first_witness
#print axioms Kurkov.first_witness

#check Kurkov.second_witness
#print axioms Kurkov.second_witness

#check Mirror.gap_factorial
#print axioms Mirror.gap_factorial

#check Mirror.gap_two_iff
#print axioms Mirror.gap_two_iff

#check RowShape.row_pos_iff
#print axioms RowShape.row_pos_iff

#check RowShape.a379817_log_concave
#print axioms RowShape.a379817_log_concave

#check SignedGap.model_exists
#print axioms SignedGap.model_exists

#check SignedGap.original_signed
#print axioms SignedGap.original_signed

#check SignedGap.no_truncation
#print axioms SignedGap.no_truncation

#check SignedGap.simplified_signed
#print axioms SignedGap.simplified_signed

#check SignedBoundary.model
#print axioms SignedBoundary.model

#check SignedBoundary.diagonal_iff
#print axioms SignedBoundary.diagonal_iff

#check SignedBoundary.triangle_iff
#print axioms SignedBoundary.triangle_iff

/-! Sharp Gram determinants and weighted reconstruction. -/

#check Sharp.factorial_tail
#print axioms Sharp.factorial_tail

#check Sharp.least_positive
#print axioms Sharp.least_positive

#check Sharp.family_weight
#print axioms Sharp.family_weight

#check Sharp.family_value
#print axioms Sharp.family_value

#check Sharp.G_nonneg
#print axioms Sharp.G_nonneg

#check Sharp.G_zero
#print axioms Sharp.G_zero

#check Sharp.G_divisible
#print axioms Sharp.G_divisible

#check Sharp.equality_edge
#print axioms Sharp.equality_edge

#check Sharp.equality_above
#print axioms Sharp.equality_above

#check Sharp.pair_lower
#print axioms Sharp.pair_lower

#check Sharp.pair_count
#print axioms Sharp.pair_count

#check Sharp.pair_equality
#print axioms Sharp.pair_equality

#check Sharp.smith_form
#print axioms Sharp.smith_form

#check Sharp.Weighted.projective
#print axioms Sharp.Weighted.projective

#check Sharp.Weighted.probes
#print axioms Sharp.Weighted.probes

#check Sharp.Weighted.q_probes
#print axioms Sharp.Weighted.q_probes

#check Sharp.Weighted.count_probes
#print axioms Sharp.Weighted.count_probes

#check Sharp.splitting
#print axioms Sharp.splitting

#check Sharp.envelope
#print axioms Sharp.envelope

#check Sharp.cost_lt
#print axioms Sharp.cost_lt

#check Sharp.binet
#print axioms Sharp.binet

#check Sharp.pivot_exists
#print axioms Sharp.pivot_exists

#check Sharp.Pivot.tail_relation
#print axioms Sharp.Pivot.tail_relation

#check Sharp.Pivot.lower
#print axioms Sharp.Pivot.lower

#check Sharp.exceptional
#print axioms Sharp.exceptional

#check Sharp.sharp_bound
#print axioms Sharp.sharp_bound

#check Sharp.optimal_last
#print axioms Sharp.optimal_last

#check Sharp.one_high
#print axioms Sharp.one_high
