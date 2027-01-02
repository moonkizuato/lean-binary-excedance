import WordBases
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

/- Additional word-family results. -/
#check WordBases.det_block
#print axioms WordBases.det_block
#check WordBases.unit_iff_blocks
#print axioms WordBases.unit_iff_blocks
#check WordBases.one_iff
#print axioms WordBases.one_iff
#check WordBases.two_iff
#print axioms WordBases.two_iff
#check WordBases.three_iff
#print axioms WordBases.three_iff
#check WordBases.catalogue_size
#print axioms WordBases.catalogue_size
#check WordBases.minimum_three
#print axioms WordBases.minimum_three
#check WordBases.minimum_four
#print axioms WordBases.minimum_four
#check WordBases.examples4_unit
#print axioms WordBases.examples4_unit
#check WordBases.examples4_count
#print axioms WordBases.examples4_count
#check WordBases.five_det
#print axioms WordBases.five_det
#check WordBases.five_unit
#print axioms WordBases.five_unit
#check WordBases.infinite_bases
#print axioms WordBases.infinite_bases
#check WordBases.infinite_edge
#print axioms WordBases.infinite_edge
#check WordBases.infinite_high
#print axioms WordBases.infinite_high
#check WordBases.join_det
#print axioms WordBases.join_det
#check WordBases.join_unit
#print axioms WordBases.join_unit
#check WordBases.join_injective
#print axioms WordBases.join_injective
#check WordBases.array_unit
#print axioms WordBases.array_unit
#check WordBases.array_injective
#print axioms WordBases.array_injective
#check WordBases.raise_det
#print axioms WordBases.raise_det
#check WordBases.raise_unit
#print axioms WordBases.raise_unit
#check WordBases.stretch_det
#print axioms WordBases.stretch_det
#check WordBases.stretch_rigidity
#print axioms WordBases.stretch_rigidity
#check WordBases.equalFive_det
#print axioms WordBases.equalFive_det
#check WordBases.equalTower_inj
#print axioms WordBases.equalTower_inj
#check WordBases.uniform_infinite
#print axioms WordBases.uniform_infinite
#check WordBases.level3_count
#print axioms WordBases.level3_count
#check WordBases.level3_iff
#print axioms WordBases.level3_iff
#check WordBases.level4_count
#print axioms WordBases.level4_count
#check WordBases.level4_basis
#print axioms WordBases.level4_basis
#check WordBases.uniform_minimizers
#print axioms WordBases.uniform_minimizers
#check WordBases.volume_eq
#print axioms WordBases.volume_eq
#check WordBases.Large.geometric
#print axioms WordBases.Large.geometric
#check WordBases.Large.table_complete
#print axioms WordBases.Large.table_complete
#check WordBases.Large.long_rejected
#print axioms WordBases.Large.long_rejected
#check WordBases.Large.next_stage
#print axioms WordBases.Large.next_stage
#check WordBases.Large.finish_census
#print axioms WordBases.Large.finish_census
#check WordBases.Large.ordered_words
#print axioms WordBases.Large.ordered_words
#check WordBases.level4Sets_card
#print axioms WordBases.level4Sets_card
#check WordBases.level4Sets_subset
#print axioms WordBases.level4Sets_subset
#check WordBases.level4_exact
#print axioms WordBases.level4_exact
#check WordBases.uniform_four
#print axioms WordBases.uniform_four
#check WordBases.uniform_one
#print axioms WordBases.uniform_one
#check WordBases.uniform_two
#print axioms WordBases.uniform_two
#check WordBases.all_three
#print axioms WordBases.all_three
#check WordBases.uniform_three
#print axioms WordBases.uniform_three
#check WordBases.uniform_counts
#print axioms WordBases.uniform_counts
#check WordBases.reaches_last
#print axioms WordBases.reaches_last
#check WordBases.equal_weights_iff
#print axioms WordBases.equal_weights_iff
#check WordBases.uniform_gram
#print axioms WordBases.uniform_gram

#check WordBases.Moments.window
#print axioms WordBases.Moments.window
#check WordBases.Moments.unbounded
#print axioms WordBases.Moments.unbounded
#check WordBases.Prefix.weight
#print axioms WordBases.Prefix.weight
#check WordBases.Prefix.positive
#print axioms WordBases.Prefix.positive
#check WordBases.Prefix.free_all
#print axioms WordBases.Prefix.free_all
#check WordBases.Prefix.window_iff
#print axioms WordBases.Prefix.window_iff
#check WordBases.Prefix.infinite_iff
#print axioms WordBases.Prefix.infinite_iff
#check WordBases.Prefix.window_sharp
#print axioms WordBases.Prefix.window_sharp
#check WordBases.six_det
#print axioms WordBases.six_det
#check WordBases.six_iff
#print axioms WordBases.six_iff
#check WordBases.six_injective
#print axioms WordBases.six_injective
#check WordBases.mem_prefixes
#print axioms WordBases.mem_prefixes
#check WordBases.count_two
#print axioms WordBases.count_two
#check WordBases.six_count
#print axioms WordBases.six_count
#check WordBases.mem_bounded
#print axioms WordBases.mem_bounded
#check WordBases.lower_six
#print axioms WordBases.lower_six
#check WordBases.lower_five
#print axioms WordBases.lower_five
#check WordBases.bounded_pos
#print axioms WordBases.bounded_pos
#check WordBases.bounded_product
#print axioms WordBases.bounded_product
#check WordBases.growth
#print axioms WordBases.growth

#check WordBases.Tail.last_pos
#print axioms WordBases.Tail.last_pos
#check WordBases.Tail.last_odd
#print axioms WordBases.Tail.last_odd
#check WordBases.Tail.last_even
#print axioms WordBases.Tail.last_even
#check WordBases.Tail.delta_odd
#print axioms WordBases.Tail.delta_odd
#check WordBases.Tail.delta_even
#print axioms WordBases.Tail.delta_even
#check WordBases.Tail.pure_spec
#print axioms WordBases.Tail.pure_spec
#check WordBases.Tail.bent_spec
#print axioms WordBases.Tail.bent_spec
#check WordBases.Tail.last_one_iff
#print axioms WordBases.Tail.last_one_iff
#check WordBases.Tail.pure_bent
#print axioms WordBases.Tail.pure_bent
#check WordBases.Tail.minor_iff
#print axioms WordBases.Tail.minor_iff
#check WordBases.Tiles.append_det
#print axioms WordBases.Tiles.append_det
#check WordBases.Tiles.append_unit
#print axioms WordBases.Tiles.append_unit
#check WordBases.Tiles.one_iff
#print axioms WordBases.Tiles.one_iff
#check WordBases.Tiles.two_iff
#print axioms WordBases.Tiles.two_iff
#check WordBases.Tiles.one_codes
#print axioms WordBases.Tiles.one_codes
#check WordBases.Tiles.two_codes
#print axioms WordBases.Tiles.two_codes
#check WordBases.Tiles.tiled_bound
#print axioms WordBases.Tiles.tiled_bound
#check WordBases.Tiles.unique
#print axioms WordBases.Tiles.unique
#check WordBases.Tiles.profile
#print axioms WordBases.Tiles.profile
#check WordBases.Tiles.mem_lists
#print axioms WordBases.Tiles.mem_lists
#check WordBases.Tiles.lists_card
#print axioms WordBases.Tiles.lists_card
#check WordBases.Tiles.count
#print axioms WordBases.Tiles.count

#check WordBases.first_ones
#print axioms WordBases.first_ones
#check WordBases.prepend_zero
#print axioms WordBases.prepend_zero
#check WordBases.prepend_succ
#print axioms WordBases.prepend_succ
#check WordBases.prepend_det
#print axioms WordBases.prepend_det
#check WordBases.raise_head
#print axioms WordBases.raise_head
#check WordBases.raise_succ
#print axioms WordBases.raise_succ
#check WordBases.raise_same
#print axioms WordBases.raise_same
#check WordBases.raise_odd
#print axioms WordBases.raise_odd
#check WordBases.raise_injective
#print axioms WordBases.raise_injective
#check WordBases.Runs.trail_even
#print axioms WordBases.Runs.trail_even
#check WordBases.Runs.trail_odd
#print axioms WordBases.Runs.trail_odd
#check WordBases.Runs.trail_at
#print axioms WordBases.Runs.trail_at
#check WordBases.Runs.unpack
#print axioms WordBases.Runs.unpack
#check WordBases.Runs.trail_le
#print axioms WordBases.Runs.trail_le
#check WordBases.Runs.first_iff
#print axioms WordBases.Runs.first_iff
#check WordBases.Runs.lay_weight
#print axioms WordBases.Runs.lay_weight
#check WordBases.Runs.lay_det
#print axioms WordBases.Runs.lay_det
#check WordBases.Runs.lay_iff
#print axioms WordBases.Runs.lay_iff
#check WordBases.Runs.realize_weight
#print axioms WordBases.Runs.realize_weight
#check WordBases.Runs.realize_trail
#print axioms WordBases.Runs.realize_trail
#check WordBases.Runs.realize_unit
#print axioms WordBases.Runs.realize_unit
#check WordBases.Runs.realize_injective
#print axioms WordBases.Runs.realize_injective
#check WordBases.Runs.normal_form
#print axioms WordBases.Runs.normal_form
#check WordBases.Runs.distinct_eq_range
#print axioms WordBases.Runs.distinct_eq_range
#check WordBases.Runs.choices_card
#print axioms WordBases.Runs.choices_card
#check WordBases.Runs.distinct_count
#print axioms WordBases.Runs.distinct_count
#check WordBases.Runs.profile_unique
#print axioms WordBases.Runs.profile_unique
#check WordBases.Runs.profile_iff
#print axioms WordBases.Runs.profile_iff

#check WordBases.Tiles.isolated_of_rigid
#print axioms WordBases.Tiles.isolated_of_rigid
#check WordBases.Tiles.drop_first
#print axioms WordBases.Tiles.drop_first
#check WordBases.Tiles.last_cut
#print axioms WordBases.Tiles.last_cut
#check WordBases.Tiles.sorted
#print axioms WordBases.Tiles.sorted
#check WordBases.Tiles.rigid_iff
#print axioms WordBases.Tiles.rigid_iff
#check WordBases.Tiles.isolated_iff
#print axioms WordBases.Tiles.isolated_iff
#check WordBases.Tiles.singletons_eq
#print axioms WordBases.Tiles.singletons_eq
#check WordBases.Tiles.rigid_count
#print axioms WordBases.Tiles.rigid_count
#check WordBases.Profiles.actual_eq
#print axioms WordBases.Profiles.actual_eq
#check WordBases.Profiles.count
#print axioms WordBases.Profiles.count
#check WordBases.Profiles.closed_count
#print axioms WordBases.Profiles.closed_count
#check WordBases.Profiles.unique_count
#print axioms WordBases.Profiles.unique_count
#check WordBases.Profiles.multiple_count
#print axioms WordBases.Profiles.multiple_count
#check WordBases.Profiles.realize_length
#print axioms WordBases.Profiles.realize_length
#check WordBases.Profiles.second
#print axioms WordBases.Profiles.second
#check WordBases.Profiles.cutoff_iff
#print axioms WordBases.Profiles.cutoff_iff
#check WordBases.Profiles.sharp
#print axioms WordBases.Profiles.sharp

#check WordBases.Multiplicity.extra_mono
#print axioms WordBases.Multiplicity.extra_mono
#check WordBases.Multiplicity.many.lower
#print axioms WordBases.Multiplicity.many.lower
#check WordBases.Multiplicity.many.total
#print axioms WordBases.Multiplicity.many.total
#check WordBases.Multiplicity.singleton_iff
#print axioms WordBases.Multiplicity.singleton_iff
#check WordBases.Multiplicity.first
#print axioms WordBases.Multiplicity.first
#check WordBases.Multiplicity.pad
#print axioms WordBases.Multiplicity.pad
#check WordBases.Multiplicity.six_start
#print axioms WordBases.Multiplicity.six_start
#check WordBases.Multiplicity.seven_start
#print axioms WordBases.Multiplicity.seven_start
#check WordBases.Multiplicity.seven_four
#print axioms WordBases.Multiplicity.seven_four
#check WordBases.Multiplicity.six_exact
#print axioms WordBases.Multiplicity.six_exact
#check WordBases.Multiplicity.sharp
#print axioms WordBases.Multiplicity.sharp
#check WordBases.Multiplicity.append_codes
#print axioms WordBases.Multiplicity.append_codes
#check WordBases.Multiplicity.extend_count
#print axioms WordBases.Multiplicity.extend_count
#check WordBases.Multiplicity.many.extend_tail
#print axioms WordBases.Multiplicity.many.extend_tail
#check WordBases.Multiplicity.extend_allowed
#print axioms WordBases.Multiplicity.extend_allowed
#check WordBases.Multiplicity.SixShape.spec
#print axioms WordBases.Multiplicity.SixShape.spec
#check WordBases.Multiplicity.gap
#print axioms WordBases.Multiplicity.gap
#check WordBases.Multiplicity.six_iff
#print axioms WordBases.Multiplicity.six_iff
#check WordBases.Multiplicity.threshold
#print axioms WordBases.Multiplicity.threshold
#check WordBases.Multiplicity.SixShape.listed
#print axioms WordBases.Multiplicity.SixShape.listed
#check WordBases.Multiplicity.mem_lists
#print axioms WordBases.Multiplicity.mem_lists
#check WordBases.Multiplicity.lists_card
#print axioms WordBases.Multiplicity.lists_card
#check WordBases.Multiplicity.sixLists_eq
#print axioms WordBases.Multiplicity.sixLists_eq
#check WordBases.Multiplicity.six_count
#print axioms WordBases.Multiplicity.six_count
#check WordBases.Multiplicity.seven_count
#print axioms WordBases.Multiplicity.seven_count

#check WordBases.Multiplicity.many.product
#print axioms WordBases.Multiplicity.many.product
#check WordBases.Multiplicity.blocks
#print axioms WordBases.Multiplicity.blocks
#check WordBases.Multiplicity.blocks_bound
#print axioms WordBases.Multiplicity.blocks_bound
#check WordBases.Multiplicity.forty_two
#print axioms WordBases.Multiplicity.forty_two
#check WordBases.Multiplicity.twelve_example
#print axioms WordBases.Multiplicity.twelve_example

#check WordBases.Allotment.placement_count
#print axioms WordBases.Allotment.placement_count
#check WordBases.Allotment.stabilizer_count
#print axioms WordBases.Allotment.stabilizer_count
#check WordBases.Allotment.labeled_count
#print axioms WordBases.Allotment.labeled_count
#check WordBases.Allotment.aligned_count
#print axioms WordBases.Allotment.aligned_count
#check WordBases.Allotment.limited_finite
#print axioms WordBases.Allotment.limited_finite
#check WordBases.Allotment.bounded_aligned
#print axioms WordBases.Allotment.bounded_aligned
#check WordBases.Allotment.repeated_count
#print axioms WordBases.Allotment.repeated_count
#check WordBases.Allotment.repeated_lower
#print axioms WordBases.Allotment.repeated_lower
#check WordBases.Allotment.four_example
#print axioms WordBases.Allotment.four_example
#check WordBases.Allotment.six_example
#print axioms WordBases.Allotment.six_example

#check WordBases.Rays.unbounded_iff
#print axioms WordBases.Rays.unbounded_iff
#check WordBases.Rays.append
#print axioms WordBases.Rays.append
#check WordBases.Rays.restore
#print axioms WordBases.Rays.restore
#check WordBases.Rays.certified
#print axioms WordBases.Rays.certified
#check WordBases.Rays.terminal
#print axioms WordBases.Rays.terminal
#check WordBases.Rays.covers5
#print axioms WordBases.Rays.covers5
#check WordBases.Rays.covers6
#print axioms WordBases.Rays.covers6
#check WordBases.Rays.covers7
#print axioms WordBases.Rays.covers7
#check WordBases.Rays.covers8
#print axioms WordBases.Rays.covers8
#check WordBases.Rays.covers9
#print axioms WordBases.Rays.covers9
#check WordBases.Rays.covers10
#print axioms WordBases.Rays.covers10
#check WordBases.Rays.covers11
#print axioms WordBases.Rays.covers11
#check WordBases.Rays.classify1
#print axioms WordBases.Rays.classify1
#check WordBases.Rays.classify2
#print axioms WordBases.Rays.classify2
#check WordBases.Rays.classify3
#print axioms WordBases.Rays.classify3
#check WordBases.Rays.classify4
#print axioms WordBases.Rays.classify4
#check WordBases.Rays.classify5
#print axioms WordBases.Rays.classify5
#check WordBases.Rays.classify6
#print axioms WordBases.Rays.classify6
#check WordBases.Rays.classify7
#print axioms WordBases.Rays.classify7
#check WordBases.Rays.classify8
#print axioms WordBases.Rays.classify8
#check WordBases.Rays.classify9
#print axioms WordBases.Rays.classify9
#check WordBases.Rays.classify10
#print axioms WordBases.Rays.classify10
#check WordBases.Rays.classify11
#print axioms WordBases.Rays.classify11
#check WordBases.Rays.long
#print axioms WordBases.Rays.long

#check WordBases.Rays.addTail
#print axioms WordBases.Rays.addTail
#check WordBases.Rays.addRow
#print axioms WordBases.Rays.addRow
#check WordBases.Rays.interior
#print axioms WordBases.Rays.interior
#check WordBases.Rays.five
#print axioms WordBases.Rays.five
#check WordBases.Rays.weighted
#print axioms WordBases.Rays.weighted
#check WordBases.Rays.finite_bound
#print axioms WordBases.Rays.finite_bound
#check WordBases.Rays.exponential
#print axioms WordBases.Rays.exponential
#check WordBases.Rays.reciprocal
#print axioms WordBases.Rays.reciprocal
#check WordBases.Rays.density_one
#print axioms WordBases.Rays.density_one
#check WordBases.Rays.partition
#print axioms WordBases.Rays.partition
#check WordBases.Rays.typical
#print axioms WordBases.Rays.typical

#check WordBases.Window.state_one
#print axioms WordBases.Window.state_one
#check WordBases.Window.state_zero
#print axioms WordBases.Window.state_zero
#check WordBases.Window.gcdTest
#print axioms WordBases.Window.gcdTest
#check WordBases.Window.high_mem
#print axioms WordBases.Window.high_mem
#check WordBases.Window.pair_mem
#print axioms WordBases.Window.pair_mem
#check WordBases.Window.exclusion
#print axioms WordBases.Window.exclusion
#check WordBases.Window.minor_matrix
#print axioms WordBases.Window.minor_matrix
#check WordBases.Window.minor_append
#print axioms WordBases.Window.minor_append
#check WordBases.Window.no_slide
#print axioms WordBases.Window.no_slide
#check WordBases.Window.minor_stretch
#print axioms WordBases.Window.minor_stretch
#check WordBases.Window.finite_first_gap
#print axioms WordBases.Window.finite_first_gap
#check WordBases.Window.word_wt
#print axioms WordBases.Window.word_wt
#check WordBases.Window.word_exists
#print axioms WordBases.Window.word_exists
#check WordBases.Window.columns_eq
#print axioms WordBases.Window.columns_eq
#check WordBases.Window.compatible
#print axioms WordBases.Window.compatible
#check WordBases.Window.safe_test
#print axioms WordBases.Window.safe_test
#check WordBases.Window.descend_mem
#print axioms WordBases.Window.descend_mem
#check WordBases.Window.zero_prefix
#print axioms WordBases.Window.zero_prefix
#check WordBases.Window.preserve
#print axioms WordBases.Window.preserve
#check WordBases.Window.emptyBox
#print axioms WordBases.Window.emptyBox
#check WordBases.Window.firstBox
#print axioms WordBases.Window.firstBox
#check WordBases.Window.no_bad
#print axioms WordBases.Window.no_bad
#check WordBases.Window.strip_first
#print axioms WordBases.Window.strip_first
#check WordBases.Window.next_one
#print axioms WordBases.Window.next_one
#check WordBases.Window.oriented
#print axioms WordBases.Window.oriented
#check WordBases.Window.lift_minor
#print axioms WordBases.Window.lift_minor
#check WordBases.Window.strip_triple
#print axioms WordBases.Window.strip_triple
#check WordBases.Window.glue_eq
#print axioms WordBases.Window.glue_eq
#check WordBases.Window.decomposition
#print axioms WordBases.Window.decomposition
#check WordBases.Window.times_seven
#print axioms WordBases.Window.times_seven
#check WordBases.Window.forty_two_exact
#print axioms WordBases.Window.forty_two_exact
#check WordBases.Window.forty_nine_exact
#print axioms WordBases.Window.forty_nine_exact
#check WordBases.Window.eleven_complete
#print axioms WordBases.Window.eleven_complete
#check WordBases.Window.low_eq
#print axioms WordBases.Window.low_eq
#check WordBases.Window.level_eq
#print axioms WordBases.Window.level_eq
#check WordBases.Window.sets42
#print axioms WordBases.Window.sets42
#check WordBases.Window.sets49
#print axioms WordBases.Window.sets49
#check WordBases.Window.cutCount
#print axioms WordBases.Window.cutCount
#check WordBases.Window.stabilize
#print axioms WordBases.Window.stabilize
#check WordBases.Window.all_lengths
#print axioms WordBases.Window.all_lengths
#check WordBases.Window.mixed_form
#print axioms WordBases.Window.mixed_form
#check WordBases.Window.eight_only
#print axioms WordBases.Window.eight_only
#check WordBases.Window.eight_valid
#print axioms WordBases.Window.eight_valid
#check WordBases.Window.sets48
#print axioms WordBases.Window.sets48
#check WordBases.Window.sets56
#print axioms WordBases.Window.sets56
#check WordBases.Window.forty_eight_exact
#print axioms WordBases.Window.forty_eight_exact
#check WordBases.Window.fifty_six_exact
#print axioms WordBases.Window.fifty_six_exact
#check WordBases.Window.mixed_lengths
#print axioms WordBases.Window.mixed_lengths

#check WordBases.Window.Head.lead_det
#print axioms WordBases.Window.Head.lead_det
#check WordBases.Window.Head.lead_zero
#print axioms WordBases.Window.Head.lead_zero
#check WordBases.Window.Head.Fixed.bounds
#print axioms WordBases.Window.Head.Fixed.bounds
#check WordBases.Window.Head.even_or_pure
#print axioms WordBases.Window.Head.even_or_pure
#check WordBases.Window.Head.one_pure
#print axioms WordBases.Window.Head.one_pure
#check WordBases.Window.Head.advance_excess
#print axioms WordBases.Window.Head.advance_excess
#check WordBases.Window.Head.Orbit.impossible
#print axioms WordBases.Window.Head.Orbit.impossible
#check WordBases.Window.no_slide_all
#print axioms WordBases.Window.no_slide_all
#check WordBases.Window.first_gap_bound
#print axioms WordBases.Window.first_gap_bound
#check WordBases.Window.two_gaps
#print axioms WordBases.Window.two_gaps
#check WordBases.Window.first_gap_parity
#print axioms WordBases.Window.first_gap_parity
#check WordBases.Window.first_gap_count
#print axioms WordBases.Window.first_gap_count
#check WordBases.Window.finite_first_gap_all
#print axioms WordBases.Window.finite_first_gap_all
#check WordBases.Pieces.Short.cases_last
#print axioms WordBases.Pieces.Short.cases_last
#check WordBases.Pieces.realized
#print axioms WordBases.Pieces.realized
#check WordBases.Pieces.closed_at
#print axioms WordBases.Pieces.closed_at
#check WordBases.Pieces.recurrence
#print axioms WordBases.Pieces.recurrence
#check WordBases.Pieces.cut
#print axioms WordBases.Pieces.cut
#check WordBases.Pieces.product
#print axioms WordBases.Pieces.product
#check WordBases.Pieces.product_limited
#print axioms WordBases.Pieces.product_limited
#check WordBases.Pieces.Short.finite_fiber
#print axioms WordBases.Pieces.Short.finite_fiber
#check WordBases.Pieces.lower_bound
#print axioms WordBases.Pieces.lower_bound
#check WordBases.Pieces.sorted_unique
#print axioms WordBases.Pieces.sorted_unique
#check WordBases.Pieces.visible_split
#print axioms WordBases.Pieces.visible_split
#check WordBases.Pieces.visible_product
#print axioms WordBases.Pieces.visible_product
#check WordBases.Pieces.initial_two
#print axioms WordBases.Pieces.initial_two
#check WordBases.Pieces.initial_three
#print axioms WordBases.Pieces.initial_three
#check WordBases.Pieces.initial_four
#print axioms WordBases.Pieces.initial_four
#check WordBases.Pieces.enlarge
#print axioms WordBases.Pieces.enlarge
#check WordBases.Pieces.seven_local
#print axioms WordBases.Pieces.seven_local
#check WordBases.Pieces.eight_local
#print axioms WordBases.Pieces.eight_local
#check WordBases.Pieces.visible_step
#print axioms WordBases.Pieces.visible_step
#check WordBases.Pieces.witness_lower
#print axioms WordBases.Pieces.witness_lower
#check WordBases.Pieces.error_identity
#print axioms WordBases.Pieces.error_identity
#check WordBases.Pieces.error_bound
#print axioms WordBases.Pieces.error_bound
#check WordBases.Pieces.forced_card
#print axioms WordBases.Pieces.forced_card
#check WordBases.Pieces.exact_step
#print axioms WordBases.Pieces.exact_step
#check WordBases.Pieces.exact_two
#print axioms WordBases.Pieces.exact_two
#check WordBases.Pieces.exact_three
#print axioms WordBases.Pieces.exact_three
#check WordBases.Pieces.choices_iff
#print axioms WordBases.Pieces.choices_iff
#check WordBases.Pieces.tight_step
#print axioms WordBases.Pieces.tight_step
#check WordBases.Pieces.tight_iff
#print axioms WordBases.Pieces.tight_iff
#check WordBases.Pieces.excess_counts
#print axioms WordBases.Pieces.excess_counts
#check WordBases.Pieces.all_caps
#print axioms WordBases.Pieces.all_caps

#check WordBases.Window.Descent.periods_screen
#print axioms WordBases.Window.Descent.periods_screen
#check WordBases.Window.Descent.periods_end
#print axioms WordBases.Window.Descent.periods_end
#check WordBases.Window.Descent.signed_test
#print axioms WordBases.Window.Descent.signed_test
#check WordBases.Window.Descent.final_check
#print axioms WordBases.Window.Descent.final_check
#check WordBases.Window.Descent.exclude
#print axioms WordBases.Window.Descent.exclude
#check WordBases.Window.Descent.common_one
#print axioms WordBases.Window.Descent.common_one
#check WordBases.Pieces.terminal_sets
#print axioms WordBases.Pieces.terminal_sets
#check WordBases.Pieces.choices_step
#print axioms WordBases.Pieces.choices_step
#check WordBases.Pieces.base_upper
#print axioms WordBases.Pieces.base_upper
#check WordBases.Pieces.local_counts
#print axioms WordBases.Pieces.local_counts
#check WordBases.Pieces.exact_terminals
#print axioms WordBases.Pieces.exact_terminals
#check WordBases.Pieces.eight_excess
#print axioms WordBases.Pieces.eight_excess
#check WordBases.Window.twin_value
#print axioms WordBases.Window.twin_value
#check WordBases.Window.sharp_first_gap
#print axioms WordBases.Window.sharp_first_gap
#check WordBases.Window.first_two_iff
#print axioms WordBases.Window.first_two_iff
#check WordBases.Window.spaced_second_pair
#print axioms WordBases.Window.spaced_second_pair
#check WordBases.Window.gap_alternative
#print axioms WordBases.Window.gap_alternative
#check WordBases.Window.Head.completes_iff
#print axioms WordBases.Window.Head.completes_iff
#check WordBases.Window.Head.Opposes.before
#print axioms WordBases.Window.Head.Opposes.before
#check WordBases.Window.Head.Opposes.prefix
#print axioms WordBases.Window.Head.Opposes.prefix
#check WordBases.Window.Head.Possible.avoid
#print axioms WordBases.Window.Head.Possible.avoid
#check WordBases.Window.Head.Possible.even_tail
#print axioms WordBases.Window.Head.Possible.even_tail
#check WordBases.Window.Head.Possible.third
#print axioms WordBases.Window.Head.Possible.third
#check WordBases.Window.Head.Possible.fourth
#print axioms WordBases.Window.Head.Possible.fourth
#check WordBases.Window.Head.restrict_signed
#print axioms WordBases.Window.Head.restrict_signed
#check WordBases.Window.Descent.common_of_safe
#print axioms WordBases.Window.Descent.common_of_safe
#check WordBases.Window.Descent.periods_joint
#print axioms WordBases.Window.Descent.periods_joint
#check WordBases.Window.Descent.final_eight
#print axioms WordBases.Window.Descent.final_eight
#check WordBases.Window.Descent.safe_eight
#print axioms WordBases.Window.Descent.safe_eight
#check WordBases.Pieces.choices_persist
#print axioms WordBases.Pieces.choices_persist
#check WordBases.Pieces.lower_growth
#print axioms WordBases.Pieces.lower_growth
#check WordBases.Pieces.upper_growth
#print axioms WordBases.Pieces.upper_growth
#check WordBases.Pieces.dominates
#print axioms WordBases.Pieces.dominates
#check WordBases.Pieces.threshold
#print axioms WordBases.Pieces.threshold
#check WordBases.Pieces.cube_threshold
#print axioms WordBases.Pieces.cube_threshold
#check WordBases.Pieces.model_total
#print axioms WordBases.Pieces.model_total
#check WordBases.Pieces.ratio_diverges
#print axioms WordBases.Pieces.ratio_diverges
#check WordBases.Pieces.model_identity
#print axioms WordBases.Pieces.model_identity
#check WordBases.Pieces.count_bound
#print axioms WordBases.Pieces.count_bound
#check WordBases.Pieces.rate_iff
#print axioms WordBases.Pieces.rate_iff
#check WordBases.Pieces.sharp_limit
#print axioms WordBases.Pieces.sharp_limit
#check WordBases.Pieces.sharp_everywhere
#print axioms WordBases.Pieces.sharp_everywhere
#check WordBases.Pieces.shortest
#print axioms WordBases.Pieces.shortest
#check WordBases.Pieces.along_threshold
#print axioms WordBases.Pieces.along_threshold
#check WordBases.Pieces.along_three
#print axioms WordBases.Pieces.along_three
#check WordBases.Pieces.measured
#print axioms WordBases.Pieces.measured
#check WordBases.Pieces.boundary_exact
#print axioms WordBases.Pieces.boundary_exact
#check WordBases.Pieces.boundary_model
#print axioms WordBases.Pieces.boundary_model
#check WordBases.Pieces.slice_sharp
#print axioms WordBases.Pieces.slice_sharp
#check WordBases.Pieces.slice_iff
#print axioms WordBases.Pieces.slice_iff
#check WordBases.Pieces.boundary_numbers
#print axioms WordBases.Pieces.boundary_numbers
#check WordBases.Pieces.Later.extra
#print axioms WordBases.Pieces.Later.extra
#check WordBases.Pieces.Later.growth
#print axioms WordBases.Pieces.Later.growth
#check WordBases.Pieces.eight_local_count
#print axioms WordBases.Pieces.eight_local_count
#check WordBases.Pieces.eight_local_split
#print axioms WordBases.Pieces.eight_local_split
#check WordBases.Pieces.through_nine
#print axioms WordBases.Pieces.through_nine
#check WordBases.Pieces.nine_excess
#print axioms WordBases.Pieces.nine_excess
#check WordBases.Pieces.total_through_nine
#print axioms WordBases.Pieces.total_through_nine
#check WordBases.Pieces.total_nine
#print axioms WordBases.Pieces.total_nine
#check WordBases.Pieces.later_beyond_eight
#print axioms WordBases.Pieces.later_beyond_eight
#check WordBases.Window.Head.odd_path
#print axioms WordBases.Window.Head.odd_path
#check WordBases.Window.Head.OddPath.three
#print axioms WordBases.Window.Head.OddPath.three
#check WordBases.Window.Head.FilterOdd.box_of_path
#print axioms WordBases.Window.Head.FilterOdd.box_of_path
#check WordBases.Window.Head.FilterOdd.walk_sound
#print axioms WordBases.Window.Head.FilterOdd.walk_sound
#check WordBases.Window.Head.FilterOdd.strong_sound
#print axioms WordBases.Window.Head.FilterOdd.strong_sound
#check WordBases.Window.Head.FilterOdd.lower_sound
#print axioms WordBases.Window.Head.FilterOdd.lower_sound
#check WordBases.Window.Head.FilterOdd.test_sound
#print axioms WordBases.Window.Head.FilterOdd.test_sound
#check WordBases.Window.Head.FilterOdd.impossible
#print axioms WordBases.Window.Head.FilterOdd.impossible
#check WordBases.Window.Head.FilterOdd.closed
#print axioms WordBases.Window.Head.FilterOdd.closed
#check WordBases.Window.Head.FilterOdd.all_traces
#print axioms WordBases.Window.Head.FilterOdd.all_traces
#check WordBases.Window.Head.FilterOdd.ordered
#print axioms WordBases.Window.Head.FilterOdd.ordered
#check WordBases.Window.Head.FilterOdd.rejected
#print axioms WordBases.Window.Head.FilterOdd.rejected
#check WordBases.Window.Head.FilterOdd.late_signed
#print axioms WordBases.Window.Head.FilterOdd.late_signed
#check WordBases.Window.late_zero
#print axioms WordBases.Window.late_zero
#check WordBases.Window.gap_through_27
#print axioms WordBases.Window.gap_through_27
#check WordBases.Window.Head.Thin.shapes
#print axioms WordBases.Window.Head.Thin.shapes
#check WordBases.Window.Head.Thin.reduce_pair
#print axioms WordBases.Window.Head.Thin.reduce_pair
#check WordBases.Window.Head.Thin.light_bounds
#print axioms WordBases.Window.Head.Thin.light_bounds
#check WordBases.Window.Head.Thin.lighter
#print axioms WordBases.Window.Head.Thin.lighter
#check WordBases.Window.Head.Thin.drop_one
#print axioms WordBases.Window.Head.Thin.drop_one
#check WordBases.Window.Head.Thin.two_full
#print axioms WordBases.Window.Head.Thin.two_full
#check WordBases.Pieces.thin_eq
#print axioms WordBases.Pieces.thin_eq
#check WordBases.Pieces.thin_step
#print axioms WordBases.Pieces.thin_step
#check WordBases.Pieces.thin_lists
#print axioms WordBases.Pieces.thin_lists
#check WordBases.Pieces.thin_count
#print axioms WordBases.Pieces.thin_count
#check WordBases.Pieces.choices_six
#print axioms WordBases.Pieces.choices_six
#check WordBases.Pieces.edge_six
#print axioms WordBases.Pieces.edge_six
#check WordBases.Pieces.paired_step
#print axioms WordBases.Pieces.paired_step
#check WordBases.Pieces.nine_explicit
#print axioms WordBases.Pieces.nine_explicit
#check WordBases.Pieces.paired_lists
#print axioms WordBases.Pieces.paired_lists
#check WordBases.Pieces.paired_count
#print axioms WordBases.Pieces.paired_count
#check WordBases.Pieces.paired_chart
#print axioms WordBases.Pieces.paired_chart
#check WordBases.Window.Head.Thin.first_height
#print axioms WordBases.Window.Head.Thin.first_height
#check WordBases.Window.Head.Second.quadratic_gap
#print axioms WordBases.Window.Head.Second.quadratic_gap
#check WordBases.Window.Head.Second.xxy_formula
#print axioms WordBases.Window.Head.Second.xxy_formula
#check WordBases.Window.Head.Second.xxy
#print axioms WordBases.Window.Head.Second.xxy
#check WordBases.Window.Head.Second.no_pxx
#print axioms WordBases.Window.Head.Second.no_pxx
#check WordBases.Window.Head.Second.no_bxx
#print axioms WordBases.Window.Head.Second.no_bxx
#check WordBases.Window.Head.Second.no_pxy
#print axioms WordBases.Window.Head.Second.no_pxy
#check WordBases.Window.Head.Second.no_axy
#print axioms WordBases.Window.Head.Second.no_axy
#check WordBases.Window.Head.Second.no_pxw
#print axioms WordBases.Window.Head.Second.no_pxw
#check WordBases.Window.Head.Second.one_zero
#print axioms WordBases.Window.Head.Second.one_zero
#check WordBases.Window.Head.Second.two_zeros
#print axioms WordBases.Window.Head.Second.two_zeros
#check WordBases.Window.Head.Second.two_long
#print axioms WordBases.Window.Head.Second.two_long
#check WordBases.Window.Head.Second.all_equal
#print axioms WordBases.Window.Head.Second.all_equal
#check WordBases.Pieces.strip_ending
#print axioms WordBases.Pieces.strip_ending
#check WordBases.Pieces.equal_four_base
#print axioms WordBases.Pieces.equal_four_base
#check WordBases.Pieces.equal_two_step
#print axioms WordBases.Pieces.equal_two_step
#check WordBases.Pieces.equal_four_lists
#print axioms WordBases.Pieces.equal_four_lists
#check WordBases.Pieces.equal_four_count
#print axioms WordBases.Pieces.equal_four_count
#check WordBases.Pieces.one_more_bit
#print axioms WordBases.Pieces.one_more_bit
#check WordBases.Pieces.WindowPoly.same_det
#print axioms WordBases.Pieces.WindowPoly.same_det
#check WordBases.Pieces.WindowPoly.add_one
#print axioms WordBases.Pieces.WindowPoly.add_one
#check WordBases.Pieces.WindowPoly.lift_det
#print axioms WordBases.Pieces.WindowPoly.lift_det
#check WordBases.Pieces.WindowPoly.modulus_pos
#print axioms WordBases.Pieces.WindowPoly.modulus_pos
#check WordBases.Pieces.WindowPoly.first_coeff
#print axioms WordBases.Pieces.WindowPoly.first_coeff
#check WordBases.Pieces.WindowPoly.first_divisor
#print axioms WordBases.Pieces.WindowPoly.first_divisor
#check WordBases.Pieces.WindowPoly.single_finite
#print axioms WordBases.Pieces.WindowPoly.single_finite
#check WordBases.Pieces.WindowPoly.single_lift
#print axioms WordBases.Pieces.WindowPoly.single_lift
#check WordBases.Pieces.WindowPoly.jump
#print axioms WordBases.Pieces.WindowPoly.jump
#check WordBases.Pieces.WindowPoly.single_step
#print axioms WordBases.Pieces.WindowPoly.single_step
#check WordBases.Pieces.WindowPoly.stable
#print axioms WordBases.Pieces.WindowPoly.stable
#check WordBases.Pieces.WindowPoly.stable_count
#print axioms WordBases.Pieces.WindowPoly.stable_count
#check WordBases.Pieces.WindowPoly.jump_det
#print axioms WordBases.Pieces.WindowPoly.jump_det
#check WordBases.Pieces.WindowPoly.jump_mem
#print axioms WordBases.Pieces.WindowPoly.jump_mem
#check WordBases.Pieces.WindowPoly.jump_extra
#print axioms WordBases.Pieces.WindowPoly.jump_extra
#check WordBases.Pieces.WindowPoly.jump_strict
#print axioms WordBases.Pieces.WindowPoly.jump_strict
#check WordBases.Pieces.zeros_product
#print axioms WordBases.Pieces.zeros_product
#check WordBases.Pieces.local_equal_zeros
#print axioms WordBases.Pieces.local_equal_zeros
#check WordBases.Pieces.tower_power
#print axioms WordBases.Pieces.tower_power
#check WordBases.Pieces.WindowPoly.pascal_scale
#print axioms WordBases.Pieces.WindowPoly.pascal_scale
#check WordBases.Pieces.WindowPoly.pascal_dvd
#print axioms WordBases.Pieces.WindowPoly.pascal_dvd
#check WordBases.Pieces.WindowPoly.sorted_bound
#print axioms WordBases.Pieces.WindowPoly.sorted_bound
#check WordBases.Pieces.WindowPoly.pascal_labels
#print axioms WordBases.Pieces.WindowPoly.pascal_labels
#check WordBases.Pieces.WindowPoly.letter_weight
#print axioms WordBases.Pieces.WindowPoly.letter_weight
#check WordBases.Pieces.WindowPoly.letter_trail
#print axioms WordBases.Pieces.WindowPoly.letter_trail
#check WordBases.Pieces.WindowPoly.letter_small
#print axioms WordBases.Pieces.WindowPoly.letter_small
#check WordBases.Pieces.WindowPoly.small_letter
#print axioms WordBases.Pieces.WindowPoly.small_letter
#check WordBases.Pieces.WindowPoly.letter_coeff
#print axioms WordBases.Pieces.WindowPoly.letter_coeff
#check WordBases.Pieces.WindowPoly.equal_codes
#print axioms WordBases.Pieces.WindowPoly.equal_codes
#check WordBases.Pieces.WindowPoly.local_cut_det
#print axioms WordBases.Pieces.WindowPoly.local_cut_det
#check WordBases.Pieces.WindowPoly.flat_subsingleton
#print axioms WordBases.Pieces.WindowPoly.flat_subsingleton
#check WordBases.Pieces.WindowPoly.allocation_mem
#print axioms WordBases.Pieces.WindowPoly.allocation_mem
#check WordBases.Pieces.WindowPoly.single_nonempty
#print axioms WordBases.Pieces.WindowPoly.single_nonempty
#check WordBases.Pieces.WindowPoly.flat_of_single
#print axioms WordBases.Pieces.WindowPoly.flat_of_single
#check WordBases.Pieces.WindowPoly.single_unique_iff
#print axioms WordBases.Pieces.WindowPoly.single_unique_iff
#check WordBases.Pieces.WindowPoly.single_unique_all
#print axioms WordBases.Pieces.WindowPoly.single_unique_all
#check WordBases.Pieces.WindowPoly.endpoint_spec
#print axioms WordBases.Pieces.WindowPoly.endpoint_spec
#check WordBases.Pieces.WindowPoly.endpoint_le
#print axioms WordBases.Pieces.WindowPoly.endpoint_le
#check WordBases.Pieces.WindowPoly.fromCuts_allowed
#print axioms WordBases.Pieces.WindowPoly.fromCuts_allowed
#check WordBases.Pieces.WindowPoly.fromCuts_flat
#print axioms WordBases.Pieces.WindowPoly.fromCuts_flat
#check WordBases.Pieces.WindowPoly.stop_iff
#print axioms WordBases.Pieces.WindowPoly.stop_iff
#check WordBases.Pieces.WindowPoly.cut_iff
#print axioms WordBases.Pieces.WindowPoly.cut_iff
#check WordBases.Pieces.WindowPoly.fromCuts_injective
#print axioms WordBases.Pieces.WindowPoly.fromCuts_injective
#check WordBases.Pieces.WindowPoly.fromCuts_complete
#print axioms WordBases.Pieces.WindowPoly.fromCuts_complete
#check WordBases.Pieces.WindowPoly.unique_range
#print axioms WordBases.Pieces.WindowPoly.unique_range
#check WordBases.Pieces.WindowPoly.unique_count
#print axioms WordBases.Pieces.WindowPoly.unique_count
#check WordBases.Pieces.WindowPoly.index_prod
#print axioms WordBases.Pieces.WindowPoly.index_prod
#check WordBases.Pieces.WindowPoly.volume_scale
#print axioms WordBases.Pieces.WindowPoly.volume_scale
#check WordBases.Pieces.WindowPoly.pascal_gap
#print axioms WordBases.Pieces.WindowPoly.pascal_gap
#check WordBases.Pieces.WindowPoly.skip_minor
#print axioms WordBases.Pieces.WindowPoly.skip_minor
#check WordBases.Pieces.WindowPoly.light_det
#print axioms WordBases.Pieces.WindowPoly.light_det
#check WordBases.Pieces.WindowPoly.light_scale
#print axioms WordBases.Pieces.WindowPoly.light_scale
#check WordBases.Pieces.WindowPoly.light_abs
#print axioms WordBases.Pieces.WindowPoly.light_abs
#check WordBases.Pieces.WindowPoly.excess_perm
#print axioms WordBases.Pieces.WindowPoly.excess_perm
#check WordBases.Pieces.WindowPoly.volume_perm
#print axioms WordBases.Pieces.WindowPoly.volume_perm
#check WordBases.Pieces.WindowPoly.excess_last
#print axioms WordBases.Pieces.WindowPoly.excess_last
#check WordBases.Pieces.WindowPoly.light_labels
#print axioms WordBases.Pieces.WindowPoly.light_labels
#check WordBases.Pieces.WindowPoly.twin_bounds
#print axioms WordBases.Pieces.WindowPoly.twin_bounds
#check WordBases.Pieces.WindowPoly.twin_not_flat
#print axioms WordBases.Pieces.WindowPoly.twin_not_flat
#check WordBases.Pieces.WindowPoly.letter_first
#print axioms WordBases.Pieces.WindowPoly.letter_first
#check WordBases.Pieces.WindowPoly.twin_labels
#print axioms WordBases.Pieces.WindowPoly.twin_labels
#check WordBases.Pieces.WindowPoly.twin_candidates
#print axioms WordBases.Pieces.WindowPoly.twin_candidates
#check WordBases.Pieces.WindowPoly.two_lower
#print axioms WordBases.Pieces.WindowPoly.two_lower
#check WordBases.Pieces.WindowPoly.twin_count
#print axioms WordBases.Pieces.WindowPoly.twin_count
#check WordBases.Pieces.WindowPoly.twin_list
#print axioms WordBases.Pieces.WindowPoly.twin_list
#check WordBases.Pieces.WindowPoly.single_join
#print axioms WordBases.Pieces.WindowPoly.single_join
#check WordBases.Pieces.WindowPoly.single_product
#print axioms WordBases.Pieces.WindowPoly.single_product
#check WordBases.Pieces.WindowPoly.zero_le_offset
#print axioms WordBases.Pieces.WindowPoly.zero_le_offset
#check WordBases.Pieces.WindowPoly.twin_three
#print axioms WordBases.Pieces.WindowPoly.twin_three
#check WordBases.Pieces.WindowPoly.cross_of_not_flat
#print axioms WordBases.Pieces.WindowPoly.cross_of_not_flat
#check WordBases.Pieces.WindowPoly.only_cross
#print axioms WordBases.Pieces.WindowPoly.only_cross
#check WordBases.Pieces.WindowPoly.endpoint_cross
#print axioms WordBases.Pieces.WindowPoly.endpoint_cross
#check WordBases.Pieces.WindowPoly.core_shape
#print axioms WordBases.Pieces.WindowPoly.core_shape
#check WordBases.Pieces.WindowPoly.whole_two
#print axioms WordBases.Pieces.WindowPoly.whole_two
#check WordBases.Pieces.WindowPoly.OneTwin.top
#print axioms WordBases.Pieces.WindowPoly.OneTwin.top
#check WordBases.Pieces.WindowPoly.OneTwin.count
#print axioms WordBases.Pieces.WindowPoly.OneTwin.count
#check WordBases.Pieces.WindowPoly.split_lists
#print axioms WordBases.Pieces.WindowPoly.split_lists
#check WordBases.Pieces.WindowPoly.factors_two
#print axioms WordBases.Pieces.WindowPoly.factors_two
#check WordBases.Pieces.WindowPoly.oneTwin_of_two
#print axioms WordBases.Pieces.WindowPoly.oneTwin_of_two
#check WordBases.Pieces.WindowPoly.single_two_iff
#print axioms WordBases.Pieces.WindowPoly.single_two_iff
#check WordBases.Pieces.WindowPoly.single_two_all
#print axioms WordBases.Pieces.WindowPoly.single_two_all
#check WordBases.Pieces.WindowPoly.allowed_finite
#print axioms WordBases.Pieces.WindowPoly.allowed_finite
#check WordBases.Pieces.WindowPoly.twoLists_offset
#print axioms WordBases.Pieces.WindowPoly.twoLists_offset
#check WordBases.Pieces.WindowPoly.twoLists_finite
#print axioms WordBases.Pieces.WindowPoly.twoLists_finite
#check WordBases.Pieces.WindowPoly.uniqueLists_finite
#print axioms WordBases.Pieces.WindowPoly.uniqueLists_finite
#check WordBases.Pieces.WindowPoly.firstHeads_finite
#print axioms WordBases.Pieces.WindowPoly.firstHeads_finite
#check WordBases.Pieces.WindowPoly.flat_head
#print axioms WordBases.Pieces.WindowPoly.flat_head
#check WordBases.Pieces.WindowPoly.twin_allowed
#print axioms WordBases.Pieces.WindowPoly.twin_allowed
#check WordBases.Pieces.WindowPoly.twin_whole
#print axioms WordBases.Pieces.WindowPoly.twin_whole
#check WordBases.Pieces.WindowPoly.twin_head
#print axioms WordBases.Pieces.WindowPoly.twin_head
#check WordBases.Pieces.WindowPoly.combine_injective
#print axioms WordBases.Pieces.WindowPoly.combine_injective
#check WordBases.Pieces.WindowPoly.join_allowed
#print axioms WordBases.Pieces.WindowPoly.join_allowed
#check WordBases.Pieces.WindowPoly.first_join
#print axioms WordBases.Pieces.WindowPoly.first_join
#check WordBases.Pieces.WindowPoly.slice_eq
#print axioms WordBases.Pieces.WindowPoly.slice_eq
#check WordBases.Pieces.WindowPoly.slice_card
#print axioms WordBases.Pieces.WindowPoly.slice_card
#check WordBases.Pieces.WindowPoly.twin_sum
#print axioms WordBases.Pieces.WindowPoly.twin_sum
#check WordBases.Pieces.WindowPoly.twin_sum_four
#print axioms WordBases.Pieces.WindowPoly.twin_sum_four
#check WordBases.Pieces.WindowPoly.twin_step
#print axioms WordBases.Pieces.WindowPoly.twin_step
#check WordBases.Pieces.WindowPoly.twin_initial
#print axioms WordBases.Pieces.WindowPoly.twin_initial
#check WordBases.Pieces.WindowPoly.two_count
#print axioms WordBases.Pieces.WindowPoly.two_count
#check WordBases.Pieces.WindowPoly.few_iff
#print axioms WordBases.Pieces.WindowPoly.few_iff
#check WordBases.Pieces.WindowPoly.few_stable
#print axioms WordBases.Pieces.WindowPoly.few_stable
#check WordBases.Pieces.WindowPoly.late_needs_three
#print axioms WordBases.Pieces.WindowPoly.late_needs_three
#check WordBases.Pieces.WindowPoly.few_count
#print axioms WordBases.Pieces.WindowPoly.few_count
#check WordBases.Pieces.WindowPoly.translate_base
#print axioms WordBases.Pieces.WindowPoly.translate_base
#check WordBases.Pieces.WindowPoly.strict_reduced
#print axioms WordBases.Pieces.WindowPoly.strict_reduced
#check WordBases.Pieces.WindowPoly.drop_base
#print axioms WordBases.Pieces.WindowPoly.drop_base
#check WordBases.Pieces.WindowPoly.volume_drop
#print axioms WordBases.Pieces.WindowPoly.volume_drop
#check WordBases.Pieces.WindowPoly.volume_span
#print axioms WordBases.Pieces.WindowPoly.volume_span
#check WordBases.Pieces.WindowPoly.small_volume_labels
#print axioms WordBases.Pieces.WindowPoly.small_volume_labels
#check WordBases.Pieces.WindowPoly.scaled_minor
#print axioms WordBases.Pieces.WindowPoly.scaled_minor
#check WordBases.Pieces.WindowPoly.scaled_two
#print axioms WordBases.Pieces.WindowPoly.scaled_two
#check WordBases.Pieces.WindowPoly.end_single
#print axioms WordBases.Pieces.WindowPoly.end_single
#check WordBases.Pieces.WindowPoly.end_pair
#print axioms WordBases.Pieces.WindowPoly.end_pair
#check WordBases.Pieces.WindowPoly.first_dvd
#print axioms WordBases.Pieces.WindowPoly.first_dvd
#check WordBases.Pieces.WindowPoly.second_dvd
#print axioms WordBases.Pieces.WindowPoly.second_dvd
#check WordBases.Pieces.WindowPoly.unit_volume_dvd
#print axioms WordBases.Pieces.WindowPoly.unit_volume_dvd
#check WordBases.Pieces.WindowPoly.inverse_node
#print axioms WordBases.Pieces.WindowPoly.inverse_node
#check WordBases.Pieces.WindowPoly.pivot_unit
#print axioms WordBases.Pieces.WindowPoly.pivot_unit
#check WordBases.Pieces.WindowPoly.pivot_entry
#print axioms WordBases.Pieces.WindowPoly.pivot_entry
#check WordBases.Pieces.WindowPoly.Missing.ok
#print axioms WordBases.Pieces.WindowPoly.Missing.ok
#check WordBases.Pieces.WindowPoly.Missing.one_to_one
#print axioms WordBases.Pieces.WindowPoly.Missing.one_to_one
#check WordBases.Pieces.WindowPoly.missing_pair
#print axioms WordBases.Pieces.WindowPoly.missing_pair
#check WordBases.Pieces.WindowPoly.missing_det
#print axioms WordBases.Pieces.WindowPoly.missing_det
#check WordBases.Pieces.WindowPoly.cap_det
#print axioms WordBases.Pieces.WindowPoly.cap_det
#check WordBases.Pieces.WindowPoly.response_delta
#print axioms WordBases.Pieces.WindowPoly.response_delta
#check WordBases.Pieces.WindowPoly.cap_volume
#print axioms WordBases.Pieces.WindowPoly.cap_volume
#check WordBases.Pieces.WindowPoly.missing_volume
#print axioms WordBases.Pieces.WindowPoly.missing_volume
#check WordBases.Pieces.WindowPoly.missing_product
#print axioms WordBases.Pieces.WindowPoly.missing_product
#check WordBases.Pieces.WindowPoly.inner_choose
#print axioms WordBases.Pieces.WindowPoly.inner_choose
#check WordBases.Pieces.WindowPoly.twice_two
#print axioms WordBases.Pieces.WindowPoly.twice_two
#check WordBases.Pieces.WindowPoly.volume_ends
#print axioms WordBases.Pieces.WindowPoly.volume_ends
#check WordBases.Pieces.WindowPoly.response_low
#print axioms WordBases.Pieces.WindowPoly.response_low
#check WordBases.Pieces.WindowPoly.response_lifted
#print axioms WordBases.Pieces.WindowPoly.response_lifted
#check WordBases.Pieces.WindowPoly.score_first
#print axioms WordBases.Pieces.WindowPoly.score_first
#check WordBases.Pieces.WindowPoly.score_second
#print axioms WordBases.Pieces.WindowPoly.score_second
#check WordBases.Pieces.WindowPoly.line1
#print axioms WordBases.Pieces.WindowPoly.line1
#check WordBases.Pieces.WindowPoly.line2
#print axioms WordBases.Pieces.WindowPoly.line2
#check WordBases.Pieces.WindowPoly.line3
#print axioms WordBases.Pieces.WindowPoly.line3
#check WordBases.Pieces.WindowPoly.line6
#print axioms WordBases.Pieces.WindowPoly.line6
#check WordBases.Pieces.WindowPoly.val1
#print axioms WordBases.Pieces.WindowPoly.val1
#check WordBases.Pieces.WindowPoly.val2
#print axioms WordBases.Pieces.WindowPoly.val2
#check WordBases.Pieces.WindowPoly.valBack3
#print axioms WordBases.Pieces.WindowPoly.valBack3
#check WordBases.Pieces.WindowPoly.valBack2
#print axioms WordBases.Pieces.WindowPoly.valBack2
#check WordBases.Pieces.WindowPoly.valBack1
#print axioms WordBases.Pieces.WindowPoly.valBack1
#check WordBases.Pieces.WindowPoly.valBack0
#print axioms WordBases.Pieces.WindowPoly.valBack0
#check WordBases.Pieces.WindowPoly.first_match
#print axioms WordBases.Pieces.WindowPoly.first_match
#check WordBases.Pieces.WindowPoly.pair_nodes
#print axioms WordBases.Pieces.WindowPoly.pair_nodes
#check WordBases.Pieces.WindowPoly.second_match
#print axioms WordBases.Pieces.WindowPoly.second_match
#check WordBases.Pieces.WindowPoly.abs_unit
#print axioms WordBases.Pieces.WindowPoly.abs_unit
#check WordBases.Pieces.WindowPoly.mono_complete
#print axioms WordBases.Pieces.WindowPoly.mono_complete
#check WordBases.Pieces.WindowPoly.double_complete
#print axioms WordBases.Pieces.WindowPoly.double_complete
#check WordBases.Pieces.WindowPoly.backwards_unit
#print axioms WordBases.Pieces.WindowPoly.backwards_unit
#check WordBases.Pieces.WindowPoly.low_node
#print axioms WordBases.Pieces.WindowPoly.low_node
#check WordBases.Pieces.WindowPoly.high_node
#print axioms WordBases.Pieces.WindowPoly.high_node
#check WordBases.Pieces.WindowPoly.Missing.high
#print axioms WordBases.Pieces.WindowPoly.Missing.high
#check WordBases.Pieces.WindowPoly.codes_front
#print axioms WordBases.Pieces.WindowPoly.codes_front
#check WordBases.Pieces.WindowPoly.mono_bounds
#print axioms WordBases.Pieces.WindowPoly.mono_bounds
#check WordBases.Pieces.WindowPoly.double_bounds
#print axioms WordBases.Pieces.WindowPoly.double_bounds
#check WordBases.Pieces.WindowPoly.mono_candidates
#print axioms WordBases.Pieces.WindowPoly.mono_candidates
#check WordBases.Pieces.WindowPoly.double_candidates
#print axioms WordBases.Pieces.WindowPoly.double_candidates
#check WordBases.Pieces.WindowPoly.triple_bound
#print axioms WordBases.Pieces.WindowPoly.triple_bound
#check WordBases.Pieces.WindowPoly.two_crosses
#print axioms WordBases.Pieces.WindowPoly.two_crosses
#check WordBases.Pieces.WindowPoly.mono_three
#print axioms WordBases.Pieces.WindowPoly.mono_three
#check WordBases.Pieces.WindowPoly.double_three
#print axioms WordBases.Pieces.WindowPoly.double_three
#check WordBases.Pieces.WindowPoly.mono_list
#print axioms WordBases.Pieces.WindowPoly.mono_list
#check WordBases.Pieces.WindowPoly.double_list
#print axioms WordBases.Pieces.WindowPoly.double_list
#check WordBases.Pieces.WindowPoly.mono_short_4
#print axioms WordBases.Pieces.WindowPoly.mono_short_4
#check WordBases.Pieces.WindowPoly.double_short_4
#print axioms WordBases.Pieces.WindowPoly.double_short_4
#check WordBases.Pieces.WindowPoly.mono_short_5
#print axioms WordBases.Pieces.WindowPoly.mono_short_5
#check WordBases.Pieces.WindowPoly.double_short_5
#print axioms WordBases.Pieces.WindowPoly.double_short_5
#check WordBases.Pieces.WindowPoly.core_three
#print axioms WordBases.Pieces.WindowPoly.core_three
#check WordBases.Pieces.WindowPoly.OneTriple.top
#print axioms WordBases.Pieces.WindowPoly.OneTriple.top
#check WordBases.Pieces.WindowPoly.OneTriple.count
#print axioms WordBases.Pieces.WindowPoly.OneTriple.count
#check WordBases.Pieces.WindowPoly.whole_three
#print axioms WordBases.Pieces.WindowPoly.whole_three
#check WordBases.Pieces.WindowPoly.factors_three
#print axioms WordBases.Pieces.WindowPoly.factors_three
#check WordBases.Pieces.WindowPoly.oneTriple_of_three
#print axioms WordBases.Pieces.WindowPoly.oneTriple_of_three
#check WordBases.Pieces.WindowPoly.single_three_iff
#print axioms WordBases.Pieces.WindowPoly.single_three_iff
#check WordBases.Pieces.WindowPoly.single_three_all
#print axioms WordBases.Pieces.WindowPoly.single_three_all
#check WordBases.Pieces.WindowPoly.exact_finite
#print axioms WordBases.Pieces.WindowPoly.exact_finite
#check WordBases.Pieces.WindowPoly.primeHeads_finite
#print axioms WordBases.Pieces.WindowPoly.primeHeads_finite
#check WordBases.Pieces.WindowPoly.prime_factors
#print axioms WordBases.Pieces.WindowPoly.prime_factors
#check WordBases.Pieces.WindowPoly.prime_slice_card
#print axioms WordBases.Pieces.WindowPoly.prime_slice_card
#check WordBases.Pieces.WindowPoly.prime_sum
#print axioms WordBases.Pieces.WindowPoly.prime_sum
#check WordBases.Pieces.WindowPoly.mono_admissible
#print axioms WordBases.Pieces.WindowPoly.mono_admissible
#check WordBases.Pieces.WindowPoly.double_admissible
#print axioms WordBases.Pieces.WindowPoly.double_admissible
#check WordBases.Pieces.WindowPoly.three_heads
#print axioms WordBases.Pieces.WindowPoly.three_heads
#check WordBases.Pieces.WindowPoly.short_empty
#print axioms WordBases.Pieces.WindowPoly.short_empty
#check WordBases.Pieces.WindowPoly.three_head_count
#print axioms WordBases.Pieces.WindowPoly.three_head_count
#check WordBases.Pieces.WindowPoly.threeLists_offset
#print axioms WordBases.Pieces.WindowPoly.threeLists_offset
#check WordBases.Pieces.WindowPoly.three_sum
#print axioms WordBases.Pieces.WindowPoly.three_sum
#check WordBases.Pieces.WindowPoly.three_start
#print axioms WordBases.Pieces.WindowPoly.three_start
#check WordBases.Pieces.WindowPoly.three_step
#print axioms WordBases.Pieces.WindowPoly.three_step
#check WordBases.Pieces.WindowPoly.three_count
#print axioms WordBases.Pieces.WindowPoly.three_count
#check WordBases.Pieces.WindowPoly.three_vs_two
#print axioms WordBases.Pieces.WindowPoly.three_vs_two
#check WordBases.Pieces.WindowPoly.three_iff_le
#print axioms WordBases.Pieces.WindowPoly.three_iff_le
#check WordBases.Pieces.WindowPoly.three_stable
#print axioms WordBases.Pieces.WindowPoly.three_stable
#check WordBases.Pieces.WindowPoly.late_needs_four
#print axioms WordBases.Pieces.WindowPoly.late_needs_four
#check WordBases.Pieces.WindowPoly.atMostThree_count
#print axioms WordBases.Pieces.WindowPoly.atMostThree_count
#check WordBases.Pieces.WindowPoly.only_two_cross
#print axioms WordBases.Pieces.WindowPoly.only_two_cross
#check WordBases.Pieces.WindowPoly.no_cross_chain
#print axioms WordBases.Pieces.WindowPoly.no_cross_chain

#check WordBases.Pieces.WindowPoly.first_cut_exists
#print axioms WordBases.Pieces.WindowPoly.first_cut_exists
#check WordBases.Pieces.WindowPoly.exact_by_first
#print axioms WordBases.Pieces.WindowPoly.exact_by_first
#check WordBases.Pieces.WindowPoly.obstruction
#print axioms WordBases.Pieces.WindowPoly.obstruction
#check WordBases.Pieces.WindowPoly.unit_from_right
#print axioms WordBases.Pieces.WindowPoly.unit_from_right
#check WordBases.Pieces.WindowPoly.unit_rows_injective
#print axioms WordBases.Pieces.WindowPoly.unit_rows_injective
#check WordBases.Pieces.WindowPoly.Eight.dot_sum
#print axioms WordBases.Pieces.WindowPoly.Eight.dot_sum
#check WordBases.Pieces.WindowPoly.Eight.raw_valid
#print axioms WordBases.Pieces.WindowPoly.Eight.raw_valid
#check WordBases.Pieces.WindowPoly.Eight.all_lines
#print axioms WordBases.Pieces.WindowPoly.Eight.all_lines
#check WordBases.Pieces.WindowPoly.Eight.bit_common
#print axioms WordBases.Pieces.WindowPoly.Eight.bit_common
#check WordBases.Pieces.WindowPoly.Eight.clear
#print axioms WordBases.Pieces.WindowPoly.Eight.clear
#check WordBases.Pieces.WindowPoly.Eight.survivor_count
#print axioms WordBases.Pieces.WindowPoly.Eight.survivor_count
#check WordBases.Pieces.WindowPoly.Eight.raw_pool
#print axioms WordBases.Pieces.WindowPoly.Eight.raw_pool
#check WordBases.Pieces.WindowPoly.Eight.retained
#print axioms WordBases.Pieces.WindowPoly.Eight.retained
#check WordBases.Pieces.WindowPoly.Eight.upper
#print axioms WordBases.Pieces.WindowPoly.Eight.upper
#check WordBases.Pieces.WindowPoly.Eight.starts_unit
#print axioms WordBases.Pieces.WindowPoly.Eight.starts_unit
#check WordBases.Pieces.WindowPoly.Eight.ninth_unit
#print axioms WordBases.Pieces.WindowPoly.Eight.ninth_unit
#check WordBases.Pieces.WindowPoly.Eight.starts_mem
#print axioms WordBases.Pieces.WindowPoly.Eight.starts_mem
#check WordBases.Pieces.WindowPoly.Eight.ninth_mem
#print axioms WordBases.Pieces.WindowPoly.Eight.ninth_mem
#check WordBases.Pieces.WindowPoly.Eight.ninth_late
#print axioms WordBases.Pieces.WindowPoly.Eight.ninth_late
#check WordBases.Pieces.WindowPoly.Eight.initial_card
#print axioms WordBases.Pieces.WindowPoly.Eight.initial_card
#check WordBases.Pieces.WindowPoly.Eight.feasible
#print axioms WordBases.Pieces.WindowPoly.Eight.feasible
#check WordBases.Pieces.WindowPoly.Eight.initial_list
#print axioms WordBases.Pieces.WindowPoly.Eight.initial_list
#check WordBases.Pieces.WindowPoly.Eight.exactly_eight
#print axioms WordBases.Pieces.WindowPoly.Eight.exactly_eight
#check WordBases.Pieces.WindowPoly.Eight.rises
#print axioms WordBases.Pieces.WindowPoly.Eight.rises
#check WordBases.Pieces.WindowPoly.Eight.threshold_upper
#print axioms WordBases.Pieces.WindowPoly.Eight.threshold_upper
#check WordBases.Pieces.WindowPoly.aligned_subset
#print axioms WordBases.Pieces.WindowPoly.aligned_subset
#check WordBases.Pieces.WindowPoly.slots_le
#print axioms WordBases.Pieces.WindowPoly.slots_le
#check WordBases.Pieces.WindowPoly.cross_lower
#print axioms WordBases.Pieces.WindowPoly.cross_lower
#check WordBases.Pieces.WindowPoly.light_bound
#print axioms WordBases.Pieces.WindowPoly.light_bound
#check WordBases.Pieces.WindowPoly.past_prefix
#print axioms WordBases.Pieces.WindowPoly.past_prefix
#check WordBases.Pieces.WindowPoly.scales_pos
#print axioms WordBases.Pieces.WindowPoly.scales_pos
#check WordBases.Pieces.WindowPoly.heavy_nonsingular
#print axioms WordBases.Pieces.WindowPoly.heavy_nonsingular
#check WordBases.Pieces.WindowPoly.scaled_block
#print axioms WordBases.Pieces.WindowPoly.scaled_block
#check WordBases.Pieces.WindowPoly.scaled_bound
#print axioms WordBases.Pieces.WindowPoly.scaled_bound
#check WordBases.Pieces.WindowPoly.heavy_dvd_nz
#print axioms WordBases.Pieces.WindowPoly.heavy_dvd_nz
#check WordBases.Pieces.WindowPoly.heavy_dvd
#print axioms WordBases.Pieces.WindowPoly.heavy_dvd
#check WordBases.Pieces.WindowPoly.vacancy_lower
#print axioms WordBases.Pieces.WindowPoly.vacancy_lower
#check WordBases.Pieces.WindowPoly.windowCost_pos
#print axioms WordBases.Pieces.WindowPoly.windowCost_pos
#check WordBases.Pieces.WindowPoly.cost_step
#print axioms WordBases.Pieces.WindowPoly.cost_step
#check WordBases.Pieces.WindowPoly.cost_choose
#print axioms WordBases.Pieces.WindowPoly.cost_choose
#check WordBases.Pieces.WindowPoly.volume_limit
#print axioms WordBases.Pieces.WindowPoly.volume_limit
#check WordBases.Pieces.WindowPoly.light_prefix
#print axioms WordBases.Pieces.WindowPoly.light_prefix
#check WordBases.Pieces.WindowPoly.heavy_extraction
#print axioms WordBases.Pieces.WindowPoly.heavy_extraction
#check WordBases.Pieces.WindowPoly.even_label
#print axioms WordBases.Pieces.WindowPoly.even_label
#check WordBases.Pieces.WindowPoly.long_odd
#print axioms WordBases.Pieces.WindowPoly.long_odd
#check WordBases.Pieces.WindowPoly.whole_odd
#print axioms WordBases.Pieces.WindowPoly.whole_odd
#check WordBases.Pieces.WindowPoly.step_of_odd
#print axioms WordBases.Pieces.WindowPoly.step_of_odd
#check WordBases.Pieces.WindowPoly.whole_step
#print axioms WordBases.Pieces.WindowPoly.whole_step
#check WordBases.Pieces.WindowPoly.positive_count
#print axioms WordBases.Pieces.WindowPoly.positive_count
#check WordBases.Pieces.WindowPoly.control_step_count
#print axioms WordBases.Pieces.WindowPoly.control_step_count
#check WordBases.Pieces.WindowPoly.control_sets
#print axioms WordBases.Pieces.WindowPoly.control_sets
#check WordBases.Pieces.WindowPoly.uniform_control
#print axioms WordBases.Pieces.WindowPoly.uniform_control
#check WordBases.Pieces.WindowPoly.uniform_stability
#print axioms WordBases.Pieces.WindowPoly.uniform_stability
#check WordBases.Pieces.WindowPoly.uniform_stable_count
#print axioms WordBases.Pieces.WindowPoly.uniform_stable_count
#check WordBases.Pieces.WindowPoly.pair_count
#print axioms WordBases.Pieces.WindowPoly.pair_count
#check WordBases.Pieces.WindowPoly.factor_sum
#print axioms WordBases.Pieces.WindowPoly.factor_sum
#check WordBases.Pieces.WindowPoly.exact_control
#print axioms WordBases.Pieces.WindowPoly.exact_control
#check WordBases.Pieces.WindowPoly.exact_stable
#print axioms WordBases.Pieces.WindowPoly.exact_stable
#check WordBases.Pieces.WindowPoly.heads_stable
#print axioms WordBases.Pieces.WindowPoly.heads_stable
#check WordBases.Pieces.WindowPoly.factor_control
#print axioms WordBases.Pieces.WindowPoly.factor_control
#check WordBases.Pieces.WindowPoly.factor_stable
#print axioms WordBases.Pieces.WindowPoly.factor_stable
#check WordBases.Pieces.WindowPoly.arrival_floor
#print axioms WordBases.Pieces.WindowPoly.arrival_floor
#check WordBases.Pieces.WindowPoly.sharp_if_seven
#print axioms WordBases.Pieces.WindowPoly.sharp_if_seven
#check WordBases.Pieces.WindowPoly.newton_guard
#print axioms WordBases.Pieces.WindowPoly.newton_guard
#check WordBases.Pieces.WindowPoly.newton_no_unit
#print axioms WordBases.Pieces.WindowPoly.newton_no_unit
#check WordBases.Pieces.WindowPoly.newton_constant
#print axioms WordBases.Pieces.WindowPoly.newton_constant
#check WordBases.Pieces.WindowPoly.node_row
#print axioms WordBases.Pieces.WindowPoly.node_row
#check WordBases.Pieces.WindowPoly.node_data
#print axioms WordBases.Pieces.WindowPoly.node_data
#check WordBases.Pieces.WindowPoly.volume_bounds_node
#print axioms WordBases.Pieces.WindowPoly.volume_bounds_node
#check WordBases.Pieces.WindowPoly.Nine.rows_valid
#print axioms WordBases.Pieces.WindowPoly.Nine.rows_valid
#check WordBases.Pieces.WindowPoly.Nine.all_lines
#print axioms WordBases.Pieces.WindowPoly.Nine.all_lines
#check WordBases.Pieces.WindowPoly.Nine.bit_common
#print axioms WordBases.Pieces.WindowPoly.Nine.bit_common
#check WordBases.Pieces.WindowPoly.Nine.clear
#print axioms WordBases.Pieces.WindowPoly.Nine.clear
#check WordBases.Pieces.WindowPoly.Nine.survivor_count
#print axioms WordBases.Pieces.WindowPoly.Nine.survivor_count
#check WordBases.Pieces.WindowPoly.Nine.group
#print axioms WordBases.Pieces.WindowPoly.Nine.group
#check WordBases.Pieces.WindowPoly.Nine.all_tags
#print axioms WordBases.Pieces.WindowPoly.Nine.all_tags
#check WordBases.Pieces.WindowPoly.Nine.retained
#print axioms WordBases.Pieces.WindowPoly.Nine.retained
#check WordBases.Pieces.WindowPoly.Nine.upper
#print axioms WordBases.Pieces.WindowPoly.Nine.upper
#check WordBases.Pieces.WindowPoly.Nine.lift_from_cap
#print axioms WordBases.Pieces.WindowPoly.Nine.lift_from_cap
#check WordBases.Pieces.WindowPoly.Nine.single_insert
#print axioms WordBases.Pieces.WindowPoly.Nine.single_insert
#check WordBases.Pieces.WindowPoly.Nine.exactly_nine
#print axioms WordBases.Pieces.WindowPoly.Nine.exactly_nine
#check WordBases.Pieces.WindowPoly.Nine.complete_list
#print axioms WordBases.Pieces.WindowPoly.Nine.complete_list
#check WordBases.Pieces.WindowPoly.extension_counts
#print axioms WordBases.Pieces.WindowPoly.extension_counts
#check WordBases.Pieces.WindowPoly.extensions_grow
#print axioms WordBases.Pieces.WindowPoly.extensions_grow
#check WordBases.Pieces.WindowPoly.extension_card
#print axioms WordBases.Pieces.WindowPoly.extension_card
#check WordBases.Pieces.WindowPoly.many_growing
#print axioms WordBases.Pieces.WindowPoly.many_growing
#check WordBases.Pieces.WindowPoly.extension_lifts
#print axioms WordBases.Pieces.WindowPoly.extension_lifts
#check WordBases.Pieces.WindowPoly.seven_if
#print axioms WordBases.Pieces.WindowPoly.seven_if
#check WordBases.Pieces.WindowPoly.eight_if
#print axioms WordBases.Pieces.WindowPoly.eight_if
#check WordBases.Pieces.WindowPoly.sharp_if_small
#print axioms WordBases.Pieces.WindowPoly.sharp_if_small
#check WordBases.Pieces.WindowPoly.growing_iff
#print axioms WordBases.Pieces.WindowPoly.growing_iff
#check WordBases.Pieces.WindowPoly.growing_count
#print axioms WordBases.Pieces.WindowPoly.growing_count
#check WordBases.Pieces.WindowPoly.gain_profile
#print axioms WordBases.Pieces.WindowPoly.gain_profile
#check WordBases.Pieces.WindowPoly.width_floor
#print axioms WordBases.Pieces.WindowPoly.width_floor
#check WordBases.Pieces.WindowPoly.eight_loss
#print axioms WordBases.Pieces.WindowPoly.eight_loss
#check WordBases.Pieces.WindowPoly.eight_loss_formula
#print axioms WordBases.Pieces.WindowPoly.eight_loss_formula
#check WordBases.Pieces.WindowPoly.degree_lower
#print axioms WordBases.Pieces.WindowPoly.degree_lower
#check WordBases.Pieces.WindowPoly.choose_lower
#print axioms WordBases.Pieces.WindowPoly.choose_lower
#check WordBases.Pieces.WindowPoly.quadratic_cost
#print axioms WordBases.Pieces.WindowPoly.quadratic_cost
#check WordBases.Pieces.WindowPoly.degree_cost
#print axioms WordBases.Pieces.WindowPoly.degree_cost
#check WordBases.Pieces.WindowPoly.quadratic_node
#print axioms WordBases.Pieces.WindowPoly.quadratic_node
#check WordBases.Pieces.WindowPoly.degree_prefix
#print axioms WordBases.Pieces.WindowPoly.degree_prefix
#check WordBases.Pieces.WindowPoly.reduced_odd
#print axioms WordBases.Pieces.WindowPoly.reduced_odd
#check WordBases.Pieces.WindowPoly.small_control
#print axioms WordBases.Pieces.WindowPoly.small_control
#check WordBases.Pieces.WindowPoly.small_stability
#print axioms WordBases.Pieces.WindowPoly.small_stability

/- One spare row and adjacent layers. -/
#check WordBases.Pieces.WindowPoly.Edge.push_node
#print axioms WordBases.Pieces.WindowPoly.Edge.push_node
#check WordBases.Pieces.WindowPoly.Edge.push_basis
#print axioms WordBases.Pieces.WindowPoly.Edge.push_basis
#check WordBases.Pieces.WindowPoly.Edge.no_new
#print axioms WordBases.Pieces.WindowPoly.Edge.no_new
#check WordBases.Pieces.WindowPoly.Edge.all_offsets
#print axioms WordBases.Pieces.WindowPoly.Edge.all_offsets
#check WordBases.Pieces.WindowPoly.Edge.full_list
#print axioms WordBases.Pieces.WindowPoly.Edge.full_list
#check WordBases.Pieces.WindowPoly.Edge.count
#print axioms WordBases.Pieces.WindowPoly.Edge.count
#check WordBases.Pieces.WindowPoly.Edge.band_down
#print axioms WordBases.Pieces.WindowPoly.Edge.band_down
#check WordBases.Pieces.WindowPoly.Edge.outer_weak
#print axioms WordBases.Pieces.WindowPoly.Edge.outer_weak
#check WordBases.Pieces.WindowPoly.Edge.outer_gap
#print axioms WordBases.Pieces.WindowPoly.Edge.outer_gap
#check WordBases.Pieces.WindowPoly.Edge.rise_step
#print axioms WordBases.Pieces.WindowPoly.Edge.rise_step
#check WordBases.Pieces.WindowPoly.Edge.rise_boundary
#print axioms WordBases.Pieces.WindowPoly.Edge.rise_boundary
#check WordBases.Pieces.WindowPoly.Edge.weight
#print axioms WordBases.Pieces.WindowPoly.Edge.weight
#check WordBases.Pieces.WindowPoly.Edge.read_inj
#print axioms WordBases.Pieces.WindowPoly.Edge.read_inj
#check WordBases.Pieces.WindowPoly.Edge.recover_light
#print axioms WordBases.Pieces.WindowPoly.Edge.recover_light
#check WordBases.Pieces.WindowPoly.Edge.recover_heavy
#print axioms WordBases.Pieces.WindowPoly.Edge.recover_heavy
#check WordBases.Pieces.WindowPoly.Edge.basis_inj
#print axioms WordBases.Pieces.WindowPoly.Edge.basis_inj
#check WordBases.Pieces.WindowPoly.Edge.extract
#print axioms WordBases.Pieces.WindowPoly.Edge.extract
#check WordBases.Pieces.WindowPoly.Edge.code_row
#print axioms WordBases.Pieces.WindowPoly.Edge.code_row
#check WordBases.Pieces.WindowPoly.Edge.code_top
#print axioms WordBases.Pieces.WindowPoly.Edge.code_top
#check WordBases.Pieces.WindowPoly.Edge.mem_pairs
#print axioms WordBases.Pieces.WindowPoly.Edge.mem_pairs
#check WordBases.Pieces.WindowPoly.Edge.pairs_card
#print axioms WordBases.Pieces.WindowPoly.Edge.pairs_card
#check WordBases.Pieces.WindowPoly.Edge.solution_list
#print axioms WordBases.Pieces.WindowPoly.Edge.solution_list
#check WordBases.Pieces.WindowPoly.Edge.solution_count
#print axioms WordBases.Pieces.WindowPoly.Edge.solution_count
#check WordBases.Pieces.WindowPoly.Edge.initial
#print axioms WordBases.Pieces.WindowPoly.Edge.initial
#check WordBases.Pieces.WindowPoly.Edge.sharp_onset
#print axioms WordBases.Pieces.WindowPoly.Edge.sharp_onset
#check WordBases.Pieces.WindowPoly.Edge.everywhere_lower
#print axioms WordBases.Pieces.WindowPoly.Edge.everywhere_lower
#check WordBases.Pieces.WindowPoly.Edge.choose_gap
#print axioms WordBases.Pieces.WindowPoly.Edge.choose_gap
#check WordBases.Pieces.WindowPoly.Edge.overlap
#print axioms WordBases.Pieces.WindowPoly.Edge.overlap
#check WordBases.Pieces.WindowPoly.Edge.score_iff
#print axioms WordBases.Pieces.WindowPoly.Edge.score_iff
#check WordBases.Pieces.WindowPoly.Edge.Omit.image
#print axioms WordBases.Pieces.WindowPoly.Edge.Omit.image
#check WordBases.Pieces.WindowPoly.Edge.omit_exists
#print axioms WordBases.Pieces.WindowPoly.Edge.omit_exists
#check WordBases.Pieces.WindowPoly.Edge.find_omission
#print axioms WordBases.Pieces.WindowPoly.Edge.find_omission
#check WordBases.Pieces.WindowPoly.Edge.Omit.absolute
#print axioms WordBases.Pieces.WindowPoly.Edge.Omit.absolute
#check WordBases.Pieces.WindowPoly.Edge.Omit.score_det
#print axioms WordBases.Pieces.WindowPoly.Edge.Omit.score_det
#check WordBases.Pieces.WindowPoly.Edge.back_square
#print axioms WordBases.Pieces.WindowPoly.Edge.back_square
#check WordBases.Pieces.WindowPoly.Edge.realize
#print axioms WordBases.Pieces.WindowPoly.Edge.realize
#check WordBases.Pieces.WindowPoly.Edge.complete
#print axioms WordBases.Pieces.WindowPoly.Edge.complete
#check WordBases.Pieces.WindowPoly.Edge.rise_nonneg
#print axioms WordBases.Pieces.WindowPoly.Edge.rise_nonneg
#check WordBases.Pieces.WindowPoly.Edge.rise_margin
#print axioms WordBases.Pieces.WindowPoly.Edge.rise_margin
#check WordBases.Pieces.WindowPoly.Edge.outside
#print axioms WordBases.Pieces.WindowPoly.Edge.outside
#check WordBases.Pieces.WindowPoly.Edge.Omit.light_bound
#print axioms WordBases.Pieces.WindowPoly.Edge.Omit.light_bound
#check WordBases.Pieces.WindowPoly.Edge.shifted_step
#print axioms WordBases.Pieces.WindowPoly.Edge.shifted_step
#check WordBases.Pieces.WindowPoly.Edge.band_step
#print axioms WordBases.Pieces.WindowPoly.Edge.band_step
#check WordBases.Pieces.WindowPoly.Edge.response_sub
#print axioms WordBases.Pieces.WindowPoly.Edge.response_sub
#check WordBases.Pieces.WindowPoly.Edge.shifted_response
#print axioms WordBases.Pieces.WindowPoly.Edge.shifted_response
#check WordBases.Pieces.WindowPoly.Edge.light_row
#print axioms WordBases.Pieces.WindowPoly.Edge.light_row
#check WordBases.Pieces.WindowPoly.Edge.light_response
#print axioms WordBases.Pieces.WindowPoly.Edge.light_response
#check WordBases.Pieces.WindowPoly.Path.Chain.before_high
#print axioms WordBases.Pieces.WindowPoly.Path.Chain.before_high
#check WordBases.Pieces.WindowPoly.Path.Chain.before_left
#print axioms WordBases.Pieces.WindowPoly.Path.Chain.before_left
#check WordBases.Pieces.WindowPoly.Path.Chain.before_right
#print axioms WordBases.Pieces.WindowPoly.Path.Chain.before_right
#check WordBases.Pieces.WindowPoly.Path.move_mono
#print axioms WordBases.Pieces.WindowPoly.Path.move_mono
#check WordBases.Pieces.WindowPoly.Path.move_lt
#print axioms WordBases.Pieces.WindowPoly.Path.move_lt
#check WordBases.Pieces.WindowPoly.Path.move_gt
#print axioms WordBases.Pieces.WindowPoly.Path.move_gt
#check WordBases.Pieces.WindowPoly.Path.prev_iff
#print axioms WordBases.Pieces.WindowPoly.Path.prev_iff
#check WordBases.Pieces.WindowPoly.Path.ends_gap
#print axioms WordBases.Pieces.WindowPoly.Path.ends_gap
#check WordBases.Pieces.WindowPoly.Path.ends_other
#print axioms WordBases.Pieces.WindowPoly.Path.ends_other
#check WordBases.Pieces.WindowPoly.Path.ends_prev
#print axioms WordBases.Pieces.WindowPoly.Path.ends_prev
#check WordBases.Pieces.WindowPoly.Path.ends_length
#print axioms WordBases.Pieces.WindowPoly.Path.ends_length
#check WordBases.Pieces.WindowPoly.Path.cumulative_det
#print axioms WordBases.Pieces.WindowPoly.Path.cumulative_det
#check WordBases.Pieces.WindowPoly.Path.setup_unit
#print axioms WordBases.Pieces.WindowPoly.Path.setup_unit
#check WordBases.Pieces.WindowPoly.Path.transform
#print axioms WordBases.Pieces.WindowPoly.Path.transform
#check WordBases.Pieces.WindowPoly.Path.heavy_row
#print axioms WordBases.Pieces.WindowPoly.Path.heavy_row
#check WordBases.Pieces.WindowPoly.Path.light_terms
#print axioms WordBases.Pieces.WindowPoly.Path.light_terms
#check WordBases.Pieces.WindowPoly.Path.light_row
#print axioms WordBases.Pieces.WindowPoly.Path.light_row
#check WordBases.Pieces.WindowPoly.Path.distribution
#print axioms WordBases.Pieces.WindowPoly.Path.distribution
#check WordBases.Pieces.WindowPoly.Path.initial
#print axioms WordBases.Pieces.WindowPoly.Path.initial
#check WordBases.Pieces.WindowPoly.Path.translate
#print axioms WordBases.Pieces.WindowPoly.Path.translate
#check WordBases.Pieces.WindowPoly.Path.Chain.room
#print axioms WordBases.Pieces.WindowPoly.Path.Chain.room
#check WordBases.Pieces.WindowPoly.Path.support
#print axioms WordBases.Pieces.WindowPoly.Path.support
#check WordBases.Pieces.WindowPoly.Path.unique_max
#print axioms WordBases.Pieces.WindowPoly.Path.unique_max
#check WordBases.Pieces.WindowPoly.Path.everywhere_lower
#print axioms WordBases.Pieces.WindowPoly.Path.everywhere_lower
#check WordBases.Pieces.WindowPoly.Path.Split.key_inj
#print axioms WordBases.Pieces.WindowPoly.Path.Split.key_inj
#check WordBases.Pieces.WindowPoly.Path.Split.no_key
#print axioms WordBases.Pieces.WindowPoly.Path.Split.no_key
#check WordBases.Pieces.WindowPoly.Path.Split.index_inj
#print axioms WordBases.Pieces.WindowPoly.Path.Split.index_inj
#check WordBases.Pieces.WindowPoly.Path.Split.index_bounded
#print axioms WordBases.Pieces.WindowPoly.Path.Split.index_bounded
#check WordBases.Pieces.WindowPoly.Path.Split.reduce
#print axioms WordBases.Pieces.WindowPoly.Path.Split.reduce
#check WordBases.Pieces.WindowPoly.Path.Bounded.sub
#print axioms WordBases.Pieces.WindowPoly.Path.Bounded.sub
#check WordBases.Pieces.WindowPoly.Path.missing_card
#print axioms WordBases.Pieces.WindowPoly.Path.missing_card
#check WordBases.Pieces.WindowPoly.Path.split_of_cuts
#print axioms WordBases.Pieces.WindowPoly.Path.split_of_cuts
#check WordBases.Pieces.WindowPoly.Path.split_of_edges
#print axioms WordBases.Pieces.WindowPoly.Path.split_of_edges
#check WordBases.Pieces.WindowPoly.Path.Split.cover
#print axioms WordBases.Pieces.WindowPoly.Path.Split.cover
#check WordBases.Pieces.WindowPoly.Path.Split.make_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Split.make_eq
#check WordBases.Pieces.WindowPoly.Path.mono_eq
#print axioms WordBases.Pieces.WindowPoly.Path.mono_eq
#check WordBases.Pieces.WindowPoly.Path.recover_light
#print axioms WordBases.Pieces.WindowPoly.Path.recover_light
#check WordBases.Pieces.WindowPoly.Path.recover_heavy
#print axioms WordBases.Pieces.WindowPoly.Path.recover_heavy
#check WordBases.Pieces.WindowPoly.Path.recover_sets
#print axioms WordBases.Pieces.WindowPoly.Path.recover_sets
#check WordBases.Pieces.WindowPoly.Path.Chain.past
#print axioms WordBases.Pieces.WindowPoly.Path.Chain.past
#check WordBases.Pieces.WindowPoly.Path.Chain.to_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Chain.to_gap
#check WordBases.Pieces.WindowPoly.Path.Chain.ends_strict
#print axioms WordBases.Pieces.WindowPoly.Path.Chain.ends_strict
#check WordBases.Pieces.WindowPoly.Path.Chain.ends_range
#print axioms WordBases.Pieces.WindowPoly.Path.Chain.ends_range
#check WordBases.Pieces.WindowPoly.Path.Chain.cuts_range
#print axioms WordBases.Pieces.WindowPoly.Path.Chain.cuts_range
#check WordBases.Pieces.WindowPoly.Path.Chain.fits
#print axioms WordBases.Pieces.WindowPoly.Path.Chain.fits
#check WordBases.Pieces.WindowPoly.Path.Chain.expand
#print axioms WordBases.Pieces.WindowPoly.Path.Chain.expand
#check WordBases.Pieces.WindowPoly.Path.diff_det
#print axioms WordBases.Pieces.WindowPoly.Path.diff_det
#check WordBases.Pieces.WindowPoly.Path.subtract_rows
#print axioms WordBases.Pieces.WindowPoly.Path.subtract_rows
#check WordBases.Pieces.WindowPoly.Path.leave_first
#print axioms WordBases.Pieces.WindowPoly.Path.leave_first
#check WordBases.Pieces.WindowPoly.Path.compact_det
#print axioms WordBases.Pieces.WindowPoly.Path.compact_det
#check WordBases.Pieces.WindowPoly.Path.separated
#print axioms WordBases.Pieces.WindowPoly.Path.separated
#check WordBases.Pieces.WindowPoly.Path.located
#print axioms WordBases.Pieces.WindowPoly.Path.located
#check WordBases.Pieces.WindowPoly.Path.unique_location
#print axioms WordBases.Pieces.WindowPoly.Path.unique_location
#check WordBases.Pieces.WindowPoly.Path.join_even
#print axioms WordBases.Pieces.WindowPoly.Path.join_even
#check WordBases.Pieces.WindowPoly.Path.join_odd
#print axioms WordBases.Pieces.WindowPoly.Path.join_odd
#check WordBases.Pieces.WindowPoly.Path.Chain.join_sorted
#print axioms WordBases.Pieces.WindowPoly.Path.Chain.join_sorted
#check WordBases.Pieces.WindowPoly.Path.Chain.join_back
#print axioms WordBases.Pieces.WindowPoly.Path.Chain.join_back
#check WordBases.Pieces.WindowPoly.Path.join_slots
#print axioms WordBases.Pieces.WindowPoly.Path.join_slots
#check WordBases.Pieces.WindowPoly.Path.diag_inj
#print axioms WordBases.Pieces.WindowPoly.Path.diag_inj
#check WordBases.Pieces.WindowPoly.Path.diag_of_codes
#print axioms WordBases.Pieces.WindowPoly.Path.diag_of_codes
#check WordBases.Pieces.WindowPoly.Path.pattern_sound
#print axioms WordBases.Pieces.WindowPoly.Path.pattern_sound
#check WordBases.Pieces.WindowPoly.Path.pattern_inj
#print axioms WordBases.Pieces.WindowPoly.Path.pattern_inj
#check WordBases.Pieces.WindowPoly.Path.sorted_copy
#print axioms WordBases.Pieces.WindowPoly.Path.sorted_copy
#check WordBases.Pieces.WindowPoly.Path.canonical
#print axioms WordBases.Pieces.WindowPoly.Path.canonical
#check WordBases.Pieces.WindowPoly.Path.pattern_complete
#print axioms WordBases.Pieces.WindowPoly.Path.pattern_complete
#check WordBases.Pieces.WindowPoly.Path.level_count
#print axioms WordBases.Pieces.WindowPoly.Path.level_count
#check WordBases.Pieces.WindowPoly.Path.Fits.strict
#print axioms WordBases.Pieces.WindowPoly.Path.Fits.strict
#check WordBases.Pieces.WindowPoly.Path.Fits.unique
#print axioms WordBases.Pieces.WindowPoly.Path.Fits.unique
#check WordBases.Pieces.WindowPoly.Path.Fits.pivots
#print axioms WordBases.Pieces.WindowPoly.Path.Fits.pivots
#check WordBases.Pieces.WindowPoly.Path.fits_of_cofactor
#print axioms WordBases.Pieces.WindowPoly.Path.fits_of_cofactor
#check WordBases.Pieces.WindowPoly.Path.Fits.signed
#print axioms WordBases.Pieces.WindowPoly.Path.Fits.signed
#check WordBases.Pieces.WindowPoly.Path.no_fit
#print axioms WordBases.Pieces.WindowPoly.Path.no_fit
#check WordBases.Pieces.WindowPoly.Path.gap_iff
#print axioms WordBases.Pieces.WindowPoly.Path.gap_iff
#check WordBases.Pieces.WindowPoly.Path.positive_sub
#print axioms WordBases.Pieces.WindowPoly.Path.positive_sub
#check WordBases.Pieces.WindowPoly.Path.words_inj
#print axioms WordBases.Pieces.WindowPoly.Path.words_inj
#check WordBases.Pieces.WindowPoly.Path.lists_pool
#print axioms WordBases.Pieces.WindowPoly.Path.lists_pool
#check WordBases.Pieces.WindowPoly.Path.pool_count
#print axioms WordBases.Pieces.WindowPoly.Path.pool_count
#check WordBases.Pieces.WindowPoly.Path.pool_finite
#print axioms WordBases.Pieces.WindowPoly.Path.pool_finite
#check WordBases.Pieces.WindowPoly.Path.end_of_gap
#print axioms WordBases.Pieces.WindowPoly.Path.end_of_gap
#check WordBases.Pieces.WindowPoly.Path.start_pos
#print axioms WordBases.Pieces.WindowPoly.Path.start_pos
#check WordBases.Pieces.WindowPoly.Path.Fits.after_cut
#print axioms WordBases.Pieces.WindowPoly.Path.Fits.after_cut
#check WordBases.Pieces.WindowPoly.Path.before_contract
#print axioms WordBases.Pieces.WindowPoly.Path.before_contract
#check WordBases.Pieces.WindowPoly.Path.contract
#print axioms WordBases.Pieces.WindowPoly.Path.contract
#check WordBases.Pieces.WindowPoly.Path.expand_inj
#print axioms WordBases.Pieces.WindowPoly.Path.expand_inj
#check WordBases.Pieces.WindowPoly.Path.slots
#print axioms WordBases.Pieces.WindowPoly.Path.slots
#check WordBases.Pieces.WindowPoly.Path.tail_bound
#print axioms WordBases.Pieces.WindowPoly.Path.tail_bound
#check WordBases.Pieces.WindowPoly.Path.firsts_exact
#print axioms WordBases.Pieces.WindowPoly.Path.firsts_exact
#check WordBases.Pieces.WindowPoly.Path.lasts_exact
#print axioms WordBases.Pieces.WindowPoly.Path.lasts_exact
#check WordBases.Pieces.WindowPoly.Path.mono_distance
#print axioms WordBases.Pieces.WindowPoly.Path.mono_distance
#check WordBases.Pieces.WindowPoly.Path.Sorted.chain
#print axioms WordBases.Pieces.WindowPoly.Path.Sorted.chain
#check WordBases.Pieces.WindowPoly.Path.subsets_card
#print axioms WordBases.Pieces.WindowPoly.Path.subsets_card
#check WordBases.Pieces.WindowPoly.Path.tuple_count
#print axioms WordBases.Pieces.WindowPoly.Path.tuple_count
#check WordBases.Pieces.WindowPoly.Path.pattern_count
#print axioms WordBases.Pieces.WindowPoly.Path.pattern_count
#check WordBases.Pieces.WindowPoly.Path.upper_sub
#print axioms WordBases.Pieces.WindowPoly.Path.upper_sub
#check WordBases.Pieces.WindowPoly.Path.same_level
#print axioms WordBases.Pieces.WindowPoly.Path.same_level
#check WordBases.Pieces.WindowPoly.Path.upper_zero
#print axioms WordBases.Pieces.WindowPoly.Path.upper_zero
#check WordBases.Pieces.WindowPoly.Path.upper_step
#print axioms WordBases.Pieces.WindowPoly.Path.upper_step
#check WordBases.Pieces.WindowPoly.Path.upper_disjoint
#print axioms WordBases.Pieces.WindowPoly.Path.upper_disjoint
#check WordBases.Pieces.WindowPoly.Path.tail_step
#print axioms WordBases.Pieces.WindowPoly.Path.tail_step
#check WordBases.Pieces.WindowPoly.Path.tails
#print axioms WordBases.Pieces.WindowPoly.Path.tails
#check WordBases.Pieces.WindowPoly.Path.singular_eq
#print axioms WordBases.Pieces.WindowPoly.Path.singular_eq
#check WordBases.Pieces.WindowPoly.Path.singular
#print axioms WordBases.Pieces.WindowPoly.Path.singular
#check WordBases.Pieces.WindowPoly.Path.level_one
#print axioms WordBases.Pieces.WindowPoly.Path.level_one
#check WordBases.Pieces.WindowPoly.Path.light_range
#print axioms WordBases.Pieces.WindowPoly.Path.light_range
#check WordBases.Pieces.WindowPoly.Path.word_weights
#print axioms WordBases.Pieces.WindowPoly.Path.word_weights
#check WordBases.Pieces.WindowPoly.Path.word_small
#print axioms WordBases.Pieces.WindowPoly.Path.word_small
#check WordBases.Pieces.WindowPoly.Path.word_codes
#print axioms WordBases.Pieces.WindowPoly.Path.word_codes
#check WordBases.Pieces.WindowPoly.Path.path_det
#print axioms WordBases.Pieces.WindowPoly.Path.path_det
#check WordBases.Pieces.WindowPoly.Path.determinant_iff
#print axioms WordBases.Pieces.WindowPoly.Path.determinant_iff
#check WordBases.Pieces.WindowPoly.Spare.Folded.lower
#print axioms WordBases.Pieces.WindowPoly.Spare.Folded.lower
#check WordBases.Pieces.WindowPoly.Spare.short_contradiction
#print axioms WordBases.Pieces.WindowPoly.Spare.short_contradiction
#check WordBases.Pieces.WindowPoly.Spare.square_upper
#print axioms WordBases.Pieces.WindowPoly.Spare.square_upper
#check WordBases.Pieces.WindowPoly.Spare.Folded.cap_product
#print axioms WordBases.Pieces.WindowPoly.Spare.Folded.cap_product
#check WordBases.Pieces.WindowPoly.Spare.Folded.mass_product
#print axioms WordBases.Pieces.WindowPoly.Spare.Folded.mass_product
#check WordBases.Pieces.WindowPoly.Spare.Folded.too_large
#print axioms WordBases.Pieces.WindowPoly.Spare.Folded.too_large
#check WordBases.Pieces.WindowPoly.Spare.Span.sorted_diameter
#print axioms WordBases.Pieces.WindowPoly.Spare.Span.sorted_diameter
#check WordBases.Pieces.WindowPoly.Spare.Span.diameter
#print axioms WordBases.Pieces.WindowPoly.Spare.Span.diameter
#check WordBases.Pieces.WindowPoly.Spare.link_side
#print axioms WordBases.Pieces.WindowPoly.Spare.link_side
#check WordBases.Pieces.WindowPoly.Spare.chain_dvd
#print axioms WordBases.Pieces.WindowPoly.Spare.chain_dvd
#check WordBases.Pieces.WindowPoly.Spare.Holes.divides
#print axioms WordBases.Pieces.WindowPoly.Spare.Holes.divides
#check WordBases.Pieces.WindowPoly.Spare.dyadic
#print axioms WordBases.Pieces.WindowPoly.Spare.dyadic
#check WordBases.Pieces.WindowPoly.Spare.reflect_mem
#print axioms WordBases.Pieces.WindowPoly.Spare.reflect_mem
#check WordBases.Pieces.WindowPoly.Spare.reflect_twice
#print axioms WordBases.Pieces.WindowPoly.Spare.reflect_twice
#check WordBases.Pieces.WindowPoly.Spare.Span.mirror
#print axioms WordBases.Pieces.WindowPoly.Spare.Span.mirror
#check WordBases.Pieces.WindowPoly.Spare.Span.permute
#print axioms WordBases.Pieces.WindowPoly.Spare.Span.permute
#check WordBases.Pieces.WindowPoly.Spare.Span.top
#print axioms WordBases.Pieces.WindowPoly.Spare.Span.top
#check WordBases.Pieces.WindowPoly.Spare.Span.one
#print axioms WordBases.Pieces.WindowPoly.Spare.Span.one
#check WordBases.Pieces.WindowPoly.Spare.falling_range
#print axioms WordBases.Pieces.WindowPoly.Spare.falling_range
#check WordBases.Pieces.WindowPoly.Spare.falling_sq
#print axioms WordBases.Pieces.WindowPoly.Spare.falling_sq
#check WordBases.Pieces.WindowPoly.Spare.falling_linear
#print axioms WordBases.Pieces.WindowPoly.Spare.falling_linear
#check WordBases.Pieces.WindowPoly.Spare.Span.sub
#print axioms WordBases.Pieces.WindowPoly.Spare.Span.sub
#check WordBases.Pieces.WindowPoly.Spare.Span.holes
#print axioms WordBases.Pieces.WindowPoly.Spare.Span.holes
#check WordBases.Pieces.WindowPoly.Spare.Holes.where_at
#print axioms WordBases.Pieces.WindowPoly.Spare.Holes.where_at
#check WordBases.Pieces.WindowPoly.Spare.Holes.limits
#print axioms WordBases.Pieces.WindowPoly.Spare.Holes.limits
#check WordBases.Pieces.WindowPoly.Spare.Holes.folded
#print axioms WordBases.Pieces.WindowPoly.Spare.Holes.folded
#check WordBases.Pieces.WindowPoly.Spare.link_choose
#print axioms WordBases.Pieces.WindowPoly.Spare.link_choose
#check WordBases.Pieces.WindowPoly.Spare.link_ratio
#print axioms WordBases.Pieces.WindowPoly.Spare.link_ratio
#check WordBases.Pieces.WindowPoly.Spare.link_trade
#print axioms WordBases.Pieces.WindowPoly.Spare.link_trade
#check WordBases.Pieces.WindowPoly.Spare.link_pow
#print axioms WordBases.Pieces.WindowPoly.Spare.link_pow
#check WordBases.Pieces.WindowPoly.Spare.scale_sq
#print axioms WordBases.Pieces.WindowPoly.Spare.scale_sq
#check WordBases.Pieces.WindowPoly.Spare.exponent_bound
#print axioms WordBases.Pieces.WindowPoly.Spare.exponent_bound
#check WordBases.Pieces.WindowPoly.Spare.mass
#print axioms WordBases.Pieces.WindowPoly.Spare.mass
#check WordBases.Pieces.WindowPoly.Spare.mean_bound
#print axioms WordBases.Pieces.WindowPoly.Spare.mean_bound
#check WordBases.Pieces.WindowPoly.Spare.scaled_abs
#print axioms WordBases.Pieces.WindowPoly.Spare.scaled_abs
#check WordBases.Pieces.WindowPoly.Spare.Rows.scaled_row
#print axioms WordBases.Pieces.WindowPoly.Spare.Rows.scaled_row
#check WordBases.Pieces.WindowPoly.Spare.scaled_tail
#print axioms WordBases.Pieces.WindowPoly.Spare.scaled_tail
#check WordBases.Pieces.WindowPoly.Spare.Rows.factor
#print axioms WordBases.Pieces.WindowPoly.Spare.Rows.factor
#check WordBases.Pieces.WindowPoly.Spare.pad_det
#print axioms WordBases.Pieces.WindowPoly.Spare.pad_det
#check WordBases.Pieces.WindowPoly.Spare.Rows.pad_row
#print axioms WordBases.Pieces.WindowPoly.Spare.Rows.pad_row
#check WordBases.Pieces.WindowPoly.Spare.pad_tail
#print axioms WordBases.Pieces.WindowPoly.Spare.pad_tail
#check WordBases.Pieces.WindowPoly.Spare.label_ok
#print axioms WordBases.Pieces.WindowPoly.Spare.label_ok
#check WordBases.Pieces.WindowPoly.Spare.label_inj
#print axioms WordBases.Pieces.WindowPoly.Spare.label_inj
#check WordBases.Pieces.WindowPoly.Spare.scale_prod
#print axioms WordBases.Pieces.WindowPoly.Spare.scale_prod
#check WordBases.Pieces.WindowPoly.Spare.Holes.factor
#print axioms WordBases.Pieces.WindowPoly.Spare.Holes.factor
#check WordBases.Pieces.WindowPoly.Spare.Holes.product
#print axioms WordBases.Pieces.WindowPoly.Spare.Holes.product
#check WordBases.Pieces.WindowPoly.Spare.Holes.excess
#print axioms WordBases.Pieces.WindowPoly.Spare.Holes.excess
#check WordBases.Pieces.WindowPoly.Spare.Rows.rigidity
#print axioms WordBases.Pieces.WindowPoly.Spare.Rows.rigidity
#check WordBases.Pieces.WindowPoly.Spare.completion_iff
#print axioms WordBases.Pieces.WindowPoly.Spare.completion_iff
#check WordBases.Pieces.WindowPoly.Spare.shift_det
#print axioms WordBases.Pieces.WindowPoly.Spare.shift_det
#check WordBases.Pieces.WindowPoly.Spare.shift_start
#print axioms WordBases.Pieces.WindowPoly.Spare.shift_start
#check WordBases.Pieces.WindowPoly.Spare.shift_next
#print axioms WordBases.Pieces.WindowPoly.Spare.shift_next
#check WordBases.Pieces.WindowPoly.Spare.shifted_coeff
#print axioms WordBases.Pieces.WindowPoly.Spare.shifted_coeff
#check WordBases.Pieces.WindowPoly.Spare.Rows.shift_zero
#print axioms WordBases.Pieces.WindowPoly.Spare.Rows.shift_zero
#check WordBases.Pieces.WindowPoly.Spare.Rows.shift_step
#print axioms WordBases.Pieces.WindowPoly.Spare.Rows.shift_step
#check WordBases.Pieces.WindowPoly.Spare.square_cost
#print axioms WordBases.Pieces.WindowPoly.Spare.square_cost
#check WordBases.Pieces.WindowPoly.Spare.cube_cost
#print axioms WordBases.Pieces.WindowPoly.Spare.cube_cost
#check WordBases.Pieces.WindowPoly.Spare.pull
#print axioms WordBases.Pieces.WindowPoly.Spare.pull
#check WordBases.Pieces.WindowPoly.Spare.two_links
#print axioms WordBases.Pieces.WindowPoly.Spare.two_links
#check WordBases.Pieces.WindowPoly.Spare.three_links
#print axioms WordBases.Pieces.WindowPoly.Spare.three_links
#check WordBases.Pieces.WindowPoly.Spare.cube_pull
#print axioms WordBases.Pieces.WindowPoly.Spare.cube_pull
#check WordBases.Pieces.WindowPoly.Spare.four_links
#print axioms WordBases.Pieces.WindowPoly.Spare.four_links
#check WordBases.Pieces.WindowPoly.Spare.span_first
#print axioms WordBases.Pieces.WindowPoly.Spare.span_first
#check WordBases.Pieces.WindowPoly.Spare.span_quadratic
#print axioms WordBases.Pieces.WindowPoly.Spare.span_quadratic
#check WordBases.Pieces.WindowPoly.Spare.span_dyadic
#print axioms WordBases.Pieces.WindowPoly.Spare.span_dyadic
#check WordBases.Pieces.WindowPoly.Spare.falling_large
#print axioms WordBases.Pieces.WindowPoly.Spare.falling_large
#check WordBases.Pieces.WindowPoly.Spare.endpoint_bound
#print axioms WordBases.Pieces.WindowPoly.Spare.endpoint_bound
#check WordBases.Pieces.WindowPoly.Spare.Rows.left
#print axioms WordBases.Pieces.WindowPoly.Spare.Rows.left
#check WordBases.Pieces.WindowPoly.Spare.Rows.right
#print axioms WordBases.Pieces.WindowPoly.Spare.Rows.right
#check WordBases.Pieces.WindowPoly.Spare.Rows.injective
#print axioms WordBases.Pieces.WindowPoly.Spare.Rows.injective
#check WordBases.Pieces.WindowPoly.Spare.Rows.span
#print axioms WordBases.Pieces.WindowPoly.Spare.Rows.span

/- Interpolation degree and the contraction bijection. -/
#check WordBases.Pieces.WindowPoly.Path.set_bijection
#print axioms WordBases.Pieces.WindowPoly.Path.set_bijection
#check WordBases.Pieces.WindowPoly.Path.Chain.asMap_right
#print axioms WordBases.Pieces.WindowPoly.Path.Chain.asMap_right
#check WordBases.Pieces.WindowPoly.Path.map_bijection
#print axioms WordBases.Pieces.WindowPoly.Path.map_bijection
#check WordBases.Pieces.WindowPoly.Path.level_contraction
#print axioms WordBases.Pieces.WindowPoly.Path.level_contraction
#check WordBases.Pieces.WindowPoly.Path.prev_zero
#print axioms WordBases.Pieces.WindowPoly.Path.prev_zero
#check WordBases.Pieces.WindowPoly.Path.prev_succ
#print axioms WordBases.Pieces.WindowPoly.Path.prev_succ
#check WordBases.Pieces.WindowPoly.Path.widths_sum
#print axioms WordBases.Pieces.WindowPoly.Path.widths_sum
#check WordBases.Pieces.WindowPoly.Path.Chain.prev_le
#print axioms WordBases.Pieces.WindowPoly.Path.Chain.prev_le
#check WordBases.Pieces.WindowPoly.Path.Chain.distances
#print axioms WordBases.Pieces.WindowPoly.Path.Chain.distances
#check WordBases.Pieces.WindowPoly.Path.Chain.recover
#print axioms WordBases.Pieces.WindowPoly.Path.Chain.recover
#check WordBases.Pieces.WindowPoly.Path.Distances.chain
#print axioms WordBases.Pieces.WindowPoly.Path.Distances.chain
#check WordBases.Pieces.WindowPoly.Path.Distances.recover
#print axioms WordBases.Pieces.WindowPoly.Path.Distances.recover
#check WordBases.Pieces.WindowPoly.Path.Contraction.credit_lt
#print axioms WordBases.Pieces.WindowPoly.Path.Contraction.credit_lt
#check WordBases.Pieces.WindowPoly.Path.Contraction.covers
#print axioms WordBases.Pieces.WindowPoly.Path.Contraction.covers
#check WordBases.Pieces.WindowPoly.Path.RightAt.credit_zero
#print axioms WordBases.Pieces.WindowPoly.Path.RightAt.credit_zero
#check WordBases.Pieces.WindowPoly.Path.RightAt.credit_pos
#print axioms WordBases.Pieces.WindowPoly.Path.RightAt.credit_pos
#check WordBases.Pieces.WindowPoly.Path.RightAt.adjust_pos
#print axioms WordBases.Pieces.WindowPoly.Path.RightAt.adjust_pos
#check WordBases.Pieces.WindowPoly.Path.RightAt.last_move
#print axioms WordBases.Pieces.WindowPoly.Path.RightAt.last_move
#check WordBases.Pieces.WindowPoly.Path.RightAt.distances
#print axioms WordBases.Pieces.WindowPoly.Path.RightAt.distances
#check WordBases.Pieces.WindowPoly.Path.Distances.undo
#print axioms WordBases.Pieces.WindowPoly.Path.Distances.undo
#check WordBases.Pieces.WindowPoly.Path.RightAt.drift_at
#print axioms WordBases.Pieces.WindowPoly.Path.RightAt.drift_at
#check WordBases.Pieces.WindowPoly.Path.RightAt.drift_first
#print axioms WordBases.Pieces.WindowPoly.Path.RightAt.drift_first
#check WordBases.Pieces.WindowPoly.Path.RightAt.redo
#print axioms WordBases.Pieces.WindowPoly.Path.RightAt.redo
#check WordBases.Pieces.WindowPoly.Path.bonus_anti
#print axioms WordBases.Pieces.WindowPoly.Path.bonus_anti
#check WordBases.Pieces.WindowPoly.Path.Distances.bonus_le
#print axioms WordBases.Pieces.WindowPoly.Path.Distances.bonus_le
#check WordBases.Pieces.WindowPoly.Path.Distances.before_cap
#print axioms WordBases.Pieces.WindowPoly.Path.Distances.before_cap
#check WordBases.Pieces.WindowPoly.Path.Distances.map
#print axioms WordBases.Pieces.WindowPoly.Path.Distances.map
#check WordBases.Pieces.WindowPoly.Path.Distances.right
#print axioms WordBases.Pieces.WindowPoly.Path.Distances.right
#check WordBases.Pieces.WindowPoly.Path.credit_eq
#print axioms WordBases.Pieces.WindowPoly.Path.credit_eq
#check WordBases.Pieces.WindowPoly.Path.Distances.adjust
#print axioms WordBases.Pieces.WindowPoly.Path.Distances.adjust
#check WordBases.Pieces.WindowPoly.Path.Contraction.index
#print axioms WordBases.Pieces.WindowPoly.Path.Contraction.index
#check WordBases.Pieces.WindowPoly.Path.RightAt.count
#print axioms WordBases.Pieces.WindowPoly.Path.RightAt.count
#check WordBases.Pieces.WindowPoly.Path.RightAt.unique
#print axioms WordBases.Pieces.WindowPoly.Path.RightAt.unique
#check WordBases.Pieces.WindowPoly.Path.first_at
#print axioms WordBases.Pieces.WindowPoly.Path.first_at
#check WordBases.Pieces.WindowPoly.Path.mono_first
#print axioms WordBases.Pieces.WindowPoly.Path.mono_first
#check WordBases.Pieces.WindowPoly.Path.mono_before
#print axioms WordBases.Pieces.WindowPoly.Path.mono_before
#check WordBases.Pieces.WindowPoly.Path.before_mono
#print axioms WordBases.Pieces.WindowPoly.Path.before_mono
#check WordBases.Pieces.WindowPoly.Path.right_image
#print axioms WordBases.Pieces.WindowPoly.Path.right_image
#check WordBases.Pieces.WindowPoly.Path.marked_count
#print axioms WordBases.Pieces.WindowPoly.Path.marked_count
#check WordBases.Pieces.WindowPoly.Path.count_moves
#print axioms WordBases.Pieces.WindowPoly.Path.count_moves
#check WordBases.Pieces.WindowPoly.Path.count_gap
#print axioms WordBases.Pieces.WindowPoly.Path.count_gap
#check WordBases.Pieces.WindowPoly.Path.move_uniform
#print axioms WordBases.Pieces.WindowPoly.Path.move_uniform
#check WordBases.Pieces.WindowPoly.Path.byGap_iff
#print axioms WordBases.Pieces.WindowPoly.Path.byGap_iff
#check WordBases.Pieces.WindowPoly.Path.preserves
#print axioms WordBases.Pieces.WindowPoly.Path.preserves
#check WordBases.Pieces.WindowPoly.Path.contraction_count
#print axioms WordBases.Pieces.WindowPoly.Path.contraction_count
#check WordBases.Pieces.WindowPoly.Spare.corner
#print axioms WordBases.Pieces.WindowPoly.Spare.corner
#check WordBases.Pieces.WindowPoly.Spare.prepend_zero
#print axioms WordBases.Pieces.WindowPoly.Spare.prepend_zero
#check WordBases.Pieces.WindowPoly.Spare.prepend_succ
#print axioms WordBases.Pieces.WindowPoly.Spare.prepend_succ
#check WordBases.Pieces.WindowPoly.Spare.diag_cofactor
#print axioms WordBases.Pieces.WindowPoly.Spare.diag_cofactor
#check WordBases.Pieces.WindowPoly.Spare.Interpolates.linear
#print axioms WordBases.Pieces.WindowPoly.Spare.Interpolates.linear
#check WordBases.Pieces.WindowPoly.Spare.degree_iff
#print axioms WordBases.Pieces.WindowPoly.Spare.degree_iff
#check WordBases.Pieces.WindowPoly.Spare.beyond
#print axioms WordBases.Pieces.WindowPoly.Spare.beyond
#check WordBases.Pieces.WindowPoly.Spare.Interpolates.weaken
#print axioms WordBases.Pieces.WindowPoly.Spare.Interpolates.weaken
#check WordBases.Pieces.WindowPoly.Spare.grid
#print axioms WordBases.Pieces.WindowPoly.Spare.grid
#check WordBases.Pieces.WindowPoly.Spare.interpolate_short
#print axioms WordBases.Pieces.WindowPoly.Spare.interpolate_short
#check WordBases.Pieces.WindowPoly.Spare.origin_iff
#print axioms WordBases.Pieces.WindowPoly.Spare.origin_iff
#check WordBases.Pieces.WindowPoly.Spare.IntegerValued.translate
#print axioms WordBases.Pieces.WindowPoly.Spare.IntegerValued.translate
#check WordBases.Pieces.WindowPoly.Spare.translate_iff
#print axioms WordBases.Pieces.WindowPoly.Spare.translate_iff
#check WordBases.Pieces.WindowPoly.Spare.normalize
#print axioms WordBases.Pieces.WindowPoly.Spare.normalize
#check WordBases.Pieces.WindowPoly.Spare.span_iff
#print axioms WordBases.Pieces.WindowPoly.Spare.span_iff
#check WordBases.Pieces.WindowPoly.Spare.interpolation_iff
#print axioms WordBases.Pieces.WindowPoly.Spare.interpolation_iff
#check WordBases.Pieces.WindowPoly.Spare.IntegerValued.differences
#print axioms WordBases.Pieces.WindowPoly.Spare.IntegerValued.differences
#check WordBases.Pieces.WindowPoly.Spare.evaluate_newton
#print axioms WordBases.Pieces.WindowPoly.Spare.evaluate_newton
#check WordBases.Pieces.WindowPoly.Spare.IntegerValued.coordinates
#print axioms WordBases.Pieces.WindowPoly.Spare.IntegerValued.coordinates
#check WordBases.Pieces.WindowPoly.Spare.build_origin
#print axioms WordBases.Pieces.WindowPoly.Spare.build_origin
#check WordBases.Pieces.WindowPoly.Spare.build_at
#print axioms WordBases.Pieces.WindowPoly.Spare.build_at
#check WordBases.Pieces.WindowPoly.Spare.falling_degree
#print axioms WordBases.Pieces.WindowPoly.Spare.falling_degree
#check WordBases.Pieces.WindowPoly.Spare.falling_nat
#print axioms WordBases.Pieces.WindowPoly.Spare.falling_nat
#check WordBases.Pieces.WindowPoly.Spare.falling_neg
#print axioms WordBases.Pieces.WindowPoly.Spare.falling_neg
#check WordBases.Pieces.WindowPoly.Spare.falling_integral
#print axioms WordBases.Pieces.WindowPoly.Spare.falling_integral
#check WordBases.Pieces.WindowPoly.Spare.build_degree
#print axioms WordBases.Pieces.WindowPoly.Spare.build_degree
#check WordBases.Pieces.WindowPoly.Spare.build_integral
#print axioms WordBases.Pieces.WindowPoly.Spare.build_integral
#check WordBases.Pieces.WindowPoly.Spare.prepend_det
#print axioms WordBases.Pieces.WindowPoly.Spare.prepend_det
#check WordBases.Pieces.WindowPoly.Spare.closing_det
#print axioms WordBases.Pieces.WindowPoly.Spare.closing_det
#check WordBases.Pieces.WindowPoly.Spare.eval_iff
#print axioms WordBases.Pieces.WindowPoly.Spare.eval_iff
#check WordBases.Pieces.WindowPoly.Spare.delta_iter
#print axioms WordBases.Pieces.WindowPoly.Spare.delta_iter
#check WordBases.Pieces.WindowPoly.Spare.delta_newton
#print axioms WordBases.Pieces.WindowPoly.Spare.delta_newton
#check WordBases.Pieces.WindowPoly.Spare.delta_right
#print axioms WordBases.Pieces.WindowPoly.Spare.delta_right
#check WordBases.Pieces.WindowPoly.Spare.delta_zero
#print axioms WordBases.Pieces.WindowPoly.Spare.delta_zero
#check WordBases.Pieces.WindowPoly.Spare.delta_fill
#print axioms WordBases.Pieces.WindowPoly.Spare.delta_fill
#check WordBases.Pieces.WindowPoly.Spare.mem_visible
#print axioms WordBases.Pieces.WindowPoly.Spare.mem_visible
#check WordBases.Pieces.WindowPoly.Spare.delta_sub
#print axioms WordBases.Pieces.WindowPoly.Spare.delta_sub
#check WordBases.Pieces.WindowPoly.Spare.system_iff
#print axioms WordBases.Pieces.WindowPoly.Spare.system_iff
#check WordBases.Pieces.WindowPoly.Spare.repair_iff
#print axioms WordBases.Pieces.WindowPoly.Spare.repair_iff
#check WordBases.Pieces.WindowPoly.Spare.last_iff
#print axioms WordBases.Pieces.WindowPoly.Spare.last_iff
#check WordBases.Pieces.WindowPoly.Spare.lucas_unit
#print axioms WordBases.Pieces.WindowPoly.Spare.lucas_unit
#check WordBases.Pieces.WindowPoly.Spare.power_gcd
#print axioms WordBases.Pieces.WindowPoly.Spare.power_gcd
#check WordBases.Pieces.WindowPoly.Spare.power_interp
#print axioms WordBases.Pieces.WindowPoly.Spare.power_interp
#check WordBases.Pieces.WindowPoly.Spare.visible_bounds
#print axioms WordBases.Pieces.WindowPoly.Spare.visible_bounds
#check WordBases.Pieces.WindowPoly.Spare.power_sharp
#print axioms WordBases.Pieces.WindowPoly.Spare.power_sharp
#check WordBases.Pieces.WindowPoly.Spare.unbounded
#print axioms WordBases.Pieces.WindowPoly.Spare.unbounded
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.adjacent_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.adjacent_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.twice
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.twice
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.three_span
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.three_span
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.three_score
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.three_score
#check WordBases.Pieces.WindowPoly.Path.Shift.outside
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.outside
#check WordBases.Pieces.WindowPoly.Path.Shift.Full.reaches
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Full.reaches
#check WordBases.Pieces.WindowPoly.Path.Shift.find_interval
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.find_interval
#check WordBases.Pieces.WindowPoly.Path.Shift.full_of_unit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.full_of_unit
#check WordBases.Pieces.WindowPoly.Path.Shift.arrival_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.arrival_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.coeff_abs
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.coeff_abs
#check WordBases.Pieces.WindowPoly.Path.Shift.axes_det
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.axes_det
#check WordBases.Pieces.WindowPoly.Path.Shift.step_axes
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.step_axes
#check WordBases.Pieces.WindowPoly.Path.Shift.point_axes
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.point_axes
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.C_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.C_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.barrier_sound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.barrier_sound
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.blocks_sound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.blocks_sound
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.even_ok
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.even_ok
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.even_read
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.even_read
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.odd_span
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.odd_span
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.odd_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.odd_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.odd_ok
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.odd_ok
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.odd_read
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.odd_read
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.verified
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.verified
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Gate.reduced
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Gate.reduced
#check WordBases.Pieces.WindowPoly.Path.Shift.isolated
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.isolated
#check WordBases.Pieces.WindowPoly.Path.Shift.parallel
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.parallel
#check WordBases.Pieces.WindowPoly.Path.Shift.distance
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.distance
#check WordBases.Pieces.WindowPoly.Path.Shift.unique_cut
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.unique_cut
#check WordBases.Pieces.WindowPoly.Path.Shift.width_odd
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.width_odd
#check WordBases.Pieces.WindowPoly.Path.Shift.balance
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.balance
#check WordBases.Pieces.WindowPoly.Path.Shift.adjacent
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.adjacent
#check WordBases.Pieces.WindowPoly.Path.Shift.core_span
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.core_span
#check WordBases.Pieces.WindowPoly.Path.Shift.core_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.core_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.first_list
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.first_list
#check WordBases.Pieces.WindowPoly.Path.Shift.first_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.first_count
#check WordBases.Pieces.WindowPoly.Path.Shift.cap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.cap
#check WordBases.Pieces.WindowPoly.Path.Shift.finite_keys
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.finite_keys
#check WordBases.Pieces.WindowPoly.Path.Shift.count_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.count_step
#check WordBases.Pieces.WindowPoly.Path.Shift.count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.count
#check WordBases.Pieces.WindowPoly.Path.Shift.growth
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.growth
#check WordBases.Pieces.WindowPoly.Path.Shift.size
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.size
#check WordBases.Pieces.WindowPoly.Path.Shift.front
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.front
#check WordBases.Pieces.WindowPoly.Path.Shift.back
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.back
#check WordBases.Pieces.WindowPoly.Path.Shift.compact_window
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.compact_window
#check WordBases.Pieces.WindowPoly.Path.Shift.lift_codes
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.lift_codes
#check WordBases.Pieces.WindowPoly.Path.Shift.diag_inj
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.diag_inj
#check WordBases.Pieces.WindowPoly.Path.Shift.diag_of_codes
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.diag_of_codes
#check WordBases.Pieces.WindowPoly.Path.Shift.canonical
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.canonical
#check WordBases.Pieces.WindowPoly.Path.Shift.realizes
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.realizes
#check WordBases.Pieces.WindowPoly.Path.Shift.coordinates
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.coordinates
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.small_rows
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.small_rows
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.update
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.update
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.linear
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.linear
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.expand
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.expand
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.external_value
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.external_value
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.external
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.external
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.heavy_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.heavy_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.none
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.none
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.all_offsets
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.all_offsets
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.count
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.middle
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.middle
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.large
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.large
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.value_at
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.value_at
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.response_value
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.response_value
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.response_join
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.response_join
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.cross_det
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.cross_det
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.binomial_min
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.binomial_min
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.sign_sq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.sign_sq
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.reconstruct
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.reconstruct
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.at_edge
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.at_edge
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.gains
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.gains
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.convex
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.convex
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.minimum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.minimum
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.order_inj
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.order_inj
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.label_order
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.label_order
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.reduce
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.reduce
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.omission
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.omission
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.sign_abs
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.sign_abs
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.difference
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.difference
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.diff_formula
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.diff_formula
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.slope_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.slope_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Double.slope_initial
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Double.slope_initial
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.Center.outside
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.Center.outside
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.Center.closed
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.Center.closed
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.Center.hit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.Center.hit
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.Center.read
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.Center.read
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.enclose_read
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.enclose_read
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.count_by
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.count_by
#check WordBases.Pieces.WindowPoly.Path.Shift.central_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.central_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.squares
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.squares
#check WordBases.Pieces.WindowPoly.Path.Shift.sixteen
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.sixteen
#check WordBases.Pieces.WindowPoly.Path.Shift.example_65
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.example_65
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.line_odd
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.line_odd
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.ratio_low
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.ratio_low
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.simultaneous_factors
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.simultaneous_factors
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.factors
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.factors
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.left_fence
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.left_fence
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.right_fence
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.right_fence
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.constant_fence
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.constant_fence
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.fence
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.fence
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.run_at
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.run_at
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Gate.inner_false
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Gate.inner_false
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Gate.middle_false
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Gate.middle_false
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Gate.stop
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Gate.stop
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.ok128
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.ok128
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.ok256
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.ok256
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.ok1280
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.ok1280
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.basic_ok
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.basic_ok
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.basic_diff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.basic_diff
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.four
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.four
#check WordBases.Pieces.WindowPoly.Path.Shift.frame_inj
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.frame_inj
#check WordBases.Pieces.WindowPoly.Path.Shift.last_span
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.last_span
#check WordBases.Pieces.WindowPoly.Path.Shift.frame_span
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.frame_span
#check WordBases.Pieces.WindowPoly.Path.Shift.frame_positive
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.frame_positive
#check WordBases.Pieces.WindowPoly.Path.Shift.frame_tally
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.frame_tally
#check WordBases.Pieces.WindowPoly.Path.Shift.frame_key
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.frame_key
#check WordBases.Pieces.WindowPoly.Path.Shift.gap_sum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.gap_sum
#check WordBases.Pieces.WindowPoly.Path.Shift.gap_det
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.gap_det
#check WordBases.Pieces.WindowPoly.Path.Shift.window
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.window
#check WordBases.Pieces.WindowPoly.Path.Shift.coding
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.coding
#check WordBases.Pieces.WindowPoly.Path.Shift.info
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.info
#check WordBases.Pieces.WindowPoly.Path.Shift.full_chain
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.full_chain
#check WordBases.Pieces.WindowPoly.Path.Shift.read
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.read
#check WordBases.Pieces.WindowPoly.Path.Shift.encode_inj
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.encode_inj
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.weighted
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.weighted
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.decay
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.decay
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Test.bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Test.bound
#check WordBases.Pieces.WindowPoly.Path.Shift.sorted_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.sorted_count
#check WordBases.Pieces.WindowPoly.Path.Shift.choices_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.choices_count
#check WordBases.Pieces.WindowPoly.Path.Shift.sample_inj
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.sample_inj
#check WordBases.Pieces.WindowPoly.Path.Shift.lower_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.lower_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.six_family
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.six_family
#check WordBases.Pieces.WindowPoly.Path.Shift.edge_last
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.edge_last
#check WordBases.Pieces.WindowPoly.Path.Shift.Boundary.new
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Boundary.new
#check WordBases.Pieces.WindowPoly.Path.Shift.inherited
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.inherited
#check WordBases.Pieces.WindowPoly.Path.Shift.corner
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.corner
#check WordBases.Pieces.WindowPoly.Path.Shift.top_coeff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.top_coeff
#check WordBases.Pieces.WindowPoly.Path.Shift.indicators
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.indicators
#check WordBases.Pieces.WindowPoly.Path.Shift.minor
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.minor
#check WordBases.Pieces.WindowPoly.Path.Shift.Full.signed
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Full.signed
#check WordBases.Pieces.WindowPoly.Path.Shift.Full.magnitude
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Full.magnitude
#check WordBases.Pieces.WindowPoly.Path.Shift.mark_start
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.mark_start
#check WordBases.Pieces.WindowPoly.Path.Shift.mark_end
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.mark_end
#check WordBases.Pieces.WindowPoly.Path.Shift.mark_read
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.mark_read
#check WordBases.Pieces.WindowPoly.Path.Shift.mark_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.mark_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.outer_span
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.outer_span
#check WordBases.Pieces.WindowPoly.Path.Shift.outer_inner
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.outer_inner
#check WordBases.Pieces.WindowPoly.Path.Shift.outer_inj
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.outer_inj
#check WordBases.Pieces.WindowPoly.Path.Shift.pad_row
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.pad_row
#check WordBases.Pieces.WindowPoly.Path.Shift.pad_high
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.pad_high
#check WordBases.Pieces.WindowPoly.Path.Shift.pad_det
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.pad_det
#check WordBases.Pieces.WindowPoly.Path.Shift.pad_high_axes
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.pad_high_axes
#check WordBases.Pieces.WindowPoly.Path.Shift.pad_low_axes
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.pad_low_axes
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.half
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.half
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Good.fold
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Good.fold
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Good.endpoint
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Good.endpoint
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Good.big
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Good.big
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Good.dvd
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Good.dvd
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Live.turn
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Live.turn
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Live.swap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Live.swap
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.exponential
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.exponential
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.spread
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.spread
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.narrow
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.narrow
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.below_prime
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.below_prime
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.prime_factor
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.prime_factor
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Gate.near
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Gate.near
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.bridge_sound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.bridge_sound
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.primes_first
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.primes_first
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.primes_next
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.primes_next
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Gate.reduce
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Gate.reduce
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.data_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.data_count
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.wrap_ok
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.wrap_ok
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.wrap_read
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.wrap_read
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.many_even
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.many_even
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.many_odd
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.many_odd
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.five
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.five
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.mono_choose
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.mono_choose
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.step_ratio
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.step_ratio
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.ratio_down
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.ratio_down
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.compare_pow
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.compare_pow
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.adjacent_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.adjacent_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.reflected_alt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.reflected_alt
#check WordBases.Pieces.WindowPoly.Path.Shift.Span.reflect
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Span.reflect
#check WordBases.Pieces.WindowPoly.Path.Shift.Span.reflect_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Span.reflect_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Span.cancel
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Span.cancel
#check WordBases.Pieces.WindowPoly.Path.Shift.light_cap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.light_cap
#check WordBases.Pieces.WindowPoly.Path.Shift.lift_weight
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.lift_weight
#check WordBases.Pieces.WindowPoly.Path.Shift.lift_small
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.lift_small
#check WordBases.Pieces.WindowPoly.Path.Shift.shifted_code
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.shifted_code
#check WordBases.Pieces.WindowPoly.Path.Shift.label_row
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.label_row
#check WordBases.Pieces.WindowPoly.Path.Shift.label_det
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.label_det
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.link_divides
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.link_divides
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Gate.test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Gate.test
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Test.down
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Test.down
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Test.small
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Test.small
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Test.product
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Test.product
#check WordBases.Pieces.WindowPoly.Path.Shift.single_det
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.single_det
#check WordBases.Pieces.WindowPoly.Path.Shift.single_none
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.single_none
#check WordBases.Pieces.WindowPoly.Path.Shift.single_all
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.single_all
#check WordBases.Pieces.WindowPoly.Path.Shift.single_one
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.single_one
#check WordBases.Pieces.WindowPoly.Path.Shift.tally_glue
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.tally_glue
#check WordBases.Pieces.WindowPoly.Path.Shift.glue_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.glue_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Span.glue
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Span.glue
#check WordBases.Pieces.WindowPoly.Path.Shift.glue_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.glue_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Span.start
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Span.start
#check WordBases.Pieces.WindowPoly.Path.Shift.Span.asPair_inj
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Span.asPair_inj
#check WordBases.Pieces.WindowPoly.Path.Shift.Span.key
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Span.key
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.line_many
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.line_many
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.simultaneously
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.simultaneously
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.before_four
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.before_four
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.threshold
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.threshold
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.common_width
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.common_width
#check WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.unbounded
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.RangeFamily.unbounded
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Hit.live
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Hit.live
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Hit.width_lt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Hit.width_lt
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Live.prim
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Live.prim
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Live.link
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Live.link
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Live.bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Live.bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Live.different
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Live.different
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Hit.win
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Hit.win
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Live.gate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Live.gate
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Live.small
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Live.small
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.edge_gcd
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.edge_gcd
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.Live.config
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.Live.config
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.small_checked
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.small_checked
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.hit_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.hit_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.score_three
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.score_three
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.only_key
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.only_key
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.first_words
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.first_words
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.total
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.total
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.increment
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.increment
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.between
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.between
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.tilt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.tilt
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.piece_abs
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.piece_abs
#check WordBases.Pieces.WindowPoly.Path.Shift.Triple.two_live
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Triple.two_live
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.link
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.link
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.gap_even
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.gap_even
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.too_wide
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.too_wide
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.thin_lt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.thin_lt
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.active
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.active
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.in_atom
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.in_atom
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.same_vector
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.same_vector
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.left_fixed
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.left_fixed
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.right_fixed
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.right_fixed
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.mass_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.mass_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.atom_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.atom_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.rational_mass
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.rational_mass
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.height_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.height_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.mix_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.mix_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.difference_peak
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.difference_peak
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.separate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.separate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.budget_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.budget_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.budget_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.budget_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.budget_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.budget_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.budget_three
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.budget_three
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.budget_lt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.budget_lt
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.first_inj
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.first_inj
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.width_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.width_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.catalogue_mem
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.catalogue_mem
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.by_first
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.by_first
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.index_ge
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.index_ge
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.tile_inj
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.tile_inj
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.valid_tiles
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.valid_tiles
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.cover_end
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.cover_end
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.vector
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.vector
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Bound.le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Bound.le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.charge
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.charge
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.price_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.price_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.blocked
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.blocked
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.budget_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.budget_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.wide
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.wide
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.cap_strict
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.cap_strict
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.miss
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.miss
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.jac_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.jac_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.jac_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.jac_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.jac_lt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.jac_lt
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.jac_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.jac_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.add_jac
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.add_jac
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.jac_closed
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.jac_closed
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.jac_twice
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.jac_twice
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.jac_pow
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.jac_pow
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.cap_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.cap_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.cap_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.cap_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.cap_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.cap_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.cap_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.cap_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.cap_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.cap_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.cap_drop
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.cap_drop
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.put_inj
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.put_inj
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.card_choices
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.card_choices
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.cons_mem
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.cons_mem
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.mem_choices
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.mem_choices
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.representation
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.representation
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.pairs_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.pairs_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.pairs_finite
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.pairs_finite
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.pairs_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.pairs_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.maximum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.maximum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.maximum_value
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.maximum_value
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.universal
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.universal
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.shift_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.shift_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.number_next
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.number_next
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.diff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.diff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.three_term
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.three_term
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.fib_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.fib_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.strips
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.strips
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.catalogue_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.catalogue_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.at_peak
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.at_peak
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.paired
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.paired
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.const_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.const_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.sharp
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.sharp
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.expand
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.expand
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.reject
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.reject
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.blocked_left
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.blocked_left
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.blocked_right
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.blocked_right
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.only_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.only_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.ends
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.ends
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.thin
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.thin
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.thick
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.thick
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.projection
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.projection
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.matching
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.matching
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.mix_left
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.mix_left
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.mix_right
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.mix_right
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.built
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.built
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.distinct
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.distinct
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.splitSize_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.splitSize_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.hits
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.hits
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.fiber
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.fiber
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.single_split
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.single_split
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.per_height
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.per_height
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.pair_span
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.pair_span
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.adjacent_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.adjacent_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.lo_room
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.lo_room
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.hi_room
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.hi_room
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.contracted
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.contracted
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.contract_inj
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.contract_inj
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.inside_span
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.inside_span
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.inside_inj
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.inside_inj
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.length_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.length_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.short
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.short
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.ample
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.ample
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.total_rate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.total_rate
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.large_height
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.large_height
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.golden
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.golden
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.at_305
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.at_305
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.height_91
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.height_91
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.reversed
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.reversed
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.negate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.negate
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.mirror
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.mirror
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.opposite
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.opposite
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.positive
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.positive
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.mid
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.mid
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.odd_row
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.odd_row
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.factored
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.factored
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.bridge_id
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.bridge_id
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.left_good
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.left_good
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.right_good
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.right_good
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.locate_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.locate_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.pinned
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.pinned
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.group_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.group_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.group_lower
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.group_lower
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.diagonal
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.diagonal
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.double_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.double_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.fib_lower
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.fib_lower
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.raise_ratio
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.raise_ratio
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.reserve
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.reserve
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.absorb
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.absorb
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.separate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.separate
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.mid_span
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.mid_span
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.shell_span
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.shell_span
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.shell_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.shell_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.shell_tally
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.shell_tally
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.shell_key
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.shell_key
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.odd_sum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.odd_sum
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.outside_sum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.outside_sum
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.inside_sum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.inside_sum
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.double_sum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.double_sum
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.room
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.room
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.col
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.col
#check WordBases.Pieces.WindowPoly.Path.Shift.Golden.fibonacci
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Golden.fibonacci
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.extract
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.extract
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.size_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.size_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.abs_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.abs_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.boost_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.boost_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.factor
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.factor
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.Atoms.jump
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.Atoms.jump
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.power_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.power_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.leading
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.leading
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.product
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.product
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.grow
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.grow
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.localize
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.localize
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.clean
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.clean
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.tail_sum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.tail_sum
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.boundary
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.boundary
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.mass_err
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.mass_err
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.before
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.before
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.err_score
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.err_score
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.adjust_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.adjust_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.adjust_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.adjust_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.candidate_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.candidate_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.candidates_finite
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.candidates_finite
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.arrivals_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.arrivals_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.by_light
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.by_light
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.candidate_total
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.candidate_total
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.first_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.first_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.cells_at
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.cells_at
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.cells_miss
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.cells_miss
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.gap_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.gap_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.lengths
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.lengths
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.total
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.total
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.up_to
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.up_to
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.all_cells
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.all_cells
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.whole_prefix
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.whole_prefix
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.at_end
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.at_end
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.score_exclusion
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.score_exclusion
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.no_keys
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.no_keys
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.no_arrivals
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.no_arrivals
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.inherited_only
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.inherited_only
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.exact_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.exact_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.eventual
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.eventual
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.necessary
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.necessary
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.bit_cost
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.bit_cost
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.advance
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.advance
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.radius_next
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.radius_next
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.radius_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.radius_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.limit_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.limit_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.log_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.log_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.log_log_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.log_log_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.necessary_dyadic
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.necessary_dyadic
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.side_mem
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.side_mem
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.value_side
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.value_side
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.collapse_sum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.collapse_sum
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.collapse_mass
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.collapse_mass
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.collapse_pair
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.collapse_pair
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.reflect_sign
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.reflect_sign
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.pair_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.pair_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.ratio
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.ratio
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.big_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.big_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.scale
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.scale
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.shrink
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.shrink
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.Atoms.top
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.Atoms.top
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.Atoms.jumps
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.Atoms.jumps
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.exclude
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.exclude
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.Atoms.endpoint
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.Atoms.endpoint
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.lower_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.lower_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.upper_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.upper_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.gain
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.gain
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.loss
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.loss
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.weight
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.weight
#check WordBases.Pieces.WindowPoly.Path.Shift.Sparse.near
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Sparse.near
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.charge
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.charge
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.small
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.small
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.double
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.double
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.blocked
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.blocked
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.wide
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.wide
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.narrow
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.narrow
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.holds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.holds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.occupied_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.occupied_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.full
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.full
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.common_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.common_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.tile_length
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.tile_length
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.height
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.height
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.fiber_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.fiber_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.mat_inj
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.mat_inj
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.height_add
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.height_add
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.marked_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.marked_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.marked_peak
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.marked_peak
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.room_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.room_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.room_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.room_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.room_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.room_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.room_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.room_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.room_base
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.room_base
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.coeff_next
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.coeff_next
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.room_next
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.room_next
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.trade
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.trade
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.trade_lt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.trade_lt
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.ties
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.ties
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.tilt_below
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.tilt_below
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.third_order
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.third_order
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.pick_expand
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.pick_expand
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.pick_value
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.pick_value
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.pick_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.pick_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.pick_strict
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.pick_strict
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.pick_maximum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.pick_maximum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.plain
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.plain
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.stop
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.stop
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.expand
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.expand
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.reject
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.reject
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.mix_sum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.mix_sum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.mix_value
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.mix_value
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.mix_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.mix_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.mix_lt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.mix_lt
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.mix_sharp
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.mix_sharp
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.tilt_poly
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.tilt_poly
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.paired
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.paired
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.value
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.value
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.limit_all
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.limit_all
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.head_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.head_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.tail
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.tail
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.unique
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.unique
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.vanish
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.vanish
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.column
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.column
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.extend
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.extend
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.shift_sum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.shift_sum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.rec_eval
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.rec_eval
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.empty
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.empty
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.single
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.single
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.rec_peak
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.rec_peak
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.base
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.base
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.none
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.none
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.first
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.first
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.more
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.more
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.sub
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.sub
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.positive
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.positive
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.greater
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.greater
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.twice_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.twice_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.twice
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.twice
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.twice_lt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.twice_lt
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.length_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.length_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.order_one
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.order_one
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.extremal
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.extremal
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.separate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.separate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.budget_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.budget_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.budget_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.budget_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.outer_inner
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.outer_inner
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.decreasing
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.decreasing
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.down
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.down
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.at_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.at_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.strict
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.strict
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.total
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.total
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.weight_split
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.weight_split
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.weight_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.weight_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.factor
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.factor
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.peak_value
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.peak_value
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.maximum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.maximum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.blocked_left
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.blocked_left
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.blocked_right
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.blocked_right
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.only_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.only_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.ends
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.ends
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.thin
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.thin
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.thick
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.thick
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.lower_blocks
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.lower_blocks
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.lower_tail
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.lower_tail
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.lengths
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.lengths
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.attain
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.attain
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.forced_first
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.forced_first
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.forced_second
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.forced_second
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.zeros
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.zeros
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.skip
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.skip
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.at_last
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.at_last
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.twos_recur
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.twos_recur
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.sign_lo
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.sign_lo
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.sign_hi
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.sign_hi
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.sign_cross_lo
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.sign_cross_lo
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.sign_cross_hi
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.sign_cross_hi
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.certify
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.certify
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.translate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.translate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.append_flow
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.append_flow
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.concatenate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.concatenate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.padding
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.padding
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.lip_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.lip_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.cross_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.cross_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.cross_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.cross_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.cross_point
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.cross_point
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.tests_strict
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.tests_strict
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.exact_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.exact_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.exact_fiber
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.exact_fiber
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.prefactor
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.prefactor
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.cross_one
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.cross_one
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.cross_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.cross_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.cross_index
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.cross_index
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.cross_large
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.cross_large
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.cross_base
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.cross_base
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.residue_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.residue_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.face
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.face
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.move_nn
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.move_nn
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.row_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.row_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.col_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.col_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.mem_box
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.mem_box
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.box_length
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.box_length
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.maximizer
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.maximizer
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.peak_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.peak_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.first_pair
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.first_pair
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.first_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.first_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.first_phase
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.first_phase
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.first_tie
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.first_tie
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.dimensions
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.dimensions
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.incoming
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.incoming
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.outgoing
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.outgoing
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.toggle
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.toggle
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.singles_out
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.singles_out
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.singles_in
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.singles_in
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.multiplier
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.multiplier
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.bernoulli
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.bernoulli
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.unbounded
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.unbounded
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.move_entry
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.move_entry
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.move_vanish
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.move_vanish
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.flow_transfer
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.flow_transfer
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.nonneg_rate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.nonneg_rate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.bracketing
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.bracketing
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Switch.sound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Switch.sound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.rho_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.rho_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.spacing_formula
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.spacing_formula
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.exact_rate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.exact_rate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.rho_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.rho_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.le_rho
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.le_rho
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.two_sided
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.two_sided
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.nth_root_limit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.nth_root_limit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.test_residue
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.test_residue
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.zero_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.zero_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.maximizing_pivot
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.maximizing_pivot
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.winner_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.winner_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.unique_winner
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.unique_winner
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.score_strict
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.score_strict
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.base_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.base_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.base_lt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.base_lt
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.above_one
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.above_one
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.finite_winner
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.finite_winner
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.left_min
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.left_min
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.right_min
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.right_min
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Turn.le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Turn.le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.local_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.local_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.at_turn
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.at_turn
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.binomial
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.binomial
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.cells_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.cells_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.expansion
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.expansion
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.maximum_high
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.maximum_high
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.unique_high
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.unique_high
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.neighbors
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.neighbors
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.adjacent
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.adjacent
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.sharp_neighbors
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.sharp_neighbors
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.pivot_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.pivot_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.pivot_optimal
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.pivot_optimal
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.compare_rates
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.compare_rates
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.optimal_unique
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.optimal_unique
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Optimal.eventually
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Optimal.eventually
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.mass_flow
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.mass_flow
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.flow_nil
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.flow_nil
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.flow_cons
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.flow_cons
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.flow_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.flow_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.flow_invalid
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.flow_invalid
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.mass_invalid
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.mass_invalid
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.gap_size
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.gap_size
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.inside_size
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.inside_size
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.periodic_size
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.periodic_size
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.normal.split
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.normal.split
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.normal.last
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.normal.last
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.normal.step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.normal.step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.normal.pair
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.normal.pair
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.flow_nn
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.flow_nn
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.gap_active
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.gap_active
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.cross_nonneg
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.cross_nonneg
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.cross_nonpos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.cross_nonpos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.base_order
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.base_order
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.base_at
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.base_at
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.base_next
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.base_next
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.phase
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.phase
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.exactly_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.exactly_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.threshold_limit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.threshold_limit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.first_value
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.first_value
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.center_lower
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.center_lower
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.start_lower
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.start_lower
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.twins
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.twins
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.inside_lower
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.inside_lower
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.periodic_lower
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.periodic_lower
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.pivot_exists
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.pivot_exists
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Pivot.leftward
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Pivot.leftward
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Pivot.rightward
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Pivot.rightward
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.single_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.single_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.one_inequality
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.one_inequality
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.rationals
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.rationals
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.rational_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.rational_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.root_exists
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.root_exists
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.root_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.root_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.lambda_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.lambda_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.base_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.base_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.table_checked
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.table_checked
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.table_rates
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.table_rates
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.half
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.half
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.clear_rate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.clear_rate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.clear_cross
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.clear_cross
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.scale_rate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.scale_rate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.scale_cross
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.scale_cross
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.pair_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.pair_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.weighted
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.weighted
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.schur
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.schur
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.positive_slope
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.positive_slope
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.turn_exists
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.turn_exists
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.necessary
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.necessary
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.finite_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.finite_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.score_mul
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.score_mul
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.score_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.score_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.slope_mul
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.slope_mul
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.second_mul
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.second_mul
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.increasing
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.increasing
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.invalid
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.invalid
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.endpoints
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.endpoints
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.left_price
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.left_price
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.right_price
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.right_price
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.both
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.both
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.active
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.active
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.switches_checked
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.switches_checked
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.switch_ranges
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.switch_ranges
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.first_switch
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.first_switch
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.score_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.score_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.power_budget
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.power_budget
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.predecessor_line
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.predecessor_line
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.tight_small
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.tight_small
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.transfer_norm
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.transfer_norm
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.crossing_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.crossing_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.threshold_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.threshold_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.threshold_rate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.threshold_rate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.threshold_pair
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.threshold_pair
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.base_growth
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.base_growth
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.rho_growth
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.rho_growth
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.crossing_order
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.crossing_order
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.threshold_order
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.threshold_order
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.two_rate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.two_rate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.upper_fiber
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.upper_fiber
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.energy_nil
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.energy_nil
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.energy_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.energy_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.energy_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.energy_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.mass_nonneg
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.mass_nonneg
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.upper_low
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.upper_low
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Rate.base
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Rate.base
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Rate.at_one
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Rate.at_one
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Rate.twice
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Rate.twice
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Rate.slack
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Rate.slack
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.quadratic_pair
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.quadratic_pair
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Rate.weights
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Rate.weights
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.beats
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.beats
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.violation
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.violation
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.no_extension
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.no_extension
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.aligned
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.aligned
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Ready.le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Ready.le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Ready.save
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Ready.save
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Ready.light
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Ready.light
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Ready.bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Ready.bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.separate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.separate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.budget_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.budget_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.budget_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.budget_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.budget_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.budget_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.strict
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.strict
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.budget_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.budget_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.nonneg
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.nonneg
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.anti
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.anti
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.cap_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.cap_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.cap_gt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.cap_gt
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.cap_succ
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.cap_succ
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.cap_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.cap_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.cap_twice
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.cap_twice
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.cap_next
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.cap_next
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Bound.raw
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Bound.raw
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Bound.less
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Bound.less
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Bound.outer
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Bound.outer
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Bound.paid
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Bound.paid
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.budget_split
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.budget_split
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Bound.wide
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Bound.wide
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.base_one
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.base_one
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.companion
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.companion
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.eventually_loses
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.eventually_loses
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.bounded_loss
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.bounded_loss
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.critical_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.critical_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.increasing_P
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.increasing_P
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.critical_lt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.critical_lt
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.critical_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.critical_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.critical_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.critical_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.critical_bracket
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.critical_bracket
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.separated
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.separated
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.D_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.D_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.D_one
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.D_one
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.D_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.D_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.major
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.major
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.D_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.D_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.D_next
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.D_next
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.D_recur
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.D_recur
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.strict_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.strict_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.strict_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.strict_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.double
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.double
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.flip
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.flip
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.side
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.side
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.thin
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.thin
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.forced
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.forced
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.last
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.last
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Bound.ahead
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Bound.ahead
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.extend
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.extend
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.empty
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.empty
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.single
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.single
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.half
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.half
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.zero_strict
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.zero_strict
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.general
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.general
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.long_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.long_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.all_suffixes
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.all_suffixes
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.maximum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.maximum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.equality
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.equality
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.before_last
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.before_last
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.far_tail
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.far_tail
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.zsq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.zsq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.simple
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.simple
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.small_single
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.small_single
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.lag_thin
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.lag_thin
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.lag_odd
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.lag_odd
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.lag_even
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.lag_even
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.lag_far
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.lag_far
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.lag_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.lag_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.lag_cases
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.lag_cases
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.tail_small
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.tail_small
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.tail_three
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.tail_three
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.three_center
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.three_center
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.three_off
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.three_off
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.out_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.out_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.two_pair
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.two_pair
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.two_three
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.two_three
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.two_long
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.two_long
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.two_sites
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.two_sites
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.pair
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.pair
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.initial
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.initial
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.competitor
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.competitor
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.gap_three
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.gap_three
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.rival
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.rival
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.three_three
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.three_three
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.row_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.row_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Saving.next
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Saving.next
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.row_initial
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.row_initial
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.row_saving
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.row_saving
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.out_follow
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.out_follow
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.out_miss
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.out_miss
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.out_three
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.out_three
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.out_long
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.out_long
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.out_low
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.out_low
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Bound.piece_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Bound.piece_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Bound.out_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Bound.out_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.short_lt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.short_lt
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Two.here
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Two.here
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.single_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.single_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.two_thin
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.two_thin
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.two_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.two_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Bound.out_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Bound.out_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.wide_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.wide_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.split_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.split_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.split_three
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.split_three
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.split_four
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.split_four
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.start
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.start
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Saving.down
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Saving.down
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.save_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.save_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.save_three
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.save_three
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.between
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.between
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.four_fifths
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.four_fifths
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.three_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.three_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.triple
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.triple
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.one_cell
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.one_cell
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.rare
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.rare
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.at_most_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.at_most_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.four_choices
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.four_choices
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.three_less
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.three_less
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.three_peak
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.three_peak
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.three_unique
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.three_unique
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.positive_of_ge
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.positive_of_ge
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.maximum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.maximum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.peak_value
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.peak_value
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.equality
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.equality
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.maximizers
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.maximizers
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.obstruction
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.obstruction
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.finite_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.finite_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.all_lengths
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.all_lengths
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.all_unique
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.all_unique
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.below_three
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.below_three
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.three_thin
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.three_thin
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.three_long
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.three_long
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.three_four
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.three_four
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.twos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.twos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.value
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.value
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.positive
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.positive
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.sq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.sq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.base
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.base
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.Zone.two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.half_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.half_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.beyond
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.beyond
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.inside_window
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.inside_window
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.gain_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.gain_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.next
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.next
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.afterwards
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.afterwards
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Single.zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Single.zero
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Single.sum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Single.sum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.side_balance
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.side_balance
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.side_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.side_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.terminal
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.terminal
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.border_nn
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.border_nn
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.border_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.border_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.border_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.border_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.rate_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.rate_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.rate_strict
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.rate_strict
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.rate_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.rate_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.border_sum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.border_sum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.frame_nn
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.frame_nn
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.frame_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.frame_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.frame_lt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.frame_lt
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.link_flip
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.link_flip
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.link_toggle
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.link_toggle
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.bridge_nn
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.bridge_nn
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.bridge_both
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.bridge_both
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.bridge_move
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.bridge_move
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.back_move
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.back_move
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.back_sum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.back_sum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.side_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.side_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.side_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.side_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.total_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.total_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.total_ge
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.total_ge
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.total_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.total_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.total_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.total_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.cost_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.cost_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Light.room
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Light.room
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Room.down
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Room.down
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Room.low
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Room.low
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.point_nn
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.point_nn
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.restricted_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.restricted_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.restrict_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.restrict_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.whole_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.whole_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.point_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.point_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.halves
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.halves
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.rate_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.rate_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.ordered
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.ordered
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.balanced
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.balanced
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.odd_crossing
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.odd_crossing
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.even_crossing
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.even_crossing
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.even_real_ties
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.even_real_ties
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.explicit_crossing
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.explicit_crossing
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.distance_nonneg
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.distance_nonneg
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Window.dist
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Window.dist
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Window.full
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Window.full
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.shift_distance
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.shift_distance
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Control.advance
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Control.advance
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.optimal_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.optimal_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.unique_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.unique_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.lost_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.lost_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.no_return
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.no_return
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.before
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.before
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.zero_between
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.zero_between
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.fixed_tie
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.fixed_tie
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.am_three
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.am_three
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.cubic_base
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.cubic_base
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.slope_three
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.slope_three
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.cubic_next
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.cubic_next
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.cubic_lt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.cubic_lt
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.cubic_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.cubic_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.cutoff_range
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.cutoff_range
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.cutoff_adjacent
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.cutoff_adjacent
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.earlier
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.earlier
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.later
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.later
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.last_length
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.last_length
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.table_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.table_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.arrow_split
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.arrow_split
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.decompose
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.decompose
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.spill_cost
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.spill_cost
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.descend
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.descend
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.reaches
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.reaches
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.sequence_tail
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.sequence_tail
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Pell.reaches
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Pell.reaches
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.core_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.core_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.row_square
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.row_square
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.col_square
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.col_square
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.first_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.first_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.even_halves
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.even_halves
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.mirror_ne
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.mirror_ne
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.even_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.even_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.even_integer
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.even_integer
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.even_denominator
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.even_denominator
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.clearing
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.clearing
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.cutoff_of_adjacent
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.cutoff_of_adjacent
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.limit_signs
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.limit_signs
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.limit_cutoff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.limit_cutoff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.thousand_signs
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.thousand_signs
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.thousand_cutoff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.thousand_cutoff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.thousand_winners
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.thousand_winners
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.term_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.term_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.cutoff_rounding
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.cutoff_rounding
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.cutoff_estimate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.cutoff_estimate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.three_top
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.three_top
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.first_three
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.first_three
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.exists_best
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.exists_best
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.clear_rate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.clear_rate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.clear_side
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.clear_side
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.clear_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.clear_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.integer_equality
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.integer_equality
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.numerator_one
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.numerator_one
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.last
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.last
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.last_square
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.last_square
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.zero_tail
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.zero_tail
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.tail_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.tail_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.arrow_out
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.arrow_out
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.arrow_next
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.arrow_next
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.arrow_prev
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.arrow_prev
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.count_outer
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.count_outer
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.tail_arrow
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.tail_arrow
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.left_outer
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.left_outer
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.right_outer
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.right_outer
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Control.skip
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Control.skip
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.control
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.control
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.many
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.many
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.inside_nn
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.inside_nn
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.inside_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.inside_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.inside_short
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.inside_short
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.half_frame
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.half_frame
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.other_half
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.other_half
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.fringe_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.fringe_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.inside_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.inside_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Tie.both
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Tie.both
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Both.eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Both.eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.odd_classification
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.odd_classification
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.first_tie
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.first_tie
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.sparse
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.sparse
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.classify
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.classify
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.light_maximum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.light_maximum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.initial_pell
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.initial_pell
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Pell.advance
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Pell.advance
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.parameters_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.parameters_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.parameters_increase
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.parameters_increase
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Pell.radius_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Pell.radius_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.pair_length
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.pair_length
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.ends_length
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.ends_length
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.one_site
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.one_site
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.two_single
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.two_single
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.two_double
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.two_double
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.pair_mass
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.pair_mass
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.ends_mass
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.ends_mass
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.product_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.product_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.product_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.product_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.odd_halves
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.odd_halves
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.odd_tie
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.odd_tie
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.odd_integer
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.odd_integer
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.recover_square
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.recover_square
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.recover_pell
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.recover_pell
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.rectangle
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.rectangle
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.table_short
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.table_short
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Window.rates
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Window.rates
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Room.margin
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Room.margin
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.price_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.price_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Room.price_lt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Room.price_lt
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Room.saving
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Room.saving
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.offset_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.offset_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.term_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.term_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.scale_ge
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.scale_ge
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.index_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.index_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.odd_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.odd_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.empty_volume
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.empty_volume
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.row_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.row_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.whole_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.whole_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.cut_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.cut_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.entry_sum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.entry_sum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.volume_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.volume_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.spill_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.spill_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.spill_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.spill_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.spill_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.spill_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.spill_short
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.spill_short
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.pair_lt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.pair_lt
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.pair_exact
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.pair_exact
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.one_lt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.one_lt
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.lead
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.lead
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.interior
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.interior
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.count_skip
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.count_skip
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.count_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.count_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.suffix
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.suffix
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.frame_top
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.frame_top
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.table_top
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.table_top
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.shape_top
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.shape_top
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.count_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.count_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.extract
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.extract
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.three_shape
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.three_shape
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.challenger_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.challenger_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.ends_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.ends_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.best_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.best_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Winners.mass
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Winners.mass
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Pell.weight
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Pell.weight
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Pell.identity
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Pell.identity
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Pell.tie
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.Pell.tie
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.infinite_ties
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.infinite_ties
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.weights
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.weights
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.operator
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.operator
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.crossing_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.crossing_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.crossing_unique
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.crossing_unique
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.decreasing
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.decreasing
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.fixed_length
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.fixed_length
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.at_crossing
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.at_crossing
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.table_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.table_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.table_factor
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.table_factor
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.challenger_length
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.challenger_length
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.challenger_mass
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.challenger_mass
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.initial
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.initial
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.factor_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.factor_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.factor_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.factor_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.normalized_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.normalized_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.scaled_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.scaled_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.higher_weight
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.higher_weight
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.lower_weight
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.lower_weight
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.rate_bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.rate_bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.gap_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.gap_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.global_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.global_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.best_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.best_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.window_maximum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.window_maximum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.candidate_beats
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.candidate_beats
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.winner_three
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.winner_three
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.junction_one
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.junction_one
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.junction_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.junction_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.small_junction
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.small_junction
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.junction_formula
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.junction_formula
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.band_increasing
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.band_increasing
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.junction_lt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.junction_lt
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.junction_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.junction_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.one_le_ceiling
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.one_le_ceiling
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.ceiling_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.ceiling_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.cushion_ge
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.cushion_ge
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.cushion_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.cushion_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.cushion_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.cushion_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.branch_change
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.branch_change
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.envelope_change
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.envelope_change
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.envelope_lipschitz
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.envelope_lipschitz
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.scaled_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.scaled_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.comparison
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.comparison
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.occupied_zip
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.occupied_zip
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.degree
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.degree
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.monomial_cost
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.monomial_cost
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.homogeneous_cost
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.homogeneous_cost
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.half_comparison
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.half_comparison
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.degree_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.degree_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.junction_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.junction_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.decline
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.decline
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.climb
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.climb
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.outside_right
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.outside_right
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.outside_left
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.outside_left
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.first
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.first
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.later
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.later
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.tail_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.tail_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.relevant
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.relevant
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.finite_top
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.finite_top
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.envelope_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.envelope_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.envelope_formula
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.envelope_formula
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.small_seven
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.small_seven
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.explicit_second
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.explicit_second
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.endpoint_switch
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.endpoint_switch
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.first_threshold
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.first_threshold
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.first_segment
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.first_segment
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Estimate.advance
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Estimate.advance
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Estimate.skip
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Estimate.skip
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.estimate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.estimate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.wins_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.wins_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.factor_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.factor_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.separation
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.separation
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Switch.bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Switch.bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Only.wins
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Only.wins
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Only.unique
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Only.unique
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Wins.ordered
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Wins.ordered
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.member
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.member
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Wins.nonempty
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Wins.nonempty
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.bestAt_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.bestAt_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.bestAt_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.bestAt_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.wins_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.wins_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Regime.half
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Regime.half
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.halve
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.halve
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.half_scaled
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.half_scaled
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.scaled_half_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.scaled_half_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.index_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.index_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.half_defect
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.half_defect
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.top_zone
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.top_zone
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.zone_top
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.zone_top
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.zones
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.zones
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.first_zone
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.first_zone
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.later_zone
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.later_zone
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.near_regime
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.near_regime
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.near_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.near_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.joint_limit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.joint_limit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.pattern_credit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.pattern_credit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.support_lower
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.support_lower
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.peak_above
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.peak_above
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.only_of_margin
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.only_of_margin
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.remote
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.remote
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.low_margin
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.low_margin
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.high_margin
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.high_margin
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.term_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.term_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.term_one
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.term_one
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.term_nn
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.term_nn
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.term_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.term_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.weighted
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.weighted
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.product_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.product_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.less_at_larger
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.less_at_larger
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.winner_min
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.winner_min
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.monotone_support
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.monotone_support
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Small.down
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Small.down
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.initial_identity
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.initial_identity
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.power_identity
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.power_identity
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.junction_sign
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.junction_sign
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.better_left
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.better_left
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.better_right
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.better_right
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.neighboring_tie
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.neighboring_tie
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.junction_previous
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.junction_previous
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.bracketing
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.bracketing
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.passage
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.passage
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.switch_unique
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.switch_unique
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.all_counts
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.all_counts
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.pattern_length
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.pattern_length
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.gap_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.gap_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.inside_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.inside_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.pattern_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.pattern_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.block_power
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.block_power
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.next_lower
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.next_lower
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.pattern_lower
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.pattern_lower
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.single_nn
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.single_nn
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Regime.single_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Regime.single_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Estimate.initial
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Estimate.initial
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.power_change
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.power_change
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.mass_change
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.mass_change
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.bestAt_change
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.bestAt_change
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.intermediate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.intermediate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.small_index
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.small_index
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.room_for_gaps
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.room_for_gaps
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.integer_gaps
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.integer_gaps
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.gap_credit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.gap_credit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.sample_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.sample_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.scaled_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.scaled_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.sample_increasing
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.sample_increasing
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.sample_small
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.sample_small
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.realization
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.realization
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.end_floor
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.end_floor
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.envelope_lower
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.envelope_lower
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.gain
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.gain
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.fiber_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.fiber_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.sandwich
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.sandwich
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.active
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.active
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Regime.low
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Regime.low
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Regime.le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Regime.le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Regime.capped
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Regime.capped
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Regime.absorb
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Regime.absorb
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Regime.advance
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Regime.advance
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.full_distance
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.full_distance
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Switch.value
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Switch.value
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.threshold_limit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.threshold_limit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.finite_segment
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.finite_segment
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Segment.ordered
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Segment.ordered
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Segment.between
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Segment.between
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Segment.interval_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Segment.interval_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.term_capped
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.term_capped
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.derivative_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.derivative_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.term_change
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.term_change
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.finite_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.finite_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.separated
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.separated
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.support_stable
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.support_stable
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Switch.unique
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Switch.unique
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Switch.next
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Switch.next
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.support_between
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.support_between
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.make_switch
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.make_switch
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.switch_between
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.switch_between
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.weight_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.weight_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.effective_rate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.effective_rate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.cost_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.cost_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.scaled_nonneg
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.scaled_nonneg
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.below_scaled
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.below_scaled
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.support_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.support_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.two_site_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.two_site_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.junction_exact
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.junction_exact
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.interior_exact
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.interior_exact
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.branches_exhaust
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.branches_exhaust
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.lower_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.lower_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.peak_above_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.peak_above_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.three_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.three_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.error_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.error_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.corrected
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.corrected
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.budget_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.budget_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.budget_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.budget_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.budget_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.budget_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.budget_cap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.budget_cap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.reserve_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.reserve_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.reserve_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.reserve_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.reserve_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.reserve_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.cap_size
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.cap_size
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Fine.large
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Fine.large
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.LocalPair.choose
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.LocalPair.choose
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.decision
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.decision
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.at_junction
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.at_junction
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.advanced
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.advanced
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.endpoint_sign
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.endpoint_sign
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.critical_first
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.critical_first
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.slope_bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.slope_bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.slope_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.slope_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.control_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.control_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.displaced
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.displaced
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.scaled_size
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.scaled_size
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.oneRow_nn
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.oneRow_nn
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.in_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.in_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.out_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.out_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.edge_cost
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.edge_cost
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.endpoint_residual
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.endpoint_residual
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.endpoint_large
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.endpoint_large
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.endpoint_shift
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.endpoint_shift
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.initial_bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.initial_bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.initial_value
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.initial_value
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.endpoint_tie
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.endpoint_tie
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.initial_identity_shifted
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.initial_identity_shifted
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.second_advance
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.second_advance
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.second_four
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.second_four
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.residual_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.residual_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.two_more
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.two_more
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.front_row
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.front_row
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.front
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.front
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.debt_nn
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.debt_nn
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.slots_nn
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.slots_nn
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.slots_debt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.slots_debt
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.width_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.width_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.band_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.band_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.band_skip
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.band_skip
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.through_link
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.through_link
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.empty_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.empty_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.last
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.last
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.without_credit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.without_credit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.capacity
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.capacity
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.interval_one
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.interval_one
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.interval_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.interval_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.excess
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.excess
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.exceptions
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.exceptions
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.local_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.local_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.transfer
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.transfer
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.laterCost_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.laterCost_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.shifted_later
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.shifted_later
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.adjacent
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.adjacent
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.residual_pair
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.residual_pair
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.pay
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.pay
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.fee_nn
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.fee_nn
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.charge
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.charge
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.probe_range
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.probe_range
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.probe_scaled
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.probe_scaled
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.probe_pair
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.probe_pair
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.inside_profile
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.inside_profile
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.base_profile
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.base_profile
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.short_power
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.short_power
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.whole_profile
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.whole_profile
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.profile_attained
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.profile_attained
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.probe_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.probe_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.offset_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.offset_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.location_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.location_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.shift_rate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.shift_rate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.advance_limit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.advance_limit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.cutoff_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.cutoff_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.at_cutoff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.at_cutoff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.scale_lt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.scale_lt
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.near_switch
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.near_switch
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.final_pair
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.final_pair
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.chain_length
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.chain_length
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.chain_lower
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.chain_lower
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.errorLower_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.errorLower_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.rounded
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.rounded
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.per_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.per_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.second_data
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.second_data
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.second_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.second_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.seven_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.seven_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.seven_radius
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.seven_radius
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.precision
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.precision
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.first_bracket
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.first_bracket
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.first_sharp
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.first_sharp
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.band_nn
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.band_nn
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.residual_nn
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.residual_nn
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.split_flow
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.split_flow
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.residual_sum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.residual_sum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.band_split
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.band_split
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.advance_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.advance_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.radius_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.radius_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.length_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.length_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.completed
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.completed
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.corrected_offset
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.corrected_offset
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.propagate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.propagate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.suffix
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.suffix
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.power_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.power_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.two_powers
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.two_powers
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.product_credit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.product_credit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.first_sample
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.first_sample
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.simultaneous
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.simultaneous
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.sum_rate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.sum_rate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.centered
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.centered
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.rates_global
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.rates_global
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.triple_exact
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.triple_exact
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.within_total
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.within_total
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.totalError_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.totalError_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.compare_candidate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.compare_candidate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.winning_candidate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.winning_candidate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.uniform_profile
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.uniform_profile
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.support_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.support_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.errorUpper_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.errorUpper_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.start_large
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.start_large
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.witness_length
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.witness_length
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.enter_chain
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.enter_chain
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.witness_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.witness_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.witness_rank
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.witness_rank
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.compare_score
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.compare_score
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.below
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.below
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.above
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.above
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.slots
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.slots
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.next_rate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.next_rate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.triple_ceiling
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.triple_ceiling
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.earlier
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.earlier
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.extra_unit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.extra_unit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.lower_only
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.lower_only
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.upper_only
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.upper_only
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.long
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.long
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.in_zone
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.in_zone
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.bracket
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.bracket
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.band
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.band
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Band.down
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Band.down
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Band.le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Band.le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.cap_bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.cap_bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.seventh
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.seventh
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.cap_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.cap_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.term_small
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.term_small
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.fits
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.fits
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.fit_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.fit_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.roof_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.roof_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.tiny_penalty
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.tiny_penalty
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Expansion.ref
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Expansion.ref
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Expansion.le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Expansion.le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Expansion.dist
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Expansion.dist
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Expansion.aggregate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Expansion.aggregate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.first_channel
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.first_channel
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.link_degree
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.link_degree
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.last_channel
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.last_channel
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.option_data
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.option_data
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.adjacent
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.adjacent
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.four_exact
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.four_exact
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.four_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.four_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.value_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.value_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.four_value
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.four_value
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.down
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.down
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.short_entry
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.short_entry
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.together
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.together
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.coarse
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.coarse
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Channel.degree
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Channel.degree
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Channel.volume
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Channel.volume
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Channel.gross
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Channel.gross
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Channel.exterior
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Channel.exterior
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Channel.mixed
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Channel.mixed
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.pair_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.pair_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.pair_both
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.pair_both
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.pair_one
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.pair_one
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Channel.square
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Channel.square
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Channel.twice
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Channel.twice
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Channel.once
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Channel.once
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.entry_nn
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.entry_nn
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.entry_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.entry_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.entry_inside
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.entry_inside
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.entry_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.entry_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.entry_short
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.entry_short
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.fringe_cost
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.fringe_cost
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.single_nn
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.single_nn
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Channel.one
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Channel.one
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.scarce
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.scarce
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.shared
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.shared
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.outer_cost
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.outer_cost
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Expansion.conclusion
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Expansion.conclusion
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.half_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.half_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.start_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.start_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.finish_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.finish_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.mass_product
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.mass_product
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.rad_square
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.rad_square
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.rad_interval
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.rad_interval
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.first_identity
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.first_identity
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.first_residual
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.first_residual
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.word_length
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.word_length
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.end_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.end_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.interior_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.interior_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.limit_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.limit_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.two_limits
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.two_limits
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.first_limits
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.first_limits
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.second_limits
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.second_limits
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.deficit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.deficit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.near
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.near
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.filled_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.filled_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Layout.total_width
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Layout.total_width
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.localize
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.localize
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.exact_mass
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.exact_mass
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.lower_score
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.lower_score
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.balanced_score
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.balanced_score
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.maximum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.maximum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.three_mass
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.three_mass
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.classify
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.classify
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.three_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.three_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.four_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.four_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.rim_border
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.rim_border
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.inner_flip
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.inner_flip
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.inner_range
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.inner_range
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.inner_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.inner_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.fill_sum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.fill_sum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.paid
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.paid
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.base_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.base_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.small_penalty
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.small_penalty
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.four_half
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.four_half
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.persist
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.persist
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.switch_of_tie
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.switch_of_tie
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.tie
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.tie
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.triple_lower
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.triple_lower
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.quadratic
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.quadratic
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.quartic
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.quartic
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.four_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.four_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.ranks
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.ranks
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Expansion.short
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Expansion.short
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Expansion.close
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Expansion.close
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Expansion.id
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Expansion.id
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.residual
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.residual
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.lag_bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.lag_bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.lag_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.lag_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.second_residual
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.second_residual
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.frame_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.frame_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.force_entry
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.force_entry
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.force_cut
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.force_cut
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.rigid
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.rigid
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.center_bracket
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.center_bracket
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.feasible
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.feasible
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.balanced_loss
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.balanced_loss
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.rounded_loss
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.rounded_loss
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.target_lower
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.target_lower
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.useful_lower
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.useful_lower
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.square
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.square
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.len
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.len
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.size
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.size
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.middle
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.middle
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.high
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.high
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.bounded
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Zone.bounded
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.balance
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.balance
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.second
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.second
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.segment
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.segment
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.critical
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.critical
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.first_expansion
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.first_expansion
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.first_series
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.first_series
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.second_expansion
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.second_expansion
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.second_series
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.second_series
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.four_shape
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.four_shape
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.word_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.word_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.forced_word
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.forced_word
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.product_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.product_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.double_single
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.double_single
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.sharp_single
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.sharp_single
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.off_axis
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.off_axis
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.symmetric
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.symmetric
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.sharp_peak
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.sharp_peak
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.gap_difference
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.gap_difference
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.left_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.left_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.right_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.right_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.center_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.center_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.unique_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.unique_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.example_long
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.example_long
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.window
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.window
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.second_switch
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.second_switch
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.pair_swap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.pair_swap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.pair_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.pair_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.cross_sum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.cross_sum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Budget.skip
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Budget.skip
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.budget
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.budget
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.uniform
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.uniform
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Band.scaled_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Band.scaled_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Band.half
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Band.half
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Band.max
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Band.max
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Band.step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Band.step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Band.point
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Band.point
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Budget.first
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Budget.first
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Budget.step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Budget.step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.offset_identity
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.offset_identity
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.bounded_tail
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.bounded_tail
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.nominal_offset
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.nominal_offset
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.actual_offset
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.actual_offset
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.travel_bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.travel_bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.block_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.block_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.actual_below
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.actual_below
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.gap_difference_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.gap_difference_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.block_rule
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.block_rule
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.block_large
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.block_large
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.block_order
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.block_order
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.block_unique
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.block_unique
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.remainder
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.remainder
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.conjugate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.conjugate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.conjugate_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.conjugate_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.other_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.other_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.axis_floor
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.axis_floor
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.coeff_scale
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.coeff_scale
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.coeff_bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.coeff_bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.reciprocal
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.reciprocal
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.skew_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.skew_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.skew_scaled
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.skew_scaled
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.skew_bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.skew_bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.offset_bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.offset_bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.cut_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.cut_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.second_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.second_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.gap_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.gap_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.after
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.after
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.after_second
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.after_second
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.contest_form
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.contest_form
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.contest_value
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.contest_value
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.contest_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.contest_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.no_collision
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.no_collision
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.separate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.separate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.lag_id
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.lag_id
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.lag_bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.lag_bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.delay_bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.delay_bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.at_most_one
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.at_most_one
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.square_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.square_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.width_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.width_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.width_large
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.width_large
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.width_nominal
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.width_nominal
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.width_actual
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.width_actual
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.nominal_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.nominal_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.actual_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.actual_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.option_inj
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.option_inj
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.best
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.best
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.pick_adjacent
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.pick_adjacent
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.two_picks
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.two_picks
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.multiple
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.multiple
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.one
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.one
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.narrow
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.narrow
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.narrow_centers
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.narrow_centers
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.narrow_winners
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.narrow_winners
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.narrow_label
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.narrow_label
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.narrow_example
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.narrow_example
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.radical_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.radical_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.formula
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.formula
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.move_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.move_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.move_bij
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.move_bij
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.move_order
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.move_order
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.move_data
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.move_data
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.nominal_inverse
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.nominal_inverse
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.sizes
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.sizes
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.quiet_choice
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.quiet_choice
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.active_bracket
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.active_bracket
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.active_choice
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.active_choice
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.both_behaviors
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.both_behaviors
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.sqrt_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.sqrt_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.width_floor
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.width_floor
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.integer_widths
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.integer_widths
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.round_index
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.round_index
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.endpoint_indices
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.endpoint_indices
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.lattice
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.lattice
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.small_residue
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.small_residue
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.shift_residue
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.shift_residue
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.scale_grows
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.scale_grows
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.many
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.many
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.count_limit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.count_limit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.standard_arc
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.standard_arc
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.long_run
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.long_run
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.coeff_lower
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.coeff_lower
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.transport
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.transport
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.skew_change
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.skew_change
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.cut_change
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.cut_change
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.cut_strict
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.cut_strict
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.phase_nominal
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.phase_nominal
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.phase_actual
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.phase_actual
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.early_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.early_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.early_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.early_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.early_necessary
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.early_necessary
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.index_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.index_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.early_sufficient
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.early_sufficient
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.early_absent
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.early_absent
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.tie_center
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.tie_center
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.zero_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.zero_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.radical_square
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.radical_square
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.radical_between
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.radical_between
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.radical_irrational
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.radical_irrational
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.irrational
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.irrational
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.unique_rational
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.unique_rational
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.between
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.between
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.cut_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.cut_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.cut_between
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.cut_between
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.cut_inj
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.cut_inj
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.cut_order
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.cut_order
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.nominal_small
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.nominal_small
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.nominal_fine
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.nominal_fine
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.travel_fine
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.travel_fine
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.lag_product
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.lag_product
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.lag_fine
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.lag_fine
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.actual_fine
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.actual_fine
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Arc.pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Arc.pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Arc.density_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Arc.density_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.scale_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.scale_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.reciprocal_sample
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.reciprocal_sample
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.scaled_span
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.scaled_span
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.throughout
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.throughout
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Arc.weights
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Arc.weights
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.square_root_law
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.square_root_law
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.in_labels
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.in_labels
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.at_change
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.at_change
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.label_exact
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.label_exact
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.label_bij
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.label_bij
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.change_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.change_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.finite_changes
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.finite_changes
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.ordered
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.ordered
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.pair_of_pick
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.pair_of_pick
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.select
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.select
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.chosen
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.chosen
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.winners
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.winners
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.slope_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.slope_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.factor
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.factor
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.compare
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.compare
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.compare_right
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.compare_right
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.drift
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.drift
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.total_spacing
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.total_spacing
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.count_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.count_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.steps
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.steps
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.adjacent_switches
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.adjacent_switches
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.length_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.length_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.inverse_square_irrational
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.inverse_square_irrational
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.square_irrational
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.square_irrational
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.unique_square
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.unique_square
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.nominal_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.nominal_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.nominal_rational_square
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.nominal_rational_square
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.nominal_unique
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.nominal_unique
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.index_pick
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.index_pick
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.fixed_index
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.fixed_index
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.triple_data
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.triple_data
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.support_tie
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.support_tie
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.support_unique
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.support_unique
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.second_winners
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.second_winners
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.actual_winners
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.actual_winners
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.nominal_winner
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.nominal_winner
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.early_exact
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.early_exact
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.early_move
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.early_move
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.example_indices
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.example_indices
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.example_early
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.example_early
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.strict_winner
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.strict_winner
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.trap_zone
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.trap_zone
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.trap_center
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.trap_center
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.trap_race
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.trap_race
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.rounding_trap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.rounding_trap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.in_gaps
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.in_gaps
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.visit_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.visit_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.sole_visit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.sole_visit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.visit_bij
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.visit_bij
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.visits_alone
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.visits_alone
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.visit_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.visit_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.beyond
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.beyond
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.left_bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.left_bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.right_bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.right_bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.endpoints
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.endpoints
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.min_label
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.min_label
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.min_length
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.min_length
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.block_param
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.block_param
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.full_bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.full_bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.blocks_apart
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.blocks_apart
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.nominal_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.nominal_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.width_min
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.width_min
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.width_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.width_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.below_next
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.below_next
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.complete
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.complete
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.le_cap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.le_cap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.cap_bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.cap_bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.cap_increasing
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.cap_increasing
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.cell_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.cell_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.current_cell
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.current_cell
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.turn_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.turn_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.last_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.last_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.remainders
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.remainders
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.cell_points
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.cell_points
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.cap_long
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.cap_long
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.paired
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.paired
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.pair_limit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.pair_limit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.in_interval
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.in_interval
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.limit_set
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.limit_set
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.partition
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.partition
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.split_all
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.split_all
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.miss_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.miss_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.denominators
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.denominators
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.rate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.rate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.conditioned
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.conditioned
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.simultaneous
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.simultaneous
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.mem_lengths
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.mem_lengths
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.mem_portion
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.mem_portion
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.card_portion
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.card_portion
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.union
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.union
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.disjoint
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.disjoint
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.tail_full
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.tail_full
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.count_total
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.count_total
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.sampleSize_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.sampleSize_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.finite_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.finite_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.density_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.density_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.density_limit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.density_limit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.offset_table
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.offset_table
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.offsets
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.offsets
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.limits
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.limits
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.dip_id
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.dip_id
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.peak_id
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.peak_id
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.extremal_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.extremal_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.falling_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.falling_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.total_formula
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.total_formula
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.tail_reduce
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.tail_reduce
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.count_formula
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.count_formula
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.evaluate_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.evaluate_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.exact_card
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.exact_card
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.square_interval
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.square_interval
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.first_hits
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.first_hits
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.first_early
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.first_early
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.trillion_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.trillion_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.trillion_hit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.trillion_hit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.extremal_points
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.extremal_points
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.attained
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.attained
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.min_unique
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.min_unique
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.max_unique
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.max_unique
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.extrema
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.extrema
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.envelope
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.envelope
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.scale_bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.scale_bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.size_of_cell
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.size_of_cell
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.raw_approx
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.raw_approx
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.transfer
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.transfer
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.fill_cell
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.fill_cell
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.half_lengths
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.half_lengths
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.fall_ranks
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.fall_ranks
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.rise_ranks
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.rise_ranks
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.fall_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.fall_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.rise_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.rise_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.cell_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.cell_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.index_set
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.index_set
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.portion_pick
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.portion_pick
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.split_marked
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.split_marked
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.full_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.full_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.sum_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.sum_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.marked_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.marked_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.priorCount_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.priorCount_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.enough_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.enough_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.initial
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.initial
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.coarse_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.coarse_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.upper_label
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.upper_label
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.lower_label
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.lower_label
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.label_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.label_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.point_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.point_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.point_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.point_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.marked_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.marked_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.size_bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.size_bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.mark_ranks
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.mark_ranks
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.mark_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.mark_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.hits_in_cell
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.hits_in_cell
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.before_point
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.before_point
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.choose_bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.choose_bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.choose_approx
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.choose_approx
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.extra_left
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.extra_left
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.extra_right
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.extra_right
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.extra_peak
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.extra_peak
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.at_base
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.at_base
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.delta_add
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.delta_add
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.falling
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.falling
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.rising
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.rising
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.peak_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.peak_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.overshoot
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.overshoot
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.at_most
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.at_most
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.forward
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.forward
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.backward
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.backward
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.combine
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.combine
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.trivial_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.trivial_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.split_number
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.split_number
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.split_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.split_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.table
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.table
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.periodic
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.periodic
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.left_div
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.left_div
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.right_div
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.right_div
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.large
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.large
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.radius_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.radius_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.radius_bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.radius_bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.cell_square
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.cell_square
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.radius_grows
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.radius_grows
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.normalized_bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.normalized_bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.normalized_window
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.normalized_window
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.point_rank
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.point_rank
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.nth_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.nth_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.mono_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.mono_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.strict_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.strict_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.nth_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.nth_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.inverse
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.inverse
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.nth_characterization
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.nth_characterization
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.residues
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.residues
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.lower_attained
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.lower_attained
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.peak_lower_attained
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.peak_lower_attained
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.upper_attained
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.upper_attained
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.sharp
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.sharp
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.threshold_window
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.threshold_window
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.rank_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.rank_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.proportion_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.proportion_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.product_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.product_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.joint_rate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.joint_rate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.joint_limit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.joint_limit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.first_width
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.first_width
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.cap_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.cap_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.uniform_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.uniform_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.sample_large
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.sample_large
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.uniform_rate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.uniform_rate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.uniform_law
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.uniform_law
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.allowance_min
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.allowance_min
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.limit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.limit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.target_half
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.target_half
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.target_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.target_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.target_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.target_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.down
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.down
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.isolate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.isolate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.location
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.location
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.lower_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.lower_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.upper_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.upper_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.span_large
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.span_large
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.length_span
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.length_span
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.span_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.span_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.size_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.size_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.size_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.size_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.cubic_switch
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.cubic_switch
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.cubic_segment
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.cubic_segment
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.cubic_location
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.cubic_location
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.mass_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.mass_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.relative_envelope
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.relative_envelope
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.gain
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.gain
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.held_next
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.held_next
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.strip_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.strip_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.small_weight
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.small_weight
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.length_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.length_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.sampled_only
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.sampled_only
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.single_switch
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.single_switch
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Lift.ap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Lift.ap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Lift.zp
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Lift.zp
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Lift.stamp_nn
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Lift.stamp_nn
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Lift.strip_nn
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Lift.strip_nn
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.stamp_cons
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.stamp_cons
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.stamp_skip
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.stamp_skip
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.strip_skip
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.strip_skip
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Lift.single
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Lift.single
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Lift.single_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Lift.single_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.index
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.index
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.room_for_gaps
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.room_for_gaps
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.gap_credit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.gap_credit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.pattern_credit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.pattern_credit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.support_lower
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.support_lower
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.peak_above
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.peak_above
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.envelope_lower
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.envelope_lower
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.global_target
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.global_target
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.mass_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.mass_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.original
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.original
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.half
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.half
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Lift.pair
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Lift.pair
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Lift.pair_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Lift.pair_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.long_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.long_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.plateau
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.plateau
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.right_sample
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.right_sample
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.ranks_realized
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.ranks_realized
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.scaled_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.scaled_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.cubic_rate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.cubic_rate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.ratio_one
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.ratio_one
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.ratio_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.ratio_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.ratio_rise
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.ratio_rise
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.ratio_low
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.ratio_low
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.ratio_fall
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.ratio_fall
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.ratio_five
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.ratio_five
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.ratio_high
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.ratio_high
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.meaningful
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.meaningful
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.small_term
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.small_term
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.must_fill
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.must_fill
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.absorb_pair
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.absorb_pair
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.keep_cut
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.keep_cut
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.kept_sum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.kept_sum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.kept_residual
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.kept_residual
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.one_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.one_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.kept_pair
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.kept_pair
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.roof_exists
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.roof_exists
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.roof_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.roof_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.roof_one
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.roof_one
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.roof_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.roof_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.roof_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.roof_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.roof_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.roof_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.roof_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.roof_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.roof_slack
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.roof_slack
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.icbrt_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.icbrt_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.le_icbrt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.le_icbrt
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.icbrt_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.icbrt_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.guaranteed_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.guaranteed_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.guaranteed_segment
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.guaranteed_segment
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.next_fails
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.next_fails
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Lift.row
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Lift.row
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.point_skip
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.point_skip
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.point_empty
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.point_empty
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Lift.point_one
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Lift.point_one
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.cap_strip
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.cap_strip
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.common_factor
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.common_factor
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.branch_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.branch_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.pair_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.pair_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.junction_ratio
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.junction_ratio
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.junction_high
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.junction_high
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.junction_low
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.junction_low
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.junction_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.junction_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.junction_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.junction_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.junction_min
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.junction_min
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.rowCost_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.rowCost_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Lift.rowCost_bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Lift.rowCost_bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.row_low
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.row_low
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.row_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.row_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.row_more
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.row_more
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.point_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.point_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.monotone_support
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.monotone_support
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.support_between
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.support_between
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.make_switch
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.make_switch
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.switch_between
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.switch_between
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Plain.cap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Plain.cap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Plain.twice
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Plain.twice
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Held.drop
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Held.drop
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.strip_empty
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.strip_empty
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.plain_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.plain_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.held_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.held_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.below
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.below
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.above
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.above
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.count_at
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.count_at
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.growing_prefix
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.growing_prefix
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.from_length
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.from_length
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.bracket_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.bracket_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.trillion
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.trillion
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.trillion_segment
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.trillion_segment
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.edge_310
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.edge_310
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.large_segment
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.large_segment
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.neighbor_values
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.neighbor_values
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.trillion_only
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.trillion_only
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.trillion_close
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.trillion_close
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.squared_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.squared_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.uniform_scaled
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.uniform_scaled
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.scaled_spacing
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.scaled_spacing
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.later_spacing
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.later_spacing
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.envelope_two
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.envelope_two
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.near
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.near
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.half_defect
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Light.half_defect
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.place_distance
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.place_distance
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.within_cell
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.within_cell
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.lower_residue
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.lower_residue
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.upper_residue
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.upper_residue
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.credit_next
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.credit_next
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.credit_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.credit_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.block_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.block_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.lengths_23
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.lengths_23
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.begin_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.begin_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.block_end
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.block_end
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.cell_below
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.cell_below
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.next_in_block
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.next_in_block
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.sqrt_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.sqrt_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.count_sq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.count_sq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.exceptions_sq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.exceptions_sq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.count_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.count_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.missed_card
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.missed_card
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.missed_sq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.missed_sq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.mem_chunk
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.mem_chunk
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.union_chunks
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.union_chunks
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.chunks_disjoint
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.chunks_disjoint
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.partial_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.partial_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.count_chunks
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.count_chunks
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.last_credit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.last_credit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.smaller
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.smaller
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.loss_rate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.loss_rate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.few_exclusions
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.few_exclusions
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.density_one
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.density_one
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.density_fixed
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.density_fixed
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.grid_law
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.grid_law
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.scaled_le_shifted
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.scaled_le_shifted
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.entry_credit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.entry_credit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.entry
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.entry
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.tight_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.tight_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.tight_lower
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.tight_lower
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.count_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.count_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.evaluate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.evaluate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.exact_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.exact_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.count_range
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.count_range
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.count_in_block
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.count_in_block
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.count_at_offset
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.count_at_offset
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.certify_tick
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.certify_tick
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.tick_fifty
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.tick_fifty
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.fifty_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.fifty_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.fifty_answers
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.fifty_answers
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.trillion_early
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.trillion_early
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.trillion_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.trillion_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.trillion_rank
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.trillion_rank
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.square_limit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.square_limit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.cover
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.cover
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.exception_card
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.exception_card
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.begin_value
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.begin_value
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.end_value
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.end_value
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.flat
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.flat
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.residue3
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.residue3
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.residual_bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.residual_bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.prediction_level
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.prediction_level
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.prediction_cell
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.prediction_cell
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.gap_support
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.gap_support
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.gap_prediction
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.gap_prediction
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.two_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.two_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.second_difference
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.second_difference
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.cast_level
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.cast_level
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.cut_left
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.cut_left
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.cut_right
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.cut_right
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.cut_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.cut_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.nominal_mesh
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.nominal_mesh
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.nested
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.nested
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.count3_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.count3_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.count3_strict
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.count3_strict
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.nth3_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.nth3_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.inverse3
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.inverse3
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.nth3_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.nth3_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.junction_margin
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.junction_margin
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.margin_at_switch
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.margin_at_switch
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.top_rank
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.top_rank
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.equal_envelopes
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.equal_envelopes
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.floor_shift
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.floor_shift
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.tick_second
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.tick_second
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.second_cell
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.second_cell
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.tick_min
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.tick_min
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.far_apart
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.far_apart
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.above_cut
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.above_cut
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.below_forecast
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.below_forecast
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.recurrent
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.recurrent
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.limit_set
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.limit_set
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.count_estimate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.count_estimate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.localization
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.localization
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.probe_choice
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.probe_choice
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.factor_range
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.factor_range
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.at_tie
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.at_tie
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.location
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.location
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.gap_sum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.gap_sum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.gap_cost
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.gap_cost
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.lower_shift
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.lower_shift
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.contribution
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.contribution
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.half_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.half_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.bound_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.bound_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.append_link
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.append_link
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.append_credit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.append_credit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.mesh_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.mesh_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.mesh_probe
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.mesh_probe
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.mesh_switch
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.mesh_switch
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.mesh_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.mesh_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.two_points
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.two_points
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.separation_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.separation_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.inside
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.inside
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.open_cells
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.open_cells
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.mesh_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.mesh_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.period_table
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.period_table
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.mod4
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.mod4
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.run_residue
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.run_residue
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.period_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.period_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.residue_bounds
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.residue_bounds
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.full_formula
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.full_formula
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.full_next
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.full_next
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.roof_large
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.roof_large
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.point_pair
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.point_pair
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.two_powers_exact
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.two_powers_exact
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.power_charge
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.power_charge
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.round_product
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.round_product
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.forecast_lower
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.forecast_lower
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.forecast_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.forecast_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.two_disagreements
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.two_disagreements
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.signed
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.signed
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.squared
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.squared
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.tolerance
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.tolerance
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.uniform
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.uniform
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.four_local
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.four_local
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.readout
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.readout
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.winner_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.winner_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.relative
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.relative
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.compare_power
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.compare_power
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.paired
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.paired
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.both_caps
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.both_caps
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.place_floor
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.place_floor
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.place_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.place_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.place_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.place_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.place_level
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.place_level
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.large_second
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.large_second
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.second_sample
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.second_sample
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.delta_range
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.delta_range
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.mesh_second
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.mesh_second
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.offset_table
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.offset_table
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.label_facts
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.label_facts
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.nth3_spec
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.nth3_spec
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.choose_sides
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.choose_sides
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.sign_condition
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.sign_condition
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.early_prefix
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.early_prefix
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.failures_mem
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.failures_mem
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.failures_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.failures_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.failures_lower
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.failures_lower
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.triples_grow
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.triples_grow
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.fixed_order
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.fixed_order
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.initial_sq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.initial_sq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.combine
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.combine
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.excluded_sq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.excluded_sq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.outside
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.outside
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.buffer_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.buffer_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.forecast_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.forecast_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.actual_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.actual_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.forecast_sq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.forecast_sq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.actual_sq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.actual_sq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.squares
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.squares
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.width_nonneg
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.width_nonneg
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.room
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.room
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.before
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.before
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.after
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.after
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.exact_sites
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.exact_sites
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.growing_advance
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.growing_advance
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.simultaneous_mesh
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.simultaneous_mesh
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.second_grid
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.second_grid
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.second_between
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.second_between
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.second_interval
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.second_interval
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.second_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.second_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.second_three
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.second_three
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.unique_label
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.unique_label
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.three_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.three_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.tick_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.tick_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.tick_band
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.tick_band
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.tick_large
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.tick_large
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.ratio_lower
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.ratio_lower
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.translate_identity
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.translate_identity
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.translate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.translate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.previous_ceiling
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.previous_ceiling
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.unresolved
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.unresolved
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.trillion_310
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.trillion_310
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.trillion_bracket
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.trillion_bracket
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.final_bracket
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.final_bracket
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.slow_size
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.slow_size
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.slow_control
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.slow_control
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.uniform_limit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.uniform_limit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.mass_cap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.mass_cap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.cap_winner
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.cap_winner
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.mem_exceptions
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.mem_exceptions
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.mem_band
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.mem_band
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.band_diameter
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.band_diameter
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.band_card
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.band_card
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.three
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.three
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.power_phase
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.power_phase
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.fee_small
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.fee_small
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.near_power
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.near_power
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.locate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.locate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.inside_address
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.inside_address
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.only_directions
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.only_directions
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.unique_rule
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.unique_rule
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.one_way_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.one_way_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.sqrt_coordinate_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.sqrt_coordinate_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.adjust_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.adjust_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.adjust_one_way
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.adjust_one_way
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.affine_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.affine_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.harmonic_nonneg
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.harmonic_nonneg
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.completed_margin
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.completed_margin
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.anytime_approximation
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.anytime_approximation
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.tracking_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.tracking_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.left_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.left_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.right_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.right_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.outer_mass
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.outer_mass
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.inner_mass
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.inner_mass
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.outer_sum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.outer_sum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.inner_sum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.inner_sum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.success_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.success_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.success_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.success_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.unit_shift
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.unit_shift
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.fixed_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.fixed_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.fraction_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.fraction_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.floor_pair
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.floor_pair
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.boundary_nat
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.boundary_nat
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.boundary_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.boundary_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.boundary_lt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.boundary_lt
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.begin_lt
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.begin_lt
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.point_mem
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.point_mem
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.point_boundary
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.point_boundary
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.clip_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.clip_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.flat_value
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.flat_value
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.flat_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.flat_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.subtotal_mod
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.subtotal_mod
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.subtotal_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.subtotal_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.full_index
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.full_index
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.directions_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.directions_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.full_order
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.full_order
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.between_false
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.between_false
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.directions_fit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.directions_fit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.drift_order
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.drift_order
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.drift_constant
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.drift_constant
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.initial_drift
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.initial_drift
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.small_constant
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.small_constant
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.small_drift
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.small_drift
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cycle_start
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cycle_start
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cycle_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cycle_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cycle_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cycle_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cells_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cells_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cycle_sum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cycle_sum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cycle_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cycle_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.agreement
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.agreement
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.before_last
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.before_last
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.early_table
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.early_table
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.period_threshold
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.period_threshold
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.fall_run
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.fall_run
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.competitor
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.competitor
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cheapest_rise
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cheapest_rise
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cheapest_fall
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cheapest_fall
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.begin_before
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.begin_before
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.run_cast
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.run_cast
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.run_range
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.run_range
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.endpoint_squares
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.endpoint_squares
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.begin_spacing
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.begin_spacing
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.end_spacing
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.end_spacing
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.group_small
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.group_small
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.group_large
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.group_large
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.group_positive
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.group_positive
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.fraction_identity
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.fraction_identity
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cost_inequality
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cost_inequality
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.excess_cost
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.excess_cost
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.variation_necessary
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.variation_necessary
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.trend_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.trend_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.edge_accuracy
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.edge_accuracy
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.trend_changes
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.trend_changes
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.rise_difference
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.rise_difference
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.fall_difference
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.fall_difference
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.excursions
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.excursions
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.exact_remainder
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.exact_remainder
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.endpoint_loss
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.endpoint_loss
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.residual_loss
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.residual_loss
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.approximation_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.approximation_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.expansion
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.expansion
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.success_mirror
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.success_mirror
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.five_values
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.five_values
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.signed_errors
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.signed_errors
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.error_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.error_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.error_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.error_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.calibrated
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.calibrated
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.constant_sum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.constant_sum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.success_nonneg
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.success_nonneg
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.expect_range
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.expect_range
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.deviation_add
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.deviation_add
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.deviation_size
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.deviation_size
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.start_number
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.start_number
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.turn_number
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.turn_number
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.gap_first
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.gap_first
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.gap_base
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.gap_base
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.gap_complete
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.gap_complete
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.gap_cost
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.gap_cost
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.twice_clip
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.twice_clip
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.twice_share
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.twice_share
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.at_half
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.at_half
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.two_values
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.two_values
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.lower_values
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.lower_values
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.harmonic_next
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.harmonic_next
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.residual_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.residual_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.drift_next
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.drift_next
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.scaled_residue
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.scaled_residue
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.drift_increment
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.drift_increment
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.drift_tail
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.drift_tail
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.mem_correct
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.mem_correct
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.hits_add
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.hits_add
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.hits_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.hits_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.upper_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.upper_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.lower_test
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.lower_test
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.margin
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.margin
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.inside_strict
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.inside_strict
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.inside_close
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.inside_close
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.strict_hits
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.strict_hits
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.close_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.close_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.right_control
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.right_control
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.hits_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.hits_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.hits_lower
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.hits_lower
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.trend_strict
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.trend_strict
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.high_label
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.high_label
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.low_in_rise
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.low_in_rise
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.low_label
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.low_label
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.law_mem
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.law_mem
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.law_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.law_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.law_dist
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.law_dist
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.law_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.law_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.law_one
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.law_one
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.uniform_success
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.uniform_success
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.small_budget
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.small_budget
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.uniform_monotone
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.uniform_monotone
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.band_estimate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.band_estimate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cycle_first
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cycle_first
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cycle_variation
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cycle_variation
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.radius_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.radius_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.radius_tight
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.radius_tight
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.best_radius
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.best_radius
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.miss_twice
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.miss_twice
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.rise_compare
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.rise_compare
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.fall_compare
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.fall_compare
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.from_left
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.from_left
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.min_complete
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.min_complete
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.covering_cell
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.covering_cell
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.optimal_tracking
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.optimal_tracking
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.clip_flip
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.clip_flip
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.share_flip
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.share_flip
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.mirror
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.mirror
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.median
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.median
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.interior
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.interior
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.centre
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.centre
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.complete_variation
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.complete_variation
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.moving_estimate
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.moving_estimate
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.moving_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.moving_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.multiple_fits
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.multiple_fits
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.witness_classes
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.witness_classes
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.conflict_number
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.conflict_number
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.pattern_conflict
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.pattern_conflict
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.middle_total
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.middle_total
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.middle_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.middle_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.middle_equal
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.middle_equal
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.middle_strict
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.middle_strict
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.optimal_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.optimal_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.optimal_endpoints
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.optimal_endpoints
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.pair_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.pair_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.pair_equal
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.pair_equal
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.mem_middle
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.mem_middle
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.split_window
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.split_window
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.six_address
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.six_address
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.thirty_one_address
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.thirty_one_address
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.period_criterion
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.period_criterion
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.every_prefix
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.every_prefix
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.group_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.group_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.group_range
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.group_range
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.complete_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.complete_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.prefix_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.prefix_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.square_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.square_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.price_rise
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.price_rise
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.price_fall
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.price_fall
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.price_cell
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.price_cell
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.initial_trend
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.initial_trend
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.paid_next
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.paid_next
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.price_identity
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.price_identity
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.harmonic_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.harmonic_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.slope_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.slope_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cost_limit
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cost_limit
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.stops_order
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.stops_order
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.after_stop
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.after_stop
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.stop_compare
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.stop_compare
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.forced
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.forced
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.forced_bits
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.forced_bits
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.change_label
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.change_label
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.outside_edges
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.outside_edges
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.middle_edges
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.middle_edges
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.edge_range
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.edge_range
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.reflection
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.reflection
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.rounded_near
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.rounded_near
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.trend_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.trend_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.hit_necessary
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.hit_necessary
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.hit_sufficient
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.hit_sufficient
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.shift_rule
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.shift_rule
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.chosen_near
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.chosen_near
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.chosen_at
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.chosen_at
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.upper_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.upper_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.lower_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.lower_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.apply_rule
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.apply_rule
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.var_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.var_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.rise_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.rise_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.fall_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.fall_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.rise_run
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.rise_run
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.segment_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.segment_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.pieces_bound
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.pieces_bound
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.pieces_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.pieces_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.clip_mem
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.clip_mem
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.clip_zero
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.clip_zero
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.clip_body
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.clip_body
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.clip_full
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.clip_full
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.clip_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.clip_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.clip_dist
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.clip_dist
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.share_mem
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.share_mem
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.share_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.share_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.share_dist
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.share_dist
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.large_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.large_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cycle_size
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cycle_size
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.sharp_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.sharp_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.sharp_cdf
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.sharp_cdf
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.span_upper
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.span_upper
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.span_full
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.span_full
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.span_left
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.span_left
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.span_right
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.span_right
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.span_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.span_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.window_sum
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.window_sum
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.component
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.component
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.lower_slope
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.lower_slope
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.strictly_increases
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.strictly_increases
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.median_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.median_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.empty_tail
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.empty_tail
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.wide_tail
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.wide_tail
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.stretch
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.stretch
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.inside_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.inside_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.inside_total
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.inside_total
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.strict_approach
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.strict_approach
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.tail_set
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.tail_set
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.tail_value
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.tail_value
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cell_count
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cell_count
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.mem_below
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.mem_below
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.tally_range
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.tally_range
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.tally_add
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.tally_add
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.err_add
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.err_add
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.err_size
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.err_size
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.distribution
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.distribution
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.optimal_corrections
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.optimal_corrections
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.best_monotone
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.best_monotone
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.adaptive_cost
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.adaptive_cost
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.least_cost
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.least_cost
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.index_address
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.index_address
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.check_clashes
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.check_clashes
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.last_turn
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.last_turn
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.short_obstruction
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.short_obstruction
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.fits_tracks
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.fits_tracks
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.down_near
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.down_near
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.first_endpoints
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.first_endpoints
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.up_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.up_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.down_gap
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.down_gap
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.toll_eq
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.toll_eq
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.scale_approx
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.scale_approx
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.toll_scaled
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.toll_scaled
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.toll_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.toll_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.tracks_iff
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.tracks_iff
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.tracks_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.tracks_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.project_mem
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.project_mem
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.first_follow
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.first_follow
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.follow_next
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.follow_next
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.follow_tracks
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.follow_tracks
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.trim_left
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.trim_left
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.trim_right
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.trim_right
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.trim_range
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.trim_range
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.trim_mono
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.trim_mono
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.trim_agree
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.trim_agree
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.trim_valid
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.trim_valid
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.count_rise
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.count_rise
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.up
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.up
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.down
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.down
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.turn_up
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.turn_up
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.turn_down
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.turn_down
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.start_turn
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.start_turn
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.sample_pos
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.sample_pos
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.sample_twice
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.sample_twice
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cdf_identity
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cdf_identity
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cdf_square
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cdf_square
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cdf_close
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.cdf_close
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.uniform_cdf
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.uniform_cdf
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.only_project
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.only_project
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.only_step
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.only_step
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.only_follow
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.only_follow
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.var_nonneg
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.var_nonneg
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.var_split
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.var_split
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.var_change
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.var_change
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.var_le
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.var_le
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.var_on_interval
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.var_on_interval
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.var_band
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.var_band
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.floor_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.floor_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.weight_error
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.weight_error
#check WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.one_cell
#print axioms WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.one_cell
