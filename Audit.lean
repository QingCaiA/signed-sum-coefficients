import Signed

/-! Show statements and kernel axiom dependencies of the published claims.
The separate Replay.lean also covers all private lemmas and generated declarations. -/

#check Signed.original_eq
#print axioms Signed.original_eq

#check Signed.count_factors
#print axioms Signed.count_factors

#check Signed.count_reversed
#print axioms Signed.count_reversed

#check Signed.form_perm
#print axioms Signed.form_perm

#check Signed.Q_perm
#print axioms Signed.Q_perm

#check Signed.Q_flip
#print axioms Signed.Q_flip

#check Signed.Q_coeff_odd
#print axioms Signed.Q_coeff_odd

#check Signed.Q_homogeneous
#print axioms Signed.Q_homogeneous

#check Signed.original_support
#print axioms Signed.original_support

#check Signed.answer_wrong_degree
#print axioms Signed.answer_wrong_degree

#check Signed.Q_two
#print axioms Signed.Q_two

#check Signed.Q_three
#print axioms Signed.Q_three

#check Signed.Q_four
#print axioms Signed.Q_four

#check Signed.Q_four_pairing
#print axioms Signed.Q_four_pairing

#check Signed.H_difference
#print axioms Signed.H_difference

#check Signed.specialize_zero
#print axioms Signed.specialize_zero

#check Signed.drop_many
#print axioms Signed.drop_many

#check Signed.compress_power
#print axioms Signed.compress_power

#check Signed.stepTwo_rise
#print axioms Signed.stepTwo_rise

#check Signed.Ct_factorial
#print axioms Signed.Ct_factorial

#check Signed.coeff_Q_two_entries
#print axioms Signed.coeff_Q_two_entries

#check Signed.coeff_Q_three
#print axioms Signed.coeff_Q_three

#check Signed.coeff_support_le_three
#print axioms Signed.coeff_support_le_three

#check Signed.coeff_Q_four_min
#print axioms Signed.coeff_Q_four_min

#check Signed.coeff_support_four_min
#print axioms Signed.coeff_support_four_min

#check Signed.hyp_den_ne
#print axioms Signed.hyp_den_ne

#check Signed.hyp_terminates
#print axioms Signed.hyp_terminates

#check Signed.basis_identity
#print axioms Signed.basis_identity

#check Signed.coeff_B_all
#print axioms Signed.coeff_B_all

#check Signed.coeff_H_pow
#print axioms Signed.coeff_H_pow

#check Signed.rodrigues
#print axioms Signed.rodrigues

#check Signed.legendre_monic
#print axioms Signed.legendre_monic

#check Signed.legendre_degree
#print axioms Signed.legendre_degree

#check Signed.legendre_second
#print axioms Signed.legendre_second

#check Signed.legendre_parity
#print axioms Signed.legendre_parity

#check Signed.B_legendre
#print axioms Signed.B_legendre

#check Signed.legendre_expansion
#print axioms Signed.legendre_expansion

#check Signed.integralQ_of_derivative
#print axioms Signed.integralQ_of_derivative

#check Signed.integralQ_parts
#print axioms Signed.integralQ_parts

#check Signed.legendre_orthogonal
#print axioms Signed.legendre_orthogonal

#check Signed.parts_ladder
#print axioms Signed.parts_ladder

#check Signed.ladder_legendre
#print axioms Signed.ladder_legendre

#check Signed.ladder_zero
#print axioms Signed.ladder_zero

#check Signed.ladder_annihilates
#print axioms Signed.ladder_annihilates

#check Signed.u_ne_zero
#print axioms Signed.u_ne_zero

#check Signed.u_ratio
#print axioms Signed.u_ratio

#check Signed.expansion
#print axioms Signed.expansion

#check Signed.Ct_step
#print axioms Signed.Ct_step

#check Signed.hyper_term
#print axioms Signed.hyper_term

#check Signed.hyper_sum
#print axioms Signed.hyper_sum

#check Signed.Q_five_split
#print axioms Signed.Q_five_split

#check Signed.K_coeff
#print axioms Signed.K_coeff

#check Signed.K_swap
#print axioms Signed.K_swap

#check Signed.coeff_Q_five
#print axioms Signed.coeff_Q_five

#check Signed.Dm_eq_fourValue
#print axioms Signed.Dm_eq_fourValue

#check Signed.coeff_Q_five_value
#print axioms Signed.coeff_Q_five_value

#check Signed.fiveValue_perm
#print axioms Signed.fiveValue_perm

#check Signed.tenPairs_card
#print axioms Signed.tenPairs_card

#check Signed.pairOrder_first
#print axioms Signed.pairOrder_first

#check Signed.coeff_Q_five_average
#print axioms Signed.coeff_Q_five_average

#check Signed.fiveAverage_perm
#print axioms Signed.fiveAverage_perm

#check Signed.coeff_Q_support_five
#print axioms Signed.coeff_Q_support_five

#check Signed.mem_families
#print axioms Signed.mem_families

#check Signed.specialize_one
#print axioms Signed.specialize_one

#check Signed.moment
#print axioms Signed.moment

#check Signed.formal_log_coeff
#print axioms Signed.formal_log_coeff

#check Signed.log_stable
#print axioms Signed.log_stable

#check Signed.log_odd
#print axioms Signed.log_odd

#check Signed.Z_coeff
#print axioms Signed.Z_coeff

#check Signed.original_coeff
#print axioms Signed.original_coeff

#check Signed.pivot_independent
#print axioms Signed.pivot_independent

#check Signed.pivot_average
#print axioms Signed.pivot_average

#check Signed.g_zero
#print axioms Signed.g_zero

#check Signed.recurrence
#print axioms Signed.recurrence

#check Signed.recurrence_divides
#print axioms Signed.recurrence_divides

#check Signed.answer_integral
#print axioms Signed.answer_integral

#check Signed.bitsum_fact
#print axioms Signed.bitsum_fact

#check Signed.L_valuation
#print axioms Signed.L_valuation

#check Signed.family_one_unique
#print axioms Signed.family_one_unique

#check Signed.family_term_bound
#print axioms Signed.family_term_bound

#check Signed.family_term_odd_den
#print axioms Signed.family_term_odd_den

#check Signed.answer_valuation
#print axioms Signed.answer_valuation

#check Signed.original_valuation
#print axioms Signed.original_valuation

#check Signed.answer_precision
#print axioms Signed.answer_precision

#check Signed.answer_pure
#print axioms Signed.answer_pure

#check Signed.interior_parts
#print axioms Signed.interior_parts

#check Signed.interior_pairing
#print axioms Signed.interior_pairing

#check Signed.first_interior
#print axioms Signed.first_interior

#check Signed.example_components
#print axioms Signed.example_components

#check Signed.example_groups
#print axioms Signed.example_groups

#check Signed.example_truncation
#print axioms Signed.example_truncation

#check Signed.example_precision
#print axioms Signed.example_precision

#check Signed.example_Q
#print axioms Signed.example_Q

#check Signed.lower_nonintegral
#print axioms Signed.lower_nonintegral

#check Signed.half_rise_ne
#print axioms Signed.half_rise_ne

#check Signed.step_ne
#print axioms Signed.step_ne

#check Signed.Ct_ne
#print axioms Signed.Ct_ne

#check Signed.series_bound
#print axioms Signed.series_bound

#check Signed.W_multinomial
#print axioms Signed.W_multinomial

#check Signed.U_single
#print axioms Signed.U_single

#check Signed.binaryGroup_diagonalization
#print axioms Signed.binaryGroup_diagonalization

#check Signed.binaryGroup_det
#print axioms Signed.binaryGroup_det

#check Signed.labelled_valuation
#print axioms Signed.labelled_valuation

#check Signed.even_multiplicities_zero
#print axioms Signed.even_multiplicities_zero

#check Signed.binary_vectors_zero
#print axioms Signed.binary_vectors_zero

#check Signed.form_flip
#print axioms Signed.form_flip

#check Signed.coeff_Q_three_step
#print axioms Signed.coeff_Q_three_step

#check Signed.coeff_B
#print axioms Signed.coeff_B

#check Signed.B_homogeneous
#print axioms Signed.B_homogeneous

#check Signed.G_coeff
#print axioms Signed.G_coeff

#check Signed.general_coeff
#print axioms Signed.general_coeff

#check Signed.g_integral
#print axioms Signed.g_integral

#check Signed.coordinate_estimate
#print axioms Signed.coordinate_estimate

#check Signed.U_bound
#print axioms Signed.U_bound

#check Signed.families_precision
#print axioms Signed.families_precision
