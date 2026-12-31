module

public import Sun24Conjecture.BasicAndScaling
public import Sun24Conjecture.LegendreThreeSquares
public import Sun24Conjecture.FiveSquaresAndTwin
public import Sun24Conjecture.Why24AndJacobian
public import Sun24Conjecture.LocalClassAndCertificates
public import Sun24Conjecture.TensorAndDispersion
public import Sun24Conjecture.ConjectureBridges

@[expose] public section

/-!
# Compile-Time Kernel Axiom Audit for Sun's 24-Conjecture Formalization

Every `#guard_msgs in #print axioms` check below is enforced at compile time by `lake build`.
Compilation fails if any audited theorem depends on `sorryAx`, `Lean.ofReduceBool`,
`Lean.trustCompiler`, or any custom `axiom` outside Lean 4's three standard foundational axioms
`[propext, Classical.choice, Quot.sound]`.

All **98** audited theorems across all seven mathematical modules depend exclusively on subsets of
`{propext, Classical.choice, Quot.sound}`.
-/

/-! ## 1. `BasicAndScaling`: Norm Form, Parametrizations, and Two-Way `16`-Scaling -/

/-- info: 'Sun24Conjecture.quarticQ_eq_sum_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.quarticQ_eq_sum_sq

/-- info: 'Sun24Conjecture.prime_577' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prime_577

/-- info: 'Sun24Conjecture.quarticQ_gaussian_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.quarticQ_gaussian_norm

/-- info: 'Sun24Conjecture.quarticQ_pos_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.quarticQ_pos_of_ne_zero

/-- info: 'Sun24Conjecture.five_seven_six_sShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.five_seven_six_sShift

/-- info: 'Sun24Conjecture.isSun24Rep_iff_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSun24Rep_iff_admissible

/-- info: 'Sun24Conjecture.isSun24PosRep_iff_posAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSun24PosRep_iff_posAdmissible

/-- info: 'Sun24Conjecture.four_dvd_of_sum_four_sq_mul_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.four_dvd_of_sum_four_sq_mul_sixteen

/-- info: 'Sun24Conjecture.isSun24Rep_mul_sixteen_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSun24Rep_mul_sixteen_iff

/-- info: 'Sun24Conjecture.isSun24PosRep_mul_sixteen_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSun24PosRep_mul_sixteen_iff

/-- info: 'Sun24Conjecture.isSun24Rep_pow_sixteen_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSun24Rep_pow_sixteen_iff

/-- info: 'Sun24Conjecture.fourth_power_scaling' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Sun24Conjecture.fourth_power_scaling

/-- info: 'Sun24Conjecture.fourth_power_pos_scaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.fourth_power_pos_scaling

/-- info: 'Sun24Conjecture.sShift_mul_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.sShift_mul_two

/-- info: 'Sun24Conjecture.sixteen_dvd_sShift_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.sixteen_dvd_sShift_iff

/-- info: 'Sun24Conjecture.quaternionic_reformulation_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.quaternionic_reformulation_identity

/-! ## 2. `FiveSquaresAndTwin`: Local Solvability, Untwisted Twin Hasse Failures, and Five Squares -/

/-- info: 'Sun24Conjecture.sun24_locally_solvable_prime_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.sun24_locally_solvable_prime_pow

/-- info: 'Sun24Conjecture.twin_locally_solvable_prime_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.twin_locally_solvable_prime_pow

/-- info: 'Sun24Conjecture.sigma2_not_congruence_determined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.sigma2_not_congruence_determined

/-- info: 'Sun24Conjecture.isTwinRep_mul_sixteen_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isTwinRep_mul_sixteen_iff

/-- info: 'Sun24Conjecture.not_isTwinRep_of_mem_prim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.not_isTwinRep_of_mem_prim

/-- info: 'Sun24Conjecture.not_isTwinRep_pow_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.not_isTwinRep_pow_sixteen

/-- info: 'Sun24Conjecture.infinite_untwisted_twin_exceptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.infinite_untwisted_twin_exceptions

/-- info: 'Sun24Conjecture.isSun24SixRep_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSun24SixRep_all

/-- info: 'Sun24Conjecture.not_isSun24FivePosRep_of_mem_E5_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.not_isSun24FivePosRep_of_mem_E5_plus

/-- info: 'Sun24Conjecture.isSun24FivePosRep_iff_le_1000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSun24FivePosRep_iff_le_1000

/-- info: 'Sun24Conjecture.isSun24FiveRepRestricted_le_1000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSun24FiveRepRestricted_le_1000

/-- info: 'Sun24Conjecture.isOneCondRep_le_1000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isOneCondRep_le_1000

/-- info: 'Sun24Conjecture.thm_five_i_of_legendre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_five_i_of_legendre

/-- info: 'Sun24Conjecture.thm_five_ii_of_legendre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_five_ii_of_legendre

/-- info: 'Sun24Conjecture.thm_onecond_of_legendre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_onecond_of_legendre

/-! ## 2B. `LegendreThreeSquares` & Unconditional Five-Square / 2-Ray Theorems -/

/-- info: 'Sun24Conjecture.not_isSumThreeSquares_of_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.not_isSumThreeSquares_of_obstruction

/-- info: 'Sun24Conjecture.legendre_three_squares_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.legendre_three_squares_prop

/-- info: 'Sun24Conjecture.isSumThreeSquares_iff_not_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSumThreeSquares_iff_not_obstruction

/-- info: 'Sun24Conjecture.legendre_three_squares_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.legendre_three_squares_iff

/-- info: 'Sun24Conjecture.thm_five_i_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_five_i_unconditional

/-- info: 'Sun24Conjecture.isSun24FiveRep_all_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSun24FiveRep_all_unconditional

/-- info: 'Sun24Conjecture.thm_five_ii_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_five_ii_unconditional

/-- info: 'Sun24Conjecture.thm_onecond_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_onecond_unconditional

/-- info: 'Sun24Conjecture.sShift_ray_two_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.sShift_ray_two_pos

/-- info: 'Sun24Conjecture.sShift_ray_five_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.sShift_ray_five_pos

/-- info: 'Sun24Conjecture.two_ray_pos_locally_solvable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.two_ray_pos_locally_solvable

/-- info: 'Sun24Conjecture.two_ray_pos_locally_solvable_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.two_ray_pos_locally_solvable_all

/-- info: 'Sun24Conjecture.two_ray_nonneg_locally_solvable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.two_ray_nonneg_locally_solvable

/-! ## 3. `Why24AndJacobian`: Sharp Shift Thresholds and Explicit `ℚ`-Isogeny Morphisms -/

/-- info: 'Sun24Conjecture.isSun24ShiftRep_le_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSun24ShiftRep_le_six

/-- info: 'Sun24Conjecture.not_isSun24ShiftRep_seven_of_le_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.not_isSun24ShiftRep_seven_of_le_neg_two

/-- info: 'Sun24Conjecture.isSun24ShiftRep_neg_one_lt_23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSun24ShiftRep_neg_one_lt_23

/-- info: 'Sun24Conjecture.not_isSun24ShiftRep_neg_one_23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.not_isSun24ShiftRep_neg_one_23

/-- info: 'Sun24Conjecture.isSun24ShiftRep_24_and_120_on_T6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSun24ShiftRep_24_and_120_on_T6

/-- info: 'Sun24Conjecture.not_isSun24ShiftRep_120_184' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.not_isSun24ShiftRep_120_184

/-- info: 'Sun24Conjecture.isSun24ShiftRep_24_le_184' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSun24ShiftRep_24_le_184

/-- info: 'Sun24Conjecture.unique_shift_24_on_T7_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.unique_shift_24_on_T7_bounded

/-- info: 'Sun24Conjecture.weierstrass_E1_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.weierstrass_E1_transform

/-- info: 'Sun24Conjecture.weierstrass_E2_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.weierstrass_E2_transform

/-- info: 'Sun24Conjecture.weierstrass_E3_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.weierstrass_E3_transform

/-- info: 'Sun24Conjecture.jac_composite_to_E1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.jac_composite_to_E1

/-- info: 'Sun24Conjecture.jac_composite_to_E2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.jac_composite_to_E2

/-- info: 'Sun24Conjecture.jac_composite_to_E3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.jac_composite_to_E3

/-- info: 'Sun24Conjecture.E3_minimal_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.E3_minimal_invariants

/-- info: 'Sun24Conjecture.E3_j_invariant_not_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.E3_j_invariant_not_integral

/-! ## 4. `LocalClassAndCertificates`: Lemma 7.1, Finite Certificates, and Wu `P_2` Barrier -/

/-- info: 'Sun24Conjecture.lemma_7_1_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.lemma_7_1_explicit

/-- info: 'Sun24Conjecture.lemma_7_1_local_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.lemma_7_1_local_class

/-- info: 'Sun24Conjecture.E4_prim_card' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.E4_prim_card

/-- info: 'Sun24Conjecture.E4_prim_mod_eight_ne_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.E4_prim_mod_eight_ne_four

/-- info: 'Sun24Conjecture.E4_prim_squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.E4_prim_squares

/-- info: 'Sun24Conjecture.not_isSun24PosRep_of_mem_E4_prim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.not_isSun24PosRep_of_mem_E4_prim

/-- info: 'Sun24Conjecture.isSun24Rep_le_5000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSun24Rep_le_5000

/--
info: 'Sun24Conjecture.isSun24PosRep_iff_strip16_not_mem_E4_prim_le_4000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sun24Conjecture.isSun24PosRep_iff_strip16_not_mem_E4_prim_le_4000

/-- info: 'Sun24Conjecture.univariate_square_pos_exceptions_le_63' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.univariate_square_pos_exceptions_le_63

/-- info: 'Sun24Conjecture.isSun24PosRep_bottleneck_10e13' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSun24PosRep_bottleneck_10e13

/-- info: 'Sun24Conjecture.isSun24PosRep_bottleneck_2e13' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSun24PosRep_bottleneck_2e13

/-- info: 'Sun24Conjecture.max_5sq_pos_lb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.max_5sq_pos_lb

/-- info: 'Sun24Conjecture.wu_five_pos_sq_barrier_10e10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.wu_five_pos_sq_barrier_10e10

/-- info: 'Sun24Conjecture.wu_p2_thin_shell_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.wu_p2_thin_shell_witness

/-! ## 5. `TensorAndDispersion`: Tensor Rank, K3 Pencil, Fiber Rigidity, and Parseval Floor -/

/-- info: 'Sun24Conjecture.quarticQ_rat_waring_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.quarticQ_rat_waring_four

/-- info: 'Sun24Conjecture.det_cat2Matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.det_cat2Matrix

/-- info: 'Sun24Conjecture.apolarDiscPoly_not_neg_three_mul_rat_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.apolarDiscPoly_not_neg_three_mul_rat_sq

/-- info: 'Sun24Conjecture.quarticQ_bilinear_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.quarticQ_bilinear_diff

/-- info: 'Sun24Conjecture.foldQuarticF_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.foldQuarticF_ne_zero

/-- info: 'Sun24Conjecture.inhomogeneous_K3_pencil_elimination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.inhomogeneous_K3_pencil_elimination

/-- info: 'Sun24Conjecture.composite_K3_pencil_elimination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.composite_K3_pencil_elimination

/-- info: 'Sun24Conjecture.quarticQ_vertical_fiber_factor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.quarticQ_vertical_fiber_factor

/-- info: 'Sun24Conjecture.quarticQ_mod_p_partner_congruence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.quarticQ_mod_p_partner_congruence

/-- info: 'Sun24Conjecture.vertical_collision_y_sum_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.vertical_collision_y_sum_bounds

/-- info: 'Sun24Conjecture.fiber_L1_collapse_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.fiber_L1_collapse_lower_bound

/-- info: 'Sun24Conjecture.quarticQ_second_diff_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.quarticQ_second_diff_b

/-- info: 'Sun24Conjecture.supporting_tangent_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.supporting_tangent_nonneg

/-- info: 'Sun24Conjecture.mod_p_parseval_integrality_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.mod_p_parseval_integrality_floor

/-! ## 6. `ConjectureBridges`: Univariate Bunyakovsky Bridge, `HR*(η)`, and LP-Optimality -/

/-- info: 'Sun24Conjecture.bivariate_quartic_prime_implies_sun24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.bivariate_quartic_prime_implies_sun24

/-- info: 'Sun24Conjecture.univariate_bunyakovsky_implies_full_sun24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.univariate_bunyakovsky_implies_full_sun24

/-- info: 'Sun24Conjecture.well_factorable_sifted_sum_two_squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.well_factorable_sifted_sum_two_squares

/-- info: 'Sun24Conjecture.top_slice_unique_p3_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.top_slice_unique_p3_factor

/-- info: 'Sun24Conjecture.thetaHR_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thetaHR_strictMonoOn

/-- info: 'Sun24Conjecture.thetaHR_greaves_threshold_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thetaHR_greaves_threshold_iff

/-- info: 'Sun24Conjecture.hrstar_modulus_critical_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.hrstar_modulus_critical_iff

/-- info: 'Sun24Conjecture.lp_dual_reflected_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.lp_dual_reflected_pairing

/-- info: 'Sun24Conjecture.lp_dual_residual_ratio_le_crit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.lp_dual_residual_ratio_le_crit

/-- info: 'Sun24Conjecture.lp_kernel_sq_gt_35' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.lp_kernel_sq_gt_35
