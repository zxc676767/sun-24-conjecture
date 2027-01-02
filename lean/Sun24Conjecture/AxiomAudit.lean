module

public import Sun24Conjecture.BasicAndScaling
public import Sun24Conjecture.LegendreThreeSquares
public import Sun24Conjecture.FiveSquaresAndTwin
public import Sun24Conjecture.Why24AndJacobian
public import Sun24Conjecture.Why24Complete
public import Sun24Conjecture.Why24DescentAndBD
public import Sun24Conjecture.LocalClassAndCertificates
public import Sun24Conjecture.TensorAndDispersion
public import Sun24Conjecture.SieveAndLPRigidity
public import Sun24Conjecture.ConjectureBridges
public import Sun24Conjecture.HyperKloostermanAndMellin
public import Sun24Conjecture.PaperBlueprint
public import Sun24Conjecture.NewBreakthroughsH123
public import Sun24Conjecture.NewBreakthroughsJ123
public import Sun24Conjecture.AnalyticSieveAndSalieUpgrade
public import Sun24Conjecture.NewBreakthroughsK123
public import Sun24Conjecture.SieveEnvelopeAndPrimeSqUpgrade
public import Sun24Conjecture.NewBreakthroughsL123

@[expose] public section

/-!
# Compile-Time Kernel Axiom Audit for Sun's 24-Conjecture Complete Paper Formalization

Every `#guard_msgs in #print axioms` check below is enforced at compile time by `lake build --wfail`.
Compilation fails if any audited theorem depends on `sorryAx`, `Lean.ofReduceBool`,
`Lean.trustCompiler`, or any custom foundational assumption outside Lean 4's three standard axioms
`[propext, Classical.choice, Quot.sound]`.

All **416** audited theorems across all **18** mathematical modules depend exclusively on subsets of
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

/-! ## 3. `LegendreThreeSquares` & Unconditional Five-Square / 2-Ray Theorems -/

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

/-! ## 4. `Why24AndJacobian`: Sharp Shift Thresholds and Explicit `ℚ`-Isogeny Morphisms -/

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

/-! ## 5. `LocalClassAndCertificates`: Lemma 7.1, Finite Certificates, and Wu `P_2` Barrier -/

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

/-! ## 6. `TensorAndDispersion`: Tensor Rank, K3 Pencil, Fiber Rigidity, and Parseval Floor -/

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

/-! ## 7. `ConjectureBridges`: Univariate Bunyakovsky Bridge, `HR*(η)`, and LP-Optimality -/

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

/-! ## 8. `Why24Complete`: §3 Degree Rigidity (`Prop. 3.6`) and "Why 24?" (`Thm. 3.7`) -/

/-- info: 'Sun24Conjecture.polyQuarticQ_eq_expanded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.polyQuarticQ_eq_expanded

/-- info: 'Sun24Conjecture.polyQuarticQ_natDegree_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.polyQuarticQ_natDegree_le

/-- info: 'Sun24Conjecture.polyQuarticQ_coeff_four_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.polyQuarticQ_coeff_four_mul

/-- info: 'Sun24Conjecture.quarticQ_rat_pos_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.quarticQ_rat_pos_of_ne_zero

/-- info: 'Sun24Conjecture.prop_noslice_natDegree_quarticQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_noslice_natDegree_quarticQ

/-- info: 'Sun24Conjecture.prop_noslice_natDegree_quarticQ_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_noslice_natDegree_quarticQ_real

/-- info: 'Sun24Conjecture.prop_noslice_irreducible_in_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_noslice_irreducible_in_n

/-- info: 'Sun24Conjecture.prop_noslice_no_degree_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_noslice_no_degree_le_two

/-- info: 'Sun24Conjecture.prop_noslice_no_degree_le_two_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_noslice_no_degree_le_two_real

/-- info: 'Sun24Conjecture.checkSumTwoSquaresBool_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.checkSumTwoSquaresBool_eq_true_iff

/-- info: 'Sun24Conjecture.mem_why24CandSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.mem_why24CandSet_iff

/-- info: 'Sun24Conjecture.isSun24ShiftRep_iff_exists_mem_why24CandSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSun24ShiftRep_iff_exists_mem_why24CandSet

/-- info: 'Sun24Conjecture.why24CandSet_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.why24CandSet_7

/-- info: 'Sun24Conjecture.why24CandSet_12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.why24CandSet_12

/-- info: 'Sun24Conjecture.why24CandSet_23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.why24CandSet_23

/-- info: 'Sun24Conjecture.why24CandSet_44' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.why24CandSet_44

/-- info: 'Sun24Conjecture.why24CandSet_76' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.why24CandSet_76

/-- info: 'Sun24Conjecture.why24CandSet_79' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.why24CandSet_79

/-- info: 'Sun24Conjecture.why24CandSet_184' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.why24CandSet_184

/-- info: 'Sun24Conjecture.not_inSc_02_and_12_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.not_inSc_02_and_12_of_pos

/-- info: 'Sun24Conjecture.no_pos_R1_of_nagell_lutz_E1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.no_pos_R1_of_nagell_lutz_E1

/-- info: 'Sun24Conjecture.no_pos_E2_point_dividing_576' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.no_pos_E2_point_dividing_576

/-- info: 'Sun24Conjecture.no_pos_R2_of_nagell_lutz_E2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.no_pos_R2_of_nagell_lutz_E2

/-- info: 'Sun24Conjecture.no_pos_R3_of_nagell_lutz_E3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.no_pos_R3_of_nagell_lutz_E3

/-- info: 'Sun24Conjecture.fermat_y4_add_z2_ne_x4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.fermat_y4_add_z2_ne_x4

/-- info: 'Sun24Conjecture.fermat_x4_sub_y4_ne_z2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.fermat_x4_sub_y4_ne_z2

/-- info: 'Sun24Conjecture.system_06_11_12_iff_eq_24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.system_06_11_12_iff_eq_24

/-- info: 'Sun24Conjecture.not_system_06_11_12_of_ne_24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.not_system_06_11_12_of_ne_24

/-- info: 'Sun24Conjecture.why24_T6_combinatorial_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.why24_T6_combinatorial_exhaustion

/-- info: 'Sun24Conjecture.why24_T6_unconditional_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.why24_T6_unconditional_reduction

/-- info: 'Sun24Conjecture.distToNearestInt_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.distToNearestInt_nonneg

/-- info: 'Sun24Conjecture.distToNearestInt_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.distToNearestInt_le_half

/-- info: 'Sun24Conjecture.distToNearestInt_le_abs_sub_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.distToNearestInt_le_abs_sub_int

/-- info: 'Sun24Conjecture.baker_davenport_reduction_zpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.baker_davenport_reduction_zpow

/-- info: 'Sun24Conjecture.baker_davenport_log_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.baker_davenport_log_bound

/-- info: 'Sun24Conjecture.thm_why24_of_elliptic_rank_and_pell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_why24_of_elliptic_rank_and_pell_bound

/-! ## 9. `SieveAndLPRigidity`: §8 Plastic-Constant LP, §9 Hölder–Landreau, & §10 Filtration -/

/-- info: 'Sun24Conjecture.three_rpow_three_fourths_pow_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.three_rpow_three_fourths_pow_four

/-- info: 'Sun24Conjecture.three_rpow_three_fourths_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.three_rpow_three_fourths_bounds

/-- info: 'Sun24Conjecture.sSqRoot_identities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.sSqRoot_identities

/-- info: 'Sun24Conjecture.alpha4Sq_gt_one_seventh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.alpha4Sq_gt_one_seventh

/-- info: 'Sun24Conjecture.rational_cutoff_93_div_40_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.rational_cutoff_93_div_40_margin

/-- info: 'Sun24Conjecture.plastic_cubic_unique_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.plastic_cubic_unique_root

/-- info: 'Sun24Conjecture.plasticRho_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.plasticRho_cubic

/-- info: 'Sun24Conjecture.plasticRho_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.plasticRho_unique

/-- info: 'Sun24Conjecture.plasticRho_bounds_and_alpha_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.plasticRho_bounds_and_alpha_chain

/-- info: 'Sun24Conjecture.plasticRho_barycenter_identities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.plasticRho_barycenter_identities

/-- info: 'Sun24Conjecture.prop_P4_LP_subgradient_optimality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_P4_LP_subgradient_optimality

/-- info: 'Sun24Conjecture.even_subsets_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.even_subsets_card

/-- info: 'Sun24Conjecture.even_subsets_mem_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.even_subsets_mem_card

/-- info: 'Sun24Conjecture.two_sort_parity_symmetrization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.two_sort_parity_symmetrization

/-- info: 'Sun24Conjecture.convMuSqOneChiPrimePow_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.convMuSqOneChiPrimePow_closed_form

/-- info: 'Sun24Conjecture.rhoCongRoot_prime_pow_ge_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.rhoCongRoot_prime_pow_ge_conv

/-- info: 'Sun24Conjecture.tauPrimePow_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.tauPrimePow_zero

/-- info: 'Sun24Conjecture.tauPrimePow_one_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.tauPrimePow_one_left

/-- info: 'Sun24Conjecture.tauPrimePow_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.tauPrimePow_nonneg

/-- info: 'Sun24Conjecture.tauPrimePow_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.tauPrimePow_pos

/-- info: 'Sun24Conjecture.tauPrimePow_chu_vandermonde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.tauPrimePow_chu_vandermonde

/-- info: 'Sun24Conjecture.tauAlpha_one_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.tauAlpha_one_right

/-- info: 'Sun24Conjecture.tauAlpha_one_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.tauAlpha_one_left

/-- info: 'Sun24Conjecture.tauAlpha_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.tauAlpha_nonneg

/-- info: 'Sun24Conjecture.tauAlpha_dirichlet_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.tauAlpha_dirichlet_conv

/-- info: 'Sun24Conjecture.exists_r_smallest_factors_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.exists_r_smallest_factors_bound

/-- info: 'Sun24Conjecture.landreau_truncated_divisor_ineq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.landreau_truncated_divisor_ineq

/-- info: 'Sun24Conjecture.finset_holder_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.finset_holder_rpow

/--
info: 'Sun24Conjecture.prop_holder_landreau_truncated_divisor_majorant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sun24Conjecture.prop_holder_landreau_truncated_divisor_majorant

/-- info: 'Sun24Conjecture.holder_landreau_65_16_prime_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.holder_landreau_65_16_prime_bound

/-- info: 'Sun24Conjecture.divisor_factorization_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.divisor_factorization_dichotomy

/-- info: 'Sun24Conjecture.divisor_factorization_trichotomy_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.divisor_factorization_trichotomy_all

/-- info: 'Sun24Conjecture.hasDerivAt_blowupProfileU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.hasDerivAt_blowupProfileU

/-- info: 'Sun24Conjecture.blowupProfileU_strict_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.blowupProfileU_strict_max

/-- info: 'Sun24Conjecture.blowupProfileW_max_on_unit_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.blowupProfileW_max_on_unit_interval

/-- info: 'Sun24Conjecture.mod_p_amplifier_fourier_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.mod_p_amplifier_fourier_conservation

/-- info: 'Sun24Conjecture.hilbertEd_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.hilbertEd_closed_form

/-- info: 'Sun24Conjecture.hilbertVd_four_mul_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.hilbertVd_four_mul_closed_form

/-- info: 'Sun24Conjecture.hilbert_ratio_tendsto_seven_thirty_seconds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.hilbert_ratio_tendsto_seven_thirty_seconds

/-! ## 10. `HyperKloostermanAndMellin`: §10.1 Type II Bijection & §11 Hyper-Kloosterman / Mellin -/

/-- info: 'Sun24Conjecture.typeII_large_prime_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.typeII_large_prime_unique

/-- info: 'Sun24Conjecture.typeII_cofactor_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.typeII_cofactor_decomposition

/-- info: 'Sun24Conjecture.typeII_exact_bilinear_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.typeII_exact_bilinear_sum

/-- info: 'Sun24Conjecture.exp_two_pi_I_div_pow_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.exp_two_pi_I_div_pow_eq_one

/-- info: 'Sun24Conjecture.stdAddChar_apply_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.stdAddChar_apply_exp

/-- info: 'Sun24Conjecture.stdAddChar_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.stdAddChar_ne_one

/-- info: 'Sun24Conjecture.stdAddChar_isPrimitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.stdAddChar_isPrimitive

/-- info: 'Sun24Conjecture.kloosterman_product_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.kloosterman_product_identity

/-- info: 'Sun24Conjecture.kloosterman_product_identity_stdAddChar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.kloosterman_product_identity_stdAddChar

/-- info: 'Sun24Conjecture.sum_addChar_sq_eq_quad_gaussSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.sum_addChar_sq_eq_quad_gaussSum

/-- info: 'Sun24Conjecture.hyperKl112_conj_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.hyperKl112_conj_self

/-- info: 'Sun24Conjecture.hyperKl112_zero_freq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.hyperKl112_zero_freq

/-- info: 'Sun24Conjecture.hyperKl112_all_gamma_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.hyperKl112_all_gamma_product

/-- info: 'Sun24Conjecture.hyperKl112_additive_plancherel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.hyperKl112_additive_plancherel

/-- info: 'Sun24Conjecture.kloosterman_fourth_moment_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.kloosterman_fourth_moment_product

/-- info: 'Sun24Conjecture.hyperKl112_mellin_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.hyperKl112_mellin_trivial

/-- info: 'Sun24Conjecture.hyperKl112_mellin_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.hyperKl112_mellin_reduction

/-- info: 'Sun24Conjecture.hyperKl112_mellin_odd_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.hyperKl112_mellin_odd_vanishing

/-- info: 'Sun24Conjecture.hyperKl112_mellin_even_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.hyperKl112_mellin_even_factorization

/-- info: 'Sun24Conjecture.bezout_three_way_partial_fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.bezout_three_way_partial_fraction

/-- info: 'Sun24Conjecture.curveSumKm_mu4_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.curveSumKm_mu4_invariant

/-- info: 'Sun24Conjecture.charAvgGj_mu4_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.charAvgGj_mu4_vanishing

/-! ## 11. `PaperBlueprint`: Complete Main-Theorem Blueprint (`Theorems 1.3–1.9`, `§6`, `§8`, `§9`, `§10`) -/

/-- info: 'Sun24Conjecture.checkSumTwoSqBool_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.checkSumTwoSqBool_eq_true_iff

/-- info: 'Sun24Conjecture.checkTwoRayPosBool_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.checkTwoRayPosBool_eq_true_iff

/-- info: 'Sun24Conjecture.delta2Full_mod32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.delta2Full_mod32

/-- info: 'Sun24Conjecture.delta2Full_bounds_of_not_dvd_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.delta2Full_bounds_of_not_dvd_sixteen

/-- info: 'Sun24Conjecture.card_mod32_not_dvd_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.card_mod32_not_dvd_sixteen

/-- info: 'Sun24Conjecture.sum_delta2Full_mod32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.sum_delta2Full_mod32

/-- info: 'Sun24Conjecture.sum_sq_delta2Full_mod32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.sum_sq_delta2Full_mod32

/-- info: 'Sun24Conjecture.global_second_moment_constant_847_1530' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.global_second_moment_constant_847_1530

/-- info: 'Sun24Conjecture.window_cauchy_schwarz_2adic_ratios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.window_cauchy_schwarz_2adic_ratios

/-- info: 'Sun24Conjecture.finset_sq_sum_le_card_mul_sum_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.finset_sq_sum_le_card_mul_sum_sq

/-- info: 'Sun24Conjecture.cauchy_schwarz_pos_support_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.cauchy_schwarz_pos_support_lower_bound

/-- info: 'Sun24Conjecture.thm_1_4_positive_density_deduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_1_4_positive_density_deduction

/-- info: 'Sun24Conjecture.thm_9_8_congruence_locking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_9_8_congruence_locking

/-- info: 'Sun24Conjecture.thm_9_8_square_density_from_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_9_8_square_density_from_moments

/-- info: 'Sun24Conjecture.strip16_val16_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.strip16_val16_spec

/-- info: 'Sun24Conjecture.strip16_val16_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.strip16_val16_unique

/-- info: 'Sun24Conjecture.isSun24Rep_iff_strip16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSun24Rep_iff_strip16

/-- info: 'Sun24Conjecture.isSun24PosRep_iff_strip16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSun24PosRep_iff_strip16

/-- info: 'Sun24Conjecture.thm_1_3_i_from_primitive_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_1_3_i_from_primitive_cert

/-- info: 'Sun24Conjecture.thm_1_3_i_at_2e13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_1_3_i_at_2e13

/-- info: 'Sun24Conjecture.isSun24Rep_of_strip16_le_5000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSun24Rep_of_strip16_le_5000

/-- info: 'Sun24Conjecture.thm_1_3_ii_from_primitive_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_1_3_ii_from_primitive_cert

/-- info: 'Sun24Conjecture.thm_1_3_ii_at_2e13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_1_3_ii_at_2e13

/--
info: 'Sun24Conjecture.isSun24PosRep_iff_strip16_not_mem_E4_prim_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sun24Conjecture.isSun24PosRep_iff_strip16_not_mem_E4_prim_all

/-- info: 'Sun24Conjecture.strip16_sq_mem_E4_prim_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.strip16_sq_mem_E4_prim_iff

/-- info: 'Sun24Conjecture.dyadic_16_exceptional_set_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.dyadic_16_exceptional_set_transfer

/-- info: 'Sun24Conjecture.isSun24PosRep_implies_isSun24Rep' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSun24PosRep_implies_isSun24Rep

/-- info: 'Sun24Conjecture.thm_1_7_ii_all_n_exceptional_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_1_7_ii_all_n_exceptional_bound

/-- info: 'Sun24Conjecture.isTwoRayPosRep_mul_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isTwoRayPosRep_mul_sixteen

/-- info: 'Sun24Conjecture.isTwoRayPosRep_implies_isSun24PosRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isTwoRayPosRep_implies_isSun24PosRep

/-- info: 'Sun24Conjecture.thm_9_15_two_ray_all_n_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_9_15_two_ray_all_n_transfer

/-- info: 'Sun24Conjecture.card_mod2400_not_dvd_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.card_mod2400_not_dvd_sixteen

/-- info: 'Sun24Conjecture.prop_9_12_ii_mod2400_kernel_cert' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_9_12_ii_mod2400_kernel_cert

/-- info: 'Sun24Conjecture.prop_9_12_ii_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_9_12_ii_explicit

/-- info: 'Sun24Conjecture.prop_9_12_ii_two_ray_presieve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_9_12_ii_two_ray_presieve

/-- info: 'Sun24Conjecture.thm_9_15_mollifier_sign_bootstrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_9_15_mollifier_sign_bootstrap

/-- info: 'Sun24Conjecture.cor_1_8_primes_intervals_progressions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.cor_1_8_primes_intervals_progressions

/-- info: 'Sun24Conjecture.cor_1_8_interval_progression_exponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.cor_1_8_interval_progression_exponents

/-- info: 'Sun24Conjecture.thin_shell_small_square_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thin_shell_small_square_transfer

/-- info: 'Sun24Conjecture.thin_shell_power_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thin_shell_power_scale

/-- info: 'Sun24Conjecture.cor_1_8_thin_shell_instantiations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.cor_1_8_thin_shell_instantiations

/-- info: 'Sun24Conjecture.rpow_succ_sub_gt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.rpow_succ_sub_gt_one

/-- info: 'Sun24Conjecture.piatetski_shapiro_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.piatetski_shapiro_strictMono

/-- info: 'Sun24Conjecture.prop_9_7_i_piatetski_shapiro_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_9_7_i_piatetski_shapiro_bound

/-- info: 'Sun24Conjecture.prop_9_7_i_piatetski_shapiro_power_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_9_7_i_piatetski_shapiro_power_bound

/-- info: 'Sun24Conjecture.bad_representation_cauchy_schwarz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.bad_representation_cauchy_schwarz

/-- info: 'Sun24Conjecture.bad_representation_off_diagonal_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.bad_representation_off_diagonal_bound

/-- info: 'Sun24Conjecture.cor_1_8_ii_exponent_certifications' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.cor_1_8_ii_exponent_certifications

/-- info: 'Sun24Conjecture.cor_1_8_iii_three_and_four_prime_exponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.cor_1_8_iii_three_and_four_prime_exponents

/-- info: 'Sun24Conjecture.cor_1_8_iv_bdg_waring_goldbach_sun_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.cor_1_8_iv_bdg_waring_goldbach_sun_iff

/-- info: 'Sun24Conjecture.thm_1_6_i_chen_P2_structure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_1_6_i_chen_P2_structure

/-- info: 'Sun24Conjecture.thm_1_6_i_chen_P2_structure_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_1_6_i_chen_P2_structure_cube

/-- info: 'Sun24Conjecture.thm_1_6_ii_richert_omega_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_1_6_ii_richert_omega_le_four

/-- info: 'Sun24Conjecture.thm_1_6_ii_alpha4_gt_one_seventh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_1_6_ii_alpha4_gt_one_seventh

/-- info: 'Sun24Conjecture.full_sun24_of_primitive_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.full_sun24_of_primitive_above

/-- info: 'Sun24Conjecture.bad_sifted_has_two_distinct_p3_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.bad_sifted_has_two_distinct_p3_factors

/-- info: 'Sun24Conjecture.prop_10_9_i_bilinear_typeII_cofactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_10_9_i_bilinear_typeII_cofactor

/-- info: 'Sun24Conjecture.thm_1_9_i_bt_and_bt_star_counting_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_1_9_i_bt_and_bt_star_counting_bounds

/-- info: 'Sun24Conjecture.thm_1_9_i_bt_implies_full_sun24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_1_9_i_bt_implies_full_sun24

/--
info: 'Sun24Conjecture.thm_1_9_i_bt_star_partition_implies_full_sun24' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sun24Conjecture.thm_1_9_i_bt_star_partition_implies_full_sun24

/-- info: 'Sun24Conjecture.chi4_mul_p3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.chi4_mul_p3

/-- info: 'Sun24Conjecture.chi4_div_eq_of_mod4_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.chi4_div_eq_of_mod4_one

/--
info: 'Sun24Conjecture.isSumTwoSquares_of_sum_divisors_chi4_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sun24Conjecture.isSumTwoSquares_of_sum_divisors_chi4_ne_zero

/-- info: 'Sun24Conjecture.dirichlet_hyperbola_pointwise_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.dirichlet_hyperbola_pointwise_identity

/-- info: 'Sun24Conjecture.thm_1_9_ii_tau_chi_implies_full_sun24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_1_9_ii_tau_chi_implies_full_sun24

/-- info: 'Sun24Conjecture.thm_1_9_iii_wf_implies_full_sun24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_1_9_iii_wf_implies_full_sun24

/-- info: 'Sun24Conjecture.thm_1_9_all_three_bridges_at_5000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_1_9_all_three_bridges_at_5000

/-- info: 'Sun24Conjecture.prop_3_5_finite_shifts_sublinear_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_3_5_finite_shifts_sublinear_bound

/-- info: 'Sun24Conjecture.prop_9_10_i_pure_sun_shifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_9_10_i_pure_sun_shifts

/-! ## 12. `NewBreakthroughsH123`: Routes 1–3 (`§9.5`, `§9.6`, `§10.4`) -/

/-- info: 'Sun24Conjecture.isSingleRayTwoPosRep_implies_isSun24PosRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSingleRayTwoPosRep_implies_isSun24PosRep

/-- info: 'Sun24Conjecture.isSingleRayTwoPosRep_mul_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.isSingleRayTwoPosRep_mul_sixteen

/-- info: 'Sun24Conjecture.single_ray_two_not_solvable_of_bad_mod32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.single_ray_two_not_solvable_of_bad_mod32

/-- info: 'Sun24Conjecture.prop_9_12_iii_single_ray_mod2400_cert' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_9_12_iii_single_ray_mod2400_cert

/-- info: 'Sun24Conjecture.prop_9_12_iii_single_ray_class_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_9_12_iii_single_ray_class_counts

/-- info: 'Sun24Conjecture.prop_9_12_iii_single_ray_presieve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_9_12_iii_single_ray_presieve

/-- info: 'Sun24Conjecture.even_factorization_of_isSumTwoSquares_p3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.even_factorization_of_isSumTwoSquares_p3

/--
info: 'Sun24Conjecture.prop_9_12_iii_universal_single_ray_hasse_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sun24Conjecture.prop_9_12_iii_universal_single_ray_hasse_failure

/-- info: 'Sun24Conjecture.prop_9_12_iii_admissible_ray_hasse_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_9_12_iii_admissible_ray_hasse_failure

/-- info: 'Sun24Conjecture.cor_9_16_tworay_compression_exponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.cor_9_16_tworay_compression_exponents

/-- info: 'Sun24Conjecture.thm_sq_P3_del_pezzo_presieve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_sq_P3_del_pezzo_presieve

/-- info: 'Sun24Conjecture.thm_sq_P3_richert_omega_le_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_sq_P3_richert_omega_le_three

/-- info: 'Sun24Conjecture.thm_sq_P3_odd_stepdown_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_sq_P3_odd_stepdown_identity

/-- info: 'Sun24Conjecture.prop_sq_h1_polar_cubic_disc_eq_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_sq_h1_polar_cubic_disc_eq_fold

/-- info: 'Sun24Conjecture.prop_sq_h1_almost_all_squares_threshold_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_sq_h1_almost_all_squares_threshold_iff

/-- info: 'Sun24Conjecture.prop_wf_P3_buchstab_capping_ineq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_wf_P3_buchstab_capping_ineq

/-- info: 'Sun24Conjecture.prop_wf_P3_hr_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_wf_P3_hr_stationary

/-- info: 'Sun24Conjecture.prop_wf_P3_minimal_smooth_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_wf_P3_minimal_smooth_range

/-- info: 'Sun24Conjecture.thm_PK3_n_avg_boff_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_PK3_n_avg_boff_abs_le

/-- info: 'Sun24Conjecture.prop_switched_K3_two_regime_conductors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_switched_K3_two_regime_conductors

/-! ## 13. `NewBreakthroughsJ123`: Routes J1–J3 (`§9.5`, `§9.7`, `§10.4`) -/

/-- info: 'Sun24Conjecture.thm_10_33_ii_ref_box_strict_pos_and_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_10_33_ii_ref_box_strict_pos_and_upper

/-- info: 'Sun24Conjecture.thm_10_33_iii_hr_sum_cubes_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_10_33_iii_hr_sum_cubes_factor

/-- info: 'Sun24Conjecture.thm_10_33_iii_sieve_p3_tenth_log_positivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_10_33_iii_sieve_p3_tenth_log_positivity

/-- info: 'Sun24Conjecture.thm_10_33_iii_beta_sq_monotone_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_10_33_iii_beta_sq_monotone_limit

/-- info: 'Sun24Conjecture.prop_10_35_i_aniso_typeI_level_properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_10_35_i_aniso_typeI_level_properties

/-- info: 'Sun24Conjecture.prop_10_35_ii_plucker_flex_eq_fold_and_disc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_10_35_ii_plucker_flex_eq_fold_and_disc

/-- info: 'Sun24Conjecture.prop_10_35_ii_quarticQ_mu4_scaling' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_10_35_ii_quarticQ_mu4_scaling

/-- info: 'Sun24Conjecture.thm_9_11_i_p2_quad_pos_rep_and_primitivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_9_11_i_p2_quad_pos_rep_and_primitivity

/-- info: 'Sun24Conjecture.thm_9_11_i_p2_presieved_subbranch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_9_11_i_p2_presieved_subbranch

/-- info: 'Sun24Conjecture.thm_9_11_ii_p2_branch_disjointness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_9_11_ii_p2_branch_disjointness

/-- info: 'Sun24Conjecture.rem_9_12_lagrange_gauss_already_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.rem_9_12_lagrange_gauss_already_reduced

/-- info: 'Sun24Conjecture.thm_9_15_i_polar_branch_heron_fg2_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_9_15_i_polar_branch_heron_fg2_identity

/-- info: 'Sun24Conjecture.prop_9_24_i_x1_unbounded_2adic_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_9_24_i_x1_unbounded_2adic_obstruction

/-- info: 'Sun24Conjecture.prop_9_24_ii_mod480_cert' does not depend on any axioms -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_9_24_ii_mod480_cert

/-- info: 'Sun24Conjecture.prop_9_24_ii_presieveX14_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_9_24_ii_presieveX14_explicit

/-- info: 'Sun24Conjecture.prop_9_24_iii_x1_hasse_failure_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_9_24_iii_x1_hasse_failure_family

/-- info: 'Sun24Conjecture.prop_9_24_iii_x14_prime_hasse_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_9_24_iii_x14_prime_hasse_failure

/-- info: 'Sun24Conjecture.lem_9_26_F_fold_horizontal_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Sun24Conjecture.lem_9_26_F_fold_horizontal_eq

/-- info: 'Sun24Conjecture.thm_9_27_ultrasmall_theta_curve_properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_9_27_ultrasmall_theta_curve_properties

/-! ## 14. `Why24DescentAndBD`: Unconditional `2`-Descent (`R_1, R_2, R_3`) & Kernel Baker–Davenport (`§3.7`) -/

/-- info: 'Sun24Conjecture.no_coprime_biquad_three_or_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.no_coprime_biquad_three_or_five

/-- info: 'Sun24Conjecture.no_pos_R1_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.no_pos_R1_unconditional

/-- info: 'Sun24Conjecture.no_pos_R3_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.no_pos_R3_unconditional

/-- info: 'Sun24Conjecture.no_coprime_12_18_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.no_coprime_12_18_sq

/-- info: 'Sun24Conjecture.no_pos_R2_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.no_pos_R2_unconditional

/-- info: 'Sun24Conjecture.not_isEllipticTripleInSc_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.not_isEllipticTripleInSc_of_pos

/-- info: 'Sun24Conjecture.why24_T6_only_24_or_pell_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.why24_T6_only_24_or_pell_unconditional

/-- info: 'Sun24Conjecture.pellOrbitU1_zero' does not depend on any axioms -/
#guard_msgs in
#print axioms Sun24Conjecture.pellOrbitU1_zero

/-- info: 'Sun24Conjecture.pellOrbitU2_zero' does not depend on any axioms -/
#guard_msgs in
#print axioms Sun24Conjecture.pellOrbitU2_zero

/-- info: 'Sun24Conjecture.pellOrbitU1_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.pellOrbitU1_strictMono

/-- info: 'Sun24Conjecture.pellOrbitU2_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.pellOrbitU2_strictMono

/-- info: 'Sun24Conjecture.pellSeq1_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.pellSeq1_complete

/-- info: 'Sun24Conjecture.pellSeq2_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.pellSeq2_complete

/-- info: 'Sun24Conjecture.pellSeq3_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.pellSeq3_complete

/-- info: 'Sun24Conjecture.pellSeq4_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.pellSeq4_complete

/-- info: 'Sun24Conjecture.pellSeq5_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.pellSeq5_complete

/-- info: 'Sun24Conjecture.pellSeq6_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.pellSeq6_complete

/-- info: 'Sun24Conjecture.exists_pellOrbit_of_isPellTripleInSc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.exists_pellOrbit_of_isPellTripleInSc

/-- info: 'Sun24Conjecture.pellOrbit_le_22_eq_24_or_120' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.pellOrbit_le_22_eq_24_or_120

/-- info: 'Sun24Conjecture.pellOrbitU1_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.pellOrbitU1_closed

/-- info: 'Sun24Conjecture.pellOrbitU2_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.pellOrbitU2_closed

/-- info: 'Sun24Conjecture.pellLinearFormLog_bounds_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.pellLinearFormLog_bounds_of_eq

/-- info: 'Sun24Conjecture.pellLinearForm_div_bound_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.pellLinearForm_div_bound_of_eq

/-- info: 'Sun24Conjecture.abs_log_one_add_div_one_sub_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.abs_log_one_add_div_one_sub_sub_le

/-- info: 'Sun24Conjecture.pellKappa_and_pellMu_45_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.pellKappa_and_pellMu_45_bounds

/-- info: 'Sun24Conjecture.pellOrbit_bd_margin_ge_tenth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.pellOrbit_bd_margin_ge_tenth

/-- info: 'Sun24Conjecture.pellOrbit_bd_reduction_to_22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.pellOrbit_bd_reduction_to_22

/-- info: 'Sun24Conjecture.pellTriple_eq_24_or_120_of_matveev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.pellTriple_eq_24_or_120_of_matveev

/-- info: 'Sun24Conjecture.thm_why24_from_matveev_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_why24_from_matveev_only

/-! ## 15. `AnalyticSieveAndSalieUpgrade`: Dilogarithm, Rosser–Iwaniec `F_0`, Salié–K3, & Textbook Matveev (`[A]`) -/

/-- info: 'Sun24Conjecture.dilogLi2_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.dilogLi2_zero

/-- info: 'Sun24Conjecture.dilogLi2_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.dilogLi2_one

/-- info: 'Sun24Conjecture.dilogLi2_summable_of_abs_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.dilogLi2_summable_of_abs_le_one

/-- info: 'Sun24Conjecture.dilogLi2_continuousOn_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.dilogLi2_continuousOn_Icc

/-- info: 'Sun24Conjecture.dilogLi2_abs_sub_sum_range_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.dilogLi2_abs_sub_sum_range_le

/-- info: 'Sun24Conjecture.dilogLi2_sum_range_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.dilogLi2_sum_range_bounds

/-- info: 'Sun24Conjecture.hasDerivAt_dilogLi2_integrand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.hasDerivAt_dilogLi2_integrand

/-- info: 'Sun24Conjecture.hasDerivAt_dilogLi2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.hasDerivAt_dilogLi2

/-- info: 'Sun24Conjecture.hasDerivAt_dilogLi2_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.hasDerivAt_dilogLi2_zero

/-- info: 'Sun24Conjecture.dilogLi2_eq_neg_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.dilogLi2_eq_neg_integral

/-- info: 'Sun24Conjecture.euler_dilog_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.euler_dilog_reflection

/-- info: 'Sun24Conjecture.dilogLi2_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.dilogLi2_half

/-- info: 'Sun24Conjecture.dilogSieveKernelI1_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.dilogSieveKernelI1_two

/-- info: 'Sun24Conjecture.hasDerivAt_dilogSieveKernelI1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.hasDerivAt_dilogSieveKernelI1

/-- info: 'Sun24Conjecture.integral_log_sub_one_div_eq_I1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.integral_log_sub_one_div_eq_I1

/-- info: 'Sun24Conjecture.buchstab_dilog_partner_eq_two_I1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.buchstab_dilog_partner_eq_two_I1

/-- info: 'Sun24Conjecture.prop_10_31_i_dilog_linear_sieve_identities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_10_31_i_dilog_linear_sieve_identities

/-- info: 'Sun24Conjecture.theta3HR_rational_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.theta3HR_rational_bounds

/-- info: 'Sun24Conjecture.salieSumUnits_eq_sum_erase_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.salieSumUnits_eq_sum_erase_zero

/-- info: 'Sun24Conjecture.joukowski_quadChar_fiber_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.joukowski_quadChar_fiber_sum

/-- info: 'Sun24Conjecture.salie_sum_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.salie_sum_identity

/-- info: 'Sun24Conjecture.salie_sum_sq_shift_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.salie_sum_sq_shift_all

/-- info: 'Sun24Conjecture.prop_9_13_ii_salie_to_affine_K3_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_9_13_ii_salie_to_affine_K3_collapse

/-- info: 'Sun24Conjecture.prop_9_13_ii_sun24_quartic_stdAddChar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_9_13_ii_sun24_quartic_stdAddChar

/-- info: 'Sun24Conjecture.matveevConst3_four_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.matveevConst3_four_closed

/-- info: 'Sun24Conjecture.pellOrbit_biquadratic_and_mahler_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.pellOrbit_biquadratic_and_mahler_verified

/-- info: 'Sun24Conjecture.matveev_textbook_ineq_above_2e18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.matveev_textbook_ineq_above_2e18

/-- info: 'Sun24Conjecture.matveev_textbook_ineq_P1_three_halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.matveev_textbook_ineq_P1_three_halves

/-- info: 'Sun24Conjecture.matveev_textbook_implies_threeLogBoundProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.matveev_textbook_implies_threeLogBoundProp

/-- info: 'Sun24Conjecture.thm_why24_from_textbook_matveev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_why24_from_textbook_matveev

/-! ## 16. `NewBreakthroughsK123`: Routes K1–K3 & `Theorem 10.32(ii)` Pairwise `PK3` Dichotomy -/

/-- info: 'Sun24Conjecture.prop_10_36_i_plucker_cubic_disc_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_10_36_i_plucker_cubic_disc_identity

/-- info: 'Sun24Conjecture.prop_10_36_ii_burgess_a4_orbit_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_10_36_ii_burgess_a4_orbit_identity

/-- info: 'Sun24Conjecture.theta3HR_lt_thirteen_thirty_sixths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.theta3HR_lt_thirteen_thirty_sixths

/-- info: 'Sun24Conjecture.thm_10_37_iii_a_quadratic_p3_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_10_37_iii_a_quadratic_p3_cert

/-- info: 'Sun24Conjecture.thm_10_37_iii_b_cubic_p3_exact_log_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_10_37_iii_b_cubic_p3_exact_log_margin

/-- info: 'Sun24Conjecture.thm_10_37_iii_b_cubic_omega_le_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_10_37_iii_b_cubic_omega_le_three

/--
info: 'Sun24Conjecture.thm_10_37_iv_sq_not_dvd_sixteen_of_not_dvd_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sun24Conjecture.thm_10_37_iv_sq_not_dvd_sixteen_of_not_dvd_four

/-- info: 'Sun24Conjecture.thm_9_13_i_iwaniec_sl2_identities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_9_13_i_iwaniec_sl2_identities

/-- info: 'Sun24Conjecture.thm_9_13_i_sl2_s_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_9_13_i_sl2_s_ne_zero

/-- info: 'Sun24Conjecture.thm_9_13_ii_p2_square_rational_exponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_9_13_ii_p2_square_rational_exponents

/-- info: 'Sun24Conjecture.thm_9_13_iii_cross_branch_collision_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_9_13_iii_cross_branch_collision_iff

/-- info: 'Sun24Conjecture.prop_9_18_prime_squares_properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_9_18_prime_squares_properties

/-- info: 'Sun24Conjecture.lem_9_27_descent_quartic_and_mod8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.lem_9_27_descent_quartic_and_mod8

/-- info: 'Sun24Conjecture.lem_9_27_i_mod360_kernel_cert' does not depend on any axioms -/
#guard_msgs in
#print axioms Sun24Conjecture.lem_9_27_i_mod360_kernel_cert

/-- info: 'Sun24Conjecture.cor_9_32_i_mod4_eq_three_not_x1_obstructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.cor_9_32_i_mod4_eq_three_not_x1_obstructed

/-- info: 'Sun24Conjecture.prop_9_33_i_a_three_div_a0_mod9_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_9_33_i_a_three_div_a0_mod9_obstruction

/-- info: 'Sun24Conjecture.prop_9_33_i_fixed_x_density_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_9_33_i_fixed_x_density_bounds

/--
info: 'Sun24Conjecture.thm_10_32_ii_pairwise_vanishing_of_max_quot_gt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sun24Conjecture.thm_10_32_ii_pairwise_vanishing_of_max_quot_gt

/-- info: 'Sun24Conjecture.thm_10_32_ii_Q_cutoff_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_10_32_ii_Q_cutoff_iff

/--
info: 'Sun24Conjecture.thm_10_32_ii_quarticQ_eq_zero_iff_of_mod4_eq_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sun24Conjecture.thm_10_32_ii_quarticQ_eq_zero_iff_of_mod4_eq_three

/--
info: 'Sun24Conjecture.thm_10_32_ii_counterexample_parameters_certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sun24Conjecture.thm_10_32_ii_counterexample_parameters_certified

/-! ## 17. `SieveEnvelopeAndPrimeSqUpgrade`: Linear-Sieve ODE Kernels, Richert Quartic Positivity, & Prime-Square Local Series -/

/-- info: 'Sun24Conjecture.sievef0_mid_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.sievef0_mid_two

/-- info: 'Sun24Conjecture.sieveF0_mid_three_eq_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.sieveF0_mid_three_eq_low

/-- info: 'Sun24Conjecture.sievef0_high_four_eq_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.sievef0_high_four_eq_mid

/-- info: 'Sun24Conjecture.sieveF0_eq_linearSieveUpperF0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.sieveF0_eq_linearSieveUpperF0

/-- info: 'Sun24Conjecture.sievef0_eq_linearSieveLowerF0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.sievef0_eq_linearSieveLowerF0

/-- info: 'Sun24Conjecture.continuousOn_sieveF0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.continuousOn_sieveF0

/-- info: 'Sun24Conjecture.hasDerivAt_mul_sievef0_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.hasDerivAt_mul_sievef0_mid

/-- info: 'Sun24Conjecture.hasDerivAt_mul_sieveF0_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.hasDerivAt_mul_sieveF0_mid

/-- info: 'Sun24Conjecture.hasDerivAt_mul_sievef0_of_gt_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.hasDerivAt_mul_sievef0_of_gt_two

/-- info: 'Sun24Conjecture.strictMonoOn_sievef0_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.strictMonoOn_sievef0_mid

/-- info: 'Sun24Conjecture.strictAntiOn_sieveF0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.strictAntiOn_sieveF0

/-- info: 'Sun24Conjecture.richertM3_1_quarter_eq_g_HR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.richertM3_1_quarter_eq_g_HR

/-- info: 'Sun24Conjecture.prop_10_31_i_a_hr_strict_global_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_10_31_i_a_hr_strict_global_optimum

/-- info: 'Sun24Conjecture.richert_M3_pos_at_quartic_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.richert_M3_pos_at_quartic_threshold

/-- info: 'Sun24Conjecture.affineZeroCountQ_eq_one_add_projRootCountQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.affineZeroCountQ_eq_one_add_projRootCountQ

/-- info: 'Sun24Conjecture.projRootCountQ_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.projRootCountQ_le_four

/-- info: 'Sun24Conjecture.projRootCountQ_mem_zero_two_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.projRootCountQ_mem_zero_two_four

/-- info: 'Sun24Conjecture.deltaPrimeSq_mod_four_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.deltaPrimeSq_mod_four_eq_three

/-- info: 'Sun24Conjecture.deltaPrimeSq_eps_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.deltaPrimeSq_eps_one

/-- info: 'Sun24Conjecture.deltaPrimeSq_uniform_bounds_of_ge_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.deltaPrimeSq_uniform_bounds_of_ge_five

/-- info: 'Sun24Conjecture.prop_9_18_ii_ramified_prime_sq_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.prop_9_18_ii_ramified_prime_sq_factors

/-! ## 18. `NewBreakthroughsL123`: `SL_2(ℤ)` Square Hierarchy, Critical-Slope Quartic/Quintic `P_3`, & Radial `Sp_{12}` Trichotomy -/

/-- info: 'Sun24Conjecture.thm_sq_P2_greaves_chen_sl2_det_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_sq_P2_greaves_chen_sl2_det_identity

/-- info: 'Sun24Conjecture.thm_sq_P2_greaves_chen_sl2_posRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_sq_P2_greaves_chen_sl2_posRep

/-- info: 'Sun24Conjecture.thm_sq_P2_greaves_chen_compressed_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_sq_P2_greaves_chen_compressed_branch

/-- info: 'Sun24Conjecture.thm_sq_P2_greaves_chen_exponent_hierarchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_sq_P2_greaves_chen_exponent_hierarchy

/--
info: 'Sun24Conjecture.thm_sq_P2_greaves_chen_half_level_convex_duality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sun24Conjecture.thm_sq_P2_greaves_chen_half_level_convex_duality

/--
info: 'Sun24Conjecture.thm_quartic_quintic_determinant_nonresonance_mod_p' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sun24Conjecture.thm_quartic_quintic_determinant_nonresonance_mod_p

/-- info: 'Sun24Conjecture.thm_quartic_quintic_sieve_certificates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_quartic_quintic_sieve_certificates

/-- info: 'Sun24Conjecture.thm_biquadrate_sixteen_scaling_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_biquadrate_sixteen_scaling_law

/-- info: 'Sun24Conjecture.thm_fifth_power_sixteen_scaling_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_fifth_power_sixteen_scaling_law

/--
info: 'Sun24Conjecture.thm_radial_sp12_sylvester_resultant_exclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sun24Conjecture.thm_radial_sp12_sylvester_resultant_exclusion

/--
info: 'Sun24Conjecture.thm_radial_plucker_d1_d2_identities_and_flex_exclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sun24Conjecture.thm_radial_plucker_d1_d2_identities_and_flex_exclusion

/-- info: 'Sun24Conjecture.thm_bitangent_involution_and_moment_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Conjecture.thm_bitangent_involution_and_moment_jump
