import DrsConjecture
import Lean.Util.CollectAxioms

namespace DrsConjecture.AxiomAudit

#print axioms DrsConjecture.drs_one_step_bound
#print axioms DrsConjecture.drs_two_step_bound
#print axioms DrsConjecture.SmallPrefixRows.witness_pos
#print axioms DrsConjecture.SmallPrefixRows.terminalRow_pos_cube
#print axioms DrsConjecture.SmallPrefixRows.gradientRow_pos_cube
#print axioms DrsConjecture.SmallPrefixRows.displacementRow_pos_cube
#print axioms DrsConjecture.SmallPrefixRows.bound
#print axioms DrsConjecture.drs_global_sharpness
#print axioms DrsConjecture.gramQuadF_nonneg_of_ldlt
#print axioms DrsConjecture.gramQuad_bernstein_nonneg
#print axioms DrsConjecture.gramQuad_positivstellensatz_deg0_nonneg
#print axioms DrsConjecture.gramQuad_positivstellensatz_deg2_nonneg
#print axioms DrsConjecture.three_point_terminal_scaled
#print axioms DrsConjecture.scaled_tail_descent
#print axioms DrsConjecture.shifted_tail_descent_mid
#print axioms DrsConjecture.shifted_tail_descent_small
#print axioms DrsConjecture.tail_induction_V
#print axioms DrsConjecture.tail_induction_W
#print axioms DrsConjecture.gramQuad_nonneg_of_bareissPsdCheck
#print axioms DrsConjecture.fixedCert_initialPoint_sound
#print axioms DrsConjecture.fixedCert_sound
#print axioms DrsConjecture.gramQuad_pstell_deg2_nonneg
#print axioms DrsConjecture.checkPotentialReplay_sound
#print axioms DrsConjecture.checkPstell0_sound
#print axioms DrsConjecture.checkPstell2_sound
#print axioms DrsConjecture.potentialCert0_sound
#print axioms DrsConjecture.potentialCert2_sound
#print axioms DrsConjecture.potential_chain_induction
#print axioms DrsConjecture.potential_smooth_row_nonneg
#print axioms DrsConjecture.potential_subgrad_row_nonneg
#print axioms DrsConjecture.potentialXPoint_realizes
#print axioms DrsConjecture.potentialYPoint_realizes
#print axioms DrsConjecture.potentialGPoint_realizes
#print axioms DrsConjecture.gramQuad_project
#print axioms DrsConjecture.potentialDot_atoms
#print axioms DrsConjecture.potential_startup_target_eq
#print axioms DrsConjecture.potential_bridge_target_eq
#print axioms DrsConjecture.potential_descent_target_eq
#print axioms DrsConjecture.potential_terminal_target_eq

#print axioms DrsConjecture.small_local_energy_identity
#print axioms DrsConjecture.smallKappa_lower
#print axioms DrsConjecture.small_terminal_schur
#print axioms DrsConjecture.SmallStarAnalytic.Band.energy_pos
#print axioms DrsConjecture.SmallStarAnalytic.startup
#print axioms DrsConjecture.SmallStarAnalytic.tail_bound
#print axioms DrsConjecture.drs_bound_interval_1_3_to_1
#print axioms DrsConjecture.drs_bound_interval_1_to_phi
#print axioms DrsConjecture.drs_bound_on_one_third_to_phi
#print axioms DrsConjecture.drs_bound_on_zero_to_one_third
#print axioms DrsConjecture.conjecture_5_1
#print axioms DrsConjecture.rppa_golden_ratio_bound

#print axioms DrsConjecture.convexSmooth_of_lipschitz_fderiv
#print axioms DrsConjecture.convexSmooth_of_lipschitz_grad
#print axioms DrsConjecture.subgrad_of_prox_min
#print axioms DrsConjecture.smooth_prox_of_min_fderiv
#print axioms DrsConjecture.smooth_prox_of_min
#print axioms DrsConjecture.subgrad_of_min_add_fderiv
#print axioms DrsConjecture.subgrad_of_min_add
#print axioms DrsConjecture.DrsOrbit.ofVariational
#print axioms DrsConjecture.drs_stepsize_threshold_sharp
#print axioms DrsConjecture.drs_relaxation_threshold_sharp
#print axioms DrsConjecture.conjecture_5_1_of_mathlib

open Lean Elab Command in
run_cmd do
  let standard := [`propext, `Classical.choice, `Quot.sound]
  let engines := #[``convexSmooth_of_lipschitz_fderiv, ``convexSmooth_of_lipschitz_grad,
    ``subgrad_of_prox_min, ``smooth_prox_of_min_fderiv, ``smooth_prox_of_min,
    ``subgrad_of_min_add_fderiv, ``subgrad_of_min_add, ``DrsOrbit.ofVariational,
    ``drs_stepsize_threshold_sharp, ``drs_relaxation_threshold_sharp,
    ``drs_two_step_bound, ``gramQuad_pstell_deg2_nonneg, ``fixedCert_sound, ``fixedCert_initialPoint_sound,
    ``potentialCert0_sound, ``potentialCert2_sound, ``potential_chain_induction,
    ``small_local_energy_identity, ``smallKappa_lower,
    ``SmallStarAnalytic.Band.energy_pos, ``SmallStarAnalytic.startup, ``SmallStarAnalytic.tail_bound,
    ``weighted_rows_le_gramQuadF, ``SmallPrefixRows.A_sum, ``SmallPrefixRows.I_sum,
    ``SmallPrefixRows.witness_pos, ``SmallPrefixRows.b_pos_cube, ``SmallPrefixRows.d_pos_cube,
    ``SmallPrefixRows.q_pos_cube, ``SmallPrefixRows.terminalRow_pos_cube]
  for decl in engines do
    for ax in (← collectAxioms decl) do
      unless standard.contains ax do throwError "{decl} depends on unexpected axiom {ax}"
  let reflected := standard ++ [`Lean.ofReduceBool, `Lean.trustCompiler]
  for decl in #[``conjecture_5_1_of_mathlib, ``drs_bound_interval_1_3_to_1, ``drs_bound_interval_1_to_phi, ``SmallPrefixRows.bound, ``drs_bound_on_zero_to_one_third, ``conjecture_5_1, ``rppa_golden_ratio_bound] do
    for ax in (← collectAxioms decl) do
      unless reflected.contains ax do throwError "{decl} depends on unexpected axiom {ax}"

end DrsConjecture.AxiomAudit
