import DrsConjecture
import Lean.Util.CollectAxioms

namespace DrsConjecture.AxiomAudit

#print axioms DrsConjecture.drs_one_step_bound
#print axioms DrsConjecture.drs_two_step_golden_bound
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
#print axioms DrsConjecture.fixedCert_sound
#print axioms DrsConjecture.correctedCert_sound_V
#print axioms DrsConjecture.correctedCert_sound_W
#print axioms DrsConjecture.drs_bound_interval_1_3_to_2_3
#print axioms DrsConjecture.drs_bound_interval_2_3_to_7_9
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
#print axioms DrsConjecture.drs_bound_interval_1_to_6_5_finite
#print axioms DrsConjecture.cert_05_startup_replay_ok
#print axioms DrsConjecture.cert_05_startup_psd_ok
#print axioms DrsConjecture.cert_05_descent_replay_ok
#print axioms DrsConjecture.cert_05_descent_psd_ok
#print axioms DrsConjecture.cert_05_terminal_replay_ok
#print axioms DrsConjecture.cert_05_terminal_psd_ok

#print axioms DrsConjecture.drs_bound_interval_1_to_6_5
#print axioms DrsConjecture.drs_bound_interval_6_5_to_7_5
#print axioms DrsConjecture.drs_bound_interval_7_9_to_1
#print axioms DrsConjecture.correctedBernstein_nonneg
#print axioms DrsConjecture.correctedBernstein_sound_W
#print axioms DrsConjecture.small_local_energy_identity
#print axioms DrsConjecture.smallKappa_lower
#print axioms DrsConjecture.small_terminal_schur
#print axioms DrsConjecture.smallTaper_short_loss
#print axioms DrsConjecture.small_rate_of_budget
#print axioms DrsConjecture.SmallNumerics.prefix_rate
#print axioms DrsConjecture.SmallNumerics.band_cell_rate
#print axioms DrsConjecture.endpoint_rate_of_checked_cell
#print axioms DrsConjecture.canonical_star_tail_of_startup
#print axioms DrsConjecture.drs_bound_interval_7_5_to_phi
#print axioms DrsConjecture.drs_bound_on_one_third_to_phi
#print axioms DrsConjecture.drs_bound_on_zero_to_one_third
#print axioms DrsConjecture.conjecture_5_1
#print axioms DrsConjecture.rppa_golden_ratio_bound

open Lean Elab Command in
run_cmd do
  let standard := [`propext, `Classical.choice, `Quot.sound]
  let engines := #[``gramQuad_pstell_deg2_nonneg, ``fixedCert_sound,
    ``potentialCert0_sound, ``potentialCert2_sound, ``potential_chain_induction,
    ``correctedBernstein_sound_W, ``small_local_energy_identity, ``smallKappa_lower,
    ``small_rate_of_budget, ``SmallNumerics.prefix_rate, ``SmallNumerics.band_cell_rate,
    ``endpoint_rate_of_checked_cell, ``canonical_star_tail_of_startup]
  for decl in engines do
    for ax in (← collectAxioms decl) do
      unless standard.contains ax do throwError "{decl} depends on unexpected axiom {ax}"
  let reflected := standard ++ [`Lean.ofReduceBool, `Lean.trustCompiler]
  for decl in #[``conjecture_5_1, ``rppa_golden_ratio_bound] do
    for ax in (← collectAxioms decl) do
      unless reflected.contains ax do throwError "{decl} depends on unexpected axiom {ax}"

end DrsConjecture.AxiomAudit
