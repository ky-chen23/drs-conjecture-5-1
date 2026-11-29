import DrsConjecture.Certs.Finite07.N2Cell0
import DrsConjecture.Certs.Finite07.N3Cell0
import DrsConjecture.Certs.Finite07.N4Cell0
import DrsConjecture.Certs.Finite07.N5Cell0
import DrsConjecture.Certs.Finite07.N6Cell0
import DrsConjecture.Certs.Finite07.N6Cell1
import DrsConjecture.Certs.Finite07.N7Cell0
import DrsConjecture.Certs.Finite07.N7Cell1
import DrsConjecture.Certs.Finite07.N8Cell0
import DrsConjecture.Certs.Finite07.N8Cell1
import DrsConjecture.Certs.Finite07.N9Cell0
import DrsConjecture.Certs.Finite07.N9Cell1
import DrsConjecture.Certs.Finite07.N9Cell2
import DrsConjecture.OneStep
import DrsConjecture.TwoStepGolden

namespace DrsConjecture

theorem canonical_bound_interval_7_5_to_phi_finite {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r ≤ 2 * Real.sqrt 2 - 1)
    (hlo : 7 / 5 ≤ C.lam) (hhi : C.lam ≤ (1 + Real.sqrt 5) / 2) (N : ℕ) (hN : N ≤ 8) :
    4 * (1 + (N : ℝ) * C.lam) * (C.f (C.y N) + C.g (C.y N)) ≤ ‖C.w 0‖ ^ 2 := by
  have hr_cap : C.r ≤ 373 / 204 := le_trans hr (le_of_lt r_star_lt_373_204)
  have hupper : C.lam ≤ (81 : ℝ) / 50 := le_trans hhi (le_of_lt phi_lt_81_50)
  match N with
  | 0 => simpa using canonical_one_step_bound C hr
  | 1 =>
    norm_num only [Nat.cast_one]
    by_cases hsplit : C.lam ≤ 37 / 25
    · exact canonical_cert_07_N2_cell0 C hr_cap hlo hsplit
    · simpa using canonical_two_step_golden_bound C hr_cap (by linarith) hhi
  | 2 =>
    exact canonical_cert_07_N3_cell0 C hr_cap (by linarith) (by linarith)
  | 3 =>
    exact canonical_cert_07_N4_cell0 C hr_cap (by linarith) (by linarith)
  | 4 =>
    exact canonical_cert_07_N5_cell0 C hr_cap (by linarith) (by linarith)
  | 5 =>
    by_cases hcell0 : C.lam ≤ (3/2)
    · exact canonical_cert_07_N6_cell0 C hr_cap (by linarith) hcell0
    ·
      exact canonical_cert_07_N6_cell1 C hr_cap (by linarith) (by linarith)
  | 6 =>
    by_cases hcell0 : C.lam ≤ (3/2)
    · exact canonical_cert_07_N7_cell0 C hr_cap (by linarith) hcell0
    ·
      exact canonical_cert_07_N7_cell1 C hr_cap (by linarith) (by linarith)
  | 7 =>
    by_cases hcell0 : C.lam ≤ (3/2)
    · exact canonical_cert_07_N8_cell0 C hr_cap (by linarith) hcell0
    ·
      exact canonical_cert_07_N8_cell1 C hr_cap (by linarith) (by linarith)
  | 8 =>
    by_cases hcell0 : C.lam ≤ (3/2)
    · exact canonical_cert_07_N9_cell0 C hr_cap (by linarith) hcell0
    ·
      by_cases hcell1 : C.lam ≤ (39/25)
      · exact canonical_cert_07_N9_cell1 C hr_cap (by linarith) hcell1
      ·
        exact canonical_cert_07_N9_cell2 C hr_cap (by linarith) (by linarith)
  | n + 9 => omega

theorem drs_bound_interval_7_5_to_phi_finite {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (O : DrsOrbit H) (hr : O.γ * O.L ≤ 2 * Real.sqrt 2 - 1)
    (hlo : 7 / 5 ≤ O.lam) (hhi : O.lam ≤ (1 + Real.sqrt 5) / 2) (N : ℕ) (hN : N ≤ 8) :
    O.f (O.y N) + O.g (O.y N) - (O.f O.s + O.g O.s) ≤
      ‖O.w 0 - O.wStar‖ ^ 2 / (4 * O.γ * (1 + (N : ℝ) * O.lam)) := by
  exact O.bound_of_canonical N (canonical_bound_interval_7_5_to_phi_finite O.toCanonical hr hlo hhi N hN)

end DrsConjecture
