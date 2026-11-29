import DrsConjecture.Certs.Finite03.N2Cell0
import DrsConjecture.Certs.Finite03.N2Cell1
import DrsConjecture.Certs.Finite03.N3Cell0
import DrsConjecture.Certs.Finite03.N3Cell1
import DrsConjecture.Certs.Finite03.N4Cell0
import DrsConjecture.Certs.Finite03.N4Cell1
import DrsConjecture.Certs.Finite03.N5Cell0
import DrsConjecture.Certs.Finite03.N5Cell1
import DrsConjecture.Certs.Finite03.N6Cell0
import DrsConjecture.Certs.Finite03.N6Cell1
import DrsConjecture.Certs.Finite03.N7Cell0
import DrsConjecture.Certs.Finite03.N7Cell1
import DrsConjecture.Certs.Finite03.N8Cell0
import DrsConjecture.Certs.Finite03.N8Cell1
import DrsConjecture.Certs.Finite03.N9Cell0
import DrsConjecture.Certs.Finite03.N9Cell1
import DrsConjecture.Certs.Finite03.N9Cell2
import DrsConjecture.Certs.Finite03.N9Cell3
import DrsConjecture.OneStep

namespace DrsConjecture

theorem canonical_bound_interval_7_9_to_1_finite {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r ≤ 2 * Real.sqrt 2 - 1)
    (hlo : 7 / 9 ≤ C.lam) (hhi : C.lam ≤ 1) (N : ℕ) (hN : N ≤ 8) :
    4 * (1 + (N : ℝ) * C.lam) * (C.f (C.y N) + C.g (C.y N)) ≤ ‖C.w 0‖ ^ 2 := by
  have hr_cap : C.r ≤ 373 / 204 := le_trans hr (le_of_lt r_star_lt_373_204)
  match N with
  | 0 => simpa using canonical_one_step_bound C hr
  | 1 =>
    norm_num only [Nat.cast_one]
    by_cases hcell0 : C.lam ≤ (8/9)
    · exact canonical_cert_03_N2_cell0 C hr_cap (by linarith) hcell0
    ·
      exact canonical_cert_03_N2_cell1 C hr_cap (by linarith) (by linarith)
  | 2 =>
    by_cases hcell0 : C.lam ≤ (8/9)
    · exact canonical_cert_03_N3_cell0 C hr_cap (by linarith) hcell0
    ·
      exact canonical_cert_03_N3_cell1 C hr_cap (by linarith) (by linarith)
  | 3 =>
    by_cases hcell0 : C.lam ≤ (8/9)
    · exact canonical_cert_03_N4_cell0 C hr_cap (by linarith) hcell0
    ·
      exact canonical_cert_03_N4_cell1 C hr_cap (by linarith) (by linarith)
  | 4 =>
    by_cases hcell0 : C.lam ≤ (8/9)
    · exact canonical_cert_03_N5_cell0 C hr_cap (by linarith) hcell0
    ·
      exact canonical_cert_03_N5_cell1 C hr_cap (by linarith) (by linarith)
  | 5 =>
    by_cases hcell0 : C.lam ≤ (8/9)
    · exact canonical_cert_03_N6_cell0 C hr_cap (by linarith) hcell0
    ·
      exact canonical_cert_03_N6_cell1 C hr_cap (by linarith) (by linarith)
  | 6 =>
    by_cases hcell0 : C.lam ≤ (8/9)
    · exact canonical_cert_03_N7_cell0 C hr_cap (by linarith) hcell0
    ·
      exact canonical_cert_03_N7_cell1 C hr_cap (by linarith) (by linarith)
  | 7 =>
    by_cases hcell0 : C.lam ≤ (8/9)
    · exact canonical_cert_03_N8_cell0 C hr_cap (by linarith) hcell0
    ·
      exact canonical_cert_03_N8_cell1 C hr_cap (by linarith) (by linarith)
  | 8 =>
    by_cases hcell0 : C.lam ≤ (5/6)
    · exact canonical_cert_03_N9_cell0 C hr_cap (by linarith) hcell0
    ·
      by_cases hcell1 : C.lam ≤ (8/9)
      · exact canonical_cert_03_N9_cell1 C hr_cap (by linarith) hcell1
      ·
        by_cases hcell2 : C.lam ≤ (17/18)
        · exact canonical_cert_03_N9_cell2 C hr_cap (by linarith) hcell2
        ·
          exact canonical_cert_03_N9_cell3 C hr_cap (by linarith) (by linarith)
  | n + 9 => omega

theorem drs_bound_interval_7_9_to_1_finite {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (O : DrsOrbit H) (hr : O.γ * O.L ≤ 2 * Real.sqrt 2 - 1)
    (hlo : 7 / 9 ≤ O.lam) (hhi : O.lam ≤ 1) (N : ℕ) (hN : N ≤ 8) :
    O.f (O.y N) + O.g (O.y N) - (O.f O.s + O.g O.s) ≤
      ‖O.w 0 - O.wStar‖ ^ 2 / (4 * O.γ * (1 + (N : ℝ) * O.lam)) := by
  exact O.bound_of_canonical N (canonical_bound_interval_7_9_to_1_finite O.toCanonical hr hlo hhi N hN)

end DrsConjecture
