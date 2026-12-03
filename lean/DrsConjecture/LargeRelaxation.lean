import DrsConjecture.Certs.Interval_1_3_to_1
import DrsConjecture.Certs.Interval_1_to_phi

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Assemble the two closed relaxation intervals from one third to the golden ratio. -/
theorem canonical_bound_on_one_third_to_phi (C : CanonicalDrs H)
    (hr : C.r ≤ 2 * Real.sqrt 2 - 1) (hlo : 1 / 3 ≤ C.lam)
    (hhi : C.lam ≤ (1 + Real.sqrt 5) / 2) (N : ℕ) :
    4 * (1 + (N : ℝ) * C.lam) * (C.f (C.y N) + C.g (C.y N)) ≤ ‖C.w 0‖ ^ 2 := by
  by_cases h : C.lam ≤ 1
  · exact canonical_bound_interval_1_3_to_1 C hr hlo h N
  · exact canonical_bound_interval_1_to_phi C hr (le_of_not_ge h) hhi N

/-- Conjecture 5.1 for every horizon on the complete interval `[1/3, φ]`. -/
theorem drs_bound_on_one_third_to_phi (O : DrsOrbit H)
    (hr : O.γ * O.L ≤ 2 * Real.sqrt 2 - 1) (hlo : 1 / 3 ≤ O.lam)
    (hhi : O.lam ≤ (1 + Real.sqrt 5) / 2) (N : ℕ) :
    O.f (O.y N) + O.g (O.y N) - (O.f O.s + O.g O.s) ≤
      ‖O.w 0 - O.wStar‖ ^ 2 / (4 * O.γ * (1 + (N : ℝ) * O.lam)) := by
  exact O.bound_of_canonical N (canonical_bound_on_one_third_to_phi O.toCanonical hr hlo hhi N)

end DrsConjecture
