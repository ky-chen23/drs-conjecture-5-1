import DrsConjecture.SmallStarPrefix
import DrsConjecture.StarStartup
import DrsConjecture.OneStep

namespace DrsConjecture

open SmallNumerics SmallNumerics.Certs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem canonical_bound_interval_1_14_to_1_3 (C : CanonicalDrs H)
    (hr : C.r ≤ 2*Real.sqrt 2-1) (hlo : 1/14 ≤ C.lam) (hhi : C.lam ≤ 1/3) (K : ℕ) :
    4*(1+(K:ℝ)*C.lam)*(C.f (C.y K)+C.g (C.y K)) ≤ ‖C.w 0‖^2 := by
  by_cases htail : 3 ≤ ((K:ℝ)+1)*C.lam
  · exact canonical_star_tail C hr hlo hhi K htail
  cases K with
  | zero => simpa using canonical_one_step_bound C hr
  | succ k =>
    exact canonical_star_prefix C hr hlo hhi k htail

theorem drs_bound_interval_1_14_to_1_3 (O : DrsOrbit H)
    (hr : O.γ*O.L ≤ 2*Real.sqrt 2-1) (hlo : 1/14 ≤ O.lam) (hhi : O.lam ≤ 1/3) (K : ℕ) :
    O.f (O.y K) + O.g (O.y K) - (O.f O.s + O.g O.s) ≤
      ‖O.w 0-O.wStar‖^2/(4*O.γ*(1+(K:ℝ)*O.lam)) :=
  O.bound_of_canonical K (canonical_bound_interval_1_14_to_1_3 O.toCanonical hr hlo hhi K)

end DrsConjecture
