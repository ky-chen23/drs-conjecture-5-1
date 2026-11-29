import DrsConjecture.SmallEndpointInterval
import DrsConjecture.SmallBandIntervals
import DrsConjecture.SmallStarInterval

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem canonical_bound_on_zero_to_one_third (C : CanonicalDrs H)
    (hr : C.r ≤ 2*Real.sqrt 2-1) (hl : C.lam ≤ 1/3) (K : ℕ) :
    4*(1+(K:ℝ)*C.lam)*(C.f (C.y K)+C.g (C.y K)) ≤ ‖C.w 0‖^2 := by
  by_cases hK : K = 0
  · subst K
    simpa using canonical_one_step_bound C hr
  have hpos := Nat.pos_of_ne_zero hK
  by_cases h1 : C.lam ≤ 1/64
  · exact small_endpoint_rate C K hr hpos h1
  by_cases h2 : C.lam ≤ 1/20
  · exact SmallNumerics.small_rate_interval_1_64_to_1_20 C K hr hpos (le_of_not_ge h1) h2
  by_cases h3 : C.lam ≤ 1/14
  · exact SmallNumerics.small_rate_interval_1_20_to_1_14 C K hr hpos (le_of_not_ge h2) h3
  exact canonical_bound_interval_1_14_to_1_3 C hr (le_of_not_ge h3) hl K

theorem drs_bound_on_zero_to_one_third (O : DrsOrbit H)
    (hr : O.γ*O.L ≤ 2*Real.sqrt 2-1) (hl : O.lam ≤ 1/3) (K : ℕ) :
    O.f (O.y K)+O.g (O.y K)-(O.f O.s+O.g O.s) ≤
      ‖O.w 0-O.wStar‖^2/(4*O.γ*(1+(K:ℝ)*O.lam)) :=
  O.bound_of_canonical K (canonical_bound_on_zero_to_one_third O.toCanonical hr hl K)

end DrsConjecture
