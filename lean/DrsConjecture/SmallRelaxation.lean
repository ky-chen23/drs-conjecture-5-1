import DrsConjecture.OneStep
import DrsConjecture.SmallPrefixRows
import DrsConjecture.SmallStarAnalytic

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem canonical_bound_on_zero_to_one_third (C : CanonicalDrs H)
    (hr : C.r ≤ 2*Real.sqrt 2-1) (hl : C.lam ≤ 1/3) (K : ℕ) :
    4*(1+(K:ℝ)*C.lam)*(C.f (C.y K)+C.g (C.y K)) ≤ ‖C.w 0‖^2 := by
  by_cases hK : K = 0
  · subst K
    simpa using canonical_one_step_bound C hr
  have hpos := Nat.pos_of_ne_zero hK
  by_cases htime : ((K:ℝ)+1)*C.lam < 3
  · exact SmallPrefixRows.bound C hr hl K hpos htime.le
  exact SmallStarAnalytic.tail_bound C hr hl K (le_of_not_gt htime)

theorem drs_bound_on_zero_to_one_third (O : DrsOrbit H)
    (hr : O.γ*O.L ≤ 2*Real.sqrt 2-1) (hl : O.lam ≤ 1/3) (K : ℕ) :
    O.f (O.y K)+O.g (O.y K)-(O.f O.s+O.g O.s) ≤
      ‖O.w 0-O.wStar‖^2/(4*O.γ*(1+(K:ℝ)*O.lam)) :=
  O.bound_of_canonical K (canonical_bound_on_zero_to_one_third O.toCanonical hr hl K)

end DrsConjecture
