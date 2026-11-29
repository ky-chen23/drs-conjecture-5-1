import DrsConjecture.LargeRelaxation
import DrsConjecture.SmallRelaxation
import DrsConjecture.Rppa

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Conjecture 5.1 on the closed upper parameter rectangle. At paper horizon
`N ≥ 1`, the final proximal point has zero-based orbit index `N-1`. -/
theorem conjecture_5_1 (O : DrsOrbit H) (hr : O.γ*O.L ≤ 2*Real.sqrt 2-1)
    (hl : O.lam ≤ (1+Real.sqrt 5)/2) (N : ℕ) (_hN : 1 ≤ N) :
    O.f (O.y (N-1)) + O.g (O.y (N-1)) - (O.f O.s + O.g O.s) ≤
      ‖O.w 0-O.wStar‖^2/(4*O.γ*(1+((N-1:ℕ):ℝ)*O.lam)) := by
  by_cases h : O.lam ≤ 1/3
  · exact drs_bound_on_zero_to_one_third O hr h (N-1)
  · exact drs_bound_on_one_third_to_phi O hr (le_of_not_ge h) hl (N-1)

/-- Last-iterate objective bound for relaxed proximal point in an arbitrary
real inner product space, including the golden-ratio endpoint. -/
theorem rppa_golden_ratio_bound (P : RppaOrbit H) (hl : P.lam ≤ (1+Real.sqrt 5)/2)
    (N : ℕ) (hN : 1 ≤ N) :
    P.g (P.y (N-1))-P.g P.s ≤ ‖P.w 0-P.s‖^2/(4*P.γ*(1+((N-1:ℕ):ℝ)*P.lam)) := by
  simpa [RppaOrbit.toDrs, DrsOrbit.wStar] using conjecture_5_1 P.toDrs P.smooth_cap hl N hN

end DrsConjecture
