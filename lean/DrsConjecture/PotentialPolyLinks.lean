import DrsConjecture.PotentialPolyRedistributed

namespace DrsConjecture.PotentialPoly

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem overEnergy_eval (C : CanonicalDrs H) {n idx : ℕ} (hi : idx < n)
    (lo dl : ℚ) (k : Poly) (delta : ℚ) (t s : ℝ)
    (hl : (lo:ℝ) + s*(dl:ℝ) = C.lam) :
    ((overEnergy n idx lo dl k delta).realize t s).eval (potentialBasis C n) (potentialValues C n) =
      U_over_at C (eval k t s) idx + (delta:ℝ)*‖C.a idx‖^2 := by
  rw [realize_overEnergy, hl,
    potentialEnergyTarget_realizes C _ _ _ (potentialLocalState_realizes C hi),
    ← U_over_at_eq_general]

theorem redistributedEnergy_eval (C : CanonicalDrs H) {n idx : ℕ} (hi : idx < n)
    (lo dl p q : ℚ) (k : Poly) (delta : ℚ) (t s : ℝ)
    (hl : (lo:ℝ) + s*(dl:ℝ) = C.lam) :
    ((redistributedEnergy n idx lo dl p q k delta).realize t s).eval
      (potentialBasis C n) (potentialValues C n) =
      U_redistributed_at C p q (eval k t s) idx + (delta:ℝ)*‖C.a idx‖^2 := by
  rw [realize_redistributedEnergy, hl,
    potentialEnergyTarget_realizes C _ _ _ (potentialLocalState_realizes C hi),
    ← U_redistributed_at_eq_general]

theorem initial_eval (C : CanonicalDrs H) (n : ℕ) (t s : ℝ) :
    ((initial n).realize t s).eval (potentialBasis C n) (potentialValues C n) = ‖C.w 0‖^2 := by
  rw [realize_initial, potentialInitialTarget_eval,
    potentialVector_unit _ (by omega : 0 < 3*n+2), potentialBasis_zero]

theorem objective_eval (C : CanonicalDrs H) {n idx : ℕ} (hi : idx < n)
    (lo dl : ℚ) (k : Poly) (t s : ℝ)
    (hl : (lo:ℝ) + s*(dl:ℝ) = C.lam) :
    ((objective n idx k (relaxation lo dl)).realize t s).eval
      (potentialBasis C n) (potentialValues C n) =
      4*(1+(eval k t s-1)*C.lam)*(C.f (C.y idx)+C.g (C.y idx)) := by
  rw [realize_objective, eval_relaxation, hl,
    potentialObjectiveTarget_realizes C _ _ _ (potentialLocalState_realizes C hi)]

end DrsConjecture.PotentialPoly
