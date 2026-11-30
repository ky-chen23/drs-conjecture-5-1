import DrsConjecture.PotentialTargetCheck
import DrsConjecture.Certs.Potential06.Terminal_target

namespace DrsConjecture

open PotentialPoly

private def cert_06_terminal_model := (overEnergy 1 0 (6/5) (1/5) (add (const 1) varT) 0).diff
    (objective 1 0 (add (const 1) varT) (relaxation (6/5) (1/5)))

private theorem cert_06_terminal_model_checked :
    checkTarget cert_06_terminal_target (8800*1280) cert_06_terminal_model
      (Function.Embedding.refl _) (Function.Embedding.refl _) = true := by native_decide

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cert_06_terminal_target_realizes (C : CanonicalDrs H) (t s : ℝ)
    (hlam : C.lam = 6/5+s/5) :
    potentialEval (fun a b => potentialDot cert_06_terminal_target
      ((a.val*3+b.val)*29) (potentialAtoms (potentialValues C 1) (potentialBasis C 1))) t s =
      (8800*1280 : ℝ) * (U_over_at C (1+t) 0 - 4*(1+t*C.lam)*(C.f (C.y 0)+C.g (C.y 0))) := by
  have h := checkTarget_sound _ _ _ _ _ cert_06_terminal_model_checked
    (potentialValues C 1) (potentialBasis C 1) t s
  refine h.trans ?_
  have hl : ((6/5:ℚ):ℝ) + s * ((1/5:ℚ):ℝ) = C.lam := by
    rw [hlam]
    norm_num
    ring
  simp only [cert_06_terminal_model, Target.realize_diff, realize_overEnergy,
    realize_objective, eval_relaxation, hl, eval_add, eval_varT, eval_const,
    Rat.cast_one, Rat.cast_zero, Int.cast_mul, Int.cast_ofNat]
  have hterm := potential_terminal_target_eq C (potentialBasis C 1) (potentialValues C 1)
    (potentialLocalState 1 C.lam 0) (potentialLocalState_realizes C (by decide : 0 < 1))
    overCoefficients (fun _ _ _ => 0) (1+t) 0
  rw [hterm, U_over_at_eq_general]
  simp only [zero_mul, add_zero, add_sub_cancel_left]

end DrsConjecture
