import DrsConjecture.PotentialTargetCheck
import DrsConjecture.PotentialPolyLinks
import DrsConjecture.Certs.Potential07.Common.Terminal_target

namespace DrsConjecture

open PotentialPoly

private def cert_07_common_terminal_model := (overEnergy 1 0 (7/5) (11/50) (add (const 1) varT) (0)).diff
    (objective 1 0 (add (const 1) varT) (relaxation (7/5) (11/50)))

private theorem cert_07_common_terminal_model_checked :
    checkTarget cert_07_common_terminal_target (14920000*140800) cert_07_common_terminal_model
      (Function.Embedding.refl _) (Function.Embedding.refl _) = true := by native_decide

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cert_07_common_terminal_target_realizes (C : CanonicalDrs H) (t s : ℝ)
    (hlam : C.lam = (7/5:ℝ)+s*(11/50:ℝ)) :
    potentialEval (fun a b => potentialDot cert_07_common_terminal_target
      ((a.val*3+b.val)*29) (potentialAtoms (potentialValues C 1) (potentialBasis C 1))) t s =
      (14920000*140800:ℝ) * ((U_over_at C (1+t) 0+(0)*‖C.a 0‖^2)-4*(1+((1+t)-1)*C.lam)*(C.f (C.y 0)+C.g (C.y 0))) := by
  have h := checkTarget_sound _ _ _ _ _ cert_07_common_terminal_model_checked (potentialValues C 1) (potentialBasis C 1) t s
  refine h.trans ?_
  have hl : ((7/5:ℚ):ℝ)+s*((11/50:ℚ):ℝ) = C.lam := by
    rw [hlam]
    norm_num
  simp only [cert_07_common_terminal_model, Target.realize_diff, PotentialTargetData.eval_sub]
  rw [overEnergy_eval C (by decide : 0 < 1) (7/5) (11/50) (add (const 1) varT) (0) t s hl]
  rw [objective_eval C (by decide : 0 < 1) (7/5) (11/50) (add (const 1) varT) t s hl]
  norm_num [eval_const, eval_add, eval_varT]

end DrsConjecture
