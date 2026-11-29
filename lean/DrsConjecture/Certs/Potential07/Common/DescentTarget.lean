import DrsConjecture.PotentialTargetCheck
import DrsConjecture.PotentialPolyLinks
import DrsConjecture.Certs.Potential07.Common.Descent_target

namespace DrsConjecture

open PotentialPoly

private def cert_07_common_descent_model := (overEnergy 2 0 (7/5) (11/50) (add (const 64) varT) (0)).diff
    (overEnergy 2 1 (7/5) (11/50) (add (add (const 64) varT) (const 1)) (0))

private theorem cert_07_common_descent_model_checked :
    checkTarget cert_07_common_descent_target (14920000*30954452216726016000000) cert_07_common_descent_model
      (Function.Embedding.refl _) (Function.Embedding.refl _) = true := by native_decide

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cert_07_common_descent_target_realizes (C : CanonicalDrs H) (t s : ℝ)
    (hlam : C.lam = (7/5:ℝ)+s*(11/50:ℝ)) :
    potentialEval (fun a b => potentialDot cert_07_common_descent_target
      ((a.val*3+b.val)*71) (potentialAtoms (potentialValues C 2) (potentialBasis C 2))) t s =
      (14920000*30954452216726016000000:ℝ) * ((U_over_at C (64+t) 0+(0)*‖C.a 0‖^2)-(U_over_at C ((64+t)+1) 1+(0)*‖C.a 1‖^2)) := by
  have h := checkTarget_sound _ _ _ _ _ cert_07_common_descent_model_checked (potentialValues C 2) (potentialBasis C 2) t s
  refine h.trans ?_
  have hl : ((7/5:ℚ):ℝ)+s*((11/50:ℚ):ℝ) = C.lam := by
    rw [hlam]
    norm_num
  simp only [cert_07_common_descent_model, Target.realize_diff, PotentialTargetData.eval_sub]
  rw [overEnergy_eval C (by decide : 0 < 2) (7/5) (11/50) (add (const 64) varT) (0) t s hl]
  rw [overEnergy_eval C (by decide : 1 < 2) (7/5) (11/50) (add (add (const 64) varT) (const 1)) (0) t s hl]
  norm_num [eval_const, eval_add, eval_varT]

end DrsConjecture
