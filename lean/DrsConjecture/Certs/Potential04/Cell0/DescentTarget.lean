import DrsConjecture.PotentialTargetCheck
import DrsConjecture.PotentialPolyLinks
import DrsConjecture.Certs.Potential04.Cell0.Descent_target

namespace DrsConjecture

open PotentialPoly

private def cert_04_cell0_descent_model := (redistributedEnergy 2 0 (7/9) (1/9) (-9/32) (53/64) (add (const 10) varT) (0)).diff
    (redistributedEnergy 2 1 (7/9) (1/9) (-9/32) (53/64) (add (add (const 10) varT) (const 1)) (0))

private theorem cert_04_cell0_descent_model_checked :
    checkTarget cert_04_cell0_descent_target (7734528*208642609152) cert_04_cell0_descent_model
      (Function.Embedding.refl _) (Function.Embedding.refl _) = true := by native_decide

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cert_04_cell0_descent_target_realizes (C : CanonicalDrs H) (t s : ℝ)
    (hlam : C.lam = (7/9:ℝ)+s*(1/9:ℝ)) :
    potentialEval (fun a b => potentialDot cert_04_cell0_descent_target
      ((a.val*3+b.val)*71) (potentialAtoms (potentialValues C 2) (potentialBasis C 2))) t s =
      (7734528*208642609152:ℝ) * ((U_redistributed_at C (-9/32) (53/64) (10+t) 0+(0)*‖C.a 0‖^2)-(U_redistributed_at C (-9/32) (53/64) ((10+t)+1) 1+(0)*‖C.a 1‖^2)) := by
  have h := checkTarget_sound _ _ _ _ _ cert_04_cell0_descent_model_checked (potentialValues C 2) (potentialBasis C 2) t s
  refine h.trans ?_
  have hl : ((7/9:ℚ):ℝ)+s*((1/9:ℚ):ℝ) = C.lam := by
    rw [hlam]
    norm_num
  simp only [cert_04_cell0_descent_model, Target.realize_diff, PotentialTargetData.eval_sub]
  rw [redistributedEnergy_eval C (by decide : 0 < 2) (7/9) (1/9) (-9/32) (53/64) (add (const 10) varT) (0) t s hl]
  rw [redistributedEnergy_eval C (by decide : 1 < 2) (7/9) (1/9) (-9/32) (53/64) (add (add (const 10) varT) (const 1)) (0) t s hl]
  norm_num [eval_const, eval_add, eval_varT]

end DrsConjecture
