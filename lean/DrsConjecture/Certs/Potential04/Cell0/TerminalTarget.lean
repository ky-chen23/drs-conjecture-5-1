import DrsConjecture.PotentialTargetCheck
import DrsConjecture.PotentialPolyLinks
import DrsConjecture.Certs.Potential04.Cell0.Terminal_target

namespace DrsConjecture

open PotentialPoly

private def cert_04_cell0_terminal_model := (redistributedEnergy 1 0 (7/9) (1/9) (-9/32) (53/64) (add (const 10) varT) (0)).diff
    (objective 1 0 (add (const 10) varT) (relaxation (7/9) (1/9)))

private theorem cert_04_cell0_terminal_model_checked :
    checkTarget cert_04_cell0_terminal_target (7734528*4608) cert_04_cell0_terminal_model
      (Function.Embedding.refl _) (Function.Embedding.refl _) = true := by native_decide

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cert_04_cell0_terminal_target_realizes (C : CanonicalDrs H) (t s : ℝ)
    (hlam : C.lam = (7/9:ℝ)+s*(1/9:ℝ)) :
    potentialEval (fun a b => potentialDot cert_04_cell0_terminal_target
      ((a.val*3+b.val)*29) (potentialAtoms (potentialValues C 1) (potentialBasis C 1))) t s =
      (7734528*4608:ℝ) * ((U_redistributed_at C (-9/32) (53/64) (10+t) 0+(0)*‖C.a 0‖^2)-4*(1+((10+t)-1)*C.lam)*(C.f (C.y 0)+C.g (C.y 0))) := by
  have h := checkTarget_sound _ _ _ _ _ cert_04_cell0_terminal_model_checked (potentialValues C 1) (potentialBasis C 1) t s
  refine h.trans ?_
  have hl : ((7/9:ℚ):ℝ)+s*((1/9:ℚ):ℝ) = C.lam := by
    rw [hlam]
    norm_num
  simp only [cert_04_cell0_terminal_model, Target.realize_diff, PotentialTargetData.eval_sub]
  rw [redistributedEnergy_eval C (by decide : 0 < 1) (7/9) (1/9) (-9/32) (53/64) (add (const 10) varT) (0) t s hl]
  rw [objective_eval C (by decide : 0 < 1) (7/9) (1/9) (add (const 10) varT) t s hl]
  norm_num [eval_const, eval_add, eval_varT]

end DrsConjecture
