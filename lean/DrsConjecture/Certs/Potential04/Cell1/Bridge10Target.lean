import DrsConjecture.PotentialTargetCheck
import DrsConjecture.PotentialPolyLinks
import DrsConjecture.Certs.Potential04.Cell1.Bridge10_target

namespace DrsConjecture

open PotentialPoly

private def cert_04_cell1_bridge10_model := (redistributedEnergy 2 0 (8/9) (1/9) (-17/64) (47/64) (const 10) (1/16)).diff
    (redistributedEnergy 2 1 (8/9) (1/9) (-17/64) (47/64) (add (const 10) (const 1)) (0))

private theorem cert_04_cell1_bridge10_model_checked :
    checkTarget cert_04_cell1_bridge10_target (7734528*576) cert_04_cell1_bridge10_model
      (Function.Embedding.refl _) (Function.Embedding.refl _) = true := by native_decide

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cert_04_cell1_bridge10_target_realizes (C : CanonicalDrs H) (s : ℝ)
    (hlam : C.lam = (8/9:ℝ)+s*(1/9:ℝ)) :
    potentialEval (fun a b => potentialDot cert_04_cell1_bridge10_target
      ((a.val*3+b.val)*71) (potentialAtoms (potentialValues C 2) (potentialBasis C 2))) 0 s =
      (7734528*576:ℝ) * ((U_redistributed_at C (-17/64) (47/64) 10 0+(1/16)*‖C.a 0‖^2)-(U_redistributed_at C (-17/64) (47/64) (10+1) 1+(0)*‖C.a 1‖^2)) := by
  have h := checkTarget_sound _ _ _ _ _ cert_04_cell1_bridge10_model_checked (potentialValues C 2) (potentialBasis C 2) 0 s
  refine h.trans ?_
  have hl : ((8/9:ℚ):ℝ)+s*((1/9:ℚ):ℝ) = C.lam := by
    rw [hlam]
    norm_num
  simp only [cert_04_cell1_bridge10_model, Target.realize_diff, PotentialTargetData.eval_sub]
  rw [redistributedEnergy_eval C (by decide : 0 < 2) (8/9) (1/9) (-17/64) (47/64) (const 10) (1/16) 0 s hl]
  rw [redistributedEnergy_eval C (by decide : 1 < 2) (8/9) (1/9) (-17/64) (47/64) (add (const 10) (const 1)) (0) 0 s hl]
  norm_num [eval_const, eval_add, eval_varT]

end DrsConjecture
