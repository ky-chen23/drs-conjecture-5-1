import DrsConjecture.PotentialTargetCheck
import DrsConjecture.PotentialPolyLinks
import DrsConjecture.Certs.Potential04.Cell0.Startup_target
import DrsConjecture.PotentialLaterProjection

namespace DrsConjecture

open PotentialPoly

private def cert_04_cell0_startup_model := (initial 10).diff (redistributedEnergy 10 9 (7/9) (1/9) (-9/32) (53/64) (const 10) (0))

private theorem cert_04_cell0_startup_model_checked :
    checkTarget cert_04_cell0_startup_target (3867264*73728) cert_04_cell0_startup_model
      potential04_startup10_coord potential04_startup10_value = true := by native_decide

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cert_04_cell0_startup_target_realizes (C : CanonicalDrs H) (s : ℝ)
    (hlam : C.lam = (7/9:ℝ)+s*(1/9:ℝ)) :
    potentialEval (fun a b => potentialDot cert_04_cell0_startup_target
      ((a.val*3+b.val)*599) (potentialAtoms (fun i => potentialValues C 10 (potential04_startup10_value i))
        (fun i => potentialBasis C 10 (potential04_startup10_coord i)))) 0 s =
      (3867264*73728:ℝ) * (‖C.w 0‖^2-(U_redistributed_at C (-9/32) (53/64) 10 9+(0)*‖C.a 9‖^2)) := by
  have h := checkTarget_sound _ _ _ _ _ cert_04_cell0_startup_model_checked (potentialValues C 10) (potentialBasis C 10) 0 s
  refine h.trans ?_
  have hl : ((7/9:ℚ):ℝ)+s*((1/9:ℚ):ℝ) = C.lam := by
    rw [hlam]
    norm_num
  simp only [cert_04_cell0_startup_model, Target.realize_diff, PotentialTargetData.eval_sub]
  rw [initial_eval]
  rw [redistributedEnergy_eval C (by decide : 9 < 10) (7/9) (1/9) (-9/32) (53/64) (const 10) (0) 0 s hl]
  norm_num [eval_const, eval_add, eval_varT]

end DrsConjecture
