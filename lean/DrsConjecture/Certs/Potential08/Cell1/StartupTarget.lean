import DrsConjecture.PotentialTargetCheck
import DrsConjecture.PotentialPolyLinks
import DrsConjecture.Certs.Potential08.Cell1.Startup_target
import DrsConjecture.PotentialLaterProjection

namespace DrsConjecture

open PotentialPoly

private def cert_08_cell1_startup_model := (initial 10).diff (overEnergy 10 9 (29/20) (1/20) (const 10) (1/16))

private theorem cert_08_cell1_startup_model_checked :
    checkTarget cert_08_cell1_startup_target (1193600*122880) cert_08_cell1_startup_model
      potential08_startup10_coord potential08_startup10_value = true := by native_decide

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cert_08_cell1_startup_target_realizes (C : CanonicalDrs H) (s : ℝ)
    (hlam : C.lam = (29/20:ℝ)+s*(1/20:ℝ)) :
    potentialEval (fun a b => potentialDot cert_08_cell1_startup_target
      ((a.val*3+b.val)*551) (potentialAtoms (fun i => potentialValues C 10 (potential08_startup10_value i))
        (fun i => potentialBasis C 10 (potential08_startup10_coord i)))) 0 s =
      (1193600*122880:ℝ) * (‖C.w 0‖^2-(U_over_at C 10 9+(1/16)*‖C.a 9‖^2)) := by
  have h := checkTarget_sound _ _ _ _ _ cert_08_cell1_startup_model_checked (potentialValues C 10) (potentialBasis C 10) 0 s
  refine h.trans ?_
  have hl : ((29/20:ℚ):ℝ)+s*((1/20:ℚ):ℝ) = C.lam := by
    rw [hlam]
    norm_num
  simp only [cert_08_cell1_startup_model, Target.realize_diff, PotentialTargetData.eval_sub]
  rw [initial_eval]
  rw [overEnergy_eval C (by decide : 9 < 10) (29/20) (1/20) (const 10) (1/16) 0 s hl]
  norm_num [eval_const, eval_add, eval_varT]

end DrsConjecture
