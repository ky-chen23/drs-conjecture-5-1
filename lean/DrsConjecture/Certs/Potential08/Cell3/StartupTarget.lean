import DrsConjecture.PotentialTargetCheck
import DrsConjecture.PotentialPolyLinks
import DrsConjecture.Certs.Potential08.Cell3.Startup_target
import DrsConjecture.PotentialLaterProjection

namespace DrsConjecture

open PotentialPoly

private def cert_08_cell3_startup_model := (initial 10).diff (overEnergy 10 9 (39/25) (3/50) (const 10) (37/8))

private theorem cert_08_cell3_startup_model_checked :
    checkTarget cert_08_cell3_startup_target (14920000*8294400) cert_08_cell3_startup_model
      potential08_startup10_coord potential08_startup10_value = true := by native_decide

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cert_08_cell3_startup_target_realizes (C : CanonicalDrs H) (s : ℝ)
    (hlam : C.lam = (39/25:ℝ)+s*(3/50:ℝ)) :
    potentialEval (fun a b => potentialDot cert_08_cell3_startup_target
      ((a.val*3+b.val)*551) (potentialAtoms (fun i => potentialValues C 10 (potential08_startup10_value i))
        (fun i => potentialBasis C 10 (potential08_startup10_coord i)))) 0 s =
      (14920000*8294400:ℝ) * (‖C.w 0‖^2-(U_over_at C 10 9+(37/8)*‖C.a 9‖^2)) := by
  have h := checkTarget_sound _ _ _ _ _ cert_08_cell3_startup_model_checked (potentialValues C 10) (potentialBasis C 10) 0 s
  refine h.trans ?_
  have hl : ((39/25:ℚ):ℝ)+s*((3/50:ℚ):ℝ) = C.lam := by
    rw [hlam]
    norm_num
  simp only [cert_08_cell3_startup_model, Target.realize_diff, PotentialTargetData.eval_sub]
  rw [initial_eval]
  rw [overEnergy_eval C (by decide : 9 < 10) (39/25) (3/50) (const 10) (37/8) 0 s hl]
  norm_num [eval_const, eval_add, eval_varT]

end DrsConjecture
