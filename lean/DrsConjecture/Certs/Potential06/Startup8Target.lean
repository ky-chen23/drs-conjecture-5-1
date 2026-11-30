import DrsConjecture.PotentialTargetCheck
import DrsConjecture.Certs.Potential06.Startup8_target
import DrsConjecture.Potential06Projection

namespace DrsConjecture

open PotentialPoly

private def cert_06_startup8_model := (initial 8).diff (overEnergy 8 7 (27/20) (1/20) (const 8) 0)

private theorem cert_06_startup8_model_checked :
    checkTarget cert_06_startup8_target (35200*573440) cert_06_startup8_model
      potential06_startup8_coord potential06_startup8_value = true := by native_decide

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cert_06_startup8_target_realizes (C : CanonicalDrs H) (s : ℝ)
    (hlam : C.lam = 27/20+s/20) :
    potentialEval (fun a b => potentialDot cert_06_startup8_target
      ((a.val*3+b.val)*379) (potentialAtoms (fun i => potentialValues C 8 (potential06_startup8_value i))
        (fun i => potentialBasis C 8 (potential06_startup8_coord i)))) 0 s =
      (35200*573440 : ℝ) * (‖C.w 0‖^2 - U_over_at C 8 7) := by
  have h := checkTarget_sound _ _ _ _ _ cert_06_startup8_model_checked
    (potentialValues C 8) (potentialBasis C 8) 0 s
  refine h.trans ?_
  have hl : ((27/20:ℚ):ℝ) + s * ((1/20:ℚ):ℝ) = C.lam := by
    rw [hlam]
    norm_num
    ring
  simp only [cert_06_startup8_model, Target.realize_diff, realize_overEnergy,
    realize_initial, hl, eval_const, Rat.cast_ofNat, Rat.cast_zero,
    Int.cast_mul, Int.cast_ofNat]
  rw [U_over_at_eq_general]
  have hw : potentialVector (potentialBasis C 8) (potentialUnit 26 0) = C.w 0 := by
    rw [potentialVector_unit _ (by decide : 0 < 26), potentialBasis_zero]
  rw [potential_startup_target_eq _ _ _ _ (potentialLocalState_realizes C (by decide : 7 < 8)) _ hw]
  simp

end DrsConjecture
