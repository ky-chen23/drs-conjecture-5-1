import DrsConjecture.PotentialTargetCheck
import DrsConjecture.Certs.Potential06.Startup7_target
import DrsConjecture.Potential06Projection

namespace DrsConjecture

open PotentialPoly

private def cert_06_startup7_model := (initial 7).diff (overEnergy 7 6 (13/10) (1/10) (const 7) 0)

private theorem cert_06_startup7_model_checked :
    checkTarget cert_06_startup7_target (17600*71680) cert_06_startup7_model
      potential06_startup7_coord potential06_startup7_value = true := by native_decide

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cert_06_startup7_target_realizes (C : CanonicalDrs H) (s : ℝ)
    (hlam : C.lam = 13/10+s/10) :
    potentialEval (fun a b => potentialDot cert_06_startup7_target
      ((a.val*3+b.val)*305) (potentialAtoms (fun i => potentialValues C 7 (potential06_startup7_value i))
        (fun i => potentialBasis C 7 (potential06_startup7_coord i)))) 0 s =
      (17600*71680 : ℝ) * (‖C.w 0‖^2 - U_over_at C 7 6) := by
  have h := checkTarget_sound _ _ _ _ _ cert_06_startup7_model_checked
    (potentialValues C 7) (potentialBasis C 7) 0 s
  refine h.trans ?_
  have hl : ((13/10:ℚ):ℝ) + s * ((1/10:ℚ):ℝ) = C.lam := by
    rw [hlam]
    norm_num
    ring
  simp only [cert_06_startup7_model, Target.realize_diff, realize_overEnergy,
    realize_initial, hl, eval_const, Rat.cast_ofNat, Rat.cast_zero,
    Int.cast_mul, Int.cast_ofNat]
  rw [U_over_at_eq_general]
  have hw : potentialVector (potentialBasis C 7) (potentialUnit 23 0) = C.w 0 := by
    rw [potentialVector_unit _ (by decide : 0 < 23), potentialBasis_zero]
  rw [potential_startup_target_eq _ _ _ _ (potentialLocalState_realizes C (by decide : 6 < 7)) _ hw]
  simp

end DrsConjecture
