import DrsConjecture.PotentialTargetCheck
import DrsConjecture.Certs.Potential06.Startup6_target
import DrsConjecture.Potential06Projection

namespace DrsConjecture

open PotentialPoly

private def cert_06_startup6_model := (initial 6).diff (overEnergy 6 5 (6/5) (1/5) (const 6) 0)

private theorem cert_06_startup6_model_checked :
    checkTarget cert_06_startup6_target (8800*8960) cert_06_startup6_model
      potential06_startup6_coord potential06_startup6_value = true := by native_decide

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cert_06_startup6_target_realizes (C : CanonicalDrs H) (s : ℝ)
    (hlam : C.lam = 6/5+s/5) :
    potentialEval (fun a b => potentialDot cert_06_startup6_target
      ((a.val*3+b.val)*239) (potentialAtoms (fun i => potentialValues C 6 (potential06_startup6_value i))
        (fun i => potentialBasis C 6 (potential06_startup6_coord i)))) 0 s =
      (8800*8960 : ℝ) * (‖C.w 0‖^2 - U_over_at C 6 5) := by
  have h := checkTarget_sound _ _ _ _ _ cert_06_startup6_model_checked
    (potentialValues C 6) (potentialBasis C 6) 0 s
  refine h.trans ?_
  have hl : ((6/5:ℚ):ℝ) + s * ((1/5:ℚ):ℝ) = C.lam := by
    rw [hlam]
    norm_num
    ring
  simp only [cert_06_startup6_model, Target.realize_diff, realize_overEnergy,
    realize_initial, hl, eval_const, Rat.cast_ofNat, Rat.cast_zero,
    Int.cast_mul, Int.cast_ofNat]
  rw [U_over_at_eq_general]
  have hw : potentialVector (potentialBasis C 6) (potentialUnit 20 0) = C.w 0 := by
    rw [potentialVector_unit _ (by decide : 0 < 20), potentialBasis_zero]
  rw [potential_startup_target_eq _ _ _ _ (potentialLocalState_realizes C (by decide : 5 < 6)) _ hw]
  simp

end DrsConjecture
