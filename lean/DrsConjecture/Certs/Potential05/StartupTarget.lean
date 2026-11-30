import DrsConjecture.PotentialTargetCheck
import DrsConjecture.Certs.Potential05.Startup_target

namespace DrsConjecture

open PotentialPoly

private def startupTarget05 := (initial 6).diff (overEnergy 6 5 1 (1/5) (const 6) 0)

private theorem startupTarget05_checked :
    checkTarget cert_05_startup_target (8800*30720) startupTarget05 startup05Coord startup05Value = true := by
  native_decide

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cert_05_startup_target_realizes (C : CanonicalDrs H) (s : ℝ)
    (hlam : C.lam = 1+s/5) :
    potentialEval (fun a b => potentialDot cert_05_startup_target
      ((a.val*3+b.val)*239) (potentialAtoms (fun i => potentialValues C 6 (startup05Value i))
        (fun i => potentialBasis C 6 (startup05Coord i)))) 0 s =
      (8800*30720 : ℝ) * (‖C.w 0‖^2 - U_over_at C 6 5) := by
  have h := checkTarget_sound _ _ _ _ _ startupTarget05_checked
    (potentialValues C 6) (potentialBasis C 6) 0 s
  rw [h]
  have hl : ((1:ℚ):ℝ) + s * ((1/5:ℚ):ℝ) = C.lam := by
    rw [hlam]
    norm_num
    ring
  simp only [startupTarget05, Target.realize_diff, realize_initial, realize_overEnergy,
    hl, eval_const, Rat.cast_ofNat, Rat.cast_zero, Int.cast_mul, Int.cast_ofNat]
  rw [U_over_at_eq_general]
  have hw : potentialVector (potentialBasis C 6) (potentialUnit 20 0) = C.w 0 := by
    rw [potentialVector_unit _ (by decide : 0 < 20), potentialBasis_zero]
  rw [potential_startup_target_eq _ _ _ _ (potentialLocalState_realizes C (by decide : 5 < 6)) _ hw]
  simp

end DrsConjecture
