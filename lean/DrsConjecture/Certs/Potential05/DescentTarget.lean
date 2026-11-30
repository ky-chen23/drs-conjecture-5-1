import DrsConjecture.PotentialTargetCheck
import DrsConjecture.Certs.Potential05.Descent_target

namespace DrsConjecture

open PotentialPoly

private def descentTarget05 :=
  (overEnergy 2 0 1 (1/5) (add (const 6) varT) 0).diff
    (overEnergy 2 1 1 (1/5) (add (add (const 6) varT) (const 1)) 0)

private def descentWeight05 : ℤ :=
  155111382330353387765122786622957503484773277724680297962283804724718393528061170136500670927400000

private theorem descentTarget05_checked :
    checkTarget cert_05_descent_target (8800*descentWeight05) descentTarget05
      (Function.Embedding.refl _) (Function.Embedding.refl _) = true := by
  native_decide

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cert_05_descent_target_realizes (C : CanonicalDrs H) (t s : ℝ)
    (hlam : C.lam = 1+s/5) :
    potentialEval (fun a b => potentialDot cert_05_descent_target
      ((a.val*3+b.val)*71) (potentialAtoms (potentialValues C 2) (potentialBasis C 2))) t s =
      (8800*155111382330353387765122786622957503484773277724680297962283804724718393528061170136500670927400000 : ℝ) *
        (U_over_at C (6+t) 0 - U_over_at C (7+t) 1) := by
  have h := checkTarget_sound _ _ _ _ _ descentTarget05_checked
    (potentialValues C 2) (potentialBasis C 2) t s
  change potentialEval _ t s = _ at h
  refine h.trans ?_
  have hl : ((1:ℚ):ℝ) + s * ((1/5:ℚ):ℝ) = C.lam := by
    rw [hlam]
    norm_num
    ring
  simp only [Rat.cast_one] at hl
  simp only [descentWeight05, descentTarget05, Target.realize_diff, realize_overEnergy,
    hl, eval_add, eval_varT, eval_const, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero,
    Int.cast_mul, Int.cast_ofNat]
  rw [show (7:ℝ)+t = 6+t+1 by ring, U_over_at_eq_general, U_over_at_eq_general]
  rw [potential_descent_target_eq C _ _ _ _ (potentialLocalState_realizes C (by decide : 0 < 2))
    (potentialLocalState_realizes C (by decide : 0+1 < 2)) overCoefficients (fun _ _ _ => 0) 6 t]

end DrsConjecture
