import DrsConjecture.PotentialTargetCheck
import DrsConjecture.Certs.Potential06.Descent7_target

namespace DrsConjecture

open PotentialPoly

private def cert_06_descent7_model := (overEnergy 2 0 (13/10) (1/20) (add (const 7) varT) 0).diff
    (overEnergy 2 1 (13/10) (1/20) (add (add (const 7) varT) (const 1)) 0)

private theorem cert_06_descent7_model_checked :
    checkTarget cert_06_descent7_target (35200*6900406952628491389373397575865780194848042571949062601197238298792979646546961413871278269816865351871560000) cert_06_descent7_model
      (Function.Embedding.refl _) (Function.Embedding.refl _) = true := by native_decide

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cert_06_descent7_target_realizes (C : CanonicalDrs H) (t s : ℝ)
    (hlam : C.lam = 13/10+s/20) :
    potentialEval (fun a b => potentialDot cert_06_descent7_target
      ((a.val*3+b.val)*71) (potentialAtoms (potentialValues C 2) (potentialBasis C 2))) t s =
      (35200*6900406952628491389373397575865780194848042571949062601197238298792979646546961413871278269816865351871560000 : ℝ) * (U_over_at C (7+t) 0 - U_over_at C (8+t) 1) := by
  have h := checkTarget_sound _ _ _ _ _ cert_06_descent7_model_checked
    (potentialValues C 2) (potentialBasis C 2) t s
  refine h.trans ?_
  have hl : ((13/10:ℚ):ℝ) + s * ((1/20:ℚ):ℝ) = C.lam := by
    rw [hlam]
    norm_num
    ring
  simp only [cert_06_descent7_model, Target.realize_diff, realize_overEnergy,
    hl, eval_add, eval_varT, eval_const, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero,
    Int.cast_mul, Int.cast_ofNat]
  rw [show (8:ℝ)+t = 7+t+1 by ring, U_over_at_eq_general, U_over_at_eq_general]
  rw [potential_descent_target_eq C _ _ _ _ (potentialLocalState_realizes C (by decide : 0 < 2))
    (potentialLocalState_realizes C (by decide : 0+1 < 2)) overCoefficients (fun _ _ _ => 0) 7 t]

end DrsConjecture
