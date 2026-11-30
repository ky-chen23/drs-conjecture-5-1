import DrsConjecture.PotentialTargetCheck
import DrsConjecture.Certs.Potential06.Descent8_target

namespace DrsConjecture

open PotentialPoly

private def cert_06_descent8_model := (overEnergy 2 0 (6/5) (1/5) (add (const 8) varT) 0).diff
    (overEnergy 2 1 (6/5) (1/5) (add (add (const 8) varT) (const 1)) 0)

private theorem cert_06_descent8_model_checked :
    checkTarget cert_06_descent8_target (8800*848787027698592005827713823355496795713107057929741783791573567699829404249869739309412526246032297772845928630705260000) cert_06_descent8_model
      (Function.Embedding.refl _) (Function.Embedding.refl _) = true := by native_decide

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cert_06_descent8_target_realizes (C : CanonicalDrs H) (t s : ℝ)
    (hlam : C.lam = 6/5+s/5) :
    potentialEval (fun a b => potentialDot cert_06_descent8_target
      ((a.val*3+b.val)*71) (potentialAtoms (potentialValues C 2) (potentialBasis C 2))) t s =
      (8800*848787027698592005827713823355496795713107057929741783791573567699829404249869739309412526246032297772845928630705260000 : ℝ) * (U_over_at C (8+t) 0 - U_over_at C (9+t) 1) := by
  have h := checkTarget_sound _ _ _ _ _ cert_06_descent8_model_checked
    (potentialValues C 2) (potentialBasis C 2) t s
  refine h.trans ?_
  have hl : ((6/5:ℚ):ℝ) + s * ((1/5:ℚ):ℝ) = C.lam := by
    rw [hlam]
    norm_num
    ring
  simp only [cert_06_descent8_model, Target.realize_diff, realize_overEnergy,
    hl, eval_add, eval_varT, eval_const, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero,
    Int.cast_mul, Int.cast_ofNat]
  rw [show (9:ℝ)+t = 8+t+1 by ring, U_over_at_eq_general, U_over_at_eq_general]
  rw [potential_descent_target_eq C _ _ _ _ (potentialLocalState_realizes C (by decide : 0 < 2))
    (potentialLocalState_realizes C (by decide : 0+1 < 2)) overCoefficients (fun _ _ _ => 0) 8 t]

end DrsConjecture
