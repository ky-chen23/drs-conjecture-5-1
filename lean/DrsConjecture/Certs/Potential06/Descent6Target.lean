import DrsConjecture.PotentialTargetCheck
import DrsConjecture.Certs.Potential06.Descent6_target

namespace DrsConjecture

open PotentialPoly

private def cert_06_descent6_model := (overEnergy 2 0 (6/5) (1/10) (add (const 6) varT) 0).diff
    (overEnergy 2 1 (6/5) (1/10) (add (add (const 6) varT) (const 1)) 0)

private theorem cert_06_descent6_model_checked :
    checkTarget cert_06_descent6_target (17600*25562668575763839201475678406831627588857343711797404746343833874326405413811047722432147252541194067412825440800000) cert_06_descent6_model
      (Function.Embedding.refl _) (Function.Embedding.refl _) = true := by native_decide

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cert_06_descent6_target_realizes (C : CanonicalDrs H) (t s : ℝ)
    (hlam : C.lam = 6/5+s/10) :
    potentialEval (fun a b => potentialDot cert_06_descent6_target
      ((a.val*3+b.val)*71) (potentialAtoms (potentialValues C 2) (potentialBasis C 2))) t s =
      (17600*25562668575763839201475678406831627588857343711797404746343833874326405413811047722432147252541194067412825440800000 : ℝ) * (U_over_at C (6+t) 0 - U_over_at C (7+t) 1) := by
  have h := checkTarget_sound _ _ _ _ _ cert_06_descent6_model_checked
    (potentialValues C 2) (potentialBasis C 2) t s
  refine h.trans ?_
  have hl : ((6/5:ℚ):ℝ) + s * ((1/10:ℚ):ℝ) = C.lam := by
    rw [hlam]
    norm_num
    ring
  simp only [cert_06_descent6_model, Target.realize_diff, realize_overEnergy,
    hl, eval_add, eval_varT, eval_const, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero,
    Int.cast_mul, Int.cast_ofNat]
  rw [show (7:ℝ)+t = 6+t+1 by ring, U_over_at_eq_general, U_over_at_eq_general]
  rw [potential_descent_target_eq C _ _ _ _ (potentialLocalState_realizes C (by decide : 0 < 2))
    (potentialLocalState_realizes C (by decide : 0+1 < 2)) overCoefficients (fun _ _ _ => 0) 6 t]

end DrsConjecture
