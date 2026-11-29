import DrsConjecture.PotentialAtoms
import DrsConjecture.Certs.Potential05.Descent_Psd
import DrsConjecture.Certs.Potential05.Descent_remainder

namespace DrsConjecture

def cert_05_descent_remainder_scale : ℤ := 167112565979484827121061905173399461681339397248427051251846413462390777679608483870625014409859997653077348613605607589257176504011778104421343505051282680560474881368150590814843744462400000

theorem cert_05_descent_remainder_ok :
    checkPotentialRemainder 7 cert_05_descent_remainder cert_05_descent_psd
      cert_05_descent_remainder_scale = true := by native_decide

theorem cert_05_descent_remainder_scale_pos :
    (0 : ℝ) < (cert_05_descent_remainder_scale : ℝ) := by
  norm_num [cert_05_descent_remainder_scale]

theorem cert_05_descent_remainder_gram
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (fv : Fin 7 → ℝ) (u : Fin 8 → H) (a b : Fin 3) :
    (cert_05_descent_remainder_scale : ℝ) *
      potentialDot cert_05_descent_remainder ((a.val * 3 + b.val) * 71)
        (potentialAtoms fv u) =
      gramQuad (fun i j : Fin 8 =>
        (pstellQEntry cert_05_descent_psd a.val b.val i.val j.val : ℝ)) u :=
  checkPotentialRemainder_sound 7 cert_05_descent_remainder cert_05_descent_psd
    cert_05_descent_remainder_scale cert_05_descent_remainder_ok fv u a b

end DrsConjecture
