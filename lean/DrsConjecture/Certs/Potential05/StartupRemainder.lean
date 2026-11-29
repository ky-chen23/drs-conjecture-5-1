import DrsConjecture.PotentialAtoms
import DrsConjecture.Certs.Potential05.Startup_Psd
import DrsConjecture.Certs.Potential05.Startup_remainder

namespace DrsConjecture

def cert_05_startup_remainder_scale : ℤ := 13516800

theorem cert_05_startup_remainder_ok :
    checkPotentialRemainder 14 cert_05_startup_remainder cert_05_startup_psd
      cert_05_startup_remainder_scale = true := by native_decide

theorem cert_05_startup_remainder_scale_pos :
    (0 : ℝ) < (cert_05_startup_remainder_scale : ℝ) := by
  norm_num [cert_05_startup_remainder_scale]

theorem cert_05_startup_remainder_gram
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (fv : Fin 14 → ℝ) (u : Fin 15 → H) (a b : Fin 3) :
    (cert_05_startup_remainder_scale : ℝ) *
      potentialDot cert_05_startup_remainder ((a.val * 3 + b.val) * 239)
        (potentialAtoms fv u) =
      gramQuad (fun i j : Fin 15 =>
        (pstellQEntry cert_05_startup_psd a.val b.val i.val j.val : ℝ)) u :=
  checkPotentialRemainder_sound 14 cert_05_startup_remainder cert_05_startup_psd
    cert_05_startup_remainder_scale cert_05_startup_remainder_ok fv u a b

end DrsConjecture
