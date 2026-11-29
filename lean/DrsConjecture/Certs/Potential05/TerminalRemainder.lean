import DrsConjecture.PotentialAtoms
import DrsConjecture.Certs.Potential05.Terminal_Psd
import DrsConjecture.Certs.Potential05.Terminal_remainder

namespace DrsConjecture

def cert_05_terminal_remainder_scale : ℤ := 281600

theorem cert_05_terminal_remainder_ok :
    checkPotentialRemainder 4 cert_05_terminal_remainder cert_05_terminal_psd
      cert_05_terminal_remainder_scale = true := by native_decide

theorem cert_05_terminal_remainder_scale_pos :
    (0 : ℝ) < (cert_05_terminal_remainder_scale : ℝ) := by
  norm_num [cert_05_terminal_remainder_scale]

theorem cert_05_terminal_remainder_gram
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (fv : Fin 4 → ℝ) (u : Fin 5 → H) (a b : Fin 3) :
    (cert_05_terminal_remainder_scale : ℝ) *
      potentialDot cert_05_terminal_remainder ((a.val * 3 + b.val) * 29)
        (potentialAtoms fv u) =
      gramQuad (fun i j : Fin 5 =>
        (pstellQEntry cert_05_terminal_psd a.val b.val i.val j.val : ℝ)) u :=
  checkPotentialRemainder_sound 4 cert_05_terminal_remainder cert_05_terminal_psd
    cert_05_terminal_remainder_scale cert_05_terminal_remainder_ok fv u a b

end DrsConjecture
