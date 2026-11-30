import DrsConjecture.PotentialCertificate
import DrsConjecture.Certs.Potential07.Common.TerminalRows
import DrsConjecture.Certs.Potential07.Common.Terminal_Replay
import DrsConjecture.Certs.Potential07.Common.TerminalRemainder
import DrsConjecture.Certs.Potential07.Common.TerminalTarget

namespace DrsConjecture

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem potential07_common_terminal_local {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r = (373/204))
    {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlam : C.lam = (7/5) + s * (11/50)) :
    4*(1+((1+t)-1)*C.lam)*(C.f (C.y 0)+C.g (C.y 0)) ≤ (U_over_at C (1+t) 0 + 0 * ‖C.a 0‖^2) := by
  have hc := potentialCert2_sound cert_07_common_terminal_replay cert_07_common_terminal_psd
    cert_07_common_terminal_replay_ok cert_07_common_terminal_psd_ok (potentialAtoms (potentialValues C 1) (potentialBasis C 1)) (potentialBasis C 1)
    cert_07_common_terminal_remainder_scale_pos ht hs0 hs1
  dsimp only [cert_07_common_terminal_replay] at hc
  have h := hc (fun r => potential07_common_terminal_rows_nonneg C hr s hlam r) (cert_07_common_terminal_remainder_gram (potentialValues C 1) (potentialBasis C 1))
  change 0 ≤ potentialEval (fun a b => potentialDot cert_07_common_terminal_target
    ((a.val*3+b.val)*29) (potentialAtoms (potentialValues C 1) (potentialBasis C 1))) t s at h
  rw [cert_07_common_terminal_target_realizes C t s hlam] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by norm_num : (0:ℝ) < 14920000*140800))

end DrsConjecture
