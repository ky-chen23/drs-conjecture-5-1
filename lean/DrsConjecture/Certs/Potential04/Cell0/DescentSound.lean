import DrsConjecture.PotentialCertificate
import DrsConjecture.Certs.Potential04.Cell0.DescentRows
import DrsConjecture.Certs.Potential04.Cell0.Descent_Replay
import DrsConjecture.Certs.Potential04.Cell0.DescentRemainder
import DrsConjecture.Certs.Potential04.Cell0.DescentTarget

namespace DrsConjecture

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem potential04_cell0_descent_local {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r = (373/204))
    {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlam : C.lam = (7/9) + s * (1/9)) :
    (U_redistributed_at C (-9/32) (53/64) ((10+t)+1) 1 + 0 * ‖C.a 1‖^2) ≤ (U_redistributed_at C (-9/32) (53/64) (10+t) 0 + 0 * ‖C.a 0‖^2) := by
  have hc := potentialCert2_sound cert_04_cell0_descent_replay cert_04_cell0_descent_psd
    cert_04_cell0_descent_replay_ok cert_04_cell0_descent_psd_ok (potentialAtoms (potentialValues C 2) (potentialBasis C 2)) (potentialBasis C 2)
    cert_04_cell0_descent_remainder_scale_pos ht hs0 hs1
  dsimp only [cert_04_cell0_descent_replay] at hc
  have h := hc (fun r => potential04_cell0_descent_rows_nonneg C hr s hlam r) (cert_04_cell0_descent_remainder_gram (potentialValues C 2) (potentialBasis C 2))
  change 0 ≤ potentialEval (fun a b => potentialDot cert_04_cell0_descent_target
    ((a.val*3+b.val)*71) (potentialAtoms (potentialValues C 2) (potentialBasis C 2))) t s at h
  rw [cert_04_cell0_descent_target_realizes C t s hlam] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by norm_num : (0:ℝ) < 7734528*208642609152))

end DrsConjecture
