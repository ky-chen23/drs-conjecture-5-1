import DrsConjecture.PotentialCertificate
import DrsConjecture.Certs.Potential04.Cell1.DescentRows
import DrsConjecture.Certs.Potential04.Cell1.Descent_Replay
import DrsConjecture.Certs.Potential04.Cell1.DescentRemainder
import DrsConjecture.Certs.Potential04.Cell1.DescentTarget

namespace DrsConjecture

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem potential04_cell1_descent_local {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r = (373/204))
    {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlam : C.lam = (8/9) + s * (1/9)) :
    (U_redistributed_at C (-17/64) (47/64) ((11+t)+1) 1 + 0 * ‖C.a 1‖^2) ≤ (U_redistributed_at C (-17/64) (47/64) (11+t) 0 + 0 * ‖C.a 0‖^2) := by
  have hc := potentialCert2_sound cert_04_cell1_descent_replay cert_04_cell1_descent_psd
    cert_04_cell1_descent_replay_ok cert_04_cell1_descent_psd_ok (potentialAtoms (potentialValues C 2) (potentialBasis C 2)) (potentialBasis C 2)
    cert_04_cell1_descent_remainder_scale_pos ht hs0 hs1
  dsimp only [cert_04_cell1_descent_replay] at hc
  have h := hc (fun r => potential04_cell1_descent_rows_nonneg C hr s hlam r) (cert_04_cell1_descent_remainder_gram (potentialValues C 2) (potentialBasis C 2))
  change 0 ≤ potentialEval (fun a b => potentialDot cert_04_cell1_descent_target
    ((a.val*3+b.val)*71) (potentialAtoms (potentialValues C 2) (potentialBasis C 2))) t s at h
  rw [cert_04_cell1_descent_target_realizes C t s hlam] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by norm_num : (0:ℝ) < 7734528*52664687118607339672411567224665695564581624935318649717140418750806519296968000))

end DrsConjecture
