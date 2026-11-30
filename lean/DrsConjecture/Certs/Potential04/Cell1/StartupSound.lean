import DrsConjecture.PotentialCertificate
import DrsConjecture.Certs.Potential04.Cell1.StartupRows
import DrsConjecture.Certs.Potential04.Cell1.Startup_Replay
import DrsConjecture.Certs.Potential04.Cell1.StartupRemainder
import DrsConjecture.Certs.Potential04.Cell1.StartupTarget

namespace DrsConjecture

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem potential04_cell1_startup_local {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r = (373/204))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlam : C.lam = (8/9) + s * (1/9)) :
    (U_redistributed_at C (-17/64) (47/64) 10 9 + (1/16) * ‖C.a 9‖^2) ≤ ‖C.w 0‖^2 := by
  have hc := potentialCert0_sound cert_04_cell1_startup_replay cert_04_cell1_startup_psd
    cert_04_cell1_startup_replay_ok cert_04_cell1_startup_psd_ok (potentialAtoms (fun i => potentialValues C 10 (potential04_startup10_value i)) (fun i => potentialBasis C 10 (potential04_startup10_coord i))) (fun i => potentialBasis C 10 (potential04_startup10_coord i))
    cert_04_cell1_startup_remainder_scale_pos hs0 hs1
  dsimp only [cert_04_cell1_startup_replay] at hc
  have h := hc (fun r => potential04_cell1_startup_rows_nonneg C hr s hlam r) (fun b => by simpa only [Fin.val_zero, zero_mul, zero_add] using cert_04_cell1_startup_remainder_gram (fun i => potentialValues C 10 (potential04_startup10_value i)) (fun i => potentialBasis C 10 (potential04_startup10_coord i)) 0 b)
  change 0 ≤ potentialEval (fun a b => potentialDot cert_04_cell1_startup_target
    ((a.val*3+b.val)*599) (potentialAtoms (fun i => potentialValues C 10 (potential04_startup10_value i)) (fun i => potentialBasis C 10 (potential04_startup10_coord i)))) 0 s at h
  rw [cert_04_cell1_startup_target_realizes C s hlam] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by norm_num : (0:ℝ) < 7734528*4608))

end DrsConjecture
