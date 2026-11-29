import DrsConjecture.PotentialCertificate
import DrsConjecture.Certs.Potential04.Cell0.StartupRows
import DrsConjecture.Certs.Potential04.Cell0.Startup_Replay
import DrsConjecture.Certs.Potential04.Cell0.StartupRemainder
import DrsConjecture.Certs.Potential04.Cell0.StartupTarget

namespace DrsConjecture

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem potential04_cell0_startup_local {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r = (373/204))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlam : C.lam = (7/9) + s * (1/9)) :
    (U_redistributed_at C (-9/32) (53/64) 10 9 + 0 * ‖C.a 9‖^2) ≤ ‖C.w 0‖^2 := by
  have hc := potentialCert0_sound cert_04_cell0_startup_replay cert_04_cell0_startup_psd
    cert_04_cell0_startup_replay_ok cert_04_cell0_startup_psd_ok (potentialAtoms (fun i => potentialValues C 10 (potential04_startup10_value i)) (fun i => potentialBasis C 10 (potential04_startup10_coord i))) (fun i => potentialBasis C 10 (potential04_startup10_coord i))
    cert_04_cell0_startup_remainder_scale_pos hs0 hs1
  dsimp only [cert_04_cell0_startup_replay] at hc
  have h := hc (fun r => potential04_cell0_startup_rows_nonneg C hr s hlam r) (fun b => by simpa only [Fin.val_zero, zero_mul, zero_add] using cert_04_cell0_startup_remainder_gram (fun i => potentialValues C 10 (potential04_startup10_value i)) (fun i => potentialBasis C 10 (potential04_startup10_coord i)) 0 b)
  change 0 ≤ potentialEval (fun a b => potentialDot cert_04_cell0_startup_target
    ((a.val*3+b.val)*599) (potentialAtoms (fun i => potentialValues C 10 (potential04_startup10_value i)) (fun i => potentialBasis C 10 (potential04_startup10_coord i)))) 0 s at h
  rw [cert_04_cell0_startup_target_realizes C s hlam] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by norm_num : (0:ℝ) < 3867264*73728))

end DrsConjecture
