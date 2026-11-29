import DrsConjecture.PotentialCertificate
import DrsConjecture.Certs.Potential08.Cell3.StartupRows
import DrsConjecture.Certs.Potential08.Cell3.Startup_Replay
import DrsConjecture.Certs.Potential08.Cell3.StartupRemainder
import DrsConjecture.Certs.Potential08.Cell3.StartupTarget

namespace DrsConjecture

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem potential08_cell3_startup_local {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r = (373/204))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlam : C.lam = (39/25) + s * (3/50)) :
    (U_over_at C 10 9 + (37/8) * ‖C.a 9‖^2) ≤ ‖C.w 0‖^2 := by
  have hc := potentialCert0_sound cert_08_cell3_startup_replay cert_08_cell3_startup_psd
    cert_08_cell3_startup_replay_ok cert_08_cell3_startup_psd_ok (potentialAtoms (fun i => potentialValues C 10 (potential08_startup10_value i)) (fun i => potentialBasis C 10 (potential08_startup10_coord i))) (fun i => potentialBasis C 10 (potential08_startup10_coord i))
    cert_08_cell3_startup_remainder_scale_pos hs0 hs1
  dsimp only [cert_08_cell3_startup_replay] at hc
  have h := hc (fun r => potential08_cell3_startup_rows_nonneg C hr s hlam r) (fun b => by simpa only [Fin.val_zero, zero_mul, zero_add] using cert_08_cell3_startup_remainder_gram (fun i => potentialValues C 10 (potential08_startup10_value i)) (fun i => potentialBasis C 10 (potential08_startup10_coord i)) 0 b)
  change 0 ≤ potentialEval (fun a b => potentialDot cert_08_cell3_startup_target
    ((a.val*3+b.val)*551) (potentialAtoms (fun i => potentialValues C 10 (potential08_startup10_value i)) (fun i => potentialBasis C 10 (potential08_startup10_coord i)))) 0 s at h
  rw [cert_08_cell3_startup_target_realizes C s hlam] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by norm_num : (0:ℝ) < 14920000*8294400))

end DrsConjecture
