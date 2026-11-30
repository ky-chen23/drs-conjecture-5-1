import DrsConjecture.PotentialCertificate
import DrsConjecture.PotentialInterval
import DrsConjecture.Potential06Rows
import DrsConjecture.Certs.Potential06.Startup6_Replay
import DrsConjecture.Certs.Potential06.Startup6Remainder
import DrsConjecture.Certs.Potential06.Startup6Target
import DrsConjecture.Certs.Potential06.Startup7_Replay
import DrsConjecture.Certs.Potential06.Startup7Remainder
import DrsConjecture.Certs.Potential06.Startup7Target
import DrsConjecture.Certs.Potential06.Startup8_Replay
import DrsConjecture.Certs.Potential06.Startup8Remainder
import DrsConjecture.Certs.Potential06.Startup8Target
import DrsConjecture.Certs.Potential06.Descent6_Replay
import DrsConjecture.Certs.Potential06.Descent6Remainder
import DrsConjecture.Certs.Potential06.Descent6Target
import DrsConjecture.Certs.Potential06.Descent7_Replay
import DrsConjecture.Certs.Potential06.Descent7Remainder
import DrsConjecture.Certs.Potential06.Descent7Target
import DrsConjecture.Certs.Potential06.Descent8_Replay
import DrsConjecture.Certs.Potential06.Descent8Remainder
import DrsConjecture.Certs.Potential06.Descent8Target
import DrsConjecture.Certs.Potential06.Terminal_Replay
import DrsConjecture.Certs.Potential06.TerminalRemainder
import DrsConjecture.Certs.Potential06.TerminalTarget

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem potential06_startup6 (C : CanonicalDrs H) (hr : C.r = 11 / 6)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlam : C.lam = 6/5 + s / 5) :
    U_over C 5 ≤ ‖C.w 0‖ ^ 2 := by
  let fv := fun i => potentialValues C 6 (potential06_startup6_value i)
  let u := fun i => potentialBasis C 6 (potential06_startup6_coord i)
  have hc := potentialCert0_sound cert_06_startup6_replay cert_06_startup6_psd
    cert_06_startup6_replay_ok cert_06_startup6_psd_ok (potentialAtoms fv u) u
    cert_06_startup6_remainder_scale_pos hs0 hs1
  dsimp only [cert_06_startup6_replay] at hc
  have h := hc
    (fun r => potential06_startup6_rows_nonneg C hr s (by simpa [div_eq_mul_inv] using hlam) r)
    (fun b => by simpa using cert_06_startup6_remainder_gram fv u 0 b)
  change 0 ≤ potentialEval (fun a b => potentialDot cert_06_startup6_target
    ((a.val * 3 + b.val) * 239) (potentialAtoms fv u)) 0 s at h
  rw [cert_06_startup6_target_realizes C s hlam] at h
  have hn := nonneg_of_mul_nonneg_right h (by norm_num : (0 : ℝ) < 8800 * 8960)
  simpa only [U_over, Nat.cast_ofNat, show (5 : ℝ) + 1 = 6 by norm_num] using sub_nonneg.mp hn

theorem potential06_startup7 (C : CanonicalDrs H) (hr : C.r = 11 / 6)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlam : C.lam = 13/10 + s / 10) :
    U_over C 6 ≤ ‖C.w 0‖ ^ 2 := by
  let fv := fun i => potentialValues C 7 (potential06_startup7_value i)
  let u := fun i => potentialBasis C 7 (potential06_startup7_coord i)
  have hc := potentialCert0_sound cert_06_startup7_replay cert_06_startup7_psd
    cert_06_startup7_replay_ok cert_06_startup7_psd_ok (potentialAtoms fv u) u
    cert_06_startup7_remainder_scale_pos hs0 hs1
  dsimp only [cert_06_startup7_replay] at hc
  have h := hc
    (fun r => potential06_startup7_rows_nonneg C hr s (by simpa [div_eq_mul_inv] using hlam) r)
    (fun b => by simpa using cert_06_startup7_remainder_gram fv u 0 b)
  change 0 ≤ potentialEval (fun a b => potentialDot cert_06_startup7_target
    ((a.val * 3 + b.val) * 305) (potentialAtoms fv u)) 0 s at h
  rw [cert_06_startup7_target_realizes C s hlam] at h
  have hn := nonneg_of_mul_nonneg_right h (by norm_num : (0 : ℝ) < 17600 * 71680)
  simpa only [U_over, Nat.cast_ofNat, show (6 : ℝ) + 1 = 7 by norm_num] using sub_nonneg.mp hn

theorem potential06_startup8 (C : CanonicalDrs H) (hr : C.r = 11 / 6)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlam : C.lam = 27/20 + s / 20) :
    U_over C 7 ≤ ‖C.w 0‖ ^ 2 := by
  let fv := fun i => potentialValues C 8 (potential06_startup8_value i)
  let u := fun i => potentialBasis C 8 (potential06_startup8_coord i)
  have hc := potentialCert0_sound cert_06_startup8_replay cert_06_startup8_psd
    cert_06_startup8_replay_ok cert_06_startup8_psd_ok (potentialAtoms fv u) u
    cert_06_startup8_remainder_scale_pos hs0 hs1
  dsimp only [cert_06_startup8_replay] at hc
  have h := hc
    (fun r => potential06_startup8_rows_nonneg C hr s (by simpa [div_eq_mul_inv] using hlam) r)
    (fun b => by simpa using cert_06_startup8_remainder_gram fv u 0 b)
  change 0 ≤ potentialEval (fun a b => potentialDot cert_06_startup8_target
    ((a.val * 3 + b.val) * 379) (potentialAtoms fv u)) 0 s at h
  rw [cert_06_startup8_target_realizes C s hlam] at h
  have hn := nonneg_of_mul_nonneg_right h (by norm_num : (0 : ℝ) < 35200 * 573440)
  simpa only [U_over, Nat.cast_ofNat, show (7 : ℝ) + 1 = 8 by norm_num] using sub_nonneg.mp hn

theorem potential06_descent6_local (C : CanonicalDrs H) (hr : C.r = 11 / 6)
    {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlam : C.lam = 6/5 + s / 10) :
    U_over_at C (7 + t) 1 ≤ U_over_at C (6 + t) 0 := by
  have hc := potentialCert2_sound cert_06_descent6_replay cert_06_descent6_psd
    cert_06_descent6_replay_ok cert_06_descent6_psd_ok
    (potentialAtoms (potentialValues C 2) (potentialBasis C 2)) (potentialBasis C 2)
    cert_06_descent6_remainder_scale_pos ht hs0 hs1
  dsimp only [cert_06_descent6_replay] at hc
  have h := hc
    (fun r => potential06_descent6_rows_nonneg C hr s (by simpa [div_eq_mul_inv] using hlam) r)
    (cert_06_descent6_remainder_gram (potentialValues C 2) (potentialBasis C 2))
  change 0 ≤ potentialEval (fun a b => potentialDot cert_06_descent6_target
    ((a.val * 3 + b.val) * 71)
    (potentialAtoms (potentialValues C 2) (potentialBasis C 2))) t s at h
  rw [cert_06_descent6_target_realizes C t s hlam] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by norm_num))

theorem potential06_descent7_local (C : CanonicalDrs H) (hr : C.r = 11 / 6)
    {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlam : C.lam = 13/10 + s / 20) :
    U_over_at C (8 + t) 1 ≤ U_over_at C (7 + t) 0 := by
  have hc := potentialCert2_sound cert_06_descent7_replay cert_06_descent7_psd
    cert_06_descent7_replay_ok cert_06_descent7_psd_ok
    (potentialAtoms (potentialValues C 2) (potentialBasis C 2)) (potentialBasis C 2)
    cert_06_descent7_remainder_scale_pos ht hs0 hs1
  dsimp only [cert_06_descent7_replay] at hc
  have h := hc
    (fun r => potential06_descent7_rows_nonneg C hr s (by simpa [div_eq_mul_inv] using hlam) r)
    (cert_06_descent7_remainder_gram (potentialValues C 2) (potentialBasis C 2))
  change 0 ≤ potentialEval (fun a b => potentialDot cert_06_descent7_target
    ((a.val * 3 + b.val) * 71)
    (potentialAtoms (potentialValues C 2) (potentialBasis C 2))) t s at h
  rw [cert_06_descent7_target_realizes C t s hlam] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by norm_num))

theorem potential06_descent8_local (C : CanonicalDrs H) (hr : C.r = 11 / 6)
    {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlam : C.lam = 6/5 + s / 5) :
    U_over_at C (9 + t) 1 ≤ U_over_at C (8 + t) 0 := by
  have hc := potentialCert2_sound cert_06_descent8_replay cert_06_descent8_psd
    cert_06_descent8_replay_ok cert_06_descent8_psd_ok
    (potentialAtoms (potentialValues C 2) (potentialBasis C 2)) (potentialBasis C 2)
    cert_06_descent8_remainder_scale_pos ht hs0 hs1
  dsimp only [cert_06_descent8_replay] at hc
  have h := hc
    (fun r => potential06_descent8_rows_nonneg C hr s (by simpa [div_eq_mul_inv] using hlam) r)
    (cert_06_descent8_remainder_gram (potentialValues C 2) (potentialBasis C 2))
  change 0 ≤ potentialEval (fun a b => potentialDot cert_06_descent8_target
    ((a.val * 3 + b.val) * 71)
    (potentialAtoms (potentialValues C 2) (potentialBasis C 2))) t s at h
  rw [cert_06_descent8_target_realizes C t s hlam] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by norm_num))

theorem potential06_terminal_local (C : CanonicalDrs H) (hr : C.r = 11 / 6)
    {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlam : C.lam = 6/5 + s / 5) :
    4 * (1 + t * C.lam) * (C.f (C.y 0) + C.g (C.y 0)) ≤ U_over_at C (1 + t) 0 := by
  have hc := potentialCert2_sound cert_06_terminal_replay cert_06_terminal_psd
    cert_06_terminal_replay_ok cert_06_terminal_psd_ok
    (potentialAtoms (potentialValues C 1) (potentialBasis C 1)) (potentialBasis C 1)
    cert_06_terminal_remainder_scale_pos ht hs0 hs1
  dsimp only [cert_06_terminal_replay] at hc
  have h := hc
    (fun r => potential06_terminal_rows_nonneg C hr s (by simpa [div_eq_mul_inv] using hlam) r)
    (cert_06_terminal_remainder_gram (potentialValues C 1) (potentialBasis C 1))
  change 0 ≤ potentialEval (fun a b => potentialDot cert_06_terminal_target
    ((a.val * 3 + b.val) * 29)
    (potentialAtoms (potentialValues C 1) (potentialBasis C 1))) t s at h
  rw [cert_06_terminal_target_realizes C t s hlam] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by norm_num))

end DrsConjecture
