import DrsConjecture.PotentialCertificate
import DrsConjecture.PotentialInterval
import DrsConjecture.Potential05Rows
import DrsConjecture.Certs.Potential05.Startup_Replay
import DrsConjecture.Certs.Potential05.Descent_Replay
import DrsConjecture.Certs.Potential05.Terminal_Replay
import DrsConjecture.Certs.Potential05.StartupRemainder
import DrsConjecture.Certs.Potential05.DescentRemainder
import DrsConjecture.Certs.Potential05.TerminalRemainder
import DrsConjecture.Certs.Potential05.StartupTarget
import DrsConjecture.Certs.Potential05.DescentTarget
import DrsConjecture.Certs.Potential05.TerminalTarget
import DrsConjecture.Certs.Interval_1_to_6_5_Finite

namespace DrsConjecture

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem potential05_startup (C : CanonicalDrs H) (hr : C.r = 11 / 6)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlam : C.lam = 1 + s / 5) :
    U_over C 5 ≤ ‖C.w 0‖ ^ 2 := by
  let fv := fun i => potentialValues C 6 (startup05Value i)
  let u := fun i => potentialBasis C 6 (startup05Coord i)
  have hl : C.lam = 1 + s*(1/5) := by rw [hlam]; ring
  have hc := potentialCert0_sound cert_05_startup_replay cert_05_startup_psd
    cert_05_startup_replay_ok cert_05_startup_psd_ok (potentialAtoms fv u) u
    cert_05_startup_remainder_scale_pos hs0 hs1
  dsimp only [cert_05_startup_replay] at hc
  have h := hc
    (fun r => potential05_startup_rows_nonneg C hr s hl r)
    (fun b => by simpa only [Fin.val_zero, zero_mul, zero_add] using cert_05_startup_remainder_gram fv u 0 b)
  change 0 ≤ potentialEval (fun a b => potentialDot cert_05_startup_target
    ((a.val * 3 + b.val) * 239) (potentialAtoms fv u)) 0 s at h
  rw [cert_05_startup_target_realizes C s hlam] at h
  have hn := nonneg_of_mul_nonneg_right h (by norm_num : (0 : ℝ) < 8800 * 30720)
  simpa only [U_over, Nat.cast_ofNat, show (5:ℝ)+1 = 6 by norm_num] using sub_nonneg.mp hn

theorem potential05_descent_local (C : CanonicalDrs H) (hr : C.r = 11 / 6)
    {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlam : C.lam = 1 + s / 5) :
    U_over_at C (7 + t) 1 ≤ U_over_at C (6 + t) 0 := by
  have hl : C.lam = 1 + s*(1/5) := by rw [hlam]; ring
  have hc := potentialCert2_sound cert_05_descent_replay cert_05_descent_psd
    cert_05_descent_replay_ok cert_05_descent_psd_ok
    (potentialAtoms (potentialValues C 2) (potentialBasis C 2)) (potentialBasis C 2)
    cert_05_descent_remainder_scale_pos ht hs0 hs1
  dsimp only [cert_05_descent_replay] at hc
  have h := hc
    (fun r => potential05_descent_rows_nonneg C hr s hl r)
    (cert_05_descent_remainder_gram (potentialValues C 2) (potentialBasis C 2))
  change 0 ≤ potentialEval (fun a b => potentialDot cert_05_descent_target
    ((a.val * 3 + b.val) * 71)
    (potentialAtoms (potentialValues C 2) (potentialBasis C 2))) t s at h
  rw [cert_05_descent_target_realizes C t s hlam] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by norm_num))

theorem potential05_terminal_local (C : CanonicalDrs H) (hr : C.r = 11 / 6)
    {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlam : C.lam = 1 + s / 5) :
    4 * (1 + t * C.lam) * (C.f (C.y 0) + C.g (C.y 0)) ≤ U_over_at C (1 + t) 0 := by
  have hl : C.lam = 1 + s*(1/5) := by rw [hlam]; ring
  have hc := potentialCert2_sound cert_05_terminal_replay cert_05_terminal_psd
    cert_05_terminal_replay_ok cert_05_terminal_psd_ok
    (potentialAtoms (potentialValues C 1) (potentialBasis C 1)) (potentialBasis C 1)
    cert_05_terminal_remainder_scale_pos ht hs0 hs1
  dsimp only [cert_05_terminal_replay] at hc
  have h := hc
    (fun r => potential05_terminal_rows_nonneg C hr s hl r)
    (cert_05_terminal_remainder_gram (potentialValues C 1) (potentialBasis C 1))
  change 0 ≤ potentialEval (fun a b => potentialDot cert_05_terminal_target
    ((a.val * 3 + b.val) * 29)
    (potentialAtoms (potentialValues C 1) (potentialBasis C 1))) t s at h
  rw [cert_05_terminal_target_realizes C t s hlam] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by norm_num))

/-- Bundle 05, including the unbounded tail starting at zero-based index 5. -/
theorem canonical_bound_interval_1_to_6_5 (C : CanonicalDrs H)
    (hr : C.r ≤ 2 * Real.sqrt 2 - 1) (hlo : 1 ≤ C.lam) (hhi : C.lam ≤ 6 / 5)
    (N : ℕ) :
    4 * (1 + (N : ℝ) * C.lam) * (C.f (C.y N) + C.g (C.y N)) ≤ ‖C.w 0‖ ^ 2 := by
  by_cases hN : N ≤ 4
  · exact canonical_bound_interval_1_to_6_5_finite C hr hlo hhi N hN
  have hr_cap : C.r ≤ 11 / 6 := by
    have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg 2]
  let C' := C.widenSmooth hr_cap
  let s : ℝ := 5 * (C.lam - 1)
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have hlam : C'.lam = 1 + s / 5 := by
    change C.lam = 1 + s / 5
    dsimp [s]
    ring
  have hr' : C'.r = 11 / 6 := rfl
  have hstart := potential05_startup C' hr' hs0 hs1 hlam
  apply canonical_over_tail_of_local C' 5 hstart _ _ (by omega : 5 ≤ N)
  · intro offset t ht
    simpa only [Nat.cast_ofNat, show (5:ℝ)+2 = 7 by norm_num,
      show (5:ℝ)+1 = 6 by norm_num] using
      potential05_descent_local (C'.shift offset) hr' ht hs0 hs1 hlam
  · intro offset t ht
    exact potential05_terminal_local (C'.shift offset) hr' ht hs0 hs1 hlam

/-- Conjecture 5.1 on `[1,6/5]` for every zero-based horizon. -/
theorem drs_bound_interval_1_to_6_5 (O : DrsOrbit H)
    (hr : O.γ * O.L ≤ 2 * Real.sqrt 2 - 1) (hlo : 1 ≤ O.lam) (hhi : O.lam ≤ 6 / 5)
    (N : ℕ) :
    O.f (O.y N) + O.g (O.y N) - (O.f O.s + O.g O.s) ≤
      ‖O.w 0 - O.wStar‖ ^ 2 / (4 * O.γ * (1 + (N : ℝ) * O.lam)) := by
  exact O.bound_of_canonical N (canonical_bound_interval_1_to_6_5 O.toCanonical hr hlo hhi N)

end DrsConjecture
