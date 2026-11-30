import DrsConjecture.PotentialInterval
import Mathlib.Tactic.IntervalCases
import DrsConjecture.Certs.Potential07.Common.TerminalSound
import DrsConjecture.Certs.Potential07.Common.DescentSound
import DrsConjecture.Certs.Potential07.Common.Bridge45Sound
import DrsConjecture.Certs.Potential07.Common.Bridge46Sound
import DrsConjecture.Certs.Potential07.Common.Bridge47Sound
import DrsConjecture.Certs.Potential07.Common.Bridge48Sound
import DrsConjecture.Certs.Potential07.Common.Bridge49Sound
import DrsConjecture.Certs.Potential07.Common.Bridge50Sound
import DrsConjecture.Certs.Potential07.Common.Bridge51Sound
import DrsConjecture.Certs.Potential07.Common.Bridge52Sound
import DrsConjecture.Certs.Potential07.Common.Bridge53Sound
import DrsConjecture.Certs.Potential07.Common.Bridge54Sound
import DrsConjecture.Certs.Potential07.Common.Bridge55Sound
import DrsConjecture.Certs.Potential07.Common.Bridge56Sound
import DrsConjecture.Certs.Potential07.Common.Bridge57Sound
import DrsConjecture.Certs.Potential07.Common.Bridge58Sound
import DrsConjecture.Certs.Potential07.Common.Bridge59Sound
import DrsConjecture.Certs.Potential07.Common.Bridge60Sound
import DrsConjecture.Certs.Potential07.Common.Bridge61Sound
import DrsConjecture.Certs.Potential07.Common.Bridge62Sound
import DrsConjecture.Certs.Potential07.Common.Bridge63Sound

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem potential07_common_bridge
    (C : CanonicalDrs H) (hr : C.r = 373/204)
    (hlo : 7/5 ≤ C.lam) (hhi : C.lam ≤ 81/50)
    {k : ℕ} (hk : 44 ≤ k) (hkK : k < 63) : U_over C (k+1) ≤ U_over C k := by
  let s : ℝ := (C.lam-7/5)/(11/50)
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hlo) (by norm_num)
  have hs1 : s ≤ 1 := by dsimp [s]; rw [div_le_iff₀ (by norm_num : (0:ℝ)<11/50)]; linarith
  have hlam : C.lam = 7/5+s*(11/50) := by dsimp [s]; field_simp; ring
  interval_cases k
  · have h := potential07_common_bridge45_local (C.shift 44) hr hs0 hs1 hlam
    simp only [U_over_at_shift, Nat.add_zero] at h
    norm_num only [CanonicalDrs.shift, U_over, Nat.add_zero,
      Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
    exact h
  · have h := potential07_common_bridge46_local (C.shift 45) hr hs0 hs1 hlam
    simp only [U_over_at_shift, Nat.add_zero] at h
    norm_num only [CanonicalDrs.shift, U_over, Nat.add_zero,
      Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
    exact h
  · have h := potential07_common_bridge47_local (C.shift 46) hr hs0 hs1 hlam
    simp only [U_over_at_shift, Nat.add_zero] at h
    norm_num only [CanonicalDrs.shift, U_over, Nat.add_zero,
      Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
    exact h
  · have h := potential07_common_bridge48_local (C.shift 47) hr hs0 hs1 hlam
    simp only [U_over_at_shift, Nat.add_zero] at h
    norm_num only [CanonicalDrs.shift, U_over, Nat.add_zero,
      Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
    exact h
  · have h := potential07_common_bridge49_local (C.shift 48) hr hs0 hs1 hlam
    simp only [U_over_at_shift, Nat.add_zero] at h
    norm_num only [CanonicalDrs.shift, U_over, Nat.add_zero,
      Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
    exact h
  · have h := potential07_common_bridge50_local (C.shift 49) hr hs0 hs1 hlam
    simp only [U_over_at_shift, Nat.add_zero] at h
    norm_num only [CanonicalDrs.shift, U_over, Nat.add_zero,
      Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
    exact h
  · have h := potential07_common_bridge51_local (C.shift 50) hr hs0 hs1 hlam
    simp only [U_over_at_shift, Nat.add_zero] at h
    norm_num only [CanonicalDrs.shift, U_over, Nat.add_zero,
      Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
    exact h
  · have h := potential07_common_bridge52_local (C.shift 51) hr hs0 hs1 hlam
    simp only [U_over_at_shift, Nat.add_zero] at h
    norm_num only [CanonicalDrs.shift, U_over, Nat.add_zero,
      Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
    exact h
  · have h := potential07_common_bridge53_local (C.shift 52) hr hs0 hs1 hlam
    simp only [U_over_at_shift, Nat.add_zero] at h
    norm_num only [CanonicalDrs.shift, U_over, Nat.add_zero,
      Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
    exact h
  · have h := potential07_common_bridge54_local (C.shift 53) hr hs0 hs1 hlam
    simp only [U_over_at_shift, Nat.add_zero] at h
    norm_num only [CanonicalDrs.shift, U_over, Nat.add_zero,
      Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
    exact h
  · have h := potential07_common_bridge55_local (C.shift 54) hr hs0 hs1 hlam
    simp only [U_over_at_shift, Nat.add_zero] at h
    norm_num only [CanonicalDrs.shift, U_over, Nat.add_zero,
      Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
    exact h
  · have h := potential07_common_bridge56_local (C.shift 55) hr hs0 hs1 hlam
    simp only [U_over_at_shift, Nat.add_zero] at h
    norm_num only [CanonicalDrs.shift, U_over, Nat.add_zero,
      Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
    exact h
  · have h := potential07_common_bridge57_local (C.shift 56) hr hs0 hs1 hlam
    simp only [U_over_at_shift, Nat.add_zero] at h
    norm_num only [CanonicalDrs.shift, U_over, Nat.add_zero,
      Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
    exact h
  · have h := potential07_common_bridge58_local (C.shift 57) hr hs0 hs1 hlam
    simp only [U_over_at_shift, Nat.add_zero] at h
    norm_num only [CanonicalDrs.shift, U_over, Nat.add_zero,
      Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
    exact h
  · have h := potential07_common_bridge59_local (C.shift 58) hr hs0 hs1 hlam
    simp only [U_over_at_shift, Nat.add_zero] at h
    norm_num only [CanonicalDrs.shift, U_over, Nat.add_zero,
      Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
    exact h
  · have h := potential07_common_bridge60_local (C.shift 59) hr hs0 hs1 hlam
    simp only [U_over_at_shift, Nat.add_zero] at h
    norm_num only [CanonicalDrs.shift, U_over, Nat.add_zero,
      Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
    exact h
  · have h := potential07_common_bridge61_local (C.shift 60) hr hs0 hs1 hlam
    simp only [U_over_at_shift, Nat.add_zero] at h
    norm_num only [CanonicalDrs.shift, U_over, Nat.add_zero,
      Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
    exact h
  · have h := potential07_common_bridge62_local (C.shift 61) hr hs0 hs1 hlam
    simp only [U_over_at_shift, Nat.add_zero] at h
    norm_num only [CanonicalDrs.shift, U_over, Nat.add_zero,
      Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
    exact h
  · have h := potential07_common_bridge63_local (C.shift 62) hr hs0 hs1 hlam
    simp only [U_over_at_shift, Nat.add_zero] at h
    norm_num only [CanonicalDrs.shift, U_over, Nat.add_zero,
      Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
    exact h

theorem potential07_common_descent
    (C : CanonicalDrs H) (hr : C.r = 373/204)
    (hlo : 7/5 ≤ C.lam) (hhi : C.lam ≤ 81/50)
    {k : ℕ} (hk : 63 ≤ k) : U_over C (k+1) ≤ U_over C k := by
  let s : ℝ := (C.lam-7/5)/(11/50)
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hlo) (by norm_num)
  have hs1 : s ≤ 1 := by dsimp [s]; rw [div_le_iff₀ (by norm_num : (0:ℝ)<11/50)]; linarith
  have hlam : C.lam = 7/5+s*(11/50) := by dsimp [s]; field_simp; ring
  apply U_over_step_of_local C 63 ?_ hk
  intro offset t ht
  have h := potential07_common_descent_local (C.shift offset) hr ht hs0 hs1 hlam
  have heq : (65:ℝ)+t=(64+t)+1 := by ring
  simpa only [Nat.cast_ofNat, show (63:ℝ)+2=65 by norm_num,
    show (63:ℝ)+1=64 by norm_num, heq, zero_mul, add_zero] using h

theorem potential07_common_terminal
    (C : CanonicalDrs H) (hr : C.r = 373/204)
    (hlo : 7/5 ≤ C.lam) (hhi : C.lam ≤ 81/50)
    (k : ℕ) : 4*(1+(k:ℝ)*C.lam)*(C.f (C.y k)+C.g (C.y k)) ≤ U_over C k := by
  let s : ℝ := (C.lam-7/5)/(11/50)
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hlo) (by norm_num)
  have hs1 : s ≤ 1 := by dsimp [s]; rw [div_le_iff₀ (by norm_num : (0:ℝ)<11/50)]; linarith
  have hlam : C.lam = 7/5+s*(11/50) := by dsimp [s]; field_simp; ring
  apply U_over_terminal_of_local C ?_ k
  intro offset t ht
  have h := potential07_common_terminal_local (C.shift offset) hr ht hs0 hs1 hlam
  have heq : (1+t:ℝ)-1=t := by ring
  simpa only [heq, zero_mul, add_zero] using h

end DrsConjecture
