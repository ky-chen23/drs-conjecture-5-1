import DrsConjecture.Certs.Potential08.Cell2.StartupSound
import DrsConjecture.Certs.Potential08.Cell2.Bridge10Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge11Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge12Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge13Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge14Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge15Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge16Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge17Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge18Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge19Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge20Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge21Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge22Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge23Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge24Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge25Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge26Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge27Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge28Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge29Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge30Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge31Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge32Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge33Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge34Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge35Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge36Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge37Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge38Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge39Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge40Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge41Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge42Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge43Sound
import DrsConjecture.Certs.Potential08.Cell2.Bridge44Sound
import DrsConjecture.Potential07CommonChain
import DrsConjecture.PotentialInterval
import Mathlib.Tactic.IntervalCases

namespace DrsConjecture

noncomputable def potential08_cell2_delta : ℕ → ℝ
  | 9 => (13/16)
  | 10 => (5/8)
  | 11 => (7/16)
  | 12 => (5/16)
  | 13 => (3/16)
  | 14 => (1/8)
  | 15 => (1/16)
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => 0
  | 25 => 0
  | 26 => 0
  | 27 => 0
  | 28 => 0
  | 29 => 0
  | 30 => 0
  | 31 => 0
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | 39 => 0
  | 40 => 0
  | 41 => 0
  | 42 => 0
  | 43 => 0
  | _ => 0

theorem potential08_cell2_tail {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r = 373/204) (hlo : (3/2) ≤ C.lam) (hhi : C.lam ≤ (39/25))
    {N : ℕ} (hN : 9 ≤ N) :
    4*(1+(N:ℝ)*C.lam)*(C.f (C.y N)+C.g (C.y N)) ≤ ‖C.w 0‖^2 := by
  let s : ℝ := (C.lam-(3/2))/(3/50)
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hlo) (by norm_num : (0:ℝ) ≤ (3/50))
  have hs1 : s ≤ 1 := by dsimp [s]; rw [div_le_iff₀ (by norm_num : (0:ℝ)<(3/50))]; linarith
  have hlam : C.lam = (3/2)+s*(3/50) := by dsimp [s]; field_simp; ring
  have hlo_all : (7:ℝ)/5 ≤ C.lam := by linarith
  have hhi_all : C.lam ≤ (81:ℝ)/50 := by linarith
  have hstart : U_over C 9 + potential08_cell2_delta 9 * ‖C.a 9‖^2 ≤ ‖C.w 0‖^2 := by
    simpa only [U_over, potential08_cell2_delta, Nat.cast_ofNat, show (9:ℝ)+1=10 by norm_num]
      using potential08_cell2_startup_local C hr hs0 hs1 hlam
  have hbridge (k : ℕ) (hk : 9 ≤ k) (hkK : k < 63) :
      U_over C (k+1)+potential08_cell2_delta (k+1)*‖C.a (k+1)‖^2 ≤
        U_over C k+potential08_cell2_delta k*‖C.a k‖^2 := by
    by_cases hcell : k < 44
    · interval_cases k
      · have h := potential08_cell2_bridge10_local (C.shift 9) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge11_local (C.shift 10) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge12_local (C.shift 11) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge13_local (C.shift 12) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge14_local (C.shift 13) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge15_local (C.shift 14) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge16_local (C.shift 15) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge17_local (C.shift 16) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge18_local (C.shift 17) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge19_local (C.shift 18) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge20_local (C.shift 19) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge21_local (C.shift 20) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge22_local (C.shift 21) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge23_local (C.shift 22) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge24_local (C.shift 23) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge25_local (C.shift 24) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge26_local (C.shift 25) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge27_local (C.shift 26) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge28_local (C.shift 27) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge29_local (C.shift 28) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge30_local (C.shift 29) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge31_local (C.shift 30) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge32_local (C.shift 31) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge33_local (C.shift 32) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge34_local (C.shift 33) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge35_local (C.shift 34) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge36_local (C.shift 35) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge37_local (C.shift 36) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge38_local (C.shift 37) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge39_local (C.shift 38) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge40_local (C.shift 39) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge41_local (C.shift 40) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge42_local (C.shift 41) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge43_local (C.shift 42) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell2_bridge44_local (C.shift 43) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell2_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
    · have hk44 : 44 ≤ k := by omega
      have h := potential07_common_bridge C hr hlo_all hhi_all hk44 hkK
      have hd0 : potential08_cell2_delta k = 0 := by unfold potential08_cell2_delta; split <;> first | rfl | omega
      have hd1 : potential08_cell2_delta (k+1) = 0 := by unfold potential08_cell2_delta; split <;> first | rfl | omega
      simpa only [hd0, hd1, zero_mul, add_zero] using h
  apply canonical_potential_chain_induction C (U_over C) potential08_cell2_delta
    (m := 9) (K := 63) (by omega) hstart hbridge ?_ ?_
    (fun k hk => potential07_common_descent C hr hlo_all hhi_all hk)
    (fun k _ => potential07_common_terminal C hr hlo_all hhi_all k) hN
  · intro k _ _; unfold potential08_cell2_delta; split <;> norm_num
  · norm_num [potential08_cell2_delta]

end DrsConjecture
