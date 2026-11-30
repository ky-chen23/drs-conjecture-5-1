import DrsConjecture.Certs.Potential08.Cell3.StartupSound
import DrsConjecture.Certs.Potential08.Cell3.Bridge10Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge11Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge12Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge13Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge14Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge15Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge16Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge17Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge18Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge19Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge20Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge21Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge22Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge23Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge24Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge25Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge26Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge27Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge28Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge29Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge30Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge31Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge32Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge33Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge34Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge35Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge36Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge37Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge38Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge39Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge40Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge41Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge42Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge43Sound
import DrsConjecture.Certs.Potential08.Cell3.Bridge44Sound
import DrsConjecture.Potential07CommonChain
import DrsConjecture.PotentialInterval
import Mathlib.Tactic.IntervalCases

namespace DrsConjecture

noncomputable def potential08_cell3_delta : ℕ → ℝ
  | 9 => (37/8)
  | 10 => (67/16)
  | 11 => (61/16)
  | 12 => (7/2)
  | 13 => (13/4)
  | 14 => 3
  | 15 => (45/16)
  | 16 => (21/8)
  | 17 => (39/16)
  | 18 => (9/4)
  | 19 => (33/16)
  | 20 => (31/16)
  | 21 => (29/16)
  | 22 => (27/16)
  | 23 => (25/16)
  | 24 => (23/16)
  | 25 => (21/16)
  | 26 => (19/16)
  | 27 => (17/16)
  | 28 => 1
  | 29 => (15/16)
  | 30 => (7/8)
  | 31 => (13/16)
  | 32 => (3/4)
  | 33 => (11/16)
  | 34 => (5/8)
  | 35 => (9/16)
  | 36 => (1/2)
  | 37 => (7/16)
  | 38 => (3/8)
  | 39 => (5/16)
  | 40 => (1/4)
  | 41 => (3/16)
  | 42 => (1/8)
  | 43 => (1/16)
  | _ => 0

theorem potential08_cell3_tail {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r = 373/204) (hlo : (39/25) ≤ C.lam) (hhi : C.lam ≤ (81/50))
    {N : ℕ} (hN : 9 ≤ N) :
    4*(1+(N:ℝ)*C.lam)*(C.f (C.y N)+C.g (C.y N)) ≤ ‖C.w 0‖^2 := by
  let s : ℝ := (C.lam-(39/25))/(3/50)
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hlo) (by norm_num : (0:ℝ) ≤ (3/50))
  have hs1 : s ≤ 1 := by dsimp [s]; rw [div_le_iff₀ (by norm_num : (0:ℝ)<(3/50))]; linarith
  have hlam : C.lam = (39/25)+s*(3/50) := by dsimp [s]; field_simp; ring
  have hlo_all : (7:ℝ)/5 ≤ C.lam := by linarith
  have hhi_all : C.lam ≤ (81:ℝ)/50 := by linarith
  have hstart : U_over C 9 + potential08_cell3_delta 9 * ‖C.a 9‖^2 ≤ ‖C.w 0‖^2 := by
    simpa only [U_over, potential08_cell3_delta, Nat.cast_ofNat, show (9:ℝ)+1=10 by norm_num]
      using potential08_cell3_startup_local C hr hs0 hs1 hlam
  have hbridge (k : ℕ) (hk : 9 ≤ k) (hkK : k < 63) :
      U_over C (k+1)+potential08_cell3_delta (k+1)*‖C.a (k+1)‖^2 ≤
        U_over C k+potential08_cell3_delta k*‖C.a k‖^2 := by
    by_cases hcell : k < 44
    · interval_cases k
      · have h := potential08_cell3_bridge10_local (C.shift 9) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge11_local (C.shift 10) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge12_local (C.shift 11) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge13_local (C.shift 12) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge14_local (C.shift 13) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge15_local (C.shift 14) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge16_local (C.shift 15) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge17_local (C.shift 16) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge18_local (C.shift 17) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge19_local (C.shift 18) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge20_local (C.shift 19) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge21_local (C.shift 20) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge22_local (C.shift 21) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge23_local (C.shift 22) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge24_local (C.shift 23) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge25_local (C.shift 24) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge26_local (C.shift 25) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge27_local (C.shift 26) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge28_local (C.shift 27) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge29_local (C.shift 28) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge30_local (C.shift 29) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge31_local (C.shift 30) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge32_local (C.shift 31) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge33_local (C.shift 32) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge34_local (C.shift 33) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge35_local (C.shift 34) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge36_local (C.shift 35) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge37_local (C.shift 36) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge38_local (C.shift 37) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge39_local (C.shift 38) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge40_local (C.shift 39) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge41_local (C.shift 40) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge42_local (C.shift 41) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge43_local (C.shift 42) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
      · have h := potential08_cell3_bridge44_local (C.shift 43) hr hs0 hs1 hlam
        simp only [U_over_at_shift, Nat.add_zero] at h
        norm_num only [CanonicalDrs.shift, U_over, potential08_cell3_delta,
          Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, zero_mul, add_zero] at h ⊢
        exact h
    · have hk44 : 44 ≤ k := by omega
      have h := potential07_common_bridge C hr hlo_all hhi_all hk44 hkK
      have hd0 : potential08_cell3_delta k = 0 := by unfold potential08_cell3_delta; split <;> first | rfl | omega
      have hd1 : potential08_cell3_delta (k+1) = 0 := by unfold potential08_cell3_delta; split <;> first | rfl | omega
      simpa only [hd0, hd1, zero_mul, add_zero] using h
  apply canonical_potential_chain_induction C (U_over C) potential08_cell3_delta
    (m := 9) (K := 63) (by omega) hstart hbridge ?_ ?_
    (fun k hk => potential07_common_descent C hr hlo_all hhi_all hk)
    (fun k _ => potential07_common_terminal C hr hlo_all hhi_all k) hN
  · intro k _ _; unfold potential08_cell3_delta; split <;> norm_num
  · norm_num [potential08_cell3_delta]

end DrsConjecture
