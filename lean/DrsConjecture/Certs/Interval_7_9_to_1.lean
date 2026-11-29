import DrsConjecture.Potential04Sound
import DrsConjecture.PotentialRedistributedInterval
import DrsConjecture.Certs.Interval_7_9_to_1_Finite

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem potential04_cell0_tail (C : CanonicalDrs H) (hr : C.r = 373/204)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlam : C.lam = (7/9) + s*(1/9))
    {N : ℕ} (hN : 9 ≤ N) :
    4*(1+(N:ℝ)*C.lam)*(C.f (C.y N)+C.g (C.y N)) ≤ ‖C.w 0‖^2 := by
  let U := U_redistributed C (-9/32) (53/64)
  let δ : ℕ → ℝ := fun k => if k = 9 then 0 else 0
  have hstart : U 9 + δ 9 * ‖C.a 9‖^2 ≤ ‖C.w 0‖^2 := by
    simpa only [U, δ, U_redistributed, Nat.cast_ofNat, show (9:ℝ)+1=10 by norm_num, if_pos rfl]
      using potential04_cell0_startup_local C hr hs0 hs1 hlam
  have hstep (k : ℕ) (hk : 9 ≤ k) : U (k+1) ≤ U k := by
    apply U_redistributed_step_of_local C (-9/32) (53/64) 9 ?_ hk
    intro offset t ht
    simpa only [Nat.cast_ofNat, show (9:ℝ)+1=10 by norm_num, zero_mul, add_zero]
      using potential04_cell0_descent_local (C.shift offset) hr ht hs0 hs1 hlam
  have hterm (k : ℕ) (hk : 9 ≤ k) :
      4*(1+(k:ℝ)*C.lam)*(C.f (C.y k)+C.g (C.y k)) ≤ U k := by
    apply U_redistributed_terminal_of_local C (-9/32) (53/64) 9 ?_ hk
    intro offset t ht
    simpa only [Nat.cast_ofNat, show (9:ℝ)+1=10 by norm_num, zero_mul, add_zero]
      using potential04_cell0_terminal_local (C.shift offset) hr ht hs0 hs1 hlam
  apply canonical_potential_chain_induction C U δ (m := 9) (K := 9)
    (by omega) hstart ?_ ?_ ?_ hstep hterm hN
  · intro k hk hkK
    omega
  · intro k _ _
    dsimp only [δ]
    split_ifs <;> norm_num
  · norm_num [δ]

theorem potential04_cell1_tail (C : CanonicalDrs H) (hr : C.r = 373/204)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlam : C.lam = (8/9) + s*(1/9))
    {N : ℕ} (hN : 9 ≤ N) :
    4*(1+(N:ℝ)*C.lam)*(C.f (C.y N)+C.g (C.y N)) ≤ ‖C.w 0‖^2 := by
  let U := U_redistributed C (-17/64) (47/64)
  let δ : ℕ → ℝ := fun k => if k = 9 then (1/16) else 0
  have hstart : U 9 + δ 9 * ‖C.a 9‖^2 ≤ ‖C.w 0‖^2 := by
    simpa only [U, δ, U_redistributed, Nat.cast_ofNat, show (9:ℝ)+1=10 by norm_num, if_pos rfl]
      using potential04_cell1_startup_local C hr hs0 hs1 hlam
  have hstep (k : ℕ) (hk : 10 ≤ k) : U (k+1) ≤ U k := by
    apply U_redistributed_step_of_local C (-17/64) (47/64) 10 ?_ hk
    intro offset t ht
    simpa only [Nat.cast_ofNat, show (10:ℝ)+1=11 by norm_num, zero_mul, add_zero]
      using potential04_cell1_descent_local (C.shift offset) hr ht hs0 hs1 hlam
  have hterm (k : ℕ) (hk : 9 ≤ k) :
      4*(1+(k:ℝ)*C.lam)*(C.f (C.y k)+C.g (C.y k)) ≤ U k := by
    apply U_redistributed_terminal_of_local C (-17/64) (47/64) 9 ?_ hk
    intro offset t ht
    simpa only [Nat.cast_ofNat, show (9:ℝ)+1=10 by norm_num, zero_mul, add_zero]
      using potential04_cell1_terminal_local (C.shift offset) hr ht hs0 hs1 hlam
  apply canonical_potential_chain_induction C U δ (m := 9) (K := 10)
    (by omega) hstart ?_ ?_ ?_ hstep hterm hN
  · intro k hk hkK
    have heq : k = 9 := by omega
    subst k
    have h := potential04_cell1_bridge10_local (C.shift 9) hr hs0 hs1 hlam
    simp only [U_redistributed_at_shift, Nat.add_zero] at h
    norm_num only [CanonicalDrs.shift, U, δ, U_redistributed,
      Nat.add_zero, Nat.reduceAdd, Nat.cast_ofNat, ite_true, ite_false, zero_mul, add_zero] at h ⊢
    exact h
  · intro k _ _
    dsimp only [δ]
    split_ifs <;> norm_num
  · norm_num [δ]

theorem canonical_bound_interval_7_9_to_1 (C : CanonicalDrs H)
    (hr : C.r ≤ 2 * Real.sqrt 2 - 1) (hlo : 7/9 ≤ C.lam) (hhi : C.lam ≤ 1) (N : ℕ) :
    4*(1+(N:ℝ)*C.lam)*(C.f (C.y N)+C.g (C.y N)) ≤ ‖C.w 0‖^2 := by
  by_cases hN : N ≤ 8
  · exact canonical_bound_interval_7_9_to_1_finite C hr hlo hhi N hN
  have hr_cap : C.r ≤ 373/204 := le_trans hr (le_of_lt r_star_lt_373_204)
  let C' := C.widenSmooth hr_cap
  have hr' : C'.r = 373/204 := rfl
  by_cases hmid : C.lam ≤ 8/9
  · let s : ℝ := 9*(C.lam-7/9)
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hs1 : s ≤ 1 := by dsimp [s]; linarith
    have hlam : C'.lam = 7/9+s*(1/9) := by change C.lam = _; dsimp [s]; ring
    exact potential04_cell0_tail C' hr' hs0 hs1 hlam (by omega)
  · let s : ℝ := 9*(C.lam-8/9)
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hs1 : s ≤ 1 := by dsimp [s]; linarith
    have hlam : C'.lam = 8/9+s*(1/9) := by change C.lam = _; dsimp [s]; ring
    exact potential04_cell1_tail C' hr' hs0 hs1 hlam (by omega)

theorem drs_bound_interval_7_9_to_1 (O : DrsOrbit H)
    (hr : O.γ*O.L ≤ 2*Real.sqrt 2-1) (hlo : 7/9 ≤ O.lam) (hhi : O.lam ≤ 1) (N : ℕ) :
    O.f (O.y N)+O.g (O.y N)-(O.f O.s+O.g O.s) ≤
      ‖O.w 0-O.wStar‖^2/(4*O.γ*(1+(N:ℝ)*O.lam)) := by
  exact O.bound_of_canonical N (canonical_bound_interval_7_9_to_1 O.toCanonical hr hlo hhi N)

end DrsConjecture
