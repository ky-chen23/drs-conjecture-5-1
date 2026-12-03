import DrsConjecture.StarEnergy
import DrsConjecture.StarInterpolation

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pure induction from a star startup at the first index crossing 3/λ. -/
theorem canonical_star_tail_of_startup (C : CanonicalDrs H) (hr : C.r = 64 / 35)
    (hhi : C.lam ≤ 1 / 3) (n : ℕ) (hn9 : 9 ≤ n)
    (hnlam : 3 ≤ (n:ℝ)*C.lam) (hprev : ((n-1:ℕ):ℝ)*C.lam < 3)
    (hstart : W_pot C (n-1) ≤ ‖C.w 0‖^2) (N : ℕ)
    (hN : 3 ≤ ((N:ℝ)+1)*C.lam) :
    4*(1+(N:ℝ)*C.lam)*(C.f (C.y N)+C.g (C.y N)) ≤ ‖C.w 0‖^2 := by
  have hnreal : ((n-1 : ℕ) : ℝ)+1 = (n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
  have hstep : ∀ k ≥ n-1, W_pot C (k+1) ≤ W_pot C k := by
    intro k hk
    apply shifted_tail_descent_small_at_startup C hr hhi
    have hkR : ((n-1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [C.hlam]
  have hterm : 1 ≤ ((n-1 : ℕ) : ℝ)*C.lam := by nlinarith
  have hmN : n-1 ≤ N := by
    by_contra h
    have hnat : N+1 ≤ n-1 := by omega
    have hcast : (N : ℝ)+1 ≤ ((n-1 : ℕ) : ℝ) := by exact_mod_cast hnat
    nlinarith [C.hlam]
  exact tail_induction_W C (Or.inr hr) hstart hstep hterm hmN

end DrsConjecture

namespace DrsConjecture.SmallStarAnalytic
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Band
variable {k : ℕ} (B : Band k)

private theorem residual_sum (a d : H) (h z : Fin k → H) :
    (∑ i : Fin k, localResidual (i:ℝ) (B.m i) B.l B.C (B.b i) a (h i) d (z i) (B.suffix z i)) =
      B.energy a h z - (((k:ℝ)-1)/rho)*‖a‖^2 +
      (k:ℝ)*(2+(k:ℝ)*B.l)*‖d‖^2 := by
  have hcancel : (∑ i, inner ℝ d (B.suffix z i)) = ∑ i : Fin k, ((i:ℝ)+1)*inner ℝ d (z i) := by
    rw [← inner_sum, B.sum_suffix, inner_sum]
    simp only [real_inner_smul_right]
  have hd : (∑ i, (2*B.l*B.m i-B.l+2)*‖d‖^2) = (k:ℝ)*(2+(k:ℝ)*B.l)*‖d‖^2 := by
    rw [← Finset.sum_mul]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B.sum_mass]
    ring
  unfold localResidual energy
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, inner_sum, hd,
    hcancel, sub_self, mul_zero, add_zero]
  ring

/-- The positive star residual at the first horizon crossing 3. -/
theorem startup (O : CanonicalDrs H) (hl : O.lam=B.l) (hr : O.r=rho) :
    W_pot O k ≤ ‖O.w 0‖^2 := by
  let a := O.a k
  let d := O.d k
  let h : Fin k → H := fun i => O.a i-a
  let z : Fin k → H := fun i => O.d i-d
  have hZ (i : Fin k) : B.suffix z i = ∑ j ∈ Finset.Ico i.val k, (O.d j-d) := by
    unfold suffix coeffSum
    simp only [suffixEntry, Fin.le_def, ite_smul, one_smul, zero_smul]
    exact fin_sum_from i (fun j => O.d j-d)
  have localBound (i : Fin k) := B.local_lower O hl hr i
  dsimp only at localBound
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) fun i _ => localBound i
  change (∑ i : Fin k, B.l*(2*(O.f (O.x k)+O.g (O.y k)) +
    localResidual (i:ℝ) (B.m i) B.l B.C (B.b i) a (h i) d (z i)
      (∑ j ∈ Finset.Ico i.val k, (O.d j-d)))) ≤ _ at hs
  simp_rw [← hZ, ← Finset.mul_sum, Finset.sum_add_distrib, B.residual_sum] at hs
  have htel : (∑ i : Fin k, (‖O.w i‖^2-‖O.w (i.val+1)‖^2)) = ‖O.w 0‖^2-‖O.w k‖^2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ‖O.w i‖^2-‖O.w (i+1)‖^2)]
    have he := Finset.sum_range_sub (fun i => ‖O.w i‖^2) k
    rw [← neg_sub (‖O.w k‖^2), ← he, ← Finset.sum_neg_distrib]
    simp only [neg_sub]
  rw [htel] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hwi : O.x k+O.a k=O.w k := by rw [O.hx_def]; abel
  unfold W_pot E_pot
  rw [hwi, hl, hr]
  dsimp only [a, d] at hs
  have hn := mul_nonneg B.hl.le (B.energy_nonneg (O.a k) h z)
  unfold rho at hs ⊢
  linarith only [hs, hn]

end Band

theorem startup (O : CanonicalDrs H) (hr : O.r=64/35) (hl : O.lam ≤ 1/3) :
    W_pot O (⌈3/O.lam⌉₊-1) ≤ ‖O.w 0‖^2 := by
  let n := ⌈3/O.lam⌉₊
  have ⟨hn, hs, hp⟩ := crossing O.hlam hl
  change 9 ≤ n at hn
  change 3 ≤ (n:ℝ)*O.lam at hs
  change ((n-1:ℕ):ℝ)*O.lam < 3 at hp
  have he : ((n-1:ℕ):ℝ)+1 = (n:ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1≤n)
  let B : Band (n-1) := ⟨O.lam, by omega, O.hlam, hl, he ▸ hs, hp.le⟩
  exact B.startup O rfl hr

theorem tail_bound (O : CanonicalDrs H) (hr : O.r ≤ 2*Real.sqrt 2-1) (hl : O.lam ≤ 1/3)
    (K : ℕ) (hK : 3 ≤ ((K:ℝ)+1)*O.lam) :
    4*(1+(K:ℝ)*O.lam)*(O.f (O.y K)+O.g (O.y K)) ≤ ‖O.w 0‖^2 := by
  let C := O.widenSmooth (hr.trans r_star_lt_64_35.le)
  have ⟨hn, hs, hp⟩ := crossing C.hlam hl
  exact canonical_star_tail_of_startup C rfl hl _ hn hs hp (startup C rfl hl) K hK

end
end DrsConjecture.SmallStarAnalytic
