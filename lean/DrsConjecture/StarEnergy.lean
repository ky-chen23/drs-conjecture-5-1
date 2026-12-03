import DrsConjecture.StarRows

namespace DrsConjecture.SmallStarAnalytic
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Band
variable {k : ℕ} (B : Band k)

def suffix (_B : Band k) (z : Fin k → H) (i : Fin k) := coeffSum (suffixEntry i) z

def energy (a : H) (h z : Fin k → H) :=
  (∑ i, ((2*B.C/B.m i)*‖h i‖^2 +
     2*inner ℝ (h i) ((1/rho) • a + (1/B.m i) • B.suffix z i) +
     (2-B.l+B.b i)*‖z i‖^2-B.l*B.b i*inner ℝ (z i) (B.suffix z i))) +
  ((2*(k:ℝ)-1)/rho)*‖a‖^2 + 2*inner ℝ a (∑ i, z i)

theorem sum_suffix (z : Fin k → H) : (∑ i, B.suffix z i) = ∑ j : Fin k, ((j:ℝ)+1) • z j := by
  unfold suffix coeffSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_smul]
  congr 1
  have h := fin_sum_through j (fun _ => (1:ℝ))
  simpa [suffixEntry] using h

theorem sum_mass : (∑ i : Fin k, B.m i) = (k:ℝ)*(k+1)/2 := by
  unfold m
  rw [Fin.sum_univ_eq_sum_range (fun i => (k:ℝ)-(i:ℝ)), Finset.sum_sub_distrib]
  have h (n : ℕ) : (∑ i ∈ Finset.range n, (i:ℝ)) = (n:ℝ)*(n-1)/2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [h]
  simp
  ring

theorem schur_le_energy (a : H) (h z : Fin k → H) :
    gramQuadF (schur B.l B.C B.A B.m B.b B.p') z ≤ B.energy a h z := by
  let Z := B.suffix z
  let t (i : Fin k) := (1/rho) • a + (1/B.m i) • Z i
  let g (i : Fin k) := (2*B.C/B.m i)*‖h i‖^2 + 2*inner ℝ (h i) (t i)
  let pz := coeffSum B.p' z
  have hlocal (i : Fin k) :
      0 ≤ g i + (B.m i/(2*B.C*rho^2))*‖a‖^2 + (1/(B.C*rho))*inner ℝ a (Z i)
        + (1/(2*B.C*B.m i))*‖Z i‖^2 := by
    have hp : 0 < 2*B.C/B.m i := div_pos (mul_pos (by norm_num) B.C_pos) (B.mpos i)
    have hs := complete_square hp (h i) (t i)
    have hn := div_nonneg (sq_nonneg ‖(2*B.C/B.m i) • h i+t i‖) hp.le
    rw [← hs] at hn
    convert hn using 1
    unfold g t
    simp only [← real_inner_self_eq_norm_sq, inner_add_right, inner_add_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_comm]
    field_simp [B.C_pos.ne', (B.mpos i).ne', show rho ≠ 0 by norm_num [rho]]
    ring
  have hpz : 2*inner ℝ a pz =
      2*inner ℝ a (∑ i, z i) - (1/(B.C*rho))*inner ℝ a (∑ i, Z i) := by
    rw [show (∑ i, Z i) = _ from B.sum_suffix z]
    unfold pz coeffSum
    simp only [inner_sum, real_inner_smul_right, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [B.p_eq]
    ring
  have ha := complete_square B.A_pos a pz
  have hterminal := div_nonneg (sq_nonneg ‖B.A • a+pz‖) B.A_pos.le
  rw [← ha] at hterminal
  have hsum := Finset.sum_nonneg (s := Finset.univ) fun i _ => hlocal i
  have hmass : (∑ i, B.m i/(2*B.C*rho^2)*‖a‖^2) =
      ((2*(k:ℝ)-1)/rho-B.A)*‖a‖^2 := by
    rw [← Finset.sum_mul, ← Finset.sum_div, B.sum_mass, B.A_eq]
    ring
  simp only [Finset.sum_add_distrib, hmass, ← Finset.mul_sum, ← inner_sum] at hsum
  unfold energy
  change _ ≤ (∑ i, (g i + (2-B.l+B.b i)*‖z i‖^2 - B.l*B.b i*inner ℝ (z i) (Z i))) +
    ((2*(k:ℝ)-1)/rho)*‖a‖^2+2*inner ℝ a (∑ i, z i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [schur_gram]
  change (∑ i, (2-B.l+B.b i)*‖z i‖^2) - B.l*(∑ i, B.b i*inner ℝ (z i) (Z i)) -
    (∑ i, 1/(2*B.C*B.m i)*‖Z i‖^2) - (1/B.A)*‖pz‖^2 ≤ _
  rw [one_div B.A]
  rw [div_eq_mul_inv (‖pz‖^2)] at hterminal
  linarith only [hsum, hterminal, hpz]

theorem energy_nonneg (a : H) (h z : Fin k → H) : 0 ≤ B.energy a h z :=
  (B.schur_nonneg z).trans (B.schur_le_energy a h z)

/-- Strictness of both pivots and of every weighted row gives positive
definiteness of the complete star residual in the reduced coordinates. -/
theorem energy_pos (a : H) (h z : Fin k → H) (hne : a ≠ 0 ∨ h ≠ 0 ∨ z ≠ 0) :
    0 < B.energy a h z := by
  classical
  by_cases hz : z = 0
  · subst z
    have hz' (i : Fin k) : B.suffix (0 : Fin k → H) i = 0 := by simp [suffix, coeffSum]
    simp only [energy, hz', Pi.zero_apply, smul_zero, add_zero, norm_zero,
      inner_zero_right, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero,
      Finset.sum_const_zero]
    by_cases ha : a=0
    · subst a
      have hh : h ≠ 0 := by simpa using hne
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hh
      simp only [smul_zero, inner_zero_right, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      apply Finset.sum_pos'
      · intro j _
        exact mul_nonneg (div_nonneg (by have := B.C_pos; positivity) (B.mpos j).le) (sq_nonneg _)
      · exact ⟨i, Finset.mem_univ _, mul_pos (div_pos (by have := B.C_pos; positivity) (B.mpos i))
          (sq_pos_of_pos (norm_pos_iff.mpr hi))⟩
    · have hr (i : Fin k) : 0 ≤ (2*B.C/B.m i)*‖h i‖^2 + 2*inner ℝ (h i) ((1/rho) • a)
          + B.m i/(2*B.C*rho^2)*‖a‖^2 := by
        have hp : 0 < 2*B.C/B.m i := div_pos (mul_pos (by norm_num) B.C_pos) (B.mpos i)
        have he := complete_square hp (h i) ((1/rho) • a)
        have hn := div_nonneg (sq_nonneg ‖(2*B.C/B.m i) • h i + (1/rho) • a‖) hp.le
        rw [← he] at hn
        convert hn using 1
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        field_simp [B.C_pos.ne', (B.mpos i).ne', show rho ≠ 0 by norm_num [rho]]
      have hs := Finset.sum_nonneg (s := Finset.univ) fun i _ => hr i
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, B.sum_mass] at hs
      have hp := mul_pos B.A_pos (sq_pos_of_pos (norm_pos_iff.mpr ha))
      rw [B.A_eq] at hp
      rw [show (k:ℝ)*(k+1)/2/(2*B.C*rho^2) = (k:ℝ)*(k+1)/(4*B.C*rho^2) by ring] at hs
      linarith only [hs, hp]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    let M := schur B.l B.C B.A B.m B.b B.p'
    have hrow (j : Fin k) : 0 < ∑ r, M j r*B.v r := by
      have h' := B.parameters.1 (B.w j) (B.wrange j).1 (B.wrange j).2
      rw [← B.row_identity] at h'
      exact pos_of_mul_pos_right h' (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) B.V_pos)
        B.U_pos) B.delta_pos) B.pivot_pos).le
    apply lt_of_lt_of_le _ (B.schur_le_energy a h z)
    apply lt_of_lt_of_le _ (weighted_rows_le_gramQuadF M B.v (schur_symm _ _ _ _ _ _)
      (fun j r hjr => (B.off_neg j r hjr).le) B.vpos z)
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (hrow j).le (div_nonneg (sq_nonneg _) (B.vpos j).le)
    · exact ⟨i, Finset.mem_univ _, mul_pos (hrow i) (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hi)) (B.vpos i))⟩

end Band
end
end DrsConjecture.SmallStarAnalytic
