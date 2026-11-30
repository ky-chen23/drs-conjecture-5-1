import DrsConjecture.SmallRelaxationSummation

open scoped RealInnerProductSpace

namespace DrsConjecture

noncomputable def smallP (l r θ : ℝ) (j : ℕ) : ℝ :=
  2*(1+(j:ℝ)*l) - (l+2*r/(2-θ))*(((j:ℝ)+1)*l)

noncomputable def smallBeta (l r θ w : ℝ) (j : ℕ) : ℝ :=
  2*((j:ℝ)*l)/r-2+(2-θ)*l/(2*r)+(1+1/r)*w

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The actual discrete quadratic budget before Cauchy--Schwarz. -/
theorem small_weighted_energy (C : CanonicalDrs H) (K : ℕ) (θ : ℕ → ℝ)
    (hθ0 : ∀ j ≤ K, 0 ≤ θ j) (hθ2 : ∀ j < K, θ j < 2)
    (hdec : ∀ j < K, θ (j+1) ≤ θ j) :
    (∑ j ∈ Finset.range K,
      (θ j * (((j:ℝ)+1)*C.lam) * inner ℝ (smallB C j) (smallAnchor C K j)
       + ((j:ℝ)+1)*smallP C.lam C.r (θ j) j*‖smallD C j‖^2
       + ((j:ℝ)+1)*smallBeta C.lam C.r (θ j) (θ j * smallAnchorWeight C.lam K j) j*
           ‖smallB C j‖^2)) ≤ E_pot C 0 - E_pot C K := by
  let B (j : ℕ) := ‖smallB C j‖^2
  let D (j : ℕ) := ‖smallD C j‖^2
  let w (j : ℕ) := θ j * smallAnchorWeight C.lam K j
  let z (j : ℕ) := θ j * (((j:ℝ)+1)*C.lam)
  let β (j : ℕ) := smallBeta C.lam C.r (θ j) 0 j
  let p (j : ℕ) := smallP C.lam C.r (θ j) j
  let rest (j : ℕ) := ((j:ℝ)+1)*p j*D j + ((j:ℝ)+1)*β j*B j
  have per (j : ℕ) (hj : j < K) :
      z j * inner ℝ (smallB C j) (smallAnchor C K j) +
        ((j:ℝ)+1)*p j*D j + ((j:ℝ)+1)*smallBeta C.lam C.r (θ j) (w j) j*B j ≤
      z j * inner ℝ (smallB C j) (C.x j) + rest j := by
    have htime : (j:ℝ) ≤ (K:ℝ) := by exact_mod_cast hj.le
    have hh : 0 ≤ smallAnchorWeight C.lam K j := by
      unfold smallAnchorWeight
      nlinarith [mul_nonneg (sub_nonneg.mpr htime) C.hlam.le, mul_nonneg (Nat.cast_nonneg K) C.hlam.le]
    have hw := mul_nonneg (mul_nonneg (hθ0 j hj.le) hh) (by positivity : (0:ℝ) ≤ (j:ℝ)+1)
    have bound := mul_le_mul_of_nonneg_left (small_B_inner_d C j) hw
    dsimp only [smallAnchor, z, rest, β, w, B, smallBeta]
    rw [inner_sub_right, real_inner_smul_right]
    linarith only [bound]
  have hlocal (j : ℕ) (hj : j < K) :
      θ j*(C.lam*smallJ C j+(((j:ℝ)+1)*C.lam)*smallS C j)+rest j ≤
        E_pot C j-E_pot C (j+1) := by
    have h := small_energy_step_lower C j (hθ2 j hj)
    dsimp only [rest, p, β, B, D, smallP, smallBeta]
    simpa only [mul_zero, add_zero, add_assoc] using h
  calc
    _ ≤ ∑ j ∈ Finset.range K, (z j*inner ℝ (smallB C j) (C.x j)+rest j) :=
      Finset.sum_le_sum fun j hj => per j (Finset.mem_range.mp hj)
    _ ≤ ∑ j ∈ Finset.range K, (θ j*(C.lam*smallJ C j+(((j:ℝ)+1)*C.lam)*smallS C j)+rest j) := by
      simp only [Finset.sum_add_distrib]
      apply add_le_add_left
      exact small_weighted_JS C K θ (hθ0 K le_rfl) hdec
    _ ≤ ∑ j ∈ Finset.range K, (E_pot C j-E_pot C (j+1)) :=
      Finset.sum_le_sum fun j hj => hlocal j (Finset.mem_range.mp hj)
    _ = _ := by
      have h := Finset.sum_range_sub (E_pot C) K
      linarith [show (∑ j ∈ Finset.range K, (E_pot C j-E_pot C (j+1))) =
        -(∑ j ∈ Finset.range K, (E_pot C (j+1)-E_pot C j)) by
          rw [← Finset.sum_neg_distrib]; simp only [neg_sub]]

end DrsConjecture
