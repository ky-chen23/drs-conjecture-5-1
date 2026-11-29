import DrsConjecture.Basic

open scoped RealInnerProductSpace

namespace DrsConjecture

section Canonical

/-- Unit-stepsize (`γ = 1`), zero-minimizer canonical DRS system on `H`. -/
structure CanonicalDrs (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  f : H → ℝ
  grad : H → H
  dom : Set H
  g : H → ℝ
  r : ℝ
  lam : ℝ
  w : ℕ → H
  x : ℕ → H
  y : ℕ → H
  a : ℕ → H
  ξ : ℕ → H
  d : ℕ → H
  hr : 0 < r
  hlam : 0 < lam
  hf : ConvexSmooth f grad r
  hf0 : f 0 = 0
  hgrad0 : grad 0 = 0
  h0dom : (0 : H) ∈ dom
  hg0 : g 0 = 0
  hg0_sub : IsSubgradOn dom g 0 0
  ha_def : ∀ k, a k = grad (x k)
  hx_def : ∀ k, x k = w k - a k
  hy_def : ∀ k, y k = (2 : ℝ) • x k - w k - ξ k
  hd_def : ∀ k, d k = x k - y k
  hy_sub : ∀ k, IsSubgradOn dom g (y k) (ξ k)
  hw_upd : ∀ k, w (k + 1) = w k - lam • d k

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Key algebraic consequence: `d k = a k + ξ k`. -/
theorem CanonicalDrs.d_eq_a_add_xi (C : CanonicalDrs H) (k : ℕ) :
    C.d k = C.a k + C.ξ k := by
  rw [C.hd_def k, C.hy_def k, C.hx_def k, two_smul]
  abel

/-- Nonnegativity of `f` (`f z ≥ (1/(2r)) ‖grad z‖^2 ≥ 0`). -/
theorem CanonicalDrs.f_cocoercive_zero (C : CanonicalDrs H) (z : H) :
    (1 / (2 * C.r)) * ‖C.grad z‖ ^ 2 ≤ C.f z := by
  have h := C.hf.2 z 0
  rw [C.hf0, C.hgrad0] at h
  simpa using h

/-- Nonnegativity of `J(z) = ⟪grad z, z⟫ - f z ≥ (1/(2r)) ‖grad z‖^2`. -/
theorem CanonicalDrs.J_cocoercive (C : CanonicalDrs H) (z : H) :
    (1 / (2 * C.r)) * ‖C.grad z‖ ^ 2 ≤ inner ℝ (C.grad z) z - C.f z := by
  have h := C.hf.2 0 z
  rw [C.hf0, C.hgrad0] at h
  have hnorm : ‖(0 : H) - C.grad z‖ = ‖C.grad z‖ := by simp [norm_neg]
  rw [hnorm] at h
  have hinner : inner ℝ (C.grad z) ((0 : H) - z) = -inner ℝ (C.grad z) z := by
    rw [zero_sub, inner_neg_right]
  rw [hinner] at h
  linarith

/-- Nonnegativity of `I(k) = ⟪ξ k, y k⟫ - g(y k) ≥ 0`. -/
theorem CanonicalDrs.I_nonneg (C : CanonicalDrs H) (k : ℕ) :
    0 ≤ inner ℝ (C.ξ k) (C.y k) - C.g (C.y k) := by
  have h := (C.hy_sub k).2 0 C.h0dom
  rw [C.hg0] at h
  have hinner : inner ℝ (C.ξ k) ((0 : H) - C.y k) = -inner ℝ (C.ξ k) (C.y k) := by
    rw [zero_sub, inner_neg_right]
  rw [hinner] at h
  linarith

/-- Nonnegativity of `g` on `dom`. -/
theorem CanonicalDrs.g_nonneg (C : CanonicalDrs H) {z : H} (hz : z ∈ C.dom) : 0 ≤ C.g z := by
  have h := C.hg0_sub.2 z hz
  rw [C.hg0] at h
  simpa using h

/-- Strengthen `CanonicalDrs` smoothness bound from `r` to any larger `r' ≥ r`. -/
def CanonicalDrs.widenSmooth (C : CanonicalDrs H) {r' : ℝ} (hrr' : C.r ≤ r') :
    CanonicalDrs H where
  f := C.f
  grad := C.grad
  dom := C.dom
  g := C.g
  r := r'
  lam := C.lam
  w := C.w
  x := C.x
  y := C.y
  a := C.a
  ξ := C.ξ
  d := C.d
  hr := lt_of_lt_of_le C.hr hrr'
  hlam := C.hlam
  hf := C.hf.mono hrr'
  hf0 := C.hf0
  hgrad0 := C.hgrad0
  h0dom := C.h0dom
  hg0 := C.hg0
  hg0_sub := C.hg0_sub
  ha_def := C.ha_def
  hx_def := C.hx_def
  hy_def := C.hy_def
  hd_def := C.hd_def
  hy_sub := C.hy_sub
  hw_upd := C.hw_upd

/-- Tilt-and-shift reduction of an arbitrary `DrsOrbit` to unit-stepsize canonical form. -/
noncomputable def DrsOrbit.toCanonical (O : DrsOrbit H) : CanonicalDrs H where
  f z := O.γ * (O.f (O.s + z) - O.f O.s - inner ℝ (O.grad O.s) z)
  grad z := O.γ • (O.grad (O.s + z) - O.grad O.s)
  dom := (fun z : H => O.s + z) ⁻¹' O.dom
  g z := O.γ * (O.g (O.s + z) - O.g O.s + inner ℝ (O.grad O.s) z)
  r := O.γ * O.L
  lam := O.lam
  w k := O.w k - O.wStar
  x k := O.x k - O.s
  y k := O.y k - O.s
  a k := O.γ • (O.grad (O.x k) - O.grad O.s)
  ξ k := O.γ • (O.ξ k + O.grad O.s)
  d k := O.x k - O.y k
  hr := mul_pos O.hγ O.hf.1
  hlam := O.hlam
  hf := by
    refine ⟨mul_pos O.hγ O.hf.1, fun z₁ z₂ => ?_⟩
    have hsm := O.hf.2 (O.s + z₁) (O.s + z₂)
    have hdiff_s : (O.s + z₁) - (O.s + z₂) = z₁ - z₂ := by abel
    have hgd : O.γ • (O.grad (O.s + z₁) - O.grad O.s) - O.γ • (O.grad (O.s + z₂) - O.grad O.s)
        = O.γ • (O.grad (O.s + z₁) - O.grad (O.s + z₂)) := by
      rw [← smul_sub]
      congr 1
      abel
    rw [hgd, norm_smul, Real.norm_of_nonneg (le_of_lt O.hγ), mul_pow]
    have hγne : O.γ ≠ 0 := ne_of_gt O.hγ
    have hLpos : 0 < O.L := O.hf.1
    have hγpos : 0 < O.γ := O.hγ
    have h_lhs : (1 / (2 * (O.γ * O.L))) * (O.γ ^ 2 * ‖O.grad (O.s + z₁) - O.grad (O.s + z₂)‖ ^ 2)
        = O.γ * ((1 / (2 * O.L)) * ‖O.grad (O.s + z₁) - O.grad (O.s + z₂)‖ ^ 2) := by
      field_simp [hγne, ne_of_gt hLpos]
    have h_rhs : O.γ * (O.f (O.s + z₁) - O.f O.s - inner ℝ (O.grad O.s) z₁) -
          O.γ * (O.f (O.s + z₂) - O.f O.s - inner ℝ (O.grad O.s) z₂) -
          inner ℝ (O.γ • (O.grad (O.s + z₂) - O.grad O.s)) (z₁ - z₂)
        = O.γ * (O.f (O.s + z₁) - O.f (O.s + z₂) - inner ℝ (O.grad (O.s + z₂)) ((O.s + z₁) - (O.s + z₂))) := by
      rw [hdiff_s, real_inner_smul_left, inner_sub_left]
      simp_rw [inner_sub_right]
      ring
    rw [h_lhs, h_rhs]
    exact mul_le_mul_of_nonneg_left hsm (le_of_lt hγpos)
  hf0 := by simp
  hgrad0 := by simp
  h0dom := by
    change O.s + 0 ∈ O.dom
    rw [add_zero]
    exact O.hs_opt.1
  hg0 := by simp
  hg0_sub := by
    refine ⟨?_, fun z hz => ?_⟩
    · change O.s + 0 ∈ O.dom
      rw [add_zero]
      exact O.hs_opt.1
    · dsimp only
      simp only [add_zero, sub_self, inner_zero_left, inner_zero_right, mul_zero, sub_zero]
      change O.s + z ∈ O.dom at hz
      have h := O.hs_opt.2 (O.s + z) hz
      have hdiff : O.s + z - O.s = z := by abel
      rw [hdiff, inner_neg_left] at h
      have h' : 0 ≤ O.g (O.s + z) - O.g O.s + inner ℝ (O.grad O.s) z := by linarith
      exact mul_nonneg (le_of_lt O.hγ) h'
  ha_def := fun k => by
    have hs : O.s + (O.x k - O.s) = O.x k := by abel
    simp [hs]
  hx_def := fun k => by
    rw [DrsOrbit.wStar, O.hx_prox k]
    rw [smul_sub]
    abel
  hy_def := fun k => by
    have hyk := (O.hy_prox k).2
    rw [DrsOrbit.wStar]
    have key : O.y k - O.s = (2 : ℝ) • (O.x k - O.s) - (O.w k - (O.s + O.γ • O.grad O.s)) - O.γ • (O.ξ k + O.grad O.s) := by
      have h0 : O.γ • (O.ξ k + O.grad O.s) = O.γ • O.ξ k + O.γ • O.grad O.s := smul_add _ _ _
      rw [h0, ← hyk, smul_sub]
      simp only [two_smul]
      abel
    exact key
  hd_def := fun k => by
    abel
  hy_sub := fun k => by
    have hyk := (O.hy_prox k).1
    refine ⟨?_, fun z hz => ?_⟩
    · change O.s + (O.y k - O.s) ∈ O.dom
      rw [add_sub_cancel]
      exact hyk.1
    · dsimp only
      change O.s + z ∈ O.dom at hz
      have h := hyk.2 (O.s + z) hz
      have hd1 : (O.s + z) - O.y k = z - (O.y k - O.s) := by abel
      rw [hd1] at h
      rw [real_inner_smul_left, inner_add_left]
      have h' : inner ℝ (O.ξ k) (z - (O.y k - O.s)) + inner ℝ (O.grad O.s) (z - (O.y k - O.s))
          ≤ O.g (O.s + z) - O.g O.s + inner ℝ (O.grad O.s) z - (O.g (O.s + (O.y k - O.s)) - O.g O.s + inner ℝ (O.grad O.s) (O.y k - O.s)) := by
        rw [add_sub_cancel]
        simp_rw [inner_sub_right] at h ⊢
        linarith
      have hmul := mul_le_mul_of_nonneg_left h' (le_of_lt O.hγ)
      rw [mul_sub] at hmul
      exact hmul
  hw_upd := fun k => by
    have hdiff : O.lam • (O.y k - O.x k) = -(O.lam • (O.x k - O.y k)) := by
      rw [← smul_neg]
      congr 1
      abel
    change O.w (k + 1) - O.wStar = O.w k - O.wStar - O.lam • (O.x k - O.y k)
    rw [O.hw_upd k, hdiff]
    abel

/-- Translates any canonical bound `4 A_n (f̃(ỹ_n) + g̃(ỹ_n)) ≤ ‖w̃_0‖^2` back to the
original `DrsOrbit` inequality. -/
theorem DrsOrbit.bound_of_canonical (O : DrsOrbit H) (n : ℕ)
    (hcan : 4 * (1 + (n : ℝ) * O.lam) * (O.toCanonical.f (O.toCanonical.y n) + O.toCanonical.g (O.toCanonical.y n))
      ≤ ‖O.toCanonical.w 0‖ ^ 2) :
    O.f (O.y n) + O.g (O.y n) - (O.f O.s + O.g O.s)
      ≤ ‖O.w 0 - O.wStar‖ ^ 2 / (4 * O.γ * (1 + (n : ℝ) * O.lam)) := by
  have hobj : O.toCanonical.f (O.toCanonical.y n) + O.toCanonical.g (O.toCanonical.y n)
      = O.γ * (O.f (O.y n) + O.g (O.y n) - (O.f O.s + O.g O.s)) := by
    change O.γ * (O.f (O.s + (O.y n - O.s)) - O.f O.s - inner ℝ (O.grad O.s) (O.y n - O.s)) +
        O.γ * (O.g (O.s + (O.y n - O.s)) - O.g O.s + inner ℝ (O.grad O.s) (O.y n - O.s)) = _
    rw [add_sub_cancel]
    ring
  rw [hobj] at hcan
  have hAn : (0 : ℝ) < 1 + (n : ℝ) * O.lam := by have := O.hlam; positivity
  have hden : 0 < 4 * O.γ * (1 + (n : ℝ) * O.lam) := by have := O.hγ; positivity
  rw [le_div_iff₀ hden]
  change 4 * (1 + (n : ℝ) * O.lam) * (O.γ * (O.f (O.y n) + O.g (O.y n) - (O.f O.s + O.g O.s)))
    ≤ ‖O.w 0 - O.wStar‖ ^ 2 at hcan
  linarith

end Canonical

end DrsConjecture
