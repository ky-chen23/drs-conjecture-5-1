import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Sqrt

open scoped RealInnerProductSpace

namespace DrsConjecture

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A function `f : H → ℝ` with gradient map `grad : H → H` satisfies the
convex `L`-smoothness cocoercive interpolation inequality (`L > 0`). -/
def ConvexSmooth (f : H → ℝ) (grad : H → H) (L : ℝ) : Prop :=
  0 < L ∧ ∀ x y : H,
    (1 / (2 * L)) * ‖grad x - grad y‖ ^ 2 ≤ f x - f y - inner ℝ (grad y) (x - y)

/-- Subgradient inequality for `g` restricted to an effective domain `dom ⊆ H`. -/
def IsSubgradOn (dom : Set H) (g : H → ℝ) (y ξ : H) : Prop :=
  y ∈ dom ∧ ∀ z ∈ dom, inner ℝ ξ (z - y) ≤ g z - g y

/-- A relaxed Douglas–Rachford splitting (first-`f`-then-`g`) trajectory
on any real Hilbert / inner-product space `H`, indexed 0-based (`w 0` is `w₁`,
`y n` is `y_{n+1}`). -/
structure DrsOrbit (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  f : H → ℝ
  grad : H → H
  dom : Set H
  g : H → ℝ
  γ : ℝ
  L : ℝ
  lam : ℝ
  s : H
  w : ℕ → H
  x : ℕ → H
  y : ℕ → H
  ξ : ℕ → H
  hγ : 0 < γ
  hlam : 0 < lam
  hf : ConvexSmooth f grad L
  hs_opt : IsSubgradOn dom g s (-grad s)
  hx_prox : ∀ k : ℕ, w k = x k + γ • grad (x k)
  hy_prox : ∀ k : ℕ, IsSubgradOn dom g (y k) (ξ k) ∧ (2 : ℝ) • x k - w k - y k = γ • ξ k
  hw_upd : ∀ k : ℕ, w (k + 1) = w k + lam • (y k - x k)

/-- Fixed point of the DRS operator corresponding to minimizer `s`. -/
def DrsOrbit.wStar {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (O : DrsOrbit H) : H :=
  O.s + O.γ • O.grad O.s

/-- Smoothness monotonicity (Corollary 1.4 basis): any convex `L`-smooth function
with `L ≤ L'` is also convex `L'`-smooth. -/
theorem ConvexSmooth.mono {f : H → ℝ} {grad : H → H} {L L' : ℝ}
    (hLL' : L ≤ L') (hf : ConvexSmooth f grad L) : ConvexSmooth f grad L' := by
  have hL : 0 < L := hf.1
  have hL' : 0 < L' := lt_of_lt_of_le hL hLL'
  refine ⟨hL', fun x y => ?_⟩
  have h1 : (1 / (2 * L')) * ‖grad x - grad y‖ ^ 2 ≤ (1 / (2 * L)) * ‖grad x - grad y‖ ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  exact le_trans h1 (hf.2 x y)

/-- Constant zero function is convex `L`-smooth for every `L > 0` (enables RPPA Corollary 1.3). -/
theorem convexSmooth_zero {L : ℝ} (hL : 0 < L) :
    ConvexSmooth (fun _ : H => (0 : ℝ)) (fun _ : H => (0 : H)) L := by
  refine ⟨hL, fun x y => ?_⟩
  simp

/-- From `IsSubgradOn dom g s (-grad s)` we get global optimality of `s` for `f + g` on `dom`. -/
theorem DrsOrbit.opt_le (O : DrsOrbit H) {z : H} (hz : z ∈ O.dom) :
    O.f O.s + O.g O.s ≤ O.f z + O.g z := by
  have h1 := O.hf.2 z O.s
  have h2 := O.hs_opt.2 z hz
  have hnorm : (0 : ℝ) ≤ (1 / (2 * O.L)) * ‖O.grad z - O.grad O.s‖ ^ 2 :=
    mul_nonneg (one_div_nonneg.mpr (by linarith [O.hf.1])) (sq_nonneg _)
  have hinner : inner ℝ (-O.grad O.s) (z - O.s) = -inner ℝ (O.grad O.s) (z - O.s) :=
    inner_neg_left _ _
  linarith

end Definitions

section ParameterThresholds

/-- `r_* = 2√2 - 1` satisfies `(1 + r_*)^2 = 8`. -/
theorem one_add_r_star_sq : (1 + (2 * Real.sqrt 2 - 1)) ^ 2 = 8 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem r_star_pos : (0 : ℝ) < 2 * Real.sqrt 2 - 1 := by
  have hs : (1 : ℝ) < 2 * Real.sqrt 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  linarith

/-- Rational smoothness cap check: `r_* < 64 / 35`. -/
theorem r_star_lt_64_35 : 2 * Real.sqrt 2 - 1 < (64 : ℝ) / 35 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) ≤ 2 * Real.sqrt 2 := by positivity
  nlinarith

/-- Rational smoothness cap check: `r_* < 11 / 6`. -/
theorem r_star_lt_11_6 : 2 * Real.sqrt 2 - 1 < (11 : ℝ) / 6 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) ≤ 2 * Real.sqrt 2 := by positivity
  nlinarith

/-- Rational smoothness cap check: `r_* < 373 / 204`. -/
theorem r_star_lt_373_204 : 2 * Real.sqrt 2 - 1 < (373 : ℝ) / 204 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) ≤ 2 * Real.sqrt 2 := by positivity
  nlinarith

/-- Golden ratio lower rational bracket: `37 / 25 < φ`. -/
theorem bracket_37_25_lt_phi : (37 : ℝ) / 25 < (1 + Real.sqrt 5) / 2 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith

/-- Golden ratio upper rational bracket: `φ < 81 / 50`. -/
theorem phi_lt_81_50 : (1 + Real.sqrt 5) / 2 < (81 : ℝ) / 50 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith

/-- Golden ratio upper bracket implies `φ < 5 / 3`. -/
theorem phi_lt_5_3 : (1 + Real.sqrt 5) / 2 < (5 : ℝ) / 3 :=
  lt_trans phi_lt_81_50 (by norm_num)

/-- Proximal golden-ratio factor `1 + λ - λ^2 ≥ 0` on `0 < λ ≤ φ`. -/
theorem golden_factor_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (hphi : lam ≤ (1 + Real.sqrt 5) / 2) :
    0 ≤ 1 + lam - lam ^ 2 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h1 : (2 * lam - 1) ≤ Real.sqrt 5 := by linarith
  have h1s : (1 : ℝ) ≤ Real.sqrt 5 := by nlinarith
  have h2 : -(Real.sqrt 5) ≤ 2 * lam - 1 := by linarith
  have hsq : (2 * lam - 1) ^ 2 ≤ 5 := by nlinarith
  linarith

end ParameterThresholds

end DrsConjecture
