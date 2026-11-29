import DrsConjecture.Normalization

open scoped RealInnerProductSpace

namespace DrsConjecture

section OneStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Closed-form 6-slack + 3-square Hilbert-space `N = 1` bound in canonical form:
`4 * (f (y 0) + g (y 0)) ≤ ‖w 0‖^2` whenever `C.r ≤ 2 * Real.sqrt 2 - 1`. -/
theorem canonical_one_step_bound (C : CanonicalDrs H) (hr : C.r ≤ 2 * Real.sqrt 2 - 1) :
    4 * (C.f (C.y 0) + C.g (C.y 0)) ≤ ‖C.w 0‖ ^ 2 := by
  have hr_pos : 0 < C.r := C.hr
  set w := C.w 0
  set x := C.x 0
  set y := C.y 0
  set a := C.a 0
  set b := C.ξ 0
  set c := C.grad y
  set r := C.r
  have hx : x = w - a := C.hx_def 0
  have hy : y = x - (a + b) := by
    dsimp [y, x, a, b]
    rw [C.hy_def 0, C.hx_def 0, two_smul]
    abel
  have hxy : x - y = a + b := by rw [hy]; abel
  -- Expand 6 valid nonnegative slacks:
  have hs1 : (1 / (2 * r)) * ‖a‖ ^ 2 ≤ inner ℝ a x - C.f x := by
    simpa [a, x, C.ha_def 0] using C.J_cocoercive x
  have hs2 : (1 / (2 * r)) * ‖a‖ ^ 2 ≤ C.f x := by
    simpa [a, x, C.ha_def 0] using C.f_cocoercive_zero x
  have hs3 : (1 / (2 * r)) * ‖c‖ ^ 2 ≤ inner ℝ c y - C.f y := by
    simpa [c] using C.J_cocoercive y
  have hs4 : (1 / (2 * r)) * ‖a - c‖ ^ 2 ≤ C.f x - C.f y - inner ℝ c (x - y) := by
    simpa [a, c, C.ha_def 0] using C.hf.2 x y
  have hs5 : 0 ≤ inner ℝ b y - C.g y := by
    simpa [b, y] using C.I_nonneg 0
  have hs6 : 0 ≤ C.g y := C.g_nonneg (C.hy_sub 0).1
  have hi_ax : inner ℝ a x = inner ℝ a w - ‖a‖ ^ 2 := by
    rw [hx, inner_sub_right, real_inner_self_eq_norm_sq]
  have hi_by : inner ℝ b y = inner ℝ b w - 2 * inner ℝ a b - ‖b‖ ^ 2 := by
    have hyw : y = w - (2 : ℝ) • a - b := by rw [hy, hx, two_smul]; abel
    rw [hyw, inner_sub_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm b a]
  have hi_cy : inner ℝ c y = inner ℝ c w - 2 * inner ℝ c a - inner ℝ c b := by
    have hyw : y = w - (2 : ℝ) • a - b := by rw [hy, hx, two_smul]; abel
    rw [hyw, inner_sub_right, inner_sub_right, inner_smul_right]
  have hi_cxy : inner ℝ c (x - y) = inner ℝ c a + inner ℝ c b := by
    rw [hxy, inner_add_right]
  have hsq1 : 0 ≤ ‖w - (2 : ℝ) • (a + b) - c‖ ^ 2 := sq_nonneg _
  have hbound_r : 0 ≤ (8 - (1 + r) ^ 2) / (4 * r) * ‖c‖ ^ 2 := by
    have h1r : 1 + r ≤ 2 * Real.sqrt 2 := by linarith
    have h1r_pos : 0 ≤ 1 + r := by linarith
    have hs2_eq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq_le : (1 + r) ^ 2 ≤ 8 := by nlinarith
    apply mul_nonneg (div_nonneg (by linarith) (by positivity)) (sq_nonneg _)
  have hexp1 : ‖w - (2 : ℝ) • (a + b) - c‖ ^ 2
      = ‖w‖ ^ 2 + 4 * ‖a‖ ^ 2 + 4 * ‖b‖ ^ 2 + ‖c‖ ^ 2
        - 4 * inner ℝ w a - 4 * inner ℝ w b - 2 * inner ℝ w c
        + 8 * inner ℝ a b + 4 * inner ℝ a c + 4 * inner ℝ b c := by
    have hw : w - (2 : ℝ) • (a + b) - c = w - ((2 : ℝ) • a + ((2 : ℝ) • b + c)) := by
      rw [two_smul, two_smul, two_smul]; abel
    rw [hw, norm_sub_sq_real]
    have h1 : ‖(2 : ℝ) • a + ((2 : ℝ) • b + c)‖ ^ 2
        = 4 * ‖a‖ ^ 2 + 4 * ‖b‖ ^ 2 + ‖c‖ ^ 2 + 8 * inner ℝ a b + 4 * inner ℝ a c + 4 * inner ℝ b c := by
      simp only [norm_add_sq_real, norm_smul, mul_pow, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          inner_add_right, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [h1]
    simp only [inner_add_right, real_inner_smul_right]
    ring
  have hexp_ac : ‖a - c‖ ^ 2 = ‖a‖ ^ 2 - 2 * inner ℝ a c + ‖c‖ ^ 2 := norm_sub_sq_real a c
  have hwa : inner ℝ w a = inner ℝ a w := real_inner_comm a w
  have hwb : inner ℝ w b = inner ℝ b w := real_inner_comm b w
  have hca : inner ℝ c a = inner ℝ a c := real_inner_comm a c
  have hcw : inner ℝ c w = inner ℝ w c := real_inner_comm w c
  have hcb : inner ℝ c b = inner ℝ b c := real_inner_comm b c
  have hne : r ≠ 0 := ne_of_gt hr_pos
  have hdiv : ‖w - (2 : ℝ) • (a + b) - c‖ ^ 2
      + (1 / (4 * r)) * ‖(4 : ℝ) • a + (r - 1) • c‖ ^ 2
      + ((8 - (1 + r) ^ 2) / (4 * r)) * ‖c‖ ^ 2
      + 4 * (inner ℝ a x - C.f x - (1 / (2 * r)) * ‖a‖ ^ 2)
      + 2 * (C.f x - (1 / (2 * r)) * ‖a‖ ^ 2)
      + 2 * (inner ℝ c y - C.f y - (1 / (2 * r)) * ‖c‖ ^ 2)
      + 2 * (C.f x - C.f y - inner ℝ c (x - y) - (1 / (2 * r)) * ‖a - c‖ ^ 2)
      + 4 * (inner ℝ b y - C.g y)
      = ‖w‖ ^ 2 - 4 * (C.f y + C.g y) := by
    have hexp2' : ‖(4 : ℝ) • a + (r - 1) • c‖ ^ 2
        = 16 * ‖a‖ ^ 2 + 8 * (r - 1) * inner ℝ a c + (r - 1) ^ 2 * ‖c‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
          Real.norm_of_nonneg (by norm_num), Real.norm_eq_abs, sq_abs,
          real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hexp1, hexp2', hi_ax, hi_by, hi_cy, hi_cxy, hexp_ac, hwa, hwb, hca, hcw, hcb]
    field_simp [hne]
    ring
  have hnonneg : 0 ≤ ‖w‖ ^ 2 - 4 * (C.f y + C.g y) := by
    rw [← hdiv]
    have ht1 : 0 ≤ 4 * (inner ℝ a x - C.f x - (1 / (2 * r)) * ‖a‖ ^ 2) := by linarith
    have ht2 : 0 ≤ 2 * (C.f x - (1 / (2 * r)) * ‖a‖ ^ 2) := by linarith
    have ht3 : 0 ≤ 2 * (inner ℝ c y - C.f y - (1 / (2 * r)) * ‖c‖ ^ 2) := by linarith
    have ht4 : 0 ≤ 2 * (C.f x - C.f y - inner ℝ c (x - y) - (1 / (2 * r)) * ‖a - c‖ ^ 2) := by linarith
    have ht5 : 0 ≤ 4 * (inner ℝ b y - C.g y) := by linarith
    have hsq2' : 0 ≤ (1 / (4 * r)) * ‖(4 : ℝ) • a + (r - 1) • c‖ ^ 2 := by positivity
    linarith
  linarith

/-- Exact `N = 1` bound across ALL real Hilbert spaces `H`, ALL `λ > 0`, and ALL `0 < γL ≤ 2√2 - 1`. -/
theorem drs_one_step_bound (O : DrsOrbit H) (hr : O.γ * O.L ≤ 2 * Real.sqrt 2 - 1) :
    O.f (O.y 0) + O.g (O.y 0) - (O.f O.s + O.g O.s) ≤ ‖O.w 0 - O.wStar‖ ^ 2 / (4 * O.γ) := by
  have hcan := canonical_one_step_bound O.toCanonical hr
  have h := O.bound_of_canonical 0 (by simpa using hcan)
  simpa using h

/-- 2D quadratic-plus-subspace sharpness identity showing `r_* = 2√2 - 1` cannot be enlarged. -/
theorem drs_one_step_2d_sharpness_ratio {r : ℝ} (hr : 0 < r) :
    let t := (1 - r) / (1 + r)
    let qstar := (1 + r) ^ 2 / (8 * r)
    2 * r * qstar * (1 - qstar + qstar * t ^ 2) = (1 + r) ^ 2 / 8 := by
  intro t qstar
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hr1 : 1 + r ≠ 0 := by linarith
  dsimp only [t, qstar]
  field_simp [hr0, hr1]
  ring

end OneStep

end DrsConjecture
