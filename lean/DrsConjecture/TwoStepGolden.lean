import DrsConjecture.Normalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped RealInnerProductSpace

namespace DrsConjecture

section TwoStepGolden

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def P0_poly (l : ℝ) : ℝ :=
  4616 + 2786 * l - 3695 * l ^ 2 + 1492 * l ^ 3

private noncomputable def Q1_poly (l : ℝ) : ℝ :=
  608735 + 608734 * l - 247247 * l ^ 2 + 57122 * l ^ 3 - 28561 * l ^ 4

private noncomputable def Q2_poly (l : ℝ) : ℝ :=
  -135836186 - 159142778 * l + 78570495 * l ^ 2 + 102876722 * l ^ 3
    - 10653253 * l ^ 4 - 11652888 * l ^ 5

private theorem ldlt_bernstein_pos {l : ℝ} (hlo : 37 / 25 ≤ l) (hl_hi : l ≤ 5 / 3) :
    0 < P0_poly l ∧ 0 < Q1_poly l ∧ 0 < Q2_poly l := by
  set s := (l - 37 / 25) / (5 / 3 - 37 / 25)
  have hs0 : 0 ≤ s := by
    have : 0 ≤ l - 37 / 25 := sub_nonneg.mpr hlo
    dsimp [s]; positivity
  have hs1 : 0 ≤ 1 - s := by
    dsimp [s]
    have hden : (0 : ℝ) < 5 / 3 - 37 / 25 := by norm_num
    rw [sub_nonneg, div_le_one hden]
    linarith
  have hP0_pos : 0 < P0_poly l := by
    have hbp : P0_poly l = (85664151 / 15625) * (1 - s) ^ 3 + 3 * (6283531 / 1125) * s * (1 - s) ^ 2
        + 3 * (3862513 / 675) * s ^ 2 * (1 - s) + (159377 / 27) * s ^ 3 := by
      dsimp [P0_poly, s]; ring
    rw [hbp]
    have hcub : (1 - s) ^ 3 + 3 * s * (1 - s) ^ 2 + 3 * s ^ 2 * (1 - s) + s ^ 3 = 1 := by ring
    nlinarith [pow_nonneg hs0 2, pow_nonneg hs1 2, pow_nonneg hs0 3, pow_nonneg hs1 3]
  have hQ1_pos : 0 < Q1_poly l := by
    have hbq : Q1_poly l = (396967843079 / 390625) * (1 - s) ^ 4
        + 4 * (47377770472 / 46875) * s * (1 - s) ^ 3
        + 6 * (16926823349 / 16875) * s ^ 2 * (1 - s) ^ 2
        + 4 * (670336664 / 675) * s ^ 3 * (1 - s)
        + (79426175 / 81) * s ^ 4 := by
      dsimp [Q1_poly, s]; ring
    rw [hbq]
    have hquart : ((1 - s) + s) ^ 4 = 1 := by ring
    have h4 : (1 - s) ^ 4 + 4 * s * (1 - s) ^ 3 + 6 * s ^ 2 * (1 - s) ^ 2
        + 4 * s ^ 3 * (1 - s) + s ^ 4 = 1 := by linarith [hquart]
    nlinarith [pow_nonneg hs0 2, pow_nonneg hs1 2, pow_nonneg hs0 3, pow_nonneg hs1 3,
        pow_nonneg hs0 4, pow_nonneg hs1 4]
  have hQ2_pos : 0 < Q2_poly l := by
    have hbq2 : Q2_poly l = (3715255296984 / 9765625) * (1 - s) ^ 5
        + 5 * (24934082150292 / 1953125) * s * (1 - s) ^ 4
        + 10 * (5909363596234 / 234375) * s ^ 2 * (1 - s) ^ 3
        + 10 * (634186469714 / 16875) * s ^ 3 * (1 - s) ^ 2
        + 5 * (503283431084 / 10125) * s ^ 4 * (1 - s)
        + (1657805968 / 27) * s ^ 5 := by
      dsimp [Q2_poly, s]; ring
    rw [hbq2]
    have h5 : (1 - s) ^ 5 + 5 * s * (1 - s) ^ 4 + 10 * s ^ 2 * (1 - s) ^ 3
        + 10 * s ^ 3 * (1 - s) ^ 2 + 5 * s ^ 4 * (1 - s) + s ^ 5 = 1 := by ring
    nlinarith [pow_nonneg hs0 2, pow_nonneg hs1 2, pow_nonneg hs0 3, pow_nonneg hs1 3,
        pow_nonneg hs0 4, pow_nonneg hs1 4, pow_nonneg hs0 5, pow_nonneg hs1 5]
  exact ⟨hP0_pos, hQ1_pos, hQ2_pos⟩

private theorem smooth_3x3_ldlt_nonneg {l : ℝ} (hlo : 37 / 25 ≤ l) (hl_hi : l ≤ 5 / 3)
    (a b c : H) :
    0 ≤ ((4616 + 2786 * l - 3695 * l ^ 2 + 1492 * l ^ 3) / (373 * (1 + l) ^ 2)) * inner ℝ a a
      + 2 * ((-3462 - 2378 * l + 2984 * l ^ 2 - 338 * l ^ 3) / (373 * (1 + l) ^ 2)) * inner ℝ a b
      + 2 * ((-577 + 542 * l + 1492 * l ^ 2 - 746 * l ^ 3) / (373 * (1 + l) ^ 2)) * inner ℝ a c
      + ((3124 + 3264 * l - 1352 * l ^ 2) / (373 * (1 + l) ^ 2)) * inner ℝ b b
      + 2 * ((746 + 338 * l - 816 * l ^ 2 + 338 * l ^ 3) / (373 * (1 + l) ^ 2)) * inner ℝ b c
      + ((35 - 268 * l - 268 * l ^ 2 + 408 * l ^ 3) / (373 * (1 + l) ^ 2)) * inner ℝ c c := by
  have ⟨hP0_pos, hQ1_pos, hQ2_pos⟩ := ldlt_bernstein_pos hlo hl_hi
  have hP0_ne : P0_poly l ≠ 0 := ne_of_gt hP0_pos
  have hQ1_ne : Q1_poly l ≠ 0 := ne_of_gt hQ1_pos
  have hl1 : 1 + l ≠ 0 := by linarith
  set P0 := P0_poly l
  set Q1 := Q1_poly l
  set Q2 := Q2_poly l
  set D0 := P0 / (373 * (1 + l) ^ 2)
  set D1 := 4 * Q1 / (373 * P0)
  set D2 := Q2 / (373 * Q1)
  set L10 := (-3462 - 2378 * l + 2984 * l ^ 2 - 338 * l ^ 3) / P0
  set L20 := (-577 + 542 * l + 1492 * l ^ 2 - 746 * l ^ 3) / P0
  set L21 := (722981 + 625469 * l - 676674 * l ^ 2 - 120159 * l ^ 3 + 126074 * l ^ 4) / (2 * Q1)
  set z1 := a + L10 • b + L20 • c
  set z2 := b + L21 • c
  have hD0_nn : 0 ≤ D0 := by dsimp [D0]; positivity
  have hD1_nn : 0 ≤ D1 := by dsimp [D1]; positivity
  have hD2_nn : 0 ≤ D2 := by dsimp [D2]; positivity
  have hc00 : D0 = (4616 + 2786 * l - 3695 * l ^ 2 + 1492 * l ^ 3) / (373 * (1 + l) ^ 2) := rfl
  have hc01 : D0 * L10 = (-3462 - 2378 * l + 2984 * l ^ 2 - 338 * l ^ 3) / (373 * (1 + l) ^ 2) := by
    dsimp only [D0, L10]; field_simp [hl1, hP0_ne]
  have hc02 : D0 * L20 = (-577 + 542 * l + 1492 * l ^ 2 - 746 * l ^ 3) / (373 * (1 + l) ^ 2) := by
    dsimp only [D0, L20]; field_simp [hl1, hP0_ne]
  have hc11 : D0 * L10 ^ 2 + D1 = (3124 + 3264 * l - 1352 * l ^ 2) / (373 * (1 + l) ^ 2) := by
    dsimp only [D0, L10, D1]; field_simp [hl1, hP0_ne]; dsimp only [P0, Q1, P0_poly, Q1_poly]; ring
  have hc12 : D0 * L10 * L20 + D1 * L21 = (746 + 338 * l - 816 * l ^ 2 + 338 * l ^ 3) / (373 * (1 + l) ^ 2) := by
    dsimp only [D0, L10, L20, D1, L21]; field_simp [hl1, hP0_ne, hQ1_ne]; dsimp only [P0, P0_poly]; ring
  have hc22 : D0 * L20 ^ 2 + D1 * L21 ^ 2 + D2 = (35 - 268 * l - 268 * l ^ 2 + 408 * l ^ 3) / (373 * (1 + l) ^ 2) := by
    dsimp only [D0, L20, D1, L21, D2]; field_simp [hl1, hP0_ne, hQ1_ne]; dsimp only [P0, Q1, Q2, P0_poly, Q1_poly, Q2_poly]; ring
  have hexp_z1 : ‖z1‖ ^ 2 = inner ℝ a a + 2 * L10 * inner ℝ a b + 2 * L20 * inner ℝ a c
      + L10 ^ 2 * inner ℝ b b + 2 * L10 * L20 * inner ℝ b c + L20 ^ 2 * inner ℝ c c := by
    rw [← real_inner_self_eq_norm_sq z1]
    dsimp only [z1]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm b a, real_inner_comm c a, real_inner_comm c b]
    ring
  have hexp_z2 : ‖z2‖ ^ 2 = inner ℝ b b + 2 * L21 * inner ℝ b c + L21 ^ 2 * inner ℝ c c := by
    rw [← real_inner_self_eq_norm_sq z2]
    dsimp only [z2]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm c b]
    ring
  have hid : D0 * ‖z1‖ ^ 2 + D1 * ‖z2‖ ^ 2 + D2 * ‖c‖ ^ 2
      = ((4616 + 2786 * l - 3695 * l ^ 2 + 1492 * l ^ 3) / (373 * (1 + l) ^ 2)) * inner ℝ a a
        + 2 * ((-3462 - 2378 * l + 2984 * l ^ 2 - 338 * l ^ 3) / (373 * (1 + l) ^ 2)) * inner ℝ a b
        + 2 * ((-577 + 542 * l + 1492 * l ^ 2 - 746 * l ^ 3) / (373 * (1 + l) ^ 2)) * inner ℝ a c
        + ((3124 + 3264 * l - 1352 * l ^ 2) / (373 * (1 + l) ^ 2)) * inner ℝ b b
        + 2 * ((746 + 338 * l - 816 * l ^ 2 + 338 * l ^ 3) / (373 * (1 + l) ^ 2)) * inner ℝ b c
        + ((35 - 268 * l - 268 * l ^ 2 + 408 * l ^ 3) / (373 * (1 + l) ^ 2)) * inner ℝ c c := by
    rw [hexp_z1, hexp_z2, ← real_inner_self_eq_norm_sq c]
    rw [← hc00, ← hc01, ← hc02, ← hc11, ← hc12, ← hc22]
    ring
  rw [← hid]
  exact add_nonneg (add_nonneg (mul_nonneg hD0_nn (sq_nonneg _)) (mul_nonneg hD1_nn (sq_nonneg _)))
    (mul_nonneg hD2_nn (sq_nonneg _))

private theorem two_step_golden_algebraic_identity (l : ℝ) (hl1 : 1 + l ≠ 0) (hl2 : 1 + 2 * l ≠ 0)
    (w a b u v c : H) (fx fxx fyy gy gyy : ℝ) :
    let r : ℝ := 373 / 204
    let x := w - a
    let y := x - a - u
    let xx := w - l • (a + u) - b
    let yy := xx - b - v
    let p := 4 * l * (1 + l) / (1 + 2 * l)
    let q := 4 * (1 + l) - p
    let κ := 4 * l * (1 + l) * (1 + l - l ^ 2) / (1 + 2 * l) ^ 2
    let z0 := w + ((l - 2 * l ^ 2) / (1 + l)) • a
        + ((-2 - 4 * l) / (1 + l)) • b
        + ((-2 * l - 2 * l ^ 2) / (1 + 2 * l)) • u
        + ((-2 - 4 * l - 2 * l ^ 2) / (1 + 2 * l)) • v
        + ((-1 - 2 * l) / (1 + l)) • c
    ‖w‖ ^ 2 - 4 * (1 + l) * (fyy + gyy)
      = (2 * l * (2 * l - 1) / (1 + l)) * (inner ℝ a x - fx - (1 / (2 * r)) * ‖a‖ ^ 2)
        + (4 * (2 * l + 1) / (1 + l)) * (inner ℝ b xx - fxx - (1 / (2 * r)) * ‖b‖ ^ 2)
        + (2 * (2 * l + 1) / (1 + l)) * (inner ℝ c yy - fyy - (1 / (2 * r)) * ‖c‖ ^ 2)
        + 2 * (fx - (1 / (2 * r)) * ‖a‖ ^ 2)
        + (4 / (1 + l)) * (fx - fxx - inner ℝ b (x - xx) - (1 / (2 * r)) * ‖a - b‖ ^ 2)
        + (2 / (1 + l)) * (fx - fyy - inner ℝ c (x - yy) - (1 / (2 * r)) * ‖a - c‖ ^ 2)
        + (4 * (2 - l)) * (fxx - fx - inner ℝ a (xx - x) - (1 / (2 * r)) * ‖b - a‖ ^ 2)
        + (4 * l) * (fxx - fyy - inner ℝ c (xx - yy) - (1 / (2 * r)) * ‖b - c‖ ^ 2)
        + p * (inner ℝ u y - gy)
        + q * (inner ℝ v yy - gyy)
        + p * (gy - gyy - inner ℝ v (y - yy))
        + ‖z0‖ ^ 2 + κ * ‖u - v‖ ^ 2
        + (((4616 + 2786 * l - 3695 * l ^ 2 + 1492 * l ^ 3) / (373 * (1 + l) ^ 2)) * inner ℝ a a
          + 2 * ((-3462 - 2378 * l + 2984 * l ^ 2 - 338 * l ^ 3) / (373 * (1 + l) ^ 2)) * inner ℝ a b
          + 2 * ((-577 + 542 * l + 1492 * l ^ 2 - 746 * l ^ 3) / (373 * (1 + l) ^ 2)) * inner ℝ a c
          + ((3124 + 3264 * l - 1352 * l ^ 2) / (373 * (1 + l) ^ 2)) * inner ℝ b b
          + 2 * ((746 + 338 * l - 816 * l ^ 2 + 338 * l ^ 3) / (373 * (1 + l) ^ 2)) * inner ℝ b c
          + ((35 - 268 * l - 268 * l ^ 2 + 408 * l ^ 3) / (373 * (1 + l) ^ 2)) * inner ℝ c c) := by
  intro r x y xx yy p q κ z0
  have hl1_sq : (1 + l) ^ 2 ≠ 0 := pow_ne_zero 2 hl1
  have hl2_sq : (1 + 2 * l) ^ 2 ≠ 0 := pow_ne_zero 2 hl2
  have hden : (373 : ℝ) * (1 + l) ^ 2 * (1 + 2 * l) ^ 2 ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) hl1_sq) hl2_sq
  apply mul_left_cancel₀ hden
  have hz0_sc : (373 * (1 + l) ^ 2 * (1 + 2 * l) ^ 2) * ‖z0‖ ^ 2
      = 373 * ‖((1 + l) * (1 + 2 * l)) • w
          + ((l - 2 * l ^ 2) * (1 + 2 * l)) • a
          + ((-2 - 4 * l) * (1 + 2 * l)) • b
          + ((-2 * l - 2 * l ^ 2) * (1 + l)) • u
          + ((-2 - 4 * l - 2 * l ^ 2) * (1 + l)) • v
          + ((-1 - 2 * l) * (1 + 2 * l)) • c‖ ^ 2 := by
    have hsm : ((1 + l) * (1 + 2 * l)) • z0
        = ((1 + l) * (1 + 2 * l)) • w
          + ((l - 2 * l ^ 2) * (1 + 2 * l)) • a
          + ((-2 - 4 * l) * (1 + 2 * l)) • b
          + ((-2 * l - 2 * l ^ 2) * (1 + l)) • u
          + ((-2 - 4 * l - 2 * l ^ 2) * (1 + l)) • v
          + ((-1 - 2 * l) * (1 + 2 * l)) • c := by
      dsimp only [z0]
      simp only [smul_add, smul_smul]
      have c1 : ((1 + l) * (1 + 2 * l)) * ((l - 2 * l ^ 2) / (1 + l)) = (l - 2 * l ^ 2) * (1 + 2 * l) := by field_simp [hl1]
      have c2 : ((1 + l) * (1 + 2 * l)) * ((-2 - 4 * l) / (1 + l)) = (-2 - 4 * l) * (1 + 2 * l) := by field_simp [hl1]
      have c3 : ((1 + l) * (1 + 2 * l)) * ((-2 * l - 2 * l ^ 2) / (1 + 2 * l)) = (-2 * l - 2 * l ^ 2) * (1 + l) := by
        rw [mul_assoc, mul_div_cancel₀ _ hl2]; ring
      have c4 : ((1 + l) * (1 + 2 * l)) * ((-2 - 4 * l - 2 * l ^ 2) / (1 + 2 * l)) = (-2 - 4 * l - 2 * l ^ 2) * (1 + l) := by
        rw [mul_assoc, mul_div_cancel₀ _ hl2]; ring
      have c5 : ((1 + l) * (1 + 2 * l)) * ((-1 - 2 * l) / (1 + l)) = (-1 - 2 * l) * (1 + 2 * l) := by field_simp [hl1]
      rw [c1, c2, c3, c4, c5]
    have hnorm := congrArg (fun ξ : H => (373 : ℝ) * ‖ξ‖ ^ 2) hsm
    dsimp only at hnorm
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hnorm
    calc (373 * (1 + l) ^ 2 * (1 + 2 * l) ^ 2) * ‖z0‖ ^ 2
        = 373 * (((1 + l) * (1 + 2 * l)) ^ 2 * ‖z0‖ ^ 2) := by ring
      _ = _ := hnorm
  have huv_sc : (373 * (1 + l) ^ 2 * (1 + 2 * l) ^ 2) * (κ * ‖u - v‖ ^ 2)
      = (373 * 4 * l * (1 + l) ^ 3 * (1 + l - l ^ 2)) * ‖u - v‖ ^ 2 := by
    dsimp only [κ]
    have h1 : (373 * (1 + l) ^ 2 * (1 + 2 * l) ^ 2) * (4 * l * (1 + l) * (1 + l - l ^ 2) / (1 + 2 * l) ^ 2)
        = 373 * 4 * l * (1 + l) ^ 3 * (1 + l - l ^ 2) := by
      rw [mul_assoc (373 * (1 + l) ^ 2), mul_div_cancel₀ _ hl2_sq]; ring
    rw [← mul_assoc, h1]
  have hexp_z0_sc : ‖((1 + l) * (1 + 2 * l)) • w
          + ((l - 2 * l ^ 2) * (1 + 2 * l)) • a
          + ((-2 - 4 * l) * (1 + 2 * l)) • b
          + ((-2 * l - 2 * l ^ 2) * (1 + l)) • u
          + ((-2 - 4 * l - 2 * l ^ 2) * (1 + l)) • v
          + ((-1 - 2 * l) * (1 + 2 * l)) • c‖ ^ 2
      = ((1 + l) * (1 + 2 * l)) ^ 2 * inner ℝ w w
        + 2 * ((1 + l) * (1 + 2 * l)) * ((l - 2 * l ^ 2) * (1 + 2 * l)) * inner ℝ w a
        + 2 * ((1 + l) * (1 + 2 * l)) * ((-2 - 4 * l) * (1 + 2 * l)) * inner ℝ w b
        + 2 * ((1 + l) * (1 + 2 * l)) * ((-2 * l - 2 * l ^ 2) * (1 + l)) * inner ℝ w u
        + 2 * ((1 + l) * (1 + 2 * l)) * ((-2 - 4 * l - 2 * l ^ 2) * (1 + l)) * inner ℝ w v
        + 2 * ((1 + l) * (1 + 2 * l)) * ((-1 - 2 * l) * (1 + 2 * l)) * inner ℝ w c
        + ((l - 2 * l ^ 2) * (1 + 2 * l)) ^ 2 * inner ℝ a a
        + 2 * ((l - 2 * l ^ 2) * (1 + 2 * l)) * ((-2 - 4 * l) * (1 + 2 * l)) * inner ℝ a b
        + 2 * ((l - 2 * l ^ 2) * (1 + 2 * l)) * ((-2 * l - 2 * l ^ 2) * (1 + l)) * inner ℝ a u
        + 2 * ((l - 2 * l ^ 2) * (1 + 2 * l)) * ((-2 - 4 * l - 2 * l ^ 2) * (1 + l)) * inner ℝ a v
        + 2 * ((l - 2 * l ^ 2) * (1 + 2 * l)) * ((-1 - 2 * l) * (1 + 2 * l)) * inner ℝ a c
        + ((-2 - 4 * l) * (1 + 2 * l)) ^ 2 * inner ℝ b b
        + 2 * ((-2 - 4 * l) * (1 + 2 * l)) * ((-2 * l - 2 * l ^ 2) * (1 + l)) * inner ℝ b u
        + 2 * ((-2 - 4 * l) * (1 + 2 * l)) * ((-2 - 4 * l - 2 * l ^ 2) * (1 + l)) * inner ℝ b v
        + 2 * ((-2 - 4 * l) * (1 + 2 * l)) * ((-1 - 2 * l) * (1 + 2 * l)) * inner ℝ b c
        + ((-2 * l - 2 * l ^ 2) * (1 + l)) ^ 2 * inner ℝ u u
        + 2 * ((-2 * l - 2 * l ^ 2) * (1 + l)) * ((-2 - 4 * l - 2 * l ^ 2) * (1 + l)) * inner ℝ u v
        + 2 * ((-2 * l - 2 * l ^ 2) * (1 + l)) * ((-1 - 2 * l) * (1 + 2 * l)) * inner ℝ u c
        + ((-2 - 4 * l - 2 * l ^ 2) * (1 + l)) ^ 2 * inner ℝ v v
        + 2 * ((-2 - 4 * l - 2 * l ^ 2) * (1 + l)) * ((-1 - 2 * l) * (1 + 2 * l)) * inner ℝ v c
        + ((-1 - 2 * l) * (1 + 2 * l)) ^ 2 * inner ℝ c c := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm a w, real_inner_comm b w, real_inner_comm u w, real_inner_comm v w,
        real_inner_comm c w, real_inner_comm b a, real_inner_comm u a, real_inner_comm v a,
        real_inner_comm c a, real_inner_comm u b, real_inner_comm v b, real_inner_comm c b,
        real_inner_comm v u, real_inner_comm c u, real_inner_comm c v]
    ring
  have hexp_uv : ‖u - v‖ ^ 2 = inner ℝ u u - 2 * inner ℝ u v + inner ℝ v v := by
    rw [← real_inner_self_eq_norm_sq (u - v)]
    simp only [inner_sub_left, inner_sub_right, real_inner_comm v u]
    ring
  simp only [mul_add, mul_sub]
  rw [hz0_sc, huv_sc, hexp_z0_sc, hexp_uv]
  dsimp only [r, x, y, xx, yy, p, q]
  simp only [← real_inner_self_eq_norm_sq, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_right,
      real_inner_comm a w, real_inner_comm b w, real_inner_comm u w, real_inner_comm v w,
      real_inner_comm c w, real_inner_comm b a, real_inner_comm u a, real_inner_comm v a,
      real_inner_comm c a, real_inner_comm u b, real_inner_comm v b, real_inner_comm c b,
      real_inner_comm v u, real_inner_comm c u, real_inner_comm c v]
  have hl1' : l + 1 ≠ 0 := by rwa [add_comm]
  have hl2' : 1 + l * 2 ≠ 0 := by rwa [mul_comm]
  have hl2'' : l * 2 + 1 ≠ 0 := by rwa [add_comm]
  have hl2''' : 2 * l + 1 ≠ 0 := by rwa [add_comm]
  field_simp [hl1, hl1', hl2, hl2', hl2'', hl2''']
  ring

/-- Exact `N = 2` canonical bound on `37/25 ≤ λ ≤ (1 + √5) / 2` and `r ≤ 373 / 204`.
Uses the block decomposition into:
- 7 smooth `f` cocoercivity slacks + 3 nonsmooth `g` convexity slacks,
- the eliminated `w_0` square `‖z_0‖^2`,
- the rank-1 nonsmooth proximal block `κ_prox(λ) ‖ξ_0 - ξ_1‖^2` vanishing at `λ = φ`,
- the exact 3-pivot `L D Lᵀ` factorization of the `3 × 3` smooth block `B(λ)` certified
  positive across `[37/25, 5/3]` via Bernstein positivity of `(P₀, Q₁, Q₂)`. -/
theorem canonical_two_step_golden_bound (C : CanonicalDrs H)
    (hr : C.r ≤ 373 / 204)
    (hlo : 37 / 25 ≤ C.lam) (hphi : C.lam ≤ (1 + Real.sqrt 5) / 2) :
    4 * (1 + C.lam) * (C.f (C.y 1) + C.g (C.y 1)) ≤ ‖C.w 0‖ ^ 2 := by
  let C' := C.widenSmooth hr
  set l := C'.lam
  set r := C'.r
  have hr_eq : r = 373 / 204 := rfl
  have hl_eq : l = C.lam := rfl
  rw [← hl_eq] at hlo hphi
  have hl_pos : 0 < l := C'.hlam
  have hl_hi : l ≤ 5 / 3 := le_trans hphi (le_of_lt phi_lt_5_3)
  have hl1 : 1 + l ≠ 0 := by linarith
  have hl2 : 1 + 2 * l ≠ 0 := by linarith
  set w := C'.w 0
  set x := C'.x 0
  set y := C'.y 0
  set xx := C'.x 1
  set yy := C'.y 1
  set a := C'.a 0
  set b := C'.a 1
  set u := C'.ξ 0
  set v := C'.ξ 1
  set c := C'.grad yy
  have hx : x = w - a := by dsimp [x, w, a]; rw [C'.hx_def 0]
  have hy : y = x - a - u := by dsimp [y, x, a, u]; rw [C'.hy_def 0, C'.hx_def 0, two_smul]; abel
  have hxx : xx = w - l • (a + u) - b := by
    dsimp [xx, w, l, a, u, b]
    have hd0 : C'.d 0 = a + u := C'.d_eq_a_add_xi 0
    rw [C'.hx_def 1, C'.hw_upd 0, hd0]
  have hyy : yy = xx - b - v := by
    have hx1 : C'.w 1 = C'.x 1 + C'.a 1 := by rw [C'.hx_def 1]; abel
    have h1 : C'.y 1 = C'.x 1 - C'.a 1 - C'.ξ 1 := by
      rw [C'.hy_def 1, hx1, two_smul]; abel
    simpa [yy, xx, b, v] using h1
  set p := 4 * l * (1 + l) / (1 + 2 * l)
  set q := 4 * (1 + l) - p
  have hp_nn : 0 ≤ p := by dsimp [p]; positivity
  have hq_nn : 0 ≤ q := by
    have hq_eq : q = 4 * (1 + l) ^ 2 / (1 + 2 * l) := by
      dsimp [q, p]; rw [eq_div_iff hl2, sub_mul, div_mul_cancel₀ _ hl2]; ring
    rw [hq_eq]; positivity
  have hw01_nn : 0 ≤ 2 * l * (2 * l - 1) / (1 + l) := by
    have h2l : 0 ≤ 2 * l - 1 := by linarith
    positivity
  have hw02_nn : 0 ≤ 4 * (2 * l + 1) / (1 + l) := by positivity
  have hw03_nn : 0 ≤ 2 * (2 * l + 1) / (1 + l) := by positivity
  have hw12_nn : 0 ≤ 4 / (1 + l) := by positivity
  have hw13_nn : 0 ≤ 2 / (1 + l) := by positivity
  have hw21_nn : 0 ≤ 4 * (2 - l) := by linarith
  have hw23_nn : 0 ≤ 4 * l := by positivity
  set κ := 4 * l * (1 + l) * (1 + l - l ^ 2) / (1 + 2 * l) ^ 2
  have hκ_nn : 0 ≤ κ := by
    have hgf : 0 ≤ 1 + l - l ^ 2 := golden_factor_nonneg (le_of_lt hl_pos) hphi
    dsimp [κ]; positivity
  have hsg1 : 0 ≤ inner ℝ u y - C'.g y := C'.I_nonneg 0
  have hsg2 : 0 ≤ inner ℝ v yy - C'.g yy := C'.I_nonneg 1
  have hsg3 : 0 ≤ C'.g y - C'.g yy - inner ℝ v (y - yy) := by
    have := (C'.hy_sub 1).2 y (C'.hy_sub 0).1; linarith
  have hsf01 : 0 ≤ inner ℝ a x - C'.f x - (1 / (2 * r)) * ‖a‖ ^ 2 := by
    dsimp only [a, x, r]
    have := C'.J_cocoercive (C'.x 0); rw [← C'.ha_def 0] at this; exact sub_nonneg.mpr this
  have hsf02 : 0 ≤ inner ℝ b xx - C'.f xx - (1 / (2 * r)) * ‖b‖ ^ 2 := by
    dsimp only [b, xx, r]
    have := C'.J_cocoercive (C'.x 1); rw [← C'.ha_def 1] at this; exact sub_nonneg.mpr this
  have hsf03 : 0 ≤ inner ℝ c yy - C'.f yy - (1 / (2 * r)) * ‖c‖ ^ 2 := by
    dsimp only [c, yy, r]
    have := C'.J_cocoercive (C'.y 1); exact sub_nonneg.mpr this
  have hsf10 : 0 ≤ C'.f x - (1 / (2 * r)) * ‖a‖ ^ 2 := by
    dsimp only [x, a, r]
    have := C'.f_cocoercive_zero (C'.x 0); rw [← C'.ha_def 0] at this; exact sub_nonneg.mpr this
  have hsf12 : 0 ≤ C'.f x - C'.f xx - inner ℝ b (x - xx) - (1 / (2 * r)) * ‖a - b‖ ^ 2 := by
    dsimp only [x, xx, a, b, r]
    have := C'.hf.2 (C'.x 0) (C'.x 1); rw [← C'.ha_def 0, ← C'.ha_def 1] at this; linarith
  have hsf13 : 0 ≤ C'.f x - C'.f yy - inner ℝ c (x - yy) - (1 / (2 * r)) * ‖a - c‖ ^ 2 := by
    dsimp only [x, yy, a, c, r]
    have := C'.hf.2 (C'.x 0) (C'.y 1); rw [← C'.ha_def 0] at this; linarith
  have hsf21 : 0 ≤ C'.f xx - C'.f x - inner ℝ a (xx - x) - (1 / (2 * r)) * ‖b - a‖ ^ 2 := by
    dsimp only [xx, x, a, b, r]
    have := C'.hf.2 (C'.x 1) (C'.x 0); rw [← C'.ha_def 0, ← C'.ha_def 1] at this; linarith
  have hsf23 : 0 ≤ C'.f xx - C'.f yy - inner ℝ c (xx - yy) - (1 / (2 * r)) * ‖b - c‖ ^ 2 := by
    dsimp only [xx, yy, b, c, r]
    have := C'.hf.2 (C'.x 1) (C'.y 1); rw [← C'.ha_def 1] at this; linarith
  have hblock := smooth_3x3_ldlt_nonneg hlo hl_hi a b c
  have hid := two_step_golden_algebraic_identity l hl1 hl2 w a b u v c (C'.f x) (C'.f xx) (C'.f yy) (C'.g y) (C'.g yy)
  dsimp only at hid
  rw [← hx, ← hy, ← hxx, ← hyy, ← hr_eq] at hid
  have hrem : 0 ≤ ‖w‖ ^ 2 - 4 * (1 + l) * (C'.f yy + C'.g yy) := by
    rw [hid]
    have ht1 : 0 ≤ (2 * l * (2 * l - 1) / (1 + l)) * (inner ℝ a x - C'.f x - (1 / (2 * r)) * ‖a‖ ^ 2) :=
      mul_nonneg hw01_nn hsf01
    have ht2 : 0 ≤ (4 * (2 * l + 1) / (1 + l)) * (inner ℝ b xx - C'.f xx - (1 / (2 * r)) * ‖b‖ ^ 2) :=
      mul_nonneg hw02_nn hsf02
    have ht3 : 0 ≤ (2 * (2 * l + 1) / (1 + l)) * (inner ℝ c yy - C'.f yy - (1 / (2 * r)) * ‖c‖ ^ 2) :=
      mul_nonneg hw03_nn hsf03
    have ht4 : 0 ≤ 2 * (C'.f x - (1 / (2 * r)) * ‖a‖ ^ 2) := by linarith
    have ht5 : 0 ≤ (4 / (1 + l)) * (C'.f x - C'.f xx - inner ℝ b (x - xx) - (1 / (2 * r)) * ‖a - b‖ ^ 2) :=
      mul_nonneg hw12_nn hsf12
    have ht6 : 0 ≤ (2 / (1 + l)) * (C'.f x - C'.f yy - inner ℝ c (x - yy) - (1 / (2 * r)) * ‖a - c‖ ^ 2) :=
      mul_nonneg hw13_nn hsf13
    have ht7 : 0 ≤ (4 * (2 - l)) * (C'.f xx - C'.f x - inner ℝ a (xx - x) - (1 / (2 * r)) * ‖b - a‖ ^ 2) :=
      mul_nonneg hw21_nn hsf21
    have ht8 : 0 ≤ (4 * l) * (C'.f xx - C'.f yy - inner ℝ c (xx - yy) - (1 / (2 * r)) * ‖b - c‖ ^ 2) :=
      mul_nonneg hw23_nn hsf23
    have htg1 : 0 ≤ p * (inner ℝ u y - C'.g y) := mul_nonneg hp_nn hsg1
    have htg2 : 0 ≤ q * (inner ℝ v yy - C'.g yy) := mul_nonneg hq_nn hsg2
    have htg3 : 0 ≤ p * (C'.g y - C'.g yy - inner ℝ v (y - yy)) := mul_nonneg hp_nn hsg3
    have hq0 : 0 ≤ ‖w + ((l - 2 * l ^ 2) / (1 + l)) • a
        + ((-2 - 4 * l) / (1 + l)) • b
        + ((-2 * l - 2 * l ^ 2) / (1 + 2 * l)) • u
        + ((-2 - 4 * l - 2 * l ^ 2) / (1 + 2 * l)) • v
        + ((-1 - 2 * l) / (1 + l)) • c‖ ^ 2 := sq_nonneg _
    have hqk : 0 ≤ κ * ‖u - v‖ ^ 2 := mul_nonneg hκ_nn (sq_nonneg _)
    dsimp only [p, q, κ] at htg1 htg2 htg3 hqk
    linarith
  change 4 * (1 + l) * (C'.f yy + C'.g yy) ≤ ‖w‖ ^ 2
  linarith

/-- Exact `N = 2` bound across ALL real Hilbert spaces `H`, ALL `0 < γL ≤ 2√2 - 1`,
and ALL `37/25 ≤ λ ≤ φ = (1 + √5) / 2`. -/
theorem drs_two_step_golden_bound (O : DrsOrbit H)
    (hr : O.γ * O.L ≤ 2 * Real.sqrt 2 - 1)
    (hlo : 37 / 25 ≤ O.lam) (hphi : O.lam ≤ (1 + Real.sqrt 5) / 2) :
    O.f (O.y 1) + O.g (O.y 1) - (O.f O.s + O.g O.s)
      ≤ ‖O.w 0 - O.wStar‖ ^ 2 / (4 * O.γ * (1 + O.lam)) := by
  have hr_cap : O.toCanonical.r ≤ 373 / 204 := le_trans hr (le_of_lt r_star_lt_373_204)
  have hcan := canonical_two_step_golden_bound O.toCanonical hr_cap hlo hphi
  have h := O.bound_of_canonical 1 (by simpa using hcan)
  simpa using h

end TwoStepGolden

end DrsConjecture
