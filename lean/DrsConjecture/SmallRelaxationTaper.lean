import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DrsConjecture

/-- Short horizons use a taper that vanishes no later than the pole of
the backward anchor weight. This guarantees decreasing summation weights. -/
noncomputable def smallTaperWeight (c τ H t : ℝ) : ℝ :=
  c * max 0 (1-t/min τ H)

noncomputable def smallTaperTheta (c τ H t : ℝ) : ℝ :=
  smallTaperWeight c τ H t / (H-t)

theorem smallTaper_antitone {c τ H x y : ℝ} (hc : 0 ≤ c) (hτ : 0 < τ)
    (hH : 0 < H) (hxy : x ≤ y) (hy : y < H) :
    smallTaperTheta c τ H y ≤ smallTaperTheta c τ H x := by
  let d := min τ H
  have hd : 0 < d := lt_min hτ hH
  have hdH : d ≤ H := min_le_right _ _
  have hxH : 0 < H-x := by linarith
  have hyH : 0 < H-y := by linarith
  change c * max 0 (1-y/d) / (H-y) ≤ c * max 0 (1-x/d) / (H-x)
  by_cases hdy : d ≤ y
  · rw [max_eq_left (by have := (le_div_iff₀ hd).mpr (by linarith : 1*d ≤ y); linarith : 1-y/d ≤ 0),
      mul_zero, zero_div]
    positivity
  have hy' : 0 ≤ 1-y/d := by have := (div_le_iff₀ hd).mpr (by linarith : y ≤ 1*d); linarith
  have hx' : 0 ≤ 1-x/d := by have := (div_le_iff₀ hd).mpr (by linarith : x ≤ 1*d); linarith
  rw [max_eq_right hy', max_eq_right hx', div_le_div_iff₀ hyH hxH]
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  field_simp [hd.ne']
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hdH)]

theorem smallTaper_le_original {c τ H t : ℝ} (hc : 0 ≤ c) (hτ : 0 < τ) (hH : 0 < H)
    (ht : 0 ≤ t) : smallTaperWeight c τ H t ≤ c * max 0 (1-t/τ) := by
  apply mul_le_mul_of_nonneg_left _ hc
  apply max_le_max_left
  have h := div_le_div_of_nonneg_left ht (lt_min hτ hH) (min_le_left τ H)
  linarith

/-- Maximum loss in the diagonal dissipation when clipping the two tapers
whose cutoff can exceed the anchor weight. No loss occurs once 2+2T ≥ τ. -/
theorem smallTaper_short_loss {t T τ a : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hshort : 2+2*T ≤ τ) (hcase : (τ = 11/4 ∧ a = 3) ∨ (τ = 16/7 ∧ a = 13/4)) :
    a*((1-t/τ)-(1-t/(2+2*T))) ≤ 1/25 := by
  have hT := ht.trans htT
  have hH : 0 < 2+2*T := by linarith
  have hτ : 0 < τ := hH.trans_le hshort
  have ha : 0 ≤ a := by rcases hcase with h|h <;> rw [h.2] <;> norm_num
  have bound : t*(τ-(2+2*T)) ≤ T*(τ-(2+2*T)) := by
    exact mul_le_mul_of_nonneg_right htT (sub_nonneg.mpr hshort)
  have e : a*((1-t/τ)-(1-t/(2+2*T))) = a*(t*(τ-(2+2*T)))/(τ*(2+2*T)) := by
    field_simp [hτ.ne',hH.ne']; ring
  rw [e, div_le_iff₀ (mul_pos hτ hH)]
  apply le_trans (mul_le_mul_of_nonneg_left bound ha)
  rcases hcase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · nlinarith only [sq_nonneg (T-203/1200)]
  · nlinarith only [sq_nonneg (T-1/16)]

end DrsConjecture
