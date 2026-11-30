import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DrsConjecture

/-- The ratio of two backward anchor weights increases when the anchor time
is rounded up and the relaxation is rounded down. -/
theorem small_anchor_ratio {X Y l lo i m : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y)
    (hlo : 0 ≤ lo) (hl : lo ≤ l) (hi : i ≤ m) (hx : 0 < X-i*l) (hy : 0 < Y-i*lo) :
    (X-m*l)/(X-i*l) ≤ (Y-m*lo)/(Y-i*lo) := by
  rw [div_le_div_iff₀ hx hy]
  have hprod : X*lo ≤ Y*l := mul_le_mul hXY hl hlo (hX.trans hXY)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hprod)]

/-- Pointwise diagonal and quadratic row enclosures before applying an
anchor lower bound or a ratio of two anchor weights. -/
theorem small_local_row_majorant {n l hi H θ b β W : ℝ}
    (hn : 0 < n) (hl : 0 ≤ l) (hlhi : l ≤ hi) (hH : 0 < H)
    (hθ : 0 ≤ θ) (hw : θ*H ≤ W) (hβ : 0 < β) (hb : n*β ≤ b) :
    (θ*(n*l))/b ≤ W*hi/(H*β) ∧
    (θ*(n*l))^2/b ≤ (W^2*n*hi^2/β)/H^2 := by
  have hb0 := (mul_pos hn hβ).trans_le hb
  have hW := (mul_nonneg hθ hH.le).trans hw
  have hhi := hl.trans hlhi
  have hnum := mul_le_mul hw hlhi hl hW
  have hn' : θ*(n*l)*H ≤ n*(W*hi) := by
    nlinarith only [mul_le_mul_of_nonneg_left hnum hn.le]
  have hz : 0 ≤ θ*(n*l) := by positivity
  constructor
  · rw [div_le_div_iff₀ hb0 (mul_pos hH hβ)]
    nlinarith only [mul_le_mul_of_nonneg_right hn' hβ.le,
      mul_le_mul_of_nonneg_left hb (mul_nonneg hW hhi)]
  · have hsq := (sq_le_sq₀ (mul_nonneg hz hH.le) (by positivity)).mpr hn'
    rw [div_div, div_le_div_iff₀ hb0 (mul_pos hβ (sq_pos_of_pos hH))]
    have hx := mul_le_mul_of_nonneg_left hb (show 0 ≤ W^2*n*hi^2 by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right hsq hβ.le, hx]

end DrsConjecture
