import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact outward rounding used by the small-relaxation budget certificates.
The grid and the strict square-root enclosure agree with
`verifier/small_relaxation.py`. All lemmas in this file are kernel proofs. -/

namespace DrsConjecture.SmallNumerics

def grid : ℚ := 100000000

def upper (x : ℚ) : ℚ := (⌈x * grid⌉ : ℤ) / grid

def upperSqrt (x : ℚ) : ℚ := ((Nat.sqrt ⌊x * grid ^ 2⌋₊ + 1 : ℕ) : ℚ) / grid

theorem le_upper (x : ℚ) : x ≤ upper x := by
  unfold upper
  apply (le_div_iff₀ (by norm_num [grid] : (0 : ℚ) < grid)).2
  exact Int.le_ceil _

theorem upper_nonneg {x : ℚ} (hx : 0 ≤ x) : 0 ≤ upper x := hx.trans (le_upper x)

theorem upperSqrt_nonneg (x : ℚ) : 0 ≤ upperSqrt x := by
  unfold upperSqrt grid
  positivity

theorem lt_upperSqrt_sq (x : ℚ) : x < upperSqrt x ^ 2 := by
  have hf := Nat.lt_floor_add_one (x * grid ^ 2)
  have hs : ⌊x * grid ^ 2⌋₊ + 1 ≤ (Nat.sqrt ⌊x * grid ^ 2⌋₊ + 1) ^ 2 :=
    Nat.lt_succ_sqrt' _
  have hs' : (⌊x * grid ^ 2⌋₊ : ℚ) + 1 ≤
      ((Nat.sqrt ⌊x * grid ^ 2⌋₊ + 1 : ℕ) : ℚ) ^ 2 := by exact_mod_cast hs
  unfold upperSqrt
  rw [div_pow]
  apply (lt_div_iff₀ (by norm_num [grid] : (0 : ℚ) < grid ^ 2)).2
  exact hf.trans_le hs'

theorem le_upperSqrt_sq (x : ℚ) : x ≤ upperSqrt x ^ 2 := (lt_upperSqrt_sq x).le

theorem real_le_upper (x : ℚ) : (x : ℝ) ≤ (upper x : ℝ) := by
  exact_mod_cast le_upper x

theorem real_sqrt_le_upperSqrt (x : ℚ) : Real.sqrt (x : ℝ) ≤ (upperSqrt x : ℝ) := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact_mod_cast upperSqrt_nonneg x
  · exact_mod_cast le_upperSqrt_sq x

def kappa (t r : ℚ) : ℚ :=
  (t ^ 3 + (10 - 2 * r) * t ^ 2 + 2 * (11 - 3 * r - r ^ 2) * t +
    2 * (8 - (1 + r) ^ 2)) /
  (t ^ 3 + (10 + r) * t ^ 2 + (22 + 4 * r) * t + 14 + 4 * r)

end DrsConjecture.SmallNumerics
