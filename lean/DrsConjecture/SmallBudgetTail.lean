import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DrsConjecture.SmallNumerics

open Finset

/-- A finite telescoping form of the tail estimate; no infinite-series
assumption is needed for a trajectory with any finite terminal horizon. -/
theorem sum_tail_inv_prod_le (n K : ℕ) (hn : 0 < n) (hK : n ≤ K) :
    (∑ i ∈ Ico n K, (1 : ℝ) / ((i : ℝ) * ((i : ℝ)+1))) ≤ 1/(n : ℝ) := by
  have hterm (i : ℕ) (hi : i ∈ Ico n K) :
      (1 : ℝ) / ((i : ℝ) * ((i : ℝ)+1)) = 1/(i : ℝ) - 1/((i+1 : ℕ) : ℝ) := by
    have hi0 : (0 : ℝ) < i := by exact_mod_cast (lt_of_lt_of_le hn (mem_Ico.mp hi).1)
    have hi1 : (0 : ℝ) < (i : ℝ)+1 := by positivity
    push_cast
    field_simp [hi0.ne', hi1.ne']
    ring
  have hsum := sum_Ico_sub (fun i : ℕ => (1 : ℝ)/(i : ℝ)) hK
  have heq : (∑ i ∈ Ico n K, (1 : ℝ) / ((i : ℝ) * ((i : ℝ)+1))) =
      -∑ i ∈ Ico n K, ((1 : ℝ)/((i+1 : ℕ) : ℝ) - 1/(i : ℝ)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [hterm i hi]
    ring
  rw [heq, hsum]
  have hnonneg : (0 : ℝ) ≤ 1/(K : ℝ) := by positivity
  linarith

theorem sum_tail_inv_sq_le (n K : ℕ) (hn : 0 < n) (hK : n ≤ K) :
    (∑ i ∈ Ico n K, (1 : ℝ) / ((i : ℝ)+1)^2) ≤ 1/(n : ℝ) := by
  apply le_trans (sum_le_sum fun i hi => ?_) (sum_tail_inv_prod_le n K hn hK)
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (lt_of_lt_of_le hn (mem_Ico.mp hi).1)
  apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hi0 (by positivity))
  nlinarith

/-- Used for the SB tail after all taper weights have vanished. -/
theorem sum_tail_budget_le (n K : ℕ) (hn : 0 < n) (hK : n ≤ K)
    (a b : ℕ → ℝ) (A d : ℝ) (hA : 0 ≤ A) (hd : 0 < d)
    (ha : ∀ i ∈ Ico n K, a i ≤ A)
    (hb : ∀ i ∈ Ico n K, d*(i : ℝ)*((i : ℝ)+1) ≤ b i) :
    (∑ i ∈ Ico n K, a i / b i) ≤ A/(d*(n : ℝ)) := by
  have hstep (i : ℕ) (hi : i ∈ Ico n K) :
      a i / b i ≤ (A/d) * (1/((i : ℝ)*((i : ℝ)+1))) := by
    have hi0 : (0 : ℝ) < i := by exact_mod_cast (lt_of_lt_of_le hn (mem_Ico.mp hi).1)
    have hlo : 0 < d*(i : ℝ)*((i : ℝ)+1) := by positivity
    have hbi := hlo.trans_le (hb i hi)
    calc
      _ ≤ A / b i := div_le_div_of_nonneg_right (ha i hi) hbi.le
      _ ≤ A/(d*(i : ℝ)*((i : ℝ)+1)) := div_le_div_of_nonneg_left hA hlo (hb i hi)
      _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
  calc
    _ ≤ ∑ i ∈ Ico n K, (A/d) * (1/((i : ℝ)*((i : ℝ)+1))) := sum_le_sum hstep
    _ = (A/d) * ∑ i ∈ Ico n K, (1 : ℝ)/((i : ℝ)*((i : ℝ)+1)) := by rw [mul_sum]
    _ ≤ (A/d) * (1/(n : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_tail_inv_prod_le n K hn hK) (div_nonneg hA hd.le)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- The SD denominator is quadratic, and admits the same conservative tail. -/
theorem sum_tail_square_budget_le (n K : ℕ) (hn : 0 < n) (hK : n ≤ K)
    (a b : ℕ → ℝ) (A d : ℝ) (hA : 0 ≤ A) (hd : 0 < d)
    (ha : ∀ i ∈ Ico n K, a i ≤ A)
    (hb : ∀ i ∈ Ico n K, d*((i : ℝ)+1)^2 ≤ b i) :
    (∑ i ∈ Ico n K, a i / b i) ≤ A/(d*(n : ℝ)) := by
  apply sum_tail_budget_le n K hn hK a b A d hA hd ha
  intro i hi
  apply le_trans _ (hb i hi)
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  nlinarith

end DrsConjecture.SmallNumerics
