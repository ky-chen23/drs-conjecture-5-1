import DrsConjecture.GramKernel
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped RealInnerProductSpace
open Finset

namespace DrsConjecture

/-- Strictly upper triangular pairs of a finite trajectory. -/
def smallStrictPairs (K : ℕ) : Finset (Fin K × Fin K) :=
  univ.filter (fun ij => ij.1 < ij.2)

/-- Upper triangular pairs, including the diagonal. -/
def smallUpperPairs (K : ℕ) : Finset (Fin K × Fin K) :=
  univ.filter (fun ij => ij.1 ≤ ij.2)

noncomputable def smallBudgetZ {K : ℕ} (b z : Fin K → ℝ) : ℝ := ∑ i, z i ^ 2 / b i

noncomputable def smallBudgetSB {K : ℕ} (b z : Fin K → ℝ) : ℝ :=
  ∑ ij ∈ smallStrictPairs K, z ij.1 ^ 2 / (b ij.1 * b ij.2)

noncomputable def smallBudgetSD {K : ℕ} (b p z h : Fin K → ℝ) : ℝ :=
  ∑ ij ∈ smallUpperPairs K, h ij.2 ^ 2 * z ij.1 ^ 2 / (b ij.1 * p ij.2)

theorem small_strict_pairs_sum {K : ℕ} (f : Fin K → Fin K → ℝ) :
    (∑ ij ∈ smallStrictPairs K, f ij.1 ij.2) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
  simp only [smallStrictPairs, sum_filter, Fintype.sum_prod_type]

theorem small_upper_pairs_sum {K : ℕ} (f : Fin K → Fin K → ℝ) :
    (∑ ij ∈ smallUpperPairs K, f ij.1 ij.2) =
      ∑ i, ∑ j, if i ≤ j then f i j else 0 := by
  simp only [smallUpperPairs, sum_filter, Fintype.sum_prod_type]

theorem small_strict_product_sum_le {K : ℕ} (x : Fin K → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    2 * (∑ ij ∈ smallStrictPairs K, x ij.1 * x ij.2) ≤ (∑ i, x i) ^ 2 := by
  rw [small_strict_pairs_sum (fun i j => x i*x j)]
  have hswap : (∑ i, ∑ j, if i < j then x i * x j else 0) =
      ∑ i, ∑ j, if j < i then x i * x j else 0 := by
    rw [sum_comm]
    simp only [mul_comm]
  calc
    _ = ∑ i, ∑ j,
        ((if i < j then x i*x j else 0) + (if j < i then x i*x j else 0)) := by
      simp only [sum_add_distrib]
      rw [← hswap]
      ring
    _ ≤ ∑ i, ∑ j, x i*x j := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      by_cases hij : i < j
      · simp [hij, not_lt.mpr hij.le]
      · by_cases hji : j < i
        · simp [hij, hji]
        · simp only [hij, hji, if_false, zero_add]
          exact mul_nonneg (hx i) (hx j)
    _ = (∑ i, x i)^2 := by simp only [← mul_sum, ← sum_mul]; ring

theorem small_upper_product_sum_le {K : ℕ} (x y : Fin K → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) :
    (∑ ij ∈ smallUpperPairs K, x ij.1*y ij.2) ≤ (∑ i, x i)*(∑ j, y j) := by
  rw [small_upper_pairs_sum (fun i j => x i*y j), sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (hx i) (hy j)

/-- A square bound gives the precise Young budget used for each cross block. -/
theorem small_young_of_sq_le {a u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : a^2 ≤ u*v) : a ≤ u/4+v := by
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [sq_nonneg (u/4-v)]

variable {H : Type*} [NormedAddCommGroup H]

theorem small_norm_sum_sq_le {K : ℕ} (b z : Fin K → ℝ) (B : Fin K → H)
    (hb : ∀ i, 0 < b i) :
    (∑ i, z i * ‖B i‖)^2 ≤ smallBudgetZ b z * (∑ i, b i*‖B i‖^2) := by
  apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
    univ (r := fun i => z i*‖B i‖) (f := fun i => z i^2/b i)
    (g := fun i => b i*‖B i‖^2)
  · intro i _; exact div_nonneg (sq_nonneg _) (hb i).le
  · intro i _; exact mul_nonneg (hb i).le (sq_nonneg _)
  · intro i _
    field_simp [(hb i).ne']

theorem small_BB_norm_sum_le {K : ℕ} (b z : Fin K → ℝ) (B : Fin K → H)
    (hb : ∀ i, 0 < b i) :
    (∑ ij ∈ smallStrictPairs K, z ij.1*‖B ij.1‖*‖B ij.2‖) ≤
      Real.sqrt (smallBudgetSB b z / 2) * (∑ i, b i*‖B i‖^2) := by
  let X := ∑ i, b i*‖B i‖^2
  have hX : 0 ≤ X := sum_nonneg (fun i _ => mul_nonneg (hb i).le (sq_nonneg _))
  have hsb : 0 ≤ smallBudgetSB b z := by
    unfold smallBudgetSB
    exact sum_nonneg (fun ij _ => div_nonneg (sq_nonneg _) (mul_pos (hb _) (hb _)).le)
  have hc := sum_sq_le_sum_mul_sum_of_sq_eq_mul (smallStrictPairs K)
    (r := fun ij => z ij.1*‖B ij.1‖*‖B ij.2‖)
    (f := fun ij => z ij.1^2/(b ij.1*b ij.2))
    (g := fun ij => (b ij.1*‖B ij.1‖^2)*(b ij.2*‖B ij.2‖^2))
    (fun ij _ => div_nonneg (sq_nonneg _) (mul_pos (hb _) (hb _)).le)
    (fun ij _ => mul_nonneg (mul_nonneg (hb _).le (sq_nonneg _))
      (mul_nonneg (hb _).le (sq_nonneg _)))
    (fun ij _ => by field_simp [(hb ij.1).ne', (hb ij.2).ne'])
  have ht := small_strict_product_sum_le (fun i => b i*‖B i‖^2)
    (fun i => mul_nonneg (hb i).le (sq_nonneg _))
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hX)
  rw [mul_pow, Real.sq_sqrt (div_nonneg hsb (by norm_num))]
  have hmul := mul_le_mul_of_nonneg_left ht hsb
  dsimp only [X]
  change _ ≤ smallBudgetSB b z * _ at hc
  nlinarith only [hc, hmul]

theorem small_BD_norm_sum_le {K : ℕ} (b p z h : Fin K → ℝ)
    (B D : Fin K → H) (hb : ∀ i, 0 < b i) (hp : ∀ j, 0 < p j) :
    (∑ ij ∈ smallUpperPairs K, z ij.1*h ij.2*‖B ij.1‖*‖D ij.2‖) ≤
      (smallBudgetSD b p z h / 4) * (∑ i, b i*‖B i‖^2) + (∑ j, p j*‖D j‖^2) := by
  let X := ∑ i, b i*‖B i‖^2
  let Y := ∑ j, p j*‖D j‖^2
  have hX : 0 ≤ X := sum_nonneg (fun i _ => mul_nonneg (hb i).le (sq_nonneg _))
  have hY : 0 ≤ Y := sum_nonneg (fun j _ => mul_nonneg (hp j).le (sq_nonneg _))
  have hsd : 0 ≤ smallBudgetSD b p z h := by
    unfold smallBudgetSD
    exact sum_nonneg (fun ij _ => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_pos (hb _) (hp _)).le)
  have hc := sum_sq_le_sum_mul_sum_of_sq_eq_mul (smallUpperPairs K)
    (r := fun ij => z ij.1*h ij.2*‖B ij.1‖*‖D ij.2‖)
    (f := fun ij => h ij.2^2*z ij.1^2/(b ij.1*p ij.2))
    (g := fun ij => (b ij.1*‖B ij.1‖^2)*(p ij.2*‖D ij.2‖^2))
    (fun ij _ => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_pos (hb _) (hp _)).le)
    (fun ij _ => mul_nonneg (mul_nonneg (hb _).le (sq_nonneg _))
      (mul_nonneg (hp _).le (sq_nonneg _)))
    (fun ij _ => by field_simp [(hb ij.1).ne', (hp ij.2).ne'])
  have ht := small_upper_product_sum_le (fun i => b i*‖B i‖^2) (fun j => p j*‖D j‖^2)
    (fun i => mul_nonneg (hb i).le (sq_nonneg _)) (fun j => mul_nonneg (hp j).le (sq_nonneg _))
  have hmul := mul_le_mul_of_nonneg_left ht hsd
  change _ ≤ smallBudgetSD b p z h * _ at hc
  have hsq : (∑ ij ∈ smallUpperPairs K, z ij.1*h ij.2*‖B ij.1‖*‖D ij.2‖)^2 ≤
      (smallBudgetSD b p z h * X) * Y := by
    exact hc.trans (by dsimp only [X, Y]; nlinarith only [hmul])
  convert small_young_of_sq_le (mul_nonneg hsd hX) hY hsq using 1; ring

theorem small_q_norm_sum_le {K : ℕ} (b z : Fin K → ℝ) (B : Fin K → H)
    (q : H) (κ : ℝ) (hb : ∀ i, 0 < b i) (hκ : 0 < κ) :
    (∑ i, z i*‖B i‖) * ‖q‖ ≤
      (smallBudgetZ b z / (4*κ)) * (∑ i, b i*‖B i‖^2) + κ*‖q‖^2 := by
  let X := ∑ i, b i*‖B i‖^2
  have hX : 0 ≤ X := sum_nonneg (fun i _ => mul_nonneg (hb i).le (sq_nonneg _))
  have hZ : 0 ≤ smallBudgetZ b z := sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hb i).le)
  have hc := mul_le_mul_of_nonneg_right (small_norm_sum_sq_le b z B hb) (sq_nonneg ‖q‖)
  have hsq : ((∑ i, z i*‖B i‖)*‖q‖)^2 ≤
      (smallBudgetZ b z * X / κ) * (κ*‖q‖^2) := by
    rw [mul_pow]
    convert hc using 1; dsimp only [X]; field_simp [hκ.ne']
  convert small_young_of_sq_le (div_nonneg (mul_nonneg hZ hX) hκ.le)
    (mul_nonneg hκ.le (sq_nonneg _)) hsq using 1; ring

theorem small_upper_split {K : ℕ} (f : Fin K → Fin K → ℝ) :
    (∑ ij ∈ smallUpperPairs K, f ij.1 ij.2) =
      (∑ i, f i i) + ∑ ij ∈ smallStrictPairs K, f ij.1 ij.2 := by
  rw [small_upper_pairs_sum f, small_strict_pairs_sum f, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hpoint (j : Fin K) : (if i ≤ j then f i j else 0) =
      (if j = i then f i i else 0) + (if i < j then f i j else 0) := by
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, hij.le, ne_of_gt hij]
    · subst j; simp
    · simp [not_le.mpr hij, not_lt.mpr hij.le, ne_of_lt hij]
  simp_rw [hpoint, sum_add_distrib]
  simp

variable [InnerProductSpace ℝ H]

/-- The four Cauchy--Schwarz budgets control the full triangular Hilbert form. -/
theorem small_quadratic_budget {K : ℕ} (b p z h : Fin K → ℝ)
    (B D : Fin K → H) (q : H) (κ diag : ℝ)
    (hb : ∀ i, 0 < b i) (hp : ∀ j, 0 < p j)
    (hz : ∀ i, 0 ≤ z i) (hh : ∀ j, 0 ≤ h j) (hκ : 0 < κ)
    (hdiag : ∀ i, z i / b i ≤ diag)
    (hbudget : diag + Real.sqrt (smallBudgetSB b z / 2) +
      smallBudgetZ b z / (4*κ) + smallBudgetSD b p z h / 4 ≤ 1) :
    (∑ i, z i * inner ℝ (B i)
      (((univ.filter (fun j : Fin K => i ≤ j)).sum (fun j : Fin K => h j • D j + B j)) - q)) ≤
      (∑ i, b i*‖B i‖^2) + (∑ j, p j*‖D j‖^2) + κ*‖q‖^2 := by
  let X := ∑ i, b i*‖B i‖^2
  let Y := ∑ j, p j*‖D j‖^2
  have hX : 0 ≤ X := sum_nonneg (fun i _ => mul_nonneg (hb i).le (sq_nonneg _))
  have hd : (∑ i, z i*‖B i‖^2) ≤ diag*X := by
    dsimp only [X]
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ (hb i)).mp (hdiag i)) (sq_nonneg ‖B i‖)
    nlinarith only [h]
  have hBB := small_BB_norm_sum_le b z B hb
  have hBD := small_BD_norm_sum_le b p z h B D hb hp
  have hq := small_q_norm_sum_le b z B q κ hb hκ
  have hmajor :
      (∑ i, z i * inner ℝ (B i)
        (((univ.filter (fun j : Fin K => i ≤ j)).sum (fun j : Fin K => h j • D j + B j)) - q)) ≤
      (∑ ij ∈ smallUpperPairs K, z ij.1*h ij.2*‖B ij.1‖*‖D ij.2‖) +
      (∑ ij ∈ smallUpperPairs K, z ij.1*‖B ij.1‖*‖B ij.2‖) +
      (∑ i, z i*‖B i‖)*‖q‖ := by
    rw [small_upper_pairs_sum (fun i j => z i*h j*‖B i‖*‖D j‖),
      small_upper_pairs_sum (fun i j => z i*‖B i‖*‖B j‖), sum_mul,
      ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    simp only [inner_sub_right, inner_sum, inner_add_right, real_inner_smul_right,
      mul_sub, mul_sum]
    have hq' := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (abs_real_inner_le_norm (B i) q)) (hz i)
    have hc : (∑ j ∈ univ.filter (fun j : Fin K => i ≤ j),
        z i * (h j * inner ℝ (B i) (D j) + inner ℝ (B i) (B j))) ≤
        (∑ j, if i ≤ j then z i*h j*‖B i‖*‖D j‖ else 0) +
          ∑ j, if i ≤ j then z i*‖B i‖*‖B j‖ else 0 := by
      rw [← sum_add_distrib, sum_filter]
      apply sum_le_sum
      intro j _
      split_ifs with hij
      · have h1 := mul_le_mul_of_nonneg_left (real_inner_le_norm (B i) (D j))
          (mul_nonneg (hz i) (hh j))
        have h2 := mul_le_mul_of_nonneg_left (real_inner_le_norm (B i) (B j)) (hz i)
        nlinarith only [h1, h2]
      · simp
    nlinarith only [hc, hq']
  rw [small_upper_split (fun i j => z i*‖B i‖*‖B j‖)] at hmajor
  have hdiag_eq : (∑ i, z i*‖B i‖*‖B i‖) = ∑ i, z i*‖B i‖^2 := by
    apply sum_congr rfl
    intro i _
    ring
  rw [hdiag_eq] at hmajor
  have hm := mul_le_mul_of_nonneg_right hbudget hX
  dsimp only [X, Y] at hm hd
  nlinarith only [hmajor, hd, hBB, hBD, hq, hm]

theorem small_fin_tail_sum {V : Type*} [AddCommMonoid V] (f : ℕ → V) (K i : ℕ) :
    ((univ.filter (fun j : Fin K => i ≤ (j : ℕ))).sum (fun j : Fin K => f j)) =
      ∑ j ∈ Ico i K, f j := by
  rw [sum_filter, Fin.sum_univ_eq_sum_range (fun j => if i ≤ j then f j else 0)]
  have heq : (range K).filter (fun j => i ≤ j) = Ico i K := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico, and_comm]
  rw [← sum_filter, heq]

/-- Natural-number indexing of the triangular budget, matching the telescoped
trajectory identity on `Ico i K`. -/
theorem small_quadratic_budget_range (K : ℕ) (b p z h : ℕ → ℝ)
    (B D : ℕ → H) (q : H) (κ diag : ℝ)
    (hb : ∀ i < K, 0 < b i) (hp : ∀ j < K, 0 < p j)
    (hz : ∀ i < K, 0 ≤ z i) (hh : ∀ j < K, 0 ≤ h j) (hκ : 0 < κ)
    (hdiag : ∀ i < K, z i / b i ≤ diag)
    (hbudget : diag + Real.sqrt (smallBudgetSB (fun i : Fin K => b i) (fun i => z i) / 2) +
      smallBudgetZ (fun i : Fin K => b i) (fun i => z i) / (4*κ) +
      smallBudgetSD (fun i : Fin K => b i) (fun i => p i) (fun i => z i) (fun i => h i) / 4 ≤ 1) :
    (∑ i ∈ range K, z i * inner ℝ (B i)
      ((∑ j ∈ Ico i K, (h j • D j + B j)) - q)) ≤
      (∑ i ∈ range K, b i*‖B i‖^2) + (∑ j ∈ range K, p j*‖D j‖^2) + κ*‖q‖^2 := by
  have bound := small_quadratic_budget (fun i : Fin K => b i) (fun i => p i)
    (fun i => z i) (fun i => h i) (fun i => B i) (fun i => D i) q κ diag
    (fun i => hb i i.isLt) (fun i => hp i i.isLt) (fun i => hz i i.isLt)
    (fun i => hh i i.isLt) hκ (fun i => hdiag i i.isLt) hbudget
  have htail (i : Fin K) :
      ((univ.filter (fun j : Fin K => i ≤ j)).sum (fun j : Fin K => h j • D j + B j)) =
        ∑ j ∈ Ico (i : ℕ) K, (h j • D j + B j) := by
    simpa only [Fin.le_def] using small_fin_tail_sum (fun j => h j • D j + B j) K i
  simp_rw [htail] at bound
  rw [Fin.sum_univ_eq_sum_range (fun i => z i * inner ℝ (B i)
    ((∑ j ∈ Ico i K, (h j • D j + B j)) - q)),
    Fin.sum_univ_eq_sum_range (fun i => b i*‖B i‖^2),
    Fin.sum_univ_eq_sum_range (fun j => p j*‖D j‖^2)] at bound
  exact bound


/-- Squared Frobenius budget including the diagonal. -/
noncomputable def smallBudgetSF {K : ℕ} (b z : Fin K → ℝ) : ℝ :=
  ∑ ij ∈ smallUpperPairs K, z ij.1^2/(b ij.1*b ij.2)

omit [InnerProductSpace ℝ H] in
 theorem small_BB_frobenius_sum_le {K : ℕ} (b z : Fin K → ℝ) (B : Fin K → H)
    (hb : ∀ i, 0 < b i) :
    (∑ ij ∈ smallUpperPairs K, z ij.1*‖B ij.1‖*‖B ij.2‖) ≤
      Real.sqrt (smallBudgetSF b z) * (∑ i, b i*‖B i‖^2) := by
  let X := ∑ i, b i*‖B i‖^2
  have hX : 0 ≤ X := sum_nonneg (fun i _ => mul_nonneg (hb i).le (sq_nonneg _))
  have hsf : 0 ≤ smallBudgetSF b z := by
    unfold smallBudgetSF
    exact sum_nonneg (fun ij _ => div_nonneg (sq_nonneg _) (mul_pos (hb _) (hb _)).le)
  have hc := sum_sq_le_sum_mul_sum_of_sq_eq_mul (smallUpperPairs K)
    (r := fun ij => z ij.1*‖B ij.1‖*‖B ij.2‖)
    (f := fun ij => z ij.1^2/(b ij.1*b ij.2))
    (g := fun ij => (b ij.1*‖B ij.1‖^2)*(b ij.2*‖B ij.2‖^2))
    (fun ij _ => div_nonneg (sq_nonneg _) (mul_pos (hb _) (hb _)).le)
    (fun ij _ => mul_nonneg (mul_nonneg (hb _).le (sq_nonneg _))
      (mul_nonneg (hb _).le (sq_nonneg _)))
    (fun ij _ => by field_simp [(hb ij.1).ne', (hb ij.2).ne'])
  have ht := small_upper_product_sum_le (fun i => b i*‖B i‖^2) (fun i => b i*‖B i‖^2)
    (fun i => mul_nonneg (hb i).le (sq_nonneg _)) (fun i => mul_nonneg (hb i).le (sq_nonneg _))
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hX)
  rw [mul_pow, Real.sq_sqrt hsf]
  have hmul := mul_le_mul_of_nonneg_left ht hsf
  dsimp only [X]
  change _ ≤ smallBudgetSF b z * _ at hc
  nlinarith only [hc, hmul]

/-- The endpoint envelope uses a single Frobenius estimate for B--B,
including its diagonal, instead of the separate diagonal/strict pair budget. -/
theorem small_quadratic_budget_frobenius {K : ℕ} (b p z h : Fin K → ℝ)
    (B D : Fin K → H) (q : H) (κ : ℝ)
    (hb : ∀ i, 0 < b i) (hp : ∀ j, 0 < p j)
    (hz : ∀ i, 0 ≤ z i) (hh : ∀ j, 0 ≤ h j) (hκ : 0 < κ)
    (hbudget : Real.sqrt (smallBudgetSF b z) +
      smallBudgetZ b z / (4*κ) + smallBudgetSD b p z h / 4 ≤ 1) :
    (∑ i, z i * inner ℝ (B i)
      (((univ.filter (fun j : Fin K => i ≤ j)).sum (fun j : Fin K => h j • D j + B j)) - q)) ≤
      (∑ i, b i*‖B i‖^2) + (∑ j, p j*‖D j‖^2) + κ*‖q‖^2 := by
  let X := ∑ i, b i*‖B i‖^2
  have hX : 0 ≤ X := sum_nonneg (fun i _ => mul_nonneg (hb i).le (sq_nonneg _))
  have hBB := small_BB_frobenius_sum_le b z B hb
  have hBD := small_BD_norm_sum_le b p z h B D hb hp
  have hq := small_q_norm_sum_le b z B q κ hb hκ
  have hmajor :
      (∑ i, z i * inner ℝ (B i)
        (((univ.filter (fun j : Fin K => i ≤ j)).sum (fun j : Fin K => h j • D j + B j)) - q)) ≤
      (∑ ij ∈ smallUpperPairs K, z ij.1*h ij.2*‖B ij.1‖*‖D ij.2‖) +
      (∑ ij ∈ smallUpperPairs K, z ij.1*‖B ij.1‖*‖B ij.2‖) +
      (∑ i, z i*‖B i‖)*‖q‖ := by
    rw [small_upper_pairs_sum (fun i j => z i*h j*‖B i‖*‖D j‖),
      small_upper_pairs_sum (fun i j => z i*‖B i‖*‖B j‖), sum_mul,
      ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    simp only [inner_sub_right, inner_sum, inner_add_right, real_inner_smul_right,
      mul_sub, mul_sum]
    have hq' := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (abs_real_inner_le_norm (B i) q)) (hz i)
    have hc : (∑ j ∈ univ.filter (fun j : Fin K => i ≤ j),
        z i * (h j * inner ℝ (B i) (D j) + inner ℝ (B i) (B j))) ≤
        (∑ j, if i ≤ j then z i*h j*‖B i‖*‖D j‖ else 0) +
          ∑ j, if i ≤ j then z i*‖B i‖*‖B j‖ else 0 := by
      rw [← sum_add_distrib, sum_filter]
      apply sum_le_sum
      intro j _
      split_ifs with hij
      · have h1 := mul_le_mul_of_nonneg_left (real_inner_le_norm (B i) (D j))
          (mul_nonneg (hz i) (hh j))
        have h2 := mul_le_mul_of_nonneg_left (real_inner_le_norm (B i) (B j)) (hz i)
        nlinarith only [h1, h2]
      · simp
    nlinarith only [hc, hq']
  have hm := mul_le_mul_of_nonneg_right hbudget hX
  dsimp only [X] at hm
  nlinarith only [hmajor, hBB, hBD, hq, hm]

theorem small_quadratic_budget_frobenius_range (K : ℕ) (b p z h : ℕ → ℝ)
    (B D : ℕ → H) (q : H) (κ : ℝ)
    (hb : ∀ i < K, 0 < b i) (hp : ∀ j < K, 0 < p j)
    (hz : ∀ i < K, 0 ≤ z i) (hh : ∀ j < K, 0 ≤ h j) (hκ : 0 < κ)
    (hbudget : Real.sqrt (smallBudgetSF (fun i : Fin K => b i) (fun i => z i)) +
      smallBudgetZ (fun i : Fin K => b i) (fun i => z i) / (4*κ) +
      smallBudgetSD (fun i : Fin K => b i) (fun i => p i) (fun i => z i) (fun i => h i) / 4 ≤ 1) :
    (∑ i ∈ range K, z i * inner ℝ (B i)
      ((∑ j ∈ Ico i K, (h j • D j + B j)) - q)) ≤
      (∑ i ∈ range K, b i*‖B i‖^2) + (∑ j ∈ range K, p j*‖D j‖^2) + κ*‖q‖^2 := by
  have bound := small_quadratic_budget_frobenius (fun i : Fin K => b i) (fun i => p i)
    (fun i => z i) (fun i => h i) (fun i => B i) (fun i => D i) q κ
    (fun i => hb i i.isLt) (fun i => hp i i.isLt) (fun i => hz i i.isLt)
    (fun i => hh i i.isLt) hκ hbudget
  have htail (i : Fin K) :
      ((univ.filter (fun j : Fin K => i ≤ j)).sum (fun j : Fin K => h j • D j + B j)) =
        ∑ j ∈ Ico (i : ℕ) K, (h j • D j + B j) := by
    simpa only [Fin.le_def] using small_fin_tail_sum (fun j => h j • D j + B j) K i
  simp_rw [htail] at bound
  rw [Fin.sum_univ_eq_sum_range (fun i => z i * inner ℝ (B i)
    ((∑ j ∈ Ico i K, (h j • D j + B j)) - q)),
    Fin.sum_univ_eq_sum_range (fun i => b i*‖B i‖^2),
    Fin.sum_univ_eq_sum_range (fun j => p j*‖D j‖^2)] at bound
  exact bound

end DrsConjecture
