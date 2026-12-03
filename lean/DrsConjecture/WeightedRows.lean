import DrsConjecture.GramKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace DrsConjecture

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The weighted row sums of a symmetric Z-matrix give a lower bound for its
Gram form, in any real inner product space. Strict row positivity therefore
also gives strict positivity away from the zero family. -/
theorem weighted_rows_le_gramQuadF (M : ι → ι → ℝ) (v : ι → ℝ)
    (hsym : ∀ i j, M i j = M j i) (hoff : ∀ i j, i ≠ j → M i j ≤ 0)
    (hv : ∀ i, 0 < v i) (u : ι → H) :
    ∑ i, (∑ j, M i j * v j) * (‖u i‖ ^ 2 / v i) ≤ gramQuadF M u := by
  classical
  let F := fun i j => M i j * v j * (‖u i‖ ^ 2 / v i)
  have hpair (i j : ι) :
      F i j + F j i ≤ 2 * (M i j * inner ℝ (u i) (u j)) := by
    by_cases hij : i = j
    · subst j
      simp only [F, real_inner_self_eq_norm_sq]
      field_simp [(hv i).ne']
      linarith
    · have hCS := real_inner_le_norm (u i) (u j)
      have hsq := sq_nonneg (v j * ‖u i‖ - v i * ‖u j‖)
      have hyoung : 2 * inner ℝ (u i) (u j) ≤
          v j * (‖u i‖ ^ 2 / v i) + v i * (‖u j‖ ^ 2 / v j) := by
        field_simp [(hv i), (hv j)]
        nlinarith only [hsq, mul_nonneg (mul_nonneg (hv i).le (hv j).le) (sub_nonneg.mpr hCS)]
      have := mul_le_mul_of_nonpos_left hyoung (hoff i j hij)
      dsimp only [F]
      rw [← hsym i j]
      linarith only [this]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hpair i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [Finset.sum_comm (f := fun i j => F j i)] at hsum
  simpa only [F, ← Finset.sum_mul, gramQuadF] using
    (show (∑ i, ∑ j, F i j) ≤  ∑ i, ∑ j, M i j * inner ℝ (u i) (u j) by linarith only [hsum])

theorem gramQuadF_nonneg_of_weighted_rows (M : ι → ι → ℝ) (v : ι → ℝ)
    (hsym : ∀ i j, M i j = M j i) (hoff : ∀ i j, i ≠ j → M i j ≤ 0)
    (hv : ∀ i, 0 < v i) (hrow : ∀ i, 0 ≤ ∑ j, M i j * v j) (u : ι → H) :
    0 ≤ gramQuadF M u :=
  le_trans (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hrow i) (div_nonneg (sq_nonneg _) (hv i).le))
    (weighted_rows_le_gramQuadF M v hsym hoff hv u)


/-- Directed cross terms may be given just once. Symmetrizing them gives a
Z-matrix, and each incoming and outgoing edge contributes to its row test. -/
theorem cross_le_diag_of_weighted_rows (a v : ι → ℝ) (L : ι → ι → ℝ)
    (hv : ∀ i, 0 < v i) (hL : ∀ i j, 0 ≤ L i j)
    (hr : ∀ i, (∑ j, L i j * v j) + (∑ j, L j i * v j) ≤ 2*a i*v i)
    (u : ι → H) :
    (∑ i, ∑ j, L i j * inner ℝ (u i) (u j)) ≤ ∑ i, a i * ‖u i‖^2 := by
  classical
  let M := fun i j => (if i = j then a i else 0) - (L i j + L j i)/2
  have hsym (i j) : M i j = M j i := by
    by_cases h : i = j
    · subst j; rfl
    · simp [M, h, Ne.symm h, add_comm]
  have hoff (i j) (h : i ≠ j) : M i j ≤ 0 := by
    simp only [M, if_neg h, zero_sub, neg_nonpos]
    exact div_nonneg (add_nonneg (hL i j) (hL j i)) (by norm_num)
  have hrow (i) : 0 ≤ ∑ j, M i j*v j := by
    simp only [M, sub_mul, ite_mul, zero_mul, div_mul_eq_mul_div, add_mul,
      Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    linarith only [hr i]
  have h := gramQuadF_nonneg_of_weighted_rows M v hsym hoff hv hrow u
  let F := fun i j => L i j * inner ℝ (u i) (u j)
  have hmirror : (∑ i, ∑ j, L j i * inner ℝ (u i) (u j)) = ∑ i, ∑ j, F i j := by
    rw [Finset.sum_comm]
    simp only [F, real_inner_comm]
  simp only [gramQuadF, M, sub_mul, ite_mul, zero_mul, div_mul_eq_mul_div, add_mul,
    Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, real_inner_self_eq_norm_sq] at h
  dsimp only [F] at hmirror
  linarith only [h, hmirror]

theorem fin_sum_from {K : ℕ} (i : Fin K) {E : Type*} [AddCommMonoid E] (f : ℕ → E) :
    (∑ j : Fin K, if i.val ≤ j.val then f j.val else 0) = ∑ j ∈ Finset.Ico i.val K, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if i.val ≤ j then f j else 0), ← Finset.sum_filter]
  congr 1
  ext j
  simp [and_comm]

theorem fin_sum_through {K : ℕ} (i : Fin K) {E : Type*} [AddCommMonoid E] (f : ℕ → E) :
    (∑ j : Fin K, if j.val ≤ i.val then f j.val else 0) = ∑ j ∈ Finset.range (i.val+1), f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ i.val then f j else 0), ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

end DrsConjecture
