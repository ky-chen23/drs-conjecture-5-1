import DrsConjecture.WeightedRows

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Hilbert-space triangular energy bound. The three hypotheses are the rows
for the gradient increments, displacement increments, and terminal anchor. -/
theorem triangular_cross_le (K : ℕ) (z h β p b d : ℕ → ℝ) (q κ : ℝ)
    (hz : ∀ i < K, 0 ≤ z i) (hh : ∀ i < K, 0 ≤ h i)
    (hb : ∀ i < K, 0 < b i) (hd : ∀ i < K, 0 < d i) (hq : 0 < q)
    (hB : ∀ i < K, z i*((∑ j ∈ Finset.Ico i K, (b j + h j*d j))+q) +
        (∑ j ∈ Finset.range (i+1), z j*b j) ≤ 2*β i*b i)
    (hD : ∀ i < K, h i*(∑ j ∈ Finset.range (i+1), z j*b j) ≤ 2*p i*d i)
    (hQ : (∑ j ∈ Finset.range K, z j*b j) ≤ 2*κ*q)
    (B D : ℕ → H) (Q : H) :
    (∑ i ∈ Finset.range K, z i * inner ℝ (B i)
        ((∑ j ∈ Finset.Ico i K, (h j • D j + B j)) + Q)) ≤
      (∑ i ∈ Finset.range K, β i*‖B i‖^2) + (∑ i ∈ Finset.range K, p i*‖D i‖^2) + κ*‖Q‖^2 := by
  let diag : (Fin K ⊕ (Fin K ⊕ Unit)) → ℝ := Sum.elim (fun i => β i) (Sum.elim (fun i => p i) (fun _ => κ))
  let v : (Fin K ⊕ (Fin K ⊕ Unit)) → ℝ := Sum.elim (fun i => b i) (Sum.elim (fun i => d i) (fun _ => q))
  let vectors : (Fin K ⊕ (Fin K ⊕ Unit)) → H := Sum.elim (fun i => B i) (Sum.elim (fun i => D i) (fun _ => Q))
  let edges : (Fin K ⊕ (Fin K ⊕ Unit)) → (Fin K ⊕ (Fin K ⊕ Unit)) → ℝ := Sum.elim (fun i => Sum.elim
    (fun j => if i.val ≤ j.val then z i else 0)
    (Sum.elim (fun j => if i.val ≤ j.val then z i*h j else 0) (fun _ => z i))) (fun _ _ => 0)
  have hv : ∀ i, 0 < v i := by
    rintro (i | i | i)
    · exact hb _ i.isLt
    · exact hd _ i.isLt
    · exact hq
  have hL : ∀ i j, 0 ≤ edges i j := by
    rintro (i | i) (j | j | j) <;> simp only [edges, Sum.elim_inl, Sum.elim_inr]
    · split <;> first | exact hz _ i.isLt | rfl
    · split <;> first | exact mul_nonneg (hz _ i.isLt) (hh _ j.isLt) | rfl
    · exact hz _ i.isLt
    all_goals rfl
  have hout (i : Fin K) : (∑ j, edges (.inl i) j*v j) =
      z i*((∑ j ∈ Finset.Ico i.val K, (b j+h j*d j))+q) := by
    have h1 (j : Fin K) : (if i.val ≤ j.val then z i else 0)*b j =
        z i*(if i.val ≤ j.val then b j else 0) := by split <;> ring
    have h2 (j : Fin K) : (if i.val ≤ j.val then z i*h j else 0)*d j =
        z i*(if i.val ≤ j.val then h j*d j else 0) := by split <;> ring
    simp only [Fintype.sum_sum_type, edges, v, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_unique, h1, h2, ← Finset.mul_sum, fin_sum_from i b, fin_sum_from i (fun j => h j*d j)]
    rw [Finset.sum_add_distrib]
    ring
  have hin (i : Fin K) : (∑ j, edges j (.inl i)*v j) = ∑ j ∈ Finset.range (i.val+1), z j*b j := by
    simp only [Fintype.sum_sum_type, edges, v, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, Finset.sum_const_zero, add_zero, fin_sum_through i (fun j => z j*b j)]
  have hr (i : Fin K ⊕ (Fin K ⊕ Unit)) : (∑ j, edges i j*v j)+(∑ j, edges j i*v j) ≤ 2*diag i*v i := by
    rcases i with i | i | i
    · rw [hout, hin]
      exact hB _ i.isLt
    · have he (j : Fin K) : (if j.val ≤ i.val then z j*h i else 0)*b j =
          h i*(if j.val ≤ i.val then z j*b j else 0) := by split <;> ring
      simpa only [Fintype.sum_sum_type, edges, diag, v, Sum.elim_inl, Sum.elim_inr, he,
        zero_mul, Finset.sum_const_zero, add_zero, zero_add, ← Finset.mul_sum,
        fin_sum_through i (fun j => z j*b j)] using hD _ i.isLt
    · simpa [edges, diag, v, Fintype.sum_sum_type, Fin.sum_univ_eq_sum_range (fun j => z j*b j)] using hQ
  have cross := cross_le_diag_of_weighted_rows diag v edges hv hL hr vectors
  have outV (i : Fin K) : (∑ j, edges (.inl i) j*inner ℝ (vectors (.inl i)) (vectors j)) =
      z i * inner ℝ (B i) ((∑ j ∈ Finset.Ico i.val K, (h j • D j + B j)) + Q) := by
    have h1 (j : Fin K) : (if i.val ≤ j.val then z i else 0)*inner ℝ (B i) (B j) =
        z i*(if i.val ≤ j.val then inner ℝ (B i) (B j) else 0) := by split <;> ring
    have h2 (j : Fin K) : (if i.val ≤ j.val then z i*h j else 0)*inner ℝ (B i) (D j) =
        z i*(if i.val ≤ j.val then h j*inner ℝ (B i) (D j) else 0) := by split <;> ring
    simp only [edges, vectors, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
      h1, h2, ← Finset.mul_sum, fin_sum_from i (fun j => inner ℝ (B i) (B j)),
      fin_sum_from i (fun j => h j*inner ℝ (B i) (D j)), inner_add_right, inner_sum, real_inner_smul_right,
      Finset.sum_add_distrib]
    ring
  rw [Fintype.sum_sum_type] at cross
  simp only [outV] at cross
  simp only [edges, diag, vectors, Sum.elim_inr, Sum.elim_inl, Fintype.sum_sum_type,
    Fintype.sum_unique, zero_mul, Finset.sum_const_zero, add_zero] at cross
  simpa only [← add_assoc, Fin.sum_univ_eq_sum_range (fun j => β j*‖B j‖^2),
    Fin.sum_univ_eq_sum_range (fun j => p j*‖D j‖^2),
    Fin.sum_univ_eq_sum_range (fun i => z i * inner ℝ (B i) ((∑ j ∈ Finset.Ico i K, (h j • D j+B j))+Q))] using cross

end DrsConjecture
