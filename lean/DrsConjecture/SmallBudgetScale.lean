import DrsConjecture.SmallRelaxationOrbitBudget

namespace DrsConjecture

/-- Normalizing the diagonal by a fixed factor scales every term of the
triangular budget by exactly that factor. -/
theorem small_budget_rescale {K : ℕ} (b p z h : Fin K → ℝ) (d : ℝ) (hd : 0 < d) :
    smallBudgetZ (fun i => b i/d) z = d*smallBudgetZ b z ∧
    Real.sqrt (smallBudgetSB (fun i => b i/d) z / 2) =
      d*Real.sqrt (smallBudgetSB b z / 2) ∧
    smallBudgetSD (fun i => b i/d) p z h = d*smallBudgetSD b p z h := by
  have hsb : smallBudgetSB (fun i => b i/d) z = d^2*smallBudgetSB b z := by
    unfold smallBudgetSB
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij _
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  constructor
  · unfold smallBudgetZ
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  constructor
  · rw [hsb, mul_div_assoc, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le]
  · unfold smallBudgetSD
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij _
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring

theorem SmallWeights.valid_of_rescaled (w : SmallWeights) {κ d diag : ℝ} (hκ : 0 < κ)
    (hd : 0 < d) (hb : ∀ i < w.K, 0 < w.b i/d) (hp : ∀ i < w.K, 0 < w.p i)
    (hdiag : ∀ i < w.K, w.z i/(w.b i/d) ≤ diag)
    (hbnd : diag + Real.sqrt (smallBudgetSB (fun i : Fin w.K => w.b i/d) (fun i => w.z i)/2) +
      smallBudgetZ (fun i : Fin w.K => w.b i/d) (fun i => w.z i)/(4*κ) +
      smallBudgetSD (fun i : Fin w.K => w.b i/d) (fun i => w.p i) (fun i => w.z i)
        (fun i => w.h i)/4 ≤ d) : w.Valid κ := by
  obtain ⟨hz,hs,hsd⟩ := small_budget_rescale (fun i : Fin w.K => w.b i) (fun i => w.p i)
    (fun i => w.z i) (fun i => w.h i) d hd
  rw [hz,hs,hsd] at hbnd
  refine ⟨hκ,fun i hi => (div_pos_iff_of_pos_right hd).mp (hb i hi),hp,diag/d,?_,?_⟩
  · intro i hi
    apply (le_div_iff₀ hd).mpr
    convert hdiag i hi using 1
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  · apply (le_of_mul_le_mul_left (a := d) (by
      rw [mul_one]
      calc
        _ = diag + d*Real.sqrt (smallBudgetSB (fun i : Fin w.K => w.b i) (fun i => w.z i)/2) +
              d*smallBudgetZ (fun i : Fin w.K => w.b i) (fun i => w.z i)/(4*κ) +
              d*smallBudgetSD (fun i : Fin w.K => w.b i) (fun i => w.p i)
                (fun i => w.z i) (fun i => w.h i)/4 := by field_simp [hd.ne']
        _ ≤ d := hbnd) hd)

end DrsConjecture
