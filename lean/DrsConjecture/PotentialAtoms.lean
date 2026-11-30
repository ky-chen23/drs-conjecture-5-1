import DrsConjecture.PotentialEngine
import DrsConjecture.PotentialRows
import DrsConjecture.PotentialPsd

open scoped RealInnerProductSpace

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Function values followed by the row-major Gram entries. -/
noncomputable def potentialAtoms {nv n : ℕ} (fv : Fin nv → ℝ) (u : Fin n → H) :
    Fin (nv + n * n) → ℝ :=
  Fin.addCases fv (fun k =>
    inner ℝ (u (finProdFinEquiv.symm k).1) (u (finProdFinEquiv.symm k).2))

/-- Interpret a checked coefficient row as its function-value and Gram parts. -/
theorem potentialDot_atoms {nv n : ℕ} (v : Array ℤ) (offset : ℕ)
    (fv : Fin nv → ℝ) (u : Fin n → H) :
    potentialDot v offset (potentialAtoms fv u) =
      (∑ j : Fin nv, (arrGetInt v (offset + j.val) : ℝ) * fv j) +
      gramQuad (fun i j : Fin n =>
        (arrGetInt v (offset + nv + (finProdFinEquiv (i, j)).val) : ℝ)) u := by
  unfold potentialDot
  rw [Fin.sum_univ_add]
  simp only [potentialAtoms, Fin.addCases_left, Fin.addCases_right,
    Fin.val_castAdd, Fin.val_natAdd]
  congr 1
  have heq : (∑ k : Fin (n * n),
      (arrGetInt v (offset + (nv + k.val)) : ℝ) *
        inner ℝ (u (finProdFinEquiv.symm k).1) (u (finProdFinEquiv.symm k).2)) =
      ∑ k : Fin n × Fin n,
        (arrGetInt v (offset + nv + (finProdFinEquiv k).val) : ℝ) *
          inner ℝ (u k.1) (u k.2) := by
    symm
    apply Fintype.sum_equiv finProdFinEquiv
    intro k
    simp [Nat.add_assoc]
  rw [heq]
  simp only [Fintype.sum_prod_type, gramQuad, gramQuadF]

theorem potentialEval_add (f g : Fin 3 → Fin 3 → ℝ) (t s : ℝ) :
    potentialEval (fun a b => f a b + g a b) t s =
      potentialEval f t s + potentialEval g t s := by
  simp only [potentialEval, mul_add, Finset.sum_add_distrib]

theorem potentialEval_mul_const (f : Fin 3 → Fin 3 → ℝ) (c t s : ℝ) :
    potentialEval (fun a b => f a b * c) t s = potentialEval f t s * c := by
  simp only [potentialEval, Finset.sum_mul, mul_assoc]

theorem potentialEval_sum {ι : Type*} [Fintype ι]
    (f : ι → Fin 3 → Fin 3 → ℝ) (t s : ℝ) :
    potentialEval (fun a b => ∑ i, f i a b) t s =
      ∑ i, potentialEval (f i) t s := by
  unfold potentialEval
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ a : Fin 3, ∑ i : ι, ∑ b : Fin 3, t ^ a.val * s ^ b.val * f i a b := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Exchange polynomial evaluation with the finite function-value and Gram sums.
This works for an arbitrary integer table, independently of certificate data. -/
theorem potentialEval_atoms {nv n : ℕ} (v : Array ℤ)
    (fv : Fin nv → ℝ) (u : Fin n → H) (t s : ℝ) :
    potentialEval (fun a b =>
      potentialDot v ((a.val * 3 + b.val) * (nv + n * n)) (potentialAtoms fv u)) t s =
    potentialValue fv (fun j => potentialEval (fun a b =>
      (arrGetInt v ((a.val * 3 + b.val) * (nv + n * n) + j.val) : ℝ)) t s) +
    gramQuad (fun i j : Fin n => potentialEval (fun a b =>
      (arrGetInt v ((a.val * 3 + b.val) * (nv + n * n) + nv +
        (finProdFinEquiv (i, j)).val) : ℝ)) t s) u := by
  simp_rw [potentialDot_atoms]
  rw [potentialEval_add]
  unfold potentialValue gramQuad gramQuadF
  simp_rw [potentialEval_sum, potentialEval_mul_const]

/-- Check that a polynomial remainder has no function-value terms and is the
checked PSD polynomial after multiplication by a positive integer. -/
def checkPotentialRemainder (nv : ℕ) (v : Array ℤ) (p : IntegerPstellData)
    (scale : ℤ) : Bool :=
  decide (0 < scale) && allBelow 3 fun a => allBelow 3 fun b =>
    (allBelow nv fun j =>
      decide (arrGetInt v ((a * 3 + b) * (nv + p.n * p.n) + j) = 0)) &&
    allPairs p.n fun i j => decide
      (scale * arrGetInt v ((a * 3 + b) * (nv + p.n * p.n) + nv + (i * p.n + j)) =
        pstellQEntry p a b i j)

theorem checkPotentialRemainder_sound (nv : ℕ) (v : Array ℤ) (p : IntegerPstellData)
    (scale : ℤ) (hc : checkPotentialRemainder nv v p scale = true)
    (fv : Fin nv → ℝ) (u : Fin p.n → H) (a b : Fin 3) :
    (scale : ℝ) * potentialDot v ((a.val * 3 + b.val) * (nv + p.n * p.n))
      (potentialAtoms fv u) =
        gramQuad (fun i j : Fin p.n => (pstellQEntry p a.val b.val i.val j.val : ℝ)) u := by
  simp only [checkPotentialRemainder, Bool.and_eq_true, allBelow_iff,
    allPairs_iff, decide_eq_true_eq] at hc
  obtain ⟨hf, hq⟩ := hc.2 a.val a.isLt b.val b.isLt
  rw [potentialDot_atoms]
  have hzero : (∑ j : Fin nv,
      (arrGetInt v ((a.val * 3 + b.val) * (nv + p.n * p.n) + j.val) : ℝ) * fv j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [hf j.val j.isLt, Int.cast_zero, zero_mul]
  rw [hzero, zero_add]
  unfold gramQuad gramQuadF
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : (scale : ℝ) *
      (arrGetInt v ((a.val * 3 + b.val) * (nv + p.n * p.n) + nv +
        (finProdFinEquiv (i, j)).val) : ℝ) =
      (pstellQEntry p a.val b.val i.val j.val : ℝ) := by
    have hcast := congrArg (fun x : ℤ => (x : ℝ)) (hq i j)
    simpa [finProdFinEquiv, Int.cast_mul, Nat.add_comm, Nat.mul_comm] using hcast
  rw [← mul_assoc, hij]

end DrsConjecture
