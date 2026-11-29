import DrsConjecture.PotentialTrajectory
import Mathlib.Data.Fin.VecNotation

open scoped RealInnerProductSpace

namespace DrsConjecture

/-- A finitely supported sum is unchanged after restriction to an injective
coordinate selection containing its support. -/
theorem sum_eq_sum_embedding {m n : ℕ} {M : Type*} [AddCommMonoid M]
    (e : Fin m ↪ Fin n) (f : Fin n → M)
    (hsupport : ∀ i, i ∉ Set.range e → f i = 0) :
    ∑ i : Fin n, f i = ∑ j : Fin m, f (e j) := by
  classical
  calc
    ∑ i : Fin n, f i = ∑ i ∈ Finset.univ.map e, f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      apply hsupport i
      simpa only [Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range] using hi
    _ = ∑ j : Fin m, f (e j) := by rw [Finset.sum_map]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Projection of vector coordinates, justified by explicit zero support. -/
theorem potentialVector_project {m n : ℕ} (e : Fin m ↪ Fin n)
    (u : Fin n → H) (a : Fin n → ℝ)
    (hsupport : ∀ i, i ∉ Set.range e → a i = 0) :
    potentialVector u a = potentialVector (fun j => u (e j)) (fun j => a (e j)) := by
  exact sum_eq_sum_embedding e (fun i => a i • u i)
    (fun i hi => by simp only [hsupport i hi, zero_smul])

/-- Projection of function-value coefficients. -/
theorem potentialValue_project {m n : ℕ} (e : Fin m ↪ Fin n)
    (fv a : Fin n → ℝ) (hsupport : ∀ i, i ∉ Set.range e → a i = 0) :
    potentialValue fv a = potentialValue (fun j => fv (e j)) (fun j => a (e j)) := by
  exact sum_eq_sum_embedding e (fun i => a i * fv i)
    (fun i hi => by simp only [hsupport i hi, zero_mul])

/-- Double Gram projection is exact when every entry outside the selected
row-and-column block vanishes.  No assumption on the Hilbert-space vectors is needed. -/
theorem gramQuad_project {m n : ℕ} (e : Fin m ↪ Fin n)
    (u : Fin n → H) (A : Fin n → Fin n → ℝ)
    (hsupport : ∀ i j, i ∉ Set.range e ∨ j ∉ Set.range e → A i j = 0) :
    gramQuad A u = gramQuad (fun i j => A (e i) (e j)) (fun i => u (e i)) := by
  unfold gramQuad gramQuadF
  rw [sum_eq_sum_embedding e (fun i => ∑ j : Fin n, A i j * inner ℝ (u i) (u j))
    (fun i hi => by simp only [hsupport i _ (Or.inl hi), zero_mul, Finset.sum_const_zero])]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact sum_eq_sum_embedding e (fun j => A (e i) j * inner ℝ (u (e i)) (u j))
    (fun j hj => by simp only [hsupport (e i) j (Or.inr hj), zero_mul])

/-- Project both the vector and function-value coordinates of an interpolation
point.  Each selection may have its own dimension and ordering. -/
def projectPotentialPoint {m n mv nv : ℕ} (e : Fin m ↪ Fin n) (v : Fin mv ↪ Fin nv)
    (P : PotentialPointData n nv) : PotentialPointData m mv where
  position i := P.position (e i)
  gradient i := P.gradient (e i)
  value i := P.value (v i)

/-- Smooth-point semantics survive support-preserving coordinate projection. -/
theorem RealizesSmoothPotentialPoint.project {m n mv nv : ℕ}
    {C : CanonicalDrs H} {u : Fin n → H} {fv : Fin nv → ℝ}
    {P : PotentialPointData n nv} {x : H}
    (h : RealizesSmoothPotentialPoint C u fv P x)
    (e : Fin m ↪ Fin n) (v : Fin mv ↪ Fin nv)
    (hp : ∀ i, i ∉ Set.range e → P.position i = 0)
    (hg : ∀ i, i ∉ Set.range e → P.gradient i = 0)
    (hf : ∀ i, i ∉ Set.range v → P.value i = 0) :
    RealizesSmoothPotentialPoint C (fun i => u (e i)) (fun i => fv (v i))
      (projectPotentialPoint e v P) x := by
  refine ⟨?_, ?_, ?_⟩
  · exact (potentialVector_project e u P.position hp).symm.trans h.position_eq
  · exact (potentialVector_project e u P.gradient hg).symm.trans h.gradient_eq
  · exact (potentialValue_project v fv P.value hf).symm.trans h.value_eq

/-- Subgradient-point semantics survive support-preserving coordinate projection. -/
theorem RealizesSubgradPotentialPoint.project {m n mv nv : ℕ}
    {C : CanonicalDrs H} {u : Fin n → H} {fv : Fin nv → ℝ}
    {P : PotentialPointData n nv} {x ξ : H}
    (h : RealizesSubgradPotentialPoint C u fv P x ξ)
    (e : Fin m ↪ Fin n) (v : Fin mv ↪ Fin nv)
    (hp : ∀ i, i ∉ Set.range e → P.position i = 0)
    (hg : ∀ i, i ∉ Set.range e → P.gradient i = 0)
    (hf : ∀ i, i ∉ Set.range v → P.value i = 0) :
    RealizesSubgradPotentialPoint C (fun i => u (e i)) (fun i => fv (v i))
      (projectPotentialPoint e v P) x ξ := by
  refine ⟨?_, ?_, ?_, h.subgrad⟩
  · exact (potentialVector_project e u P.position hp).symm.trans h.position_eq
  · exact (potentialVector_project e u P.gradient hg).symm.trans h.gradient_eq
  · exact (potentialValue_project v fv P.value hf).symm.trans h.value_eq

/-- The exact 15-coordinate selection in bundle 05's six-step startup.
The retained smooth output gradient `Y5` precedes the six nonsmooth gradients. -/
def startup05Coord : Fin 15 ↪ Fin 20 where
  toFun := fun i => ⟨if i.val < 8 then i.val else if i.val = 8 then 19 else i.val - 1,
    by split_ifs <;> omega⟩
  inj' := by decide

/-- The corresponding 14 function-value coordinates: `X0..X6`, `Y5`,
followed by the six nonsmooth function values. -/
def startup05Value : Fin 14 ↪ Fin 19 where
  toFun := fun i => ⟨if i.val < 7 then i.val else i.val + 5, by split_ifs <;> omega⟩
  inj' := by decide

theorem startup05Coord_range (i : Fin 20) :
    i ∈ Set.range startup05Coord ↔ i.val < 14 ∨ i.val = 19 := by
  revert i
  decide

theorem startup05Value_range (i : Fin 19) :
    i ∈ Set.range startup05Value ↔ i.val < 7 ∨ 12 ≤ i.val := by
  revert i
  decide

end DrsConjecture
