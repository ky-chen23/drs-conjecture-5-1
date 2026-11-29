import DrsConjecture.CertEngine

open scoped RealInnerProductSpace

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coordinates for one interpolation point.  Positions are unscaled, while
gradients and function values use the certificate model's factor 2.  There is
no restriction on the order or number of smooth output points. -/
structure PotentialPointData (dim nv : ℕ) where
  position : Fin dim → ℝ
  gradient : Fin dim → ℝ
  value : Fin nv → ℝ

noncomputable def potentialVector {dim : ℕ} (u : Fin dim → H) (a : Fin dim → ℝ) : H :=
  ∑ i : Fin dim, a i • u i

noncomputable def potentialValue {nv : ℕ} (fv a : Fin nv → ℝ) : ℝ :=
  ∑ i : Fin nv, a i * fv i

/-- The matrix part of an interpolation slack.  `curvature = 1/(4*r)` gives
smooth interpolation; `curvature = 0` gives the subgradient inequality. -/
noncomputable def potentialRowMatrix {dim nv : ℕ} (curvature : ℝ)
    (P Q : PotentialPointData dim nv) (i j : Fin dim) : ℝ :=
  -(Q.gradient i * (P.position j - Q.position j)
      + Q.gradient j * (P.position i - Q.position i)) / 2
    - curvature * (P.gradient i - Q.gradient i) * (P.gradient j - Q.gradient j)

noncomputable def potentialRowValue {dim nv : ℕ} (fv : Fin nv → ℝ)
    (P Q : PotentialPointData dim nv) : ℝ :=
  potentialValue fv (fun i => P.value i - Q.value i)

theorem potentialVector_sub {dim : ℕ} (u : Fin dim → H) (a b : Fin dim → ℝ) :
    potentialVector u (fun i => a i - b i) = potentialVector u a - potentialVector u b := by
  simp only [potentialVector, sub_smul, Finset.sum_sub_distrib]

theorem potentialRowValue_eq {dim nv : ℕ} (fv : Fin nv → ℝ)
    (P Q : PotentialPointData dim nv) :
    potentialRowValue fv P Q = potentialValue fv P.value - potentialValue fv Q.value := by
  simp only [potentialRowValue, potentialValue, sub_mul, Finset.sum_sub_distrib]

/-- Exact Gram interpretation of an arbitrary interpolation row. -/
theorem potentialRowMatrix_gram {dim nv : ℕ} (u : Fin dim → H) (curvature : ℝ)
    (P Q : PotentialPointData dim nv) :
    gramQuad (potentialRowMatrix curvature P Q) u =
      -inner ℝ (potentialVector u Q.gradient)
        (potentialVector u P.position - potentialVector u Q.position)
      - curvature * ‖potentialVector u P.gradient - potentialVector u Q.gradient‖ ^ 2 := by
  have heq : gramQuad (potentialRowMatrix curvature P Q) u =
      -(1 / 2) * gramQuad (fun i j =>
        Q.gradient i * (P.position j - Q.position j)
          + Q.gradient j * (P.position i - Q.position i)) u
      - curvature * gramQuad (fun i j =>
        (P.gradient i - Q.gradient i) * (P.gradient j - Q.gradient j)) u := by
    unfold gramQuad gramQuadF potentialRowMatrix
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [heq, gramQuad_sym_rank2, gramQuad_rank1]
  change -(1 / 2) * (2 * inner ℝ (potentialVector u Q.gradient)
      (potentialVector u (fun i => P.position i - Q.position i)))
      - curvature * ‖potentialVector u (fun i => P.gradient i - Q.gradient i)‖ ^ 2 = _
  rw [potentialVector_sub, potentialVector_sub]
  ring

/-- Semantic assumptions for a smooth interpolation point. -/
structure RealizesSmoothPotentialPoint {dim nv : ℕ} (C : CanonicalDrs H)
    (u : Fin dim → H) (fv : Fin nv → ℝ) (P : PotentialPointData dim nv) (x : H) : Prop where
  position_eq : potentialVector u P.position = x
  gradient_eq : potentialVector u P.gradient = (2 : ℝ) • C.grad x
  value_eq : potentialValue fv P.value = 2 * C.f x

/-- Semantic assumptions for a nonsmooth interpolation point. -/
structure RealizesSubgradPotentialPoint {dim nv : ℕ} (C : CanonicalDrs H)
    (u : Fin dim → H) (fv : Fin nv → ℝ) (P : PotentialPointData dim nv) (x ξ : H) : Prop where
  position_eq : potentialVector u P.position = x
  gradient_eq : potentialVector u P.gradient = (2 : ℝ) • ξ
  value_eq : potentialValue fv P.value = 2 * C.g x
  subgrad : IsSubgradOn C.dom C.g x ξ

/-- Every smooth pair gives a nonnegative interpolation slack, including all
`X` and `Y` points and the extra final `X` used by a potential certificate. -/
theorem potential_smooth_row_nonneg {dim nv : ℕ} (C : CanonicalDrs H)
    (u : Fin dim → H) (fv : Fin nv → ℝ) (P Q : PotentialPointData dim nv)
    {x y : H} (hP : RealizesSmoothPotentialPoint C u fv P x)
    (hQ : RealizesSmoothPotentialPoint C u fv Q y) :
    0 ≤ potentialRowValue fv P Q + gramQuad (potentialRowMatrix (1 / (4 * C.r)) P Q) u := by
  rw [potentialRowValue_eq, potentialRowMatrix_gram,
    hP.position_eq, hQ.position_eq, hP.gradient_eq, hQ.gradient_eq, hP.value_eq, hQ.value_eq]
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    real_inner_smul_left]
  have h := C.hf.2 x y
  have hid : (1 / (4 * C.r)) * (2 * ‖C.grad x - C.grad y‖) ^ 2 =
      2 * ((1 / (2 * C.r)) * ‖C.grad x - C.grad y‖ ^ 2) := by ring
  rw [hid]
  linarith

/-- Every nonsmooth pair gives a nonnegative interpolation slack.  The origin
may be supplied using `C.hg0_sub`, so this includes minimum-value rows. -/
theorem potential_subgrad_row_nonneg {dim nv : ℕ} (C : CanonicalDrs H)
    (u : Fin dim → H) (fv : Fin nv → ℝ) (P Q : PotentialPointData dim nv)
    {x y ξ η : H} (hP : RealizesSubgradPotentialPoint C u fv P x ξ)
    (hQ : RealizesSubgradPotentialPoint C u fv Q y η) :
    0 ≤ potentialRowValue fv P Q + gramQuad (potentialRowMatrix 0 P Q) u := by
  rw [potentialRowValue_eq, potentialRowMatrix_gram,
    hP.position_eq, hQ.position_eq, hQ.gradient_eq, hP.value_eq, hQ.value_eq,
    zero_mul, sub_zero, real_inner_smul_left]
  have h := hQ.subgrad.2 x hP.subgrad.1
  linarith

end DrsConjecture
