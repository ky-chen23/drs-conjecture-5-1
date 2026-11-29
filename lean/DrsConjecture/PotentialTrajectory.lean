import DrsConjecture.PotentialRows

open scoped RealInnerProductSpace

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Full local Gram basis, in the order used by `build_local_model_s`:
`w₀`, `2a₀..2aₙ`, `2ξ₀..2ξₙ₋₁`, `2∇f(y₀)..2∇f(yₙ₋₁)`. -/
def potentialBasis (C : CanonicalDrs H) (n : ℕ) (j : Fin (3 * n + 2)) : H :=
  if j.val = 0 then C.w 0
  else if j.val < n + 2 then (2 : ℝ) • C.a (j.val - 1)
  else if j.val < 2 * n + 2 then (2 : ℝ) • C.ξ (j.val - n - 2)
  else (2 : ℝ) • C.grad (C.y (j.val - 2 * n - 2))

/-- Full function-value vector: `2f(x₀)..2f(xₙ)`, `2f(yᵢ)`, `2g(yᵢ)`. -/
noncomputable def potentialValues (C : CanonicalDrs H) (n : ℕ)
    (j : Fin (3 * n + 1)) : ℝ :=
  if j.val < n + 1 then 2 * C.f (C.x j.val)
  else if j.val < 2 * n + 1 then 2 * C.f (C.y (j.val - n - 1))
  else 2 * C.g (C.y (j.val - 2 * n - 1))

/-- Standard coordinate vector, with zero returned for an out-of-range index. -/
def potentialUnit (dim index : ℕ) (j : Fin dim) : ℝ :=
  if j.val = index then 1 else 0

theorem potentialVector_unit {dim : ℕ} (u : Fin dim → H) {index : ℕ} (hi : index < dim) :
    potentialVector u (potentialUnit dim index) = u ⟨index, hi⟩ := by
  have hiff : ∀ j : Fin dim, j.val = index ↔ j = ⟨index, hi⟩ :=
    fun j => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  simp [potentialVector, potentialUnit, hiff]

theorem potentialValue_unit {dim : ℕ} (fv : Fin dim → ℝ) {index : ℕ} (hi : index < dim) :
    potentialValue fv (potentialUnit dim index) = fv ⟨index, hi⟩ := by
  have hiff : ∀ j : Fin dim, j.val = index ↔ j = ⟨index, hi⟩ :=
    fun j => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  simp [potentialValue, potentialUnit, hiff]

theorem potentialVector_add {dim : ℕ} (u : Fin dim → H) (a b : Fin dim → ℝ) :
    potentialVector u (fun j => a j + b j) = potentialVector u a + potentialVector u b := by
  simp only [potentialVector, add_smul, Finset.sum_add_distrib]

theorem potentialVector_mul {dim : ℕ} (u : Fin dim → H) (c : ℝ) (a : Fin dim → ℝ) :
    potentialVector u (fun j => c * a j) = c • potentialVector u a := by
  simp only [potentialVector, mul_smul, Finset.smul_sum]

@[simp] theorem potentialBasis_zero (C : CanonicalDrs H) (n : ℕ) :
    potentialBasis C n ⟨0, by omega⟩ = C.w 0 := by simp [potentialBasis]

theorem potentialBasis_a (C : CanonicalDrs H) {n i : ℕ} (hi : i ≤ n) :
    potentialBasis C n ⟨1 + i, by omega⟩ = (2 : ℝ) • C.a i := by
  simp [potentialBasis, show 1 + i < n + 2 by omega]

theorem potentialBasis_xi (C : CanonicalDrs H) {n i : ℕ} (hi : i < n) :
    potentialBasis C n ⟨n + 2 + i, by omega⟩ = (2 : ℝ) • C.ξ i := by
  simp [potentialBasis,
    show ¬n + 2 + i < n + 2 by omega, show n + 2 + i < 2 * n + 2 by omega,
    show n + 2 + i - n - 2 = i by omega]

theorem potentialBasis_grad_y (C : CanonicalDrs H) {n i : ℕ} (hi : i < n) :
    potentialBasis C n ⟨2 * n + 2 + i, by omega⟩ = (2 : ℝ) • C.grad (C.y i) := by
  simp [potentialBasis,
    show ¬2 * n + 2 + i < n + 2 by omega,
    show ¬2 * n + 2 + i < 2 * n + 2 by omega,
    show 2 * n + 2 + i - 2 * n - 2 = i by omega]

theorem potentialValues_x (C : CanonicalDrs H) {n i : ℕ} (hi : i ≤ n) :
    potentialValues C n ⟨i, by omega⟩ = 2 * C.f (C.x i) := by
  simp [potentialValues, show i < n + 1 by omega]

theorem potentialValues_fy (C : CanonicalDrs H) {n i : ℕ} (hi : i < n) :
    potentialValues C n ⟨n + 1 + i, by omega⟩ = 2 * C.f (C.y i) := by
  simp [potentialValues, show ¬n + 1 + i < n + 1 by omega,
    show n + 1 + i < 2 * n + 1 by omega, show n + 1 + i - n - 1 = i by omega]

theorem potentialValues_gy (C : CanonicalDrs H) {n i : ℕ} (hi : i < n) :
    potentialValues C n ⟨2 * n + 1 + i, by omega⟩ = 2 * C.g (C.y i) := by
  simp [potentialValues, show ¬2 * n + 1 + i < n + 1 by omega,
    show ¬2 * n + 1 + i < 2 * n + 1 by omega,
    show 2 * n + 1 + i - 2 * n - 1 = i by omega]

/-- Coordinates of `wᵢ`, updated exactly as the Python local model. -/
noncomputable def potentialWCoord (n : ℕ) (lam : ℝ) : ℕ → Fin (3 * n + 2) → ℝ
  | 0 => potentialUnit (3 * n + 2) 0
  | i + 1 => fun j => potentialWCoord n lam i j - lam / 2 *
      (potentialUnit (3 * n + 2) (1 + i) j + potentialUnit (3 * n + 2) (n + 2 + i) j)

/-- Indicator of a consecutive block of preceding trajectory coordinates. -/
def potentialPrefix {dim : ℕ} (start count : ℕ) (j : Fin dim) : ℝ :=
  if start ≤ j.val ∧ j.val < start + count then 1 else 0

theorem potentialPrefix_succ {dim : ℕ} (start count : ℕ) (j : Fin dim) :
    potentialPrefix start (count + 1) j =
      potentialPrefix start count j + potentialUnit dim (start + count) j := by
  by_cases h : j.val = start + count
  · simp [potentialPrefix, potentialUnit, h]
  · have hiff : (start ≤ j.val ∧ j.val < start + (count + 1)) ↔
        (start ≤ j.val ∧ j.val < start + count) := by omega
    simp only [potentialPrefix, potentialUnit, hiff, h, ↓reduceIte, add_zero]

/-- Closed formula: `w₀` has coefficient one, and every preceding `2a` and
`2ξ` has coefficient `-lam/2`; other coordinates have coefficient zero. -/
theorem potentialWCoord_closed (n : ℕ) (lam : ℝ) (i : ℕ) (j : Fin (3 * n + 2)) :
    potentialWCoord n lam i j = potentialUnit (3 * n + 2) 0 j
      - lam / 2 * (potentialPrefix 1 i j + potentialPrefix (n + 2) i j) := by
  induction i with
  | zero =>
    have hz : ∀ start, potentialPrefix start 0 j = 0 := by
      intro start
      simp only [potentialPrefix, Nat.add_zero, if_neg (by omega : ¬(start ≤ j.val ∧ j.val < start))]
    simp only [potentialWCoord, hz, add_zero, mul_zero, sub_zero]
  | succ i ih =>
    simp only [potentialWCoord]
    rw [ih, potentialPrefix_succ, potentialPrefix_succ]
    ring

theorem potentialWCoord_realizes (C : CanonicalDrs H) {n i : ℕ} (hi : i ≤ n) :
    potentialVector (potentialBasis C n) (potentialWCoord n C.lam i) = C.w i := by
  induction i with
  | zero => rw [potentialWCoord, potentialVector_unit _ (by omega), potentialBasis_zero]
  | succ i ih =>
    have hin : i < n := by omega
    have hile : i ≤ n := by omega
    change potentialVector (potentialBasis C n) (fun j => potentialWCoord n C.lam i j
      - C.lam / 2 * (potentialUnit (3 * n + 2) (1 + i) j
        + potentialUnit (3 * n + 2) (n + 2 + i) j)) = _
    rw [potentialVector_sub, potentialVector_mul, potentialVector_add,
      potentialVector_unit _ (by omega), potentialVector_unit _ (by omega),
      potentialBasis_a C hile, potentialBasis_xi C hin, ih hile,
      C.hw_upd i, C.d_eq_a_add_xi i, ← smul_add, smul_smul]
    congr 2
    ring

noncomputable def potentialXPoint (n : ℕ) (lam : ℝ) (i : ℕ) :
    PotentialPointData (3 * n + 2) (3 * n + 1) where
  position j := potentialWCoord n lam i j - (1 / 2) * potentialUnit (3 * n + 2) (1 + i) j
  gradient := potentialUnit (3 * n + 2) (1 + i)
  value := potentialUnit (3 * n + 1) i

noncomputable def potentialYPoint (n : ℕ) (lam : ℝ) (i : ℕ) :
    PotentialPointData (3 * n + 2) (3 * n + 1) where
  position j := potentialWCoord n lam i j - potentialUnit (3 * n + 2) (1 + i) j
    - (1 / 2) * potentialUnit (3 * n + 2) (n + 2 + i) j
  gradient := potentialUnit (3 * n + 2) (2 * n + 2 + i)
  value := potentialUnit (3 * n + 1) (n + 1 + i)

noncomputable def potentialGPoint (n : ℕ) (lam : ℝ) (i : ℕ) :
    PotentialPointData (3 * n + 2) (3 * n + 1) where
  position := (potentialYPoint n lam i).position
  gradient := potentialUnit (3 * n + 2) (n + 2 + i)
  value := potentialUnit (3 * n + 1) (2 * n + 1 + i)

def potentialOrigin (dim nv : ℕ) : PotentialPointData dim nv where
  position _ := 0
  gradient _ := 0
  value _ := 0

theorem potentialXPoint_realizes (C : CanonicalDrs H) {n i : ℕ} (hi : i ≤ n) :
    RealizesSmoothPotentialPoint C (potentialBasis C n) (potentialValues C n)
      (potentialXPoint n C.lam i) (C.x i) := by
  constructor
  · change potentialVector (potentialBasis C n) (fun j => potentialWCoord n C.lam i j
      - (1 / 2) * potentialUnit (3 * n + 2) (1 + i) j) = _
    rw [potentialVector_sub, potentialVector_mul, potentialVector_unit _ (by omega),
      potentialWCoord_realizes C hi, potentialBasis_a C hi, smul_smul]
    norm_num
    exact (C.hx_def i).symm
  · change potentialVector (potentialBasis C n) (potentialUnit (3 * n + 2) (1 + i)) = _
    rw [potentialVector_unit _ (by omega), potentialBasis_a C hi, C.ha_def i]
  · change potentialValue (potentialValues C n) (potentialUnit (3 * n + 1) i) = _
    rw [potentialValue_unit _ (by omega), potentialValues_x C hi]

theorem potentialYPoint_position (C : CanonicalDrs H) {n i : ℕ} (hi : i < n) :
    potentialVector (potentialBasis C n) (potentialYPoint n C.lam i).position = C.y i := by
  change potentialVector (potentialBasis C n) (fun j =>
    (potentialWCoord n C.lam i j - potentialUnit (3 * n + 2) (1 + i) j)
      - (1 / 2) * potentialUnit (3 * n + 2) (n + 2 + i) j) = _
  rw [potentialVector_sub, potentialVector_sub, potentialVector_mul,
    potentialVector_unit _ (by omega), potentialVector_unit _ (by omega),
    potentialWCoord_realizes C (Nat.le_of_lt hi),
    potentialBasis_a C (Nat.le_of_lt hi), potentialBasis_xi C hi, smul_smul]
  norm_num
  rw [C.hy_def i, C.hx_def i]
  simp only [two_smul]
  abel

theorem potentialYPoint_realizes (C : CanonicalDrs H) {n i : ℕ} (hi : i < n) :
    RealizesSmoothPotentialPoint C (potentialBasis C n) (potentialValues C n)
      (potentialYPoint n C.lam i) (C.y i) := by
  refine ⟨potentialYPoint_position C hi, ?_, ?_⟩
  · change potentialVector (potentialBasis C n) (potentialUnit (3 * n + 2) (2 * n + 2 + i)) = _
    rw [potentialVector_unit _ (by omega), potentialBasis_grad_y C hi]
  · change potentialValue (potentialValues C n) (potentialUnit (3 * n + 1) (n + 1 + i)) = _
    rw [potentialValue_unit _ (by omega), potentialValues_fy C hi]

theorem potentialGPoint_realizes (C : CanonicalDrs H) {n i : ℕ} (hi : i < n) :
    RealizesSubgradPotentialPoint C (potentialBasis C n) (potentialValues C n)
      (potentialGPoint n C.lam i) (C.y i) (C.ξ i) := by
  refine ⟨potentialYPoint_position C hi, ?_, ?_, C.hy_sub i⟩
  · change potentialVector (potentialBasis C n) (potentialUnit (3 * n + 2) (n + 2 + i)) = _
    rw [potentialVector_unit _ (by omega), potentialBasis_xi C hi]
  · change potentialValue (potentialValues C n) (potentialUnit (3 * n + 1) (2 * n + 1 + i)) = _
    rw [potentialValue_unit _ (by omega), potentialValues_gy C hi]

theorem potentialOrigin_smooth (C : CanonicalDrs H) {dim nv : ℕ}
    (u : Fin dim → H) (fv : Fin nv → ℝ) :
    RealizesSmoothPotentialPoint C u fv (potentialOrigin dim nv) 0 := by
  constructor <;> simp [potentialOrigin, potentialVector, potentialValue, C.hgrad0, C.hf0]

theorem potentialOrigin_subgrad (C : CanonicalDrs H) {dim nv : ℕ}
    (u : Fin dim → H) (fv : Fin nv → ℝ) :
    RealizesSubgradPotentialPoint C u fv (potentialOrigin dim nv) 0 0 := by
  refine ⟨?_, ?_, ?_, C.hg0_sub⟩ <;>
    simp [potentialOrigin, potentialVector, potentialValue, C.hg0]

/-- Coordinates of the residual `dᵢ`, the next gradient `bᵢ`, and its increment
`vᵢ`, as used in every feature of a potential link. -/
noncomputable def potentialDCoord (n i : ℕ) (j : Fin (3 * n + 2)) : ℝ :=
  (1 / 2) * (potentialUnit (3 * n + 2) (1 + i) j
    + potentialUnit (3 * n + 2) (n + 2 + i) j)

noncomputable def potentialBCoord (n i : ℕ) (j : Fin (3 * n + 2)) : ℝ :=
  (1 / 2) * potentialUnit (3 * n + 2) (1 + (i + 1)) j

noncomputable def potentialVCoord (n i : ℕ) (j : Fin (3 * n + 2)) : ℝ :=
  potentialBCoord n i j - (1 / 2) * potentialUnit (3 * n + 2) (1 + i) j

theorem potentialDCoord_realizes (C : CanonicalDrs H) {n i : ℕ} (hi : i < n) :
    potentialVector (potentialBasis C n) (potentialDCoord n i) = C.d i := by
  unfold potentialDCoord
  rw [potentialVector_mul, potentialVector_add,
    potentialVector_unit _ (by omega), potentialVector_unit _ (by omega),
    potentialBasis_a C (Nat.le_of_lt hi), potentialBasis_xi C hi,
    ← smul_add, smul_smul]
  norm_num
  exact (C.d_eq_a_add_xi i).symm

theorem potentialBCoord_realizes (C : CanonicalDrs H) {n i : ℕ} (hi : i < n) :
    potentialVector (potentialBasis C n) (potentialBCoord n i) = C.a (i + 1) := by
  unfold potentialBCoord
  rw [potentialVector_mul, potentialVector_unit _ (by omega),
    potentialBasis_a C (by omega : i + 1 ≤ n), smul_smul]
  norm_num

theorem potentialVCoord_realizes (C : CanonicalDrs H) {n i : ℕ} (hi : i < n) :
    potentialVector (potentialBasis C n) (potentialVCoord n i) = C.a (i + 1) - C.a i := by
  unfold potentialVCoord
  rw [potentialVector_sub, potentialBCoord_realizes C hi, potentialVector_mul,
    potentialVector_unit _ (by omega), potentialBasis_a C (Nat.le_of_lt hi), smul_smul]
  norm_num

noncomputable def potentialHCoord (n i : ℕ) (j : Fin (3 * n + 1)) : ℝ :=
  (1 / 2) * (potentialUnit (3 * n + 1) (n + 1 + i) j
    + potentialUnit (3 * n + 1) (2 * n + 1 + i) j)

theorem potentialValue_add {nv : ℕ} (fv a b : Fin nv → ℝ) :
    potentialValue fv (fun j => a j + b j) = potentialValue fv a + potentialValue fv b := by
  simp only [potentialValue, add_mul, Finset.sum_add_distrib]

theorem potentialValue_mul {nv : ℕ} (fv : Fin nv → ℝ) (c : ℝ) (a : Fin nv → ℝ) :
    potentialValue fv (fun j => c * a j) = c * potentialValue fv a := by
  simp only [potentialValue, mul_assoc, Finset.mul_sum]

theorem potentialHCoord_realizes (C : CanonicalDrs H) {n i : ℕ} (hi : i < n) :
    potentialValue (potentialValues C n) (potentialHCoord n i) = C.f (C.y i) + C.g (C.y i) := by
  unfold potentialHCoord
  rw [potentialValue_mul, potentialValue_add,
    potentialValue_unit _ (by omega), potentialValue_unit _ (by omega),
    potentialValues_fy C hi, potentialValues_gy C hi]
  ring

end DrsConjecture
