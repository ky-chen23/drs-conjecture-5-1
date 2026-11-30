import DrsConjecture.PotentialProjection
import DrsConjecture.PotentialEngine
import DrsConjecture.PotentialAtoms

namespace DrsConjecture

/-- Exact rational affine coordinates for one interpolation point. -/
structure RationalPotentialPoint (dim nv : ℕ) where
  position0 : Fin dim → ℚ
  position1 : Fin dim → ℚ
  gradient : Fin dim → ℚ
  value : Fin nv → ℚ

noncomputable def RationalPotentialPoint.eval {dim nv : ℕ}
    (P : RationalPotentialPoint dim nv) (s : ℝ) : PotentialPointData dim nv where
  position i := (P.position0 i : ℝ) + s * (P.position1 i : ℝ)
  gradient i := (P.gradient i : ℝ)
  value i := (P.value i : ℝ)

def rationalPotentialRow0 {dim nv : ℕ} (curvature : ℚ)
    (P Q : RationalPotentialPoint dim nv) (i j : Fin dim) : ℚ :=
  -(Q.gradient i * (P.position0 j - Q.position0 j)
      + Q.gradient j * (P.position0 i - Q.position0 i)) / 2
    - curvature * (P.gradient i - Q.gradient i) * (P.gradient j - Q.gradient j)

def rationalPotentialRow1 {dim nv : ℕ}
    (P Q : RationalPotentialPoint dim nv) (i j : Fin dim) : ℚ :=
  -(Q.gradient i * (P.position1 j - Q.position1 j)
      + Q.gradient j * (P.position1 i - Q.position1 i)) / 2

theorem rationalPotentialRow_eval {dim nv : ℕ} (curvature : ℚ)
    (P Q : RationalPotentialPoint dim nv) (s : ℝ) (i j : Fin dim) :
    potentialRowMatrix (curvature : ℝ) (P.eval s) (Q.eval s) i j =
      (rationalPotentialRow0 curvature P Q i j : ℝ)
        + s * (rationalPotentialRow1 P Q i j : ℝ) := by
  simp only [potentialRowMatrix, RationalPotentialPoint.eval, rationalPotentialRow0,
    rationalPotentialRow1, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_div,
    Rat.cast_neg, Rat.cast_ofNat]
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem rationalPotentialRow_gram {dim nv : ℕ} (curvature : ℚ)
    (P Q : RationalPotentialPoint dim nv) (s : ℝ) (u : Fin dim → H) :
    gramQuad (potentialRowMatrix (curvature : ℝ) (P.eval s) (Q.eval s)) u =
      gramQuad (fun i j => (rationalPotentialRow0 curvature P Q i j : ℝ)) u
        + s * gramQuad (fun i j => (rationalPotentialRow1 P Q i j : ℝ)) u := by
  unfold gramQuad gramQuadF
  simp_rw [rationalPotentialRow_eval, add_mul, Finset.sum_add_distrib]
  congr 1
  simp only [Finset.mul_sum, mul_assoc]

/-- Materialize each coordinate once before the quadratic row comparison. -/
@[noinline] def RationalPotentialPoint.cache {dim nv : ℕ}
    (P : RationalPotentialPoint dim nv) : RationalPotentialPoint dim nv :=
  let p0 := Array.ofFn P.position0
  let p1 := Array.ofFn P.position1
  let g := Array.ofFn P.gradient
  let f := Array.ofFn P.value
  { position0 := fun i => p0[i.val]'(by simp [p0])
    position1 := fun i => p1[i.val]'(by simp [p1])
    gradient := fun i => g[i.val]'(by simp [g])
    value := fun i => f[i.val]'(by simp [f]) }

theorem RationalPotentialPoint.cache_eq {dim nv : ℕ} (P : RationalPotentialPoint dim nv) :
    P.cache = P := by
  cases P
  simp only [RationalPotentialPoint.cache, Array.getElem_ofFn]

/-- Explicit Boolean iteration over finite coordinates, without constructing
decidability for a dependent universal proposition. -/
def potentialFinAll (n : ℕ) (p : Fin n → Bool) : Bool := (List.finRange n).all p

theorem potentialFinAll_iff {n : ℕ} {p : Fin n → Bool} :
    potentialFinAll n p = true ↔ ∀ i, p i = true := by
  simp [potentialFinAll, List.all_eq_true]

/-- Decidable comparison between one exported pair of integer atom rows and the
symbolic rational interpolation row.  Matrices use row-major order after `nv`
function-value entries. -/
def checkRationalPotentialRow {dim nv : ℕ} (row0 row1 : Array ℤ) (offset : ℕ)
    (scale curvature : ℚ) (P Q : RationalPotentialPoint dim nv) : Bool :=
  let P := P.cache
  let Q := Q.cache
  (potentialFinAll nv fun i => decide
    ((arrGetInt row0 (offset + i.val) : ℚ) = scale * (P.value i - Q.value i))) &&
  (potentialFinAll nv fun i => decide (arrGetInt row1 (offset + i.val) = 0)) &&
  (potentialFinAll dim fun i => potentialFinAll dim fun j => decide
    ((arrGetInt row0 (offset + nv + i.val * dim + j.val) : ℚ) =
      scale * rationalPotentialRow0 curvature P Q i j)) &&
  (potentialFinAll dim fun i => potentialFinAll dim fun j => decide
    ((arrGetInt row1 (offset + nv + i.val * dim + j.val) : ℚ) =
      scale * rationalPotentialRow1 P Q i j))

/-- Every successful rational row comparison yields exact real coefficient
identities.  This theorem uses no native computation. -/
theorem checkRationalPotentialRow_sound {dim nv : ℕ} (row0 row1 : Array ℤ) (offset : ℕ)
    (scale curvature : ℚ) (P Q : RationalPotentialPoint dim nv)
    (hc : checkRationalPotentialRow row0 row1 offset scale curvature P Q = true) :
    (∀ i : Fin nv, (arrGetInt row0 (offset + i.val) : ℝ) =
      (scale : ℝ) * ((P.value i : ℝ) - (Q.value i : ℝ))) ∧
    (∀ i : Fin nv, (arrGetInt row1 (offset + i.val) : ℝ) = 0) ∧
    (∀ i j : Fin dim, (arrGetInt row0 (offset + nv + i.val * dim + j.val) : ℝ) =
      (scale : ℝ) * (rationalPotentialRow0 curvature P Q i j : ℝ)) ∧
    (∀ i j : Fin dim, (arrGetInt row1 (offset + nv + i.val * dim + j.val) : ℝ) =
      (scale : ℝ) * (rationalPotentialRow1 P Q i j : ℝ)) := by
  simp only [checkRationalPotentialRow, RationalPotentialPoint.cache_eq,
    Bool.and_eq_true, potentialFinAll_iff, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hf0, hf1⟩, hq0⟩, hq1⟩ := hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact_mod_cast hf0 i
  · intro i
    exact_mod_cast hf1 i
  · intro i j
    exact_mod_cast hq0 i j
  · intro i j
    exact_mod_cast hq1 i j

def rationalPotentialUnit (dim index : ℕ) (j : Fin dim) : ℚ :=
  if j.val = index then 1 else 0

def rationalPotentialPrefix {dim : ℕ} (start count : ℕ) (j : Fin dim) : ℚ :=
  if start ≤ j.val ∧ j.val < start + count then 1 else 0

@[simp] theorem rationalPotentialUnit_cast (dim index : ℕ) (j : Fin dim) :
    (rationalPotentialUnit dim index j : ℝ) = potentialUnit dim index j := by
  unfold rationalPotentialUnit potentialUnit
  split_ifs <;> norm_num

@[simp] theorem rationalPotentialPrefix_cast {dim : ℕ} (start count : ℕ) (j : Fin dim) :
    (rationalPotentialPrefix start count j : ℝ) = potentialPrefix start count j := by
  unfold rationalPotentialPrefix potentialPrefix
  split_ifs <;> norm_num

def rationalPotentialW0 (n : ℕ) (lo : ℚ) (i : ℕ) (j : Fin (3 * n + 2)) : ℚ :=
  rationalPotentialUnit (3 * n + 2) 0 j
    - lo / 2 * (rationalPotentialPrefix 1 i j + rationalPotentialPrefix (n + 2) i j)

def rationalPotentialW1 (n : ℕ) (dl : ℚ) (i : ℕ) (j : Fin (3 * n + 2)) : ℚ :=
  -dl / 2 * (rationalPotentialPrefix 1 i j + rationalPotentialPrefix (n + 2) i j)

theorem rationalPotentialW_eval (n : ℕ) (lo dl : ℚ) (i : ℕ) (s : ℝ)
    (j : Fin (3 * n + 2)) :
    (rationalPotentialW0 n lo i j : ℝ) + s * (rationalPotentialW1 n dl i j : ℝ) =
      potentialWCoord n ((lo : ℝ) + s * (dl : ℝ)) i j := by
  rw [potentialWCoord_closed]
  simp only [rationalPotentialW0, rationalPotentialW1, Rat.cast_sub, Rat.cast_add,
    Rat.cast_mul, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat,
    rationalPotentialUnit_cast, rationalPotentialPrefix_cast]
  ring

def rationalPotentialX (n : ℕ) (lo dl : ℚ) (i : ℕ) :
    RationalPotentialPoint (3 * n + 2) (3 * n + 1) where
  position0 j := rationalPotentialW0 n lo i j - (1 / 2) * rationalPotentialUnit (3 * n + 2) (1 + i) j
  position1 := rationalPotentialW1 n dl i
  gradient := rationalPotentialUnit (3 * n + 2) (1 + i)
  value := rationalPotentialUnit (3 * n + 1) i

def rationalPotentialY (n : ℕ) (lo dl : ℚ) (i : ℕ) :
    RationalPotentialPoint (3 * n + 2) (3 * n + 1) where
  position0 j := rationalPotentialW0 n lo i j - rationalPotentialUnit (3 * n + 2) (1 + i) j
    - (1 / 2) * rationalPotentialUnit (3 * n + 2) (n + 2 + i) j
  position1 := rationalPotentialW1 n dl i
  gradient := rationalPotentialUnit (3 * n + 2) (2 * n + 2 + i)
  value := rationalPotentialUnit (3 * n + 1) (n + 1 + i)

def rationalPotentialG (n : ℕ) (lo dl : ℚ) (i : ℕ) :
    RationalPotentialPoint (3 * n + 2) (3 * n + 1) where
  position0 := (rationalPotentialY n lo dl i).position0
  position1 := rationalPotentialW1 n dl i
  gradient := rationalPotentialUnit (3 * n + 2) (n + 2 + i)
  value := rationalPotentialUnit (3 * n + 1) (2 * n + 1 + i)

def rationalPotentialOrigin (dim nv : ℕ) : RationalPotentialPoint dim nv where
  position0 _ := 0
  position1 _ := 0
  gradient _ := 0
  value _ := 0

private theorem point_ext {dim nv : ℕ} (P Q : PotentialPointData dim nv)
    (hp : P.position = Q.position) (hg : P.gradient = Q.gradient) (hv : P.value = Q.value) : P = Q := by
  cases P
  cases Q
  cases hp
  cases hg
  cases hv
  rfl

theorem rationalPotentialX_eval (n : ℕ) (lo dl : ℚ) (i : ℕ) (s : ℝ) :
    (rationalPotentialX n lo dl i).eval s =
      potentialXPoint n ((lo : ℝ) + s * (dl : ℝ)) i := by
  apply point_ext
  · funext j
    change (((rationalPotentialW0 n lo i j - 1 / 2 * rationalPotentialUnit (3 * n + 2) (1 + i) j : ℚ) : ℝ)
        + s * (rationalPotentialW1 n dl i j : ℝ)) = _
    simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      rationalPotentialUnit_cast]
    change _ = potentialWCoord n ((lo : ℝ) + s * (dl : ℝ)) i j - _
    rw [← rationalPotentialW_eval]
    ring
  · funext j
    exact rationalPotentialUnit_cast _ _ j
  · funext j
    exact rationalPotentialUnit_cast _ _ j

theorem rationalPotentialY_eval (n : ℕ) (lo dl : ℚ) (i : ℕ) (s : ℝ) :
    (rationalPotentialY n lo dl i).eval s =
      potentialYPoint n ((lo : ℝ) + s * (dl : ℝ)) i := by
  apply point_ext
  · funext j
    change (((rationalPotentialW0 n lo i j - rationalPotentialUnit (3 * n + 2) (1 + i) j
        - 1 / 2 * rationalPotentialUnit (3 * n + 2) (n + 2 + i) j : ℚ) : ℝ)
        + s * (rationalPotentialW1 n dl i j : ℝ)) = _
    simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      rationalPotentialUnit_cast]
    change _ = potentialWCoord n ((lo : ℝ) + s * (dl : ℝ)) i j - _ - _
    rw [← rationalPotentialW_eval]
    ring
  · funext j
    exact rationalPotentialUnit_cast _ _ j
  · funext j
    exact rationalPotentialUnit_cast _ _ j

theorem rationalPotentialG_eval (n : ℕ) (lo dl : ℚ) (i : ℕ) (s : ℝ) :
    (rationalPotentialG n lo dl i).eval s =
      potentialGPoint n ((lo : ℝ) + s * (dl : ℝ)) i := by
  apply point_ext
  · have h := congrArg (fun P : PotentialPointData (3 * n + 2) (3 * n + 1) => P.position)
        (rationalPotentialY_eval n lo dl i s)
    exact h
  · funext j
    exact rationalPotentialUnit_cast _ _ j
  · funext j
    exact rationalPotentialUnit_cast _ _ j

theorem rationalPotentialOrigin_eval (dim nv : ℕ) (s : ℝ) :
    (rationalPotentialOrigin dim nv).eval s = potentialOrigin dim nv := by
  apply point_ext <;> funext j <;> simp [rationalPotentialOrigin, RationalPotentialPoint.eval, potentialOrigin]

/-- The checked exported atom rows evaluate to the scaled interpolation slack. -/
theorem checkRationalPotentialRow_atoms {dim nv : ℕ} (row0 row1 : Array ℤ) (offset : ℕ)
    (scale curvature : ℚ) (P Q : RationalPotentialPoint dim nv)
    (hc : checkRationalPotentialRow row0 row1 offset scale curvature P Q = true)
    (fv : Fin nv → ℝ) (u : Fin dim → H) (s : ℝ) :
    potentialDot row0 offset (potentialAtoms fv u) + s * potentialDot row1 offset (potentialAtoms fv u) =
      (scale : ℝ) * (potentialRowValue fv (P.eval s) (Q.eval s)
        + gramQuad (potentialRowMatrix (curvature : ℝ) (P.eval s) (Q.eval s)) u) := by
  obtain ⟨hf0, hf1, hq0, hq1⟩ := checkRationalPotentialRow_sound row0 row1 offset scale curvature P Q hc
  have hq0' (i j : Fin dim) :
      (arrGetInt row0 (offset + nv + (finProdFinEquiv (i, j)).val) : ℝ) =
        (scale : ℝ) * (rationalPotentialRow0 curvature P Q i j : ℝ) := by
    simpa [finProdFinEquiv, Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hq0 i j
  have hq1' (i j : Fin dim) :
      (arrGetInt row1 (offset + nv + (finProdFinEquiv (i, j)).val) : ℝ) =
        (scale : ℝ) * (rationalPotentialRow1 P Q i j : ℝ) := by
    simpa [finProdFinEquiv, Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hq1 i j
  have hfv0 : (∑ j : Fin nv, (arrGetInt row0 (offset + j.val) : ℝ) * fv j) =
      (scale : ℝ) * potentialRowValue fv (P.eval s) (Q.eval s) := by
    simp only [hf0, potentialRowValue, potentialValue, RationalPotentialPoint.eval,
      Finset.mul_sum, mul_assoc]
  have hfv1 : (∑ j : Fin nv, (arrGetInt row1 (offset + j.val) : ℝ) * fv j) = 0 := by
    simp only [hf1, zero_mul, Finset.sum_const_zero]
  have hgram0 : gramQuad (fun i j : Fin dim =>
      (arrGetInt row0 (offset + nv + (finProdFinEquiv (i, j)).val) : ℝ)) u =
      (scale : ℝ) * gramQuad (fun i j => (rationalPotentialRow0 curvature P Q i j : ℝ)) u := by
    simp only [gramQuad, gramQuadF, hq0', Finset.mul_sum, mul_assoc]
  have hgram1 : gramQuad (fun i j : Fin dim =>
      (arrGetInt row1 (offset + nv + (finProdFinEquiv (i, j)).val) : ℝ)) u =
      (scale : ℝ) * gramQuad (fun i j => (rationalPotentialRow1 P Q i j : ℝ)) u := by
    simp only [gramQuad, gramQuadF, hq1', Finset.mul_sum, mul_assoc]
  rw [potentialDot_atoms, potentialDot_atoms, hfv0, hfv1, hgram0, hgram1,
    rationalPotentialRow_gram]
  ring

end DrsConjecture
