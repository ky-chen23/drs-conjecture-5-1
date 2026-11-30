import DrsConjecture.IntLdlt

/-!
Polynomial replay layer for potential certificates.  The coefficient checker is
independent of trajectory semantics: applications must also prove that its rows
are interpolation slacks and its target is the intended potential difference.
All results here are kernel proofs; concrete coefficient tables may be checked
by reflection at the leaves.
-/

namespace DrsConjecture

/-- Evaluation of a polynomial of degree at most two in each variable. -/
noncomputable def potentialEval (p : Fin 3 → Fin 3 → ℝ) (t s : ℝ) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, t ^ a.val * s ^ b.val * p a b

/-- Nonnegative endpoint weights, polynomial in the nonnegative time variable. -/
noncomputable def potentialWeight (w : Fin 3 → Fin 2 → ℝ) (t s : ℝ) : ℝ :=
  ∑ a : Fin 3, t ^ a.val * ((1 - s) * w a 0 + s * w a 1)

theorem potentialWeight_nonneg (w : Fin 3 → Fin 2 → ℝ)
    (hw : ∀ a b, 0 ≤ w a b) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ potentialWeight w t s := by
  apply Finset.sum_nonneg
  intro a _
  exact mul_nonneg (pow_nonneg ht _)
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hs1) (hw a 0))
      (mul_nonneg hs (hw a 1)))

/-- Coefficients of an endpoint-affine multiplier times an affine row. -/
def potentialRowCoeff {R : Type*} [Ring R] (w0 w1 r0 r1 : R) (b : ℕ) : R :=
  if b = 0 then w0 * r0
  else if b = 1 then w0 * r1 + (w1 - w0) * r0
  else if b = 2 then (w1 - w0) * r1 else 0

theorem potentialRowCoeff_eval (w : Fin 3 → Fin 2 → ℝ) (r0 r1 t s : ℝ) :
    potentialEval (fun a b => potentialRowCoeff (w a 0) (w a 1) r0 r1 b.val) t s =
      potentialWeight w t s * (r0 + s * r1) := by
  unfold potentialEval potentialWeight
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Fin.sum_univ_three, potentialRowCoeff, Fin.val_zero, Fin.val_one,
    Fin.val_two, ite_true, ite_false, one_ne_zero, OfNat.ofNat_ne_zero,
    OfNat.ofNat_ne_one, pow_zero, pow_one]
  ring

/-- Pure polynomial replay: nonnegative rows plus a nonnegative remainder. -/
theorem potential_replay_nonneg {m : ℕ}
    (target rem : Fin 3 → Fin 3 → ℝ)
    (w : Fin m → Fin 3 → Fin 2 → ℝ) (r0 r1 : Fin m → ℝ)
    (hcoeff : ∀ a b, target a b = rem a b +
      ∑ r : Fin m, potentialRowCoeff (w r a 0) (w r a 1) (r0 r) (r1 r) b.val)
    (hw : ∀ r a b, 0 ≤ w r a b)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hrows : ∀ r, 0 ≤ r0 r + s * r1 r)
    (hrem : 0 ≤ potentialEval rem t s) :
    0 ≤ potentialEval target t s := by
  have hid : potentialEval target t s = potentialEval rem t s +
      ∑ r : Fin m, potentialWeight (w r) t s * (r0 r + s * r1 r) := by
    simp_rw [← potentialRowCoeff_eval]
    unfold potentialEval
    simp_rw [hcoeff, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    calc
      _ = ∑ a : Fin 3, ∑ r : Fin m, ∑ b : Fin 3,
          t ^ a.val * s ^ b.val *
            potentialRowCoeff (w r a 0) (w r a 1) (r0 r) (r1 r) b.val := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hid]
  exact add_nonneg hrem (Finset.sum_nonneg fun r _ =>
    mul_nonneg (potentialWeight_nonneg (w r) (hw r) ht hs hs1) (hrows r))

/-- Integer coefficient tables for linear combinations of arbitrary real atoms.
The atoms may be function values or Gram entries. Tables are row-major.
`target` and `remainder` have shape 3 × 3 × atoms; row tables have shape
rows × atoms; weights have shape rows × 3 × 2. -/
structure PotentialReplayData where
  atoms : ℕ
  rows : ℕ
  target : Array ℤ
  remainder : Array ℤ
  row0 : Array ℤ
  row1 : Array ℤ
  weights : Array ℤ

def PotentialReplayData.weight (c : PotentialReplayData) (r a b : ℕ) : ℤ :=
  arrGetInt c.weights ((r * 3 + a) * 2 + b)

def PotentialReplayData.coeff (c : PotentialReplayData) (a b j : ℕ) : ℤ :=
  arrGetInt c.remainder ((a * 3 + b) * c.atoms + j) +
    sumUpTo c.rows (fun r => potentialRowCoeff (c.weight r a 0) (c.weight r a 1)
      (arrGetInt c.row0 (r * c.atoms + j)) (arrGetInt c.row1 (r * c.atoms + j)) b)

def checkPotentialReplay (c : PotentialReplayData) : Bool :=
  decide (c.target.size = 9 * c.atoms ∧ c.remainder.size = 9 * c.atoms ∧
    c.row0.size = c.rows * c.atoms ∧ c.row1.size = c.rows * c.atoms ∧
    c.weights.size = c.rows * 6) &&
  (allBelow c.rows fun r => allBelow 3 fun a => allBelow 2 fun b =>
    decide (0 ≤ c.weight r a b)) &&
  (allBelow 3 fun a => allBelow 3 fun b => allBelow c.atoms fun j =>
    decide (arrGetInt c.target ((a * 3 + b) * c.atoms + j) = c.coeff a b j))

noncomputable def potentialDot {n : ℕ} (v : Array ℤ) (offset : ℕ) (z : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (arrGetInt v (offset + j.val) : ℝ) * z j

theorem potentialRowCoeff_cast (w0 w1 r0 r1 : ℤ) (b : ℕ) :
    ((potentialRowCoeff w0 w1 r0 r1 b : ℤ) : ℝ) =
      potentialRowCoeff (w0 : ℝ) (w1 : ℝ) (r0 : ℝ) (r1 : ℝ) b := by
  simp only [potentialRowCoeff, Int.cast_ite, Int.cast_add, Int.cast_sub,
    Int.cast_mul, Int.cast_zero]

theorem potentialRowCoeff_dot {n : ℕ} (w0 w1 : ℝ)
    (v0 v1 : Fin n → ℝ) (z : Fin n → ℝ) (b : ℕ) :
    (∑ j : Fin n, potentialRowCoeff w0 w1 (v0 j) (v1 j) b * z j) =
      potentialRowCoeff w0 w1 (∑ j, v0 j * z j) (∑ j, v1 j * z j) b := by
  unfold potentialRowCoeff
  split_ifs <;>
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, zero_mul,
      Finset.sum_const_zero]

/-- Soundness of the executable integer coefficient checker for every real
valuation.  Row nonnegativity and remainder positivity are explicit obligations;
the checker alone does not establish a DRS bound. -/
theorem checkPotentialReplay_sound (c : PotentialReplayData)
    (hc : checkPotentialReplay c = true) (z : Fin c.atoms → ℝ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hrows : ∀ r : Fin c.rows, 0 ≤ potentialDot c.row0 (r.val * c.atoms) z +
      s * potentialDot c.row1 (r.val * c.atoms) z)
    (hrem : 0 ≤ potentialEval
      (fun a b => potentialDot c.remainder ((a.val * 3 + b.val) * c.atoms) z) t s) :
    0 ≤ potentialEval
      (fun a b => potentialDot c.target ((a.val * 3 + b.val) * c.atoms) z) t s := by
  simp only [checkPotentialReplay, Bool.and_eq_true, allBelow_iff,
    decide_eq_true_eq] at hc
  apply potential_replay_nonneg _ _
    (fun r a b => (c.weight r.val a.val b.val : ℝ))
    (fun r => potentialDot c.row0 (r.val * c.atoms) z)
    (fun r => potentialDot c.row1 (r.val * c.atoms) z) _ _ ht hs hs1 hrows hrem
  · intro a b
    unfold potentialDot
    have hentry (j : Fin c.atoms) := hc.2 a.val a.isLt b.val b.isLt j.val j.isLt
    simp_rw [hentry]
    simp only [PotentialReplayData.coeff, Int.cast_add, sumUpTo_cast_eq_finset_sum,
      potentialRowCoeff_cast, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    exact potentialRowCoeff_dot _ _ _ _ _ _
  · intro r a b
    change (0 : ℝ) ≤ (c.weight r.val a.val b.val : ℝ)
    exact_mod_cast hc.1.2 r.val r.isLt a.val a.isLt b.val b.isLt

end DrsConjecture
