import DrsConjecture.IntLdlt
import Mathlib.Data.Rat.Cast.Order

/-! Computable sparse bivariate rational polynomials, with kernel-proved
evaluation laws and a bounded-degree coefficient comparison checker. -/

namespace DrsConjecture.PotentialPoly

abbrev Term := ℕ × ℕ × ℚ
abbrev Poly := List Term

def const (q : ℚ) : Poly := [(0, 0, q)]
def varT : Poly := [(1, 0, 1)]
def varS : Poly := [(0, 1, 1)]
def add (p q : Poly) : Poly := p ++ q
def termMul (m n : Term) : Term := (m.1 + n.1, m.2.1 + n.2.1, m.2.2 * n.2.2)
def mul (p q : Poly) : Poly := p.flatMap fun m => q.map (termMul m)
def neg (p : Poly) : Poly := p.map fun m => (m.1, m.2.1, -m.2.2)
def sub (p q : Poly) : Poly := add p (neg q)
def scale (c : ℚ) (p : Poly) : Poly := p.map fun m => (m.1, m.2.1, c * m.2.2)

noncomputable def termEval (m : Term) (t s : ℝ) : ℝ :=
  (m.2.2 : ℝ) * t ^ m.1 * s ^ m.2.1

noncomputable def eval : Poly → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | m :: p, t, s => termEval m t s + eval p t s

@[simp] theorem eval_nil (t s : ℝ) : eval [] t s = 0 := rfl
@[simp] theorem eval_cons (m : Term) (p : Poly) (t s : ℝ) :
    eval (m :: p) t s = termEval m t s + eval p t s := rfl

@[simp] theorem eval_const (q : ℚ) (t s : ℝ) : eval (const q) t s = q := by
  simp [const, eval, termEval]

@[simp] theorem eval_varT (t s : ℝ) : eval varT t s = t := by
  simp [varT, eval, termEval]

@[simp] theorem eval_varS (t s : ℝ) : eval varS t s = s := by
  simp [varS, eval, termEval]

theorem eval_append (p q : Poly) (t s : ℝ) :
    eval (p ++ q) t s = eval p t s + eval q t s := by
  induction p with
  | nil => simp [eval]
  | cons m p ih => simp [eval, ih, add_assoc]

@[simp] theorem eval_add (p q : Poly) (t s : ℝ) :
    eval (add p q) t s = eval p t s + eval q t s := eval_append p q t s

theorem termEval_mul (m n : Term) (t s : ℝ) :
    termEval (termMul m n) t s = termEval m t s * termEval n t s := by
  simp only [termEval, termMul, Rat.cast_mul, pow_add]
  ring

theorem eval_map_termMul (m : Term) (p : Poly) (t s : ℝ) :
    eval (p.map (termMul m)) t s = termEval m t s * eval p t s := by
  induction p with
  | nil => simp [eval]
  | cons n p ih => simp [eval, termEval_mul, ih, mul_add]

@[simp] theorem eval_mul (p q : Poly) (t s : ℝ) :
    eval (mul p q) t s = eval p t s * eval q t s := by
  induction p with
  | nil => simp [mul, eval]
  | cons m p ih =>
    simp only [mul, List.flatMap_cons, eval_append, eval_map_termMul, eval_cons]
    change _ = _ at ih
    rw [show eval (List.flatMap (fun m => List.map (termMul m) q) p) t s =
      eval p t s * eval q t s from ih]
    ring

@[simp] theorem eval_neg (p : Poly) (t s : ℝ) : eval (neg p) t s = -eval p t s := by
  induction p with
  | nil => simp [neg, eval]
  | cons m p ih =>
    simp only [neg, List.map_cons, eval_cons]
    change termEval (m.1, m.2.1, -m.2.2) t s + eval (neg p) t s = _
    rw [ih]
    simp only [termEval, Rat.cast_neg]
    ring

@[simp] theorem eval_sub (p q : Poly) (t s : ℝ) :
    eval (sub p q) t s = eval p t s - eval q t s := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem eval_scale (c : ℚ) (p : Poly) (t s : ℝ) :
    eval (scale c p) t s = (c : ℝ) * eval p t s := by
  induction p with
  | nil => simp [scale, eval]
  | cons m p ih =>
    simp only [scale, List.map_cons, eval_cons]
    change termEval (m.1, m.2.1, c * m.2.2) t s + eval (scale c p) t s = _
    rw [ih]
    simp only [termEval, Rat.cast_mul]
    ring

def coeff : Poly → ℕ → ℕ → ℚ
  | [], _, _ => 0
  | m :: p, a, b => (if m.1 = a ∧ m.2.1 = b then m.2.2 else 0) + coeff p a b

/-- The checker deliberately bounds every stored term, including terms with
zero coefficient, so no out-of-range cancellation argument is trusted. -/
def checkSupport (p : Poly) : Bool :=
  p.all fun m => decide (m.1 < 3 ∧ m.2.1 < 3)

theorem checkSupport_iff (p : Poly) :
    checkSupport p = true ↔ ∀ m ∈ p, m.1 < 3 ∧ m.2.1 < 3 := by
  simp [checkSupport, List.all_eq_true]

theorem termEval_eq_coeff (m : Term) (hm : m.1 < 3 ∧ m.2.1 < 3) (t s : ℝ) :
    termEval m t s = ∑ a : Fin 3, ∑ b : Fin 3,
      t ^ a.val * s ^ b.val * (if m.1 = a.val ∧ m.2.1 = b.val then (m.2.2 : ℝ) else 0) := by
  have ha (a : Fin 3) : m.1 = a.val ↔ a = ⟨m.1, hm.1⟩ := by
    constructor
    · intro h; exact Fin.ext h.symm
    · intro h; exact (congrArg Fin.val h).symm
  have hb (b : Fin 3) : m.2.1 = b.val ↔ b = ⟨m.2.1, hm.2⟩ := by
    constructor
    · intro h; exact Fin.ext h.symm
    · intro h; exact (congrArg Fin.val h).symm
  simp_rw [ha, hb, mul_ite, mul_zero]
  simp [ite_and, termEval]
  ring

theorem eval_eq_coeff (p : Poly) (hp : checkSupport p = true) (t s : ℝ) :
    eval p t s = ∑ a : Fin 3, ∑ b : Fin 3,
      t ^ a.val * s ^ b.val * (coeff p a.val b.val : ℝ) := by
  rw [checkSupport_iff] at hp
  induction p with
  | nil => simp [eval, coeff]
  | cons m p ih =>
    have hm := hp m (by simp)
    have hp' : ∀ n ∈ p, n.1 < 3 ∧ n.2.1 < 3 := fun n hn => hp n (by simp [hn])
    rw [eval_cons, termEval_eq_coeff m hm t s, ih hp']
    simp only [coeff, Rat.cast_add, apply_ite (fun q : ℚ => (q : ℝ)), Rat.cast_zero, mul_add,
      Finset.sum_add_distrib]

def checkEqual (p q : Poly) : Bool :=
  checkSupport p && checkSupport q &&
    allPairs 3 fun a b => decide (coeff p a b = coeff q a b)

theorem checkEqual_sound {p q : Poly} (h : checkEqual p q = true) (t s : ℝ) :
    eval p t s = eval q t s := by
  simp only [checkEqual, Bool.and_eq_true, allPairs_iff, decide_eq_true_eq] at h
  rw [eval_eq_coeff p h.1.1, eval_eq_coeff q h.1.2]
  simp_rw [h.2]

end DrsConjecture.PotentialPoly
