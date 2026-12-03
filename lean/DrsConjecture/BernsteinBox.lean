import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A tensor Bernstein sign test. At one axis an input monomial x^m contributes
choose(d-m,i-m) to the coefficient of x^i (1-x)^(d-i). Keeping the binomial
weights in the coefficients avoids rational arithmetic in the checker. -/

namespace DrsConjecture.BernsteinBox

abbrev Term := ℤ × List ℕ

def monomial : List ℝ → List ℕ → ℝ
  | x :: xs, m :: ms => x^m * monomial xs ms
  | _, _ => 1

def eval (p : List Term) (xs : List ℝ) : ℝ :=
  (p.map fun (a, ms) => (a : ℝ) * monomial xs ms).sum

private def fastChoose (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

private theorem fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
  unfold fastChoose
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹_›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def weight (d m i : ℕ) : ℕ := if m ≤ i then fastChoose (d-m) (i-m) else 0

private theorem monomial_expand (x : ℝ) {d m : ℕ} (hm : m ≤ d) :
    (∑ i ∈ Finset.range (d+1), x^i * (1-x)^(d-i) * (weight d m i : ℝ)) = x^m := by
  let f := fun i => x^i * (1-x)^(d-i) * (weight d m i : ℝ)
  change ∑ i ∈ Finset.range (d+1), f i = _
  rw [show d+1 = m+(d-m+1) by omega, Finset.sum_range_add]
  have hzero : ∑ i ∈ Finset.range m, f i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [f, weight, Nat.not_le.mpr (Finset.mem_range.mp hi)]
  rw [hzero, zero_add]
  calc
    _ = x^m * ∑ i ∈ Finset.range (d-m+1), x^i * (1-x)^(d-m-i) * ((d-m).choose i : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [f, weight, fastChoose_eq, Nat.le_add_right, if_true, Nat.add_sub_cancel_left, pow_add]
      rw [show d-(m+i) = d-m-i by omega]
      ring
    _ = _ := by rw [← add_pow]; simp

def slice (d i : ℕ) (p : List Term) : List Term :=
  p.map fun (a, ms) => (a * weight d (ms.headD 0) i, ms.tail)

def fits (d : ℕ) (p : List Term) : Bool := p.all fun t => t.2.headD 0 ≤ d

private theorem eval_slice {p : List Term} {d : ℕ} (h : fits d p = true) (x : ℝ) (xs : List ℝ) :
    eval p (x::xs) =
      ∑ i ∈ Finset.range (d+1), x^i*(1-x)^(d-i)*eval (slice d i p) xs := by
  induction p with
  | nil => simp [eval, slice]
  | cons t p ih =>
    obtain ⟨a, ms⟩ := t
    change (_ && fits d p) = true at h
    obtain ⟨hm, hp⟩ := Bool.and_eq_true_iff.mp h
    have hdeg : ms.headD 0 ≤ d := of_decide_eq_true hm
    have hexp := monomial_expand x hdeg
    have hmon : monomial (x::xs) ms = x^(ms.headD 0)*monomial xs ms.tail := by
      cases ms <;> simp [monomial]
    have he (z : Term) (q : List Term) (ys : List ℝ) :
        eval (z::q) ys = (z.1 : ℝ)*monomial ys z.2 + eval q ys := rfl
    simp only [slice, List.map_cons]
    rw [he, hmon, ih hp]
    simp only [he, Int.cast_mul, Int.cast_natCast, mul_add, Finset.sum_add_distrib]
    unfold slice
    apply congrArg (· + _)
    calc
      _ = (x^(ms.headD 0)) * ((a : ℝ)*monomial xs ms.tail) := by ring
      _ = _ := by
        rw [← hexp, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring

def check : List ℕ → List Term → Bool
  | [], p => 0 ≤ (p.map Prod.fst).sum
  | d::ds, p => fits d p && (List.range (d+1)).all (fun i => check ds (slice d i p))

theorem sound {ds : List ℕ} {p : List Term} {xs : List ℝ}
    (hc : check ds p = true) (hlen : xs.length = ds.length)
    (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) : 0 ≤ eval p xs := by
  induction ds generalizing xs p with
  | nil =>
    have : xs = [] := List.length_eq_zero_iff.mp hlen
    subst xs
    have h : 0 ≤ (p.map Prod.fst).sum := of_decide_eq_true hc
    have he : eval p [] = (((p.map Prod.fst).sum : ℤ) : ℝ) := by
      clear hc h
      induction p with
      | nil => simp [eval]
      | cons t ts ih =>
        obtain ⟨a, ms⟩ := t
        simpa [eval, monomial, Int.cast_sum] using congrArg ((a:ℝ) + ·) ih
    rw [he]
    exact_mod_cast h
  | cons d ds ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨hfit, hctrl⟩ := Bool.and_eq_true_iff.mp hc
      rw [eval_slice hfit]
      apply Finset.sum_nonneg
      intro i hi
      have hb := hx x (by simp)
      apply mul_nonneg (mul_nonneg (pow_nonneg hb.1 _) (pow_nonneg (sub_nonneg.mpr hb.2) _))
      apply ih ((List.all_eq_true.mp hctrl) i (List.mem_range.mpr (Finset.mem_range.mp hi)))
        (by simpa using hlen)
      intro z hz
      exact hx z (List.mem_cons_of_mem _ hz)

end DrsConjecture.BernsteinBox
