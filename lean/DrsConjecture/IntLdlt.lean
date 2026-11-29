import DrsConjecture.GramKernel
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped RealInnerProductSpace

namespace DrsConjecture

section IntHelpers

/-- Structural boolean universal quantifier over `0, 1, ..., n - 1`. -/
def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, P => allBelow n P && P n

theorem allBelow_iff {n : ℕ} {P : ℕ → Bool} :
    allBelow n P = true ↔ ∀ i < n, P i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact h1 i hlt
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩

/-- Structural boolean universal quantifier over `Fin n × Fin n`. -/
def allPairs (n : ℕ) (P : ℕ → ℕ → Bool) : Bool :=
  allBelow n fun i => allBelow n fun j => P i j

theorem allPairs_iff {n : ℕ} {P : ℕ → ℕ → Bool} :
    allPairs n P = true ↔ ∀ i j : Fin n, P i.val j.val = true := by
  simp only [allPairs, allBelow_iff]
  exact ⟨fun h i j => h i.val i.isLt j.val j.isLt, fun h i hi j hj => h ⟨i, hi⟩ ⟨j, hj⟩⟩

/-- Structural integer sum `∑_{k=0}^{m-1} f k`. -/
def sumUpTo : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | m + 1, f => sumUpTo m f + f m

theorem sumUpTo_cast_eq_finset_sum {m : ℕ} {f : ℕ → ℤ} :
    (sumUpTo m f : ℝ) = ∑ k : Fin m, (f k.val : ℝ) := by
  induction m with
  | zero => simp [sumUpTo]
  | succ m ih =>
    rw [sumUpTo, Int.cast_add, ih, Fin.sum_univ_castSucc]
    rfl

/-- Safe integer lookup into an `Array ℤ` (default `0`). -/
def arrGetInt (a : Array ℤ) (k : ℕ) : ℤ :=
  a.getD k 0

/-- Safe entry lookup for an `n × n` row-major integer matrix stored in `Array ℤ`. -/
def matGet (n : ℕ) (A : Array ℤ) (i j : ℕ) : ℤ :=
  A.getD (i * n + j) 0

/-- Find index `p < n` with largest diagonal entry `matGet n A p p`. -/
def findMaxDiag (n : ℕ) (A : Array ℤ) : ℕ :=
  let rec go (i bestIdx : ℕ) (bestVal : ℤ) : ℕ :=
    match i with
    | 0 => bestIdx
    | k + 1 =>
      let v := matGet n A k k
      if v > bestVal then go k k v else go k bestIdx bestVal
  match n with
  | 0 => 0
  | m + 1 => go m m (matGet n A m m)

/-- Compute next Bareiss Schur-complement integer matrix `B[i,j] = (piv * A[i,j] - A[i,p] * A[j,p]) / prev`. -/
def bareissNext (n : ℕ) (A : Array ℤ) (p : ℕ) (piv prev : ℤ) : Array ℤ :=
  Id.run do
    let mut out := Array.mkEmpty (n * n)
    for i in [:n] do
      let aip := matGet n A i p
      for j in [:n] do
        let num := piv * matGet n A i j - aip * matGet n A j p
        out := out.push (num / prev)
    return out

/-- Exact fraction-free Bareiss integer PSD checker.
At each pivot step, explicitly checks `prev * B[i,j] == piv * A[i,j] - A[i,p] * A[j,p]`
for all `i, j < n`, making soundness completely independent of `Array` / `Int.ediv` internals. -/
def bareissLoop (n : ℕ) : ℕ → Array ℤ → ℤ → Bool
  | 0, A, prev => decide (0 < prev) && allPairs n fun i j => decide (matGet n A i j = 0)
  | fuel + 1, A, prev =>
    if 0 < prev then
      if allPairs n fun i j => decide (matGet n A i j = 0) then
        true
      else
        let p := findMaxDiag n A
        if p < n then
          let piv := matGet n A p p
          if 0 < piv then
            let B := bareissNext n A p piv prev
            if allPairs n fun i j =>
                decide (prev * matGet n B i j = piv * matGet n A i j - matGet n A i p * matGet n A j p) then
              bareissLoop n fuel B piv
            else false
          else false
        else false
    else false

/-- Top-level exact Bareiss PSD check for an `n × n` integer matrix `A`. -/
def bareissPsdCheck (n : ℕ) (A : Array ℤ) : Bool :=
  bareissLoop n n A 1

/-- Fast single-pass parser from a whitespace-separated integer string literal to `Array ℤ`.
Allows large certificate matrices and weight arrays to elaborate as a single AST string literal node
while `checkCert` verifies every entry at `native_decide` / `decide` time. -/
def parseIntArray (s : String) : Array ℤ :=
  let (out, cur, sign, inNum) :=
    s.foldl
      (fun (acc, cur, sign, inNum) c =>
        if c == '-' then
          (acc, cur, -1, true)
        else if '0' ≤ c ∧ c ≤ '9' then
          (acc, cur * 10 + ((c.toNat - '0'.toNat : ℕ) : ℤ), sign, true)
        else if inNum then
          (acc.push (sign * cur), 0, 1, false)
        else
          (acc, 0, 1, false))
      (Array.empty, (0 : ℤ), (1 : ℤ), false)
  if inNum then out.push (sign * cur) else out

end IntHelpers

section BareissSoundness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pure Hilbert-space single Bareiss Schur-complement identity:
if `prev * B i j = A p p * A i j - A i p * A j p` for all `i, j`, then
`A p p * gramQuad A u = ‖∑ i, A i p • u i‖^2 + prev * gramQuad B u`. -/
theorem gramQuad_bareiss_step {n : ℕ} (A B : Fin n → Fin n → ℝ) (p : Fin n) (prev : ℝ)
    (hrel : ∀ i j : Fin n, prev * B i j = A p p * A i j - A i p * A j p)
    (u : Fin n → H) :
    A p p * gramQuad A u = ‖∑ i : Fin n, A i p • u i‖ ^ 2 + prev * gramQuad B u := by
  have hnorm : ‖∑ i : Fin n, A i p • u i‖ ^ 2
      = ∑ i : Fin n, ∑ j : Fin n, (A i p * A j p) * inner ℝ (u i) (u j) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hnorm]
  unfold gramQuad gramQuadF
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij := hrel i j
  calc A p p * (A i j * inner ℝ (u i) (u j))
      = (A p p * A i j) * inner ℝ (u i) (u j) := by ring
    _ = (A i p * A j p + prev * B i j) * inner ℝ (u i) (u j) := by
        have : A p p * A i j = A i p * A j p + prev * B i j := by linarith
        rw [this]
    _ = A i p * A j p * inner ℝ (u i) (u j) + prev * (B i j * inner ℝ (u i) (u j)) := by ring

/-- Exact soundness of `bareissLoop` in ANY real Hilbert space `H`. -/
theorem bareissLoop_sound {n fuel : ℕ} {A : Array ℤ} {prev : ℤ}
    (h : bareissLoop n fuel A prev = true) (u : Fin n → H) :
    0 ≤ gramQuad (fun i j : Fin n => (matGet n A i.val j.val : ℝ)) u := by
  induction fuel generalizing A prev with
  | zero =>
    simp only [bareissLoop, Bool.and_eq_true, decide_eq_true_eq, allPairs_iff] at h
    have hz : ∀ i j : Fin n, (matGet n A i.val j.val : ℝ) = 0 := fun i j => by
      exact_mod_cast h.2 i j
    unfold gramQuad gramQuadF
    simp [hz]
  | succ fuel ih =>
    unfold bareissLoop at h
    by_cases hprev : 0 < prev
    · rw [if_pos hprev] at h
      by_cases hzero : allPairs n (fun i j => decide (matGet n A i j = 0)) = true
      · rw [allPairs_iff] at hzero
        have hz : ∀ i j : Fin n, (matGet n A i.val j.val : ℝ) = 0 := fun i j => by
          exact_mod_cast (of_decide_eq_true (hzero i j))
        unfold gramQuad gramQuadF
        simp [hz]
      · rw [if_neg hzero] at h
        dsimp only at h
        set p := findMaxDiag n A
        by_cases hp : p < n
        · rw [if_pos hp] at h
          by_cases hpiv : 0 < matGet n A p p
          · rw [if_pos hpiv] at h
            set B := bareissNext n A p (matGet n A p p) prev
            by_cases hrel : allPairs n (fun i j =>
                decide (prev * matGet n B i j = matGet n A p p * matGet n A i j - matGet n A i p * matGet n A j p)) = true
            · rw [if_pos hrel] at h
              rw [allPairs_iff] at hrel
              let pFin : Fin n := ⟨p, hp⟩
              have hB_nn : 0 ≤ gramQuad (fun i j : Fin n => (matGet n B i.val j.val : ℝ)) u := ih h
              have hrelR : ∀ i j : Fin n,
                  (prev : ℝ) * (matGet n B i.val j.val : ℝ)
                    = (matGet n A pFin.val pFin.val : ℝ) * (matGet n A i.val j.val : ℝ)
                      - (matGet n A i.val pFin.val : ℝ) * (matGet n A j.val pFin.val : ℝ) := by
                intro i j
                have hij := of_decide_eq_true (hrel i j)
                exact_mod_cast hij
              have hstep := gramQuad_bareiss_step
                (fun i j : Fin n => (matGet n A i.val j.val : ℝ))
                (fun i j : Fin n => (matGet n B i.val j.val : ℝ))
                pFin (prev : ℝ) hrelR u
              have hprevR : (0 : ℝ) < (prev : ℝ) := by exact_mod_cast hprev
              have hpivR : (0 : ℝ) < (matGet n A pFin.val pFin.val : ℝ) := by exact_mod_cast hpiv
              have hrhs : 0 ≤ (matGet n A pFin.val pFin.val : ℝ) *
                  gramQuad (fun i j : Fin n => (matGet n A i.val j.val : ℝ)) u := by
                rw [hstep]
                exact add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hprevR) hB_nn)
              exact nonneg_of_mul_nonneg_right hrhs hpivR
            · rw [if_neg hrel] at h; contradiction
          · rw [if_neg hpiv] at h; contradiction
        · rw [if_neg hp] at h; contradiction
    · rw [if_neg hprev] at h; contradiction

/-- Top-level soundness: `bareissPsdCheck n A = true` certifies `0 ≤ gramQuad A u` in ANY `H`. -/
theorem gramQuad_nonneg_of_bareissPsdCheck {n : ℕ} {A : Array ℤ}
    (h : bareissPsdCheck n A = true) (u : Fin n → H) :
    0 ≤ gramQuad (fun i j : Fin n => (matGet n A i.val j.val : ℝ)) u :=
  bareissLoop_sound h u

/-- Scaled version: if `M i j = (matGet n A i j : ℝ) / scale` with `scale > 0`,
then `bareissPsdCheck n A = true` certifies `0 ≤ gramQuad M u`. -/
theorem gramQuad_nonneg_of_bareissPsdCheck_div {n : ℕ} {A : Array ℤ} {scale : ℝ}
    (hscale : 0 < scale) (h : bareissPsdCheck n A = true) (u : Fin n → H) :
    0 ≤ gramQuad (fun i j : Fin n => (matGet n A i.val j.val : ℝ) / scale) u := by
  have h1 := gramQuad_nonneg_of_bareissPsdCheck h u
  have heq : gramQuad (fun i j : Fin n => (matGet n A i.val j.val : ℝ) / scale) u
      = gramQuad (fun i j : Fin n => (matGet n A i.val j.val : ℝ)) u / scale := by
    unfold gramQuad gramQuadF
    simp_rw [div_eq_mul_inv, mul_assoc, mul_comm scale⁻¹, ← mul_assoc, ← Finset.sum_mul]
  rw [heq]
  exact div_nonneg h1 (le_of_lt hscale)

end BareissSoundness

section UnscaledBernsteinAndKernel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unscaled integer Bernstein coefficient `b̃_j = ∑_{k=0}^j p[k] * C(d - k, j - k)`.
Satisfies `∑_{k=0}^d p[k] s^k = ∑_{j=0}^d b̃_j s^j (1 - s)^{d - j}` identically with NO denominators. -/
def bernCoeffInt (d : ℕ) (p : Array ℤ) (j : ℕ) : ℤ :=
  sumUpTo (j + 1) fun k => arrGetInt p k * (Nat.choose (d - k) (j - k) : ℤ)

/-- Exact evaluation `∑_{k=0}^d p[k] * s^k` of an integer polynomial truncated at degree `d`. -/
def polyEvalD (d : ℕ) (p : Array ℤ) (s : ℝ) : ℝ :=
  ∑ k : Fin (d + 1), (arrGetInt p k.val : ℝ) * s ^ (k : ℕ)

/-- Core denominator-free binomial expansion identity on `s ∈ ℝ`:
`∑_{k=0}^d a_k s^k = ∑_{j=0}^d (∑_{k=0}^j a_k C(d - k, j - k)) s^j (1 - s)^{d - j}`. -/
theorem poly_eq_unscaled_bernstein {d : ℕ} (a : ℕ → ℝ) (s : ℝ) :
    ∑ k : Fin (d + 1), a k.val * s ^ k.val
      = ∑ j : Fin (d + 1),
          (∑ k : Fin (j.val + 1), a k.val * (Nat.choose (d - k.val) (j.val - k.val) : ℝ))
          * (s ^ j.val * (1 - s) ^ (d - j.val)) := by
  have hterm : ∀ k : Fin (d + 1),
      a k.val * s ^ k.val
        = ∑ j : Fin (d + 1),
            if k.val ≤ j.val then
              (a k.val * (Nat.choose (d - k.val) (j.val - k.val) : ℝ)) * (s ^ j.val * (1 - s) ^ (d - j.val))
            else 0 := by
    intro k
    have hpow : (1 : ℝ) = ∑ m ∈ Finset.range (d - k.val + 1),
        s ^ m * (1 - s) ^ (d - k.val - m) * (Nat.choose (d - k.val) m : ℝ) := by
      have h1 := add_pow s (1 - s) (d - k.val)
      have hadd : s + (1 - s) = 1 := by ring
      rw [hadd, one_pow] at h1
      exact h1
    have hk_le : k.val ≤ d := Nat.lt_succ_iff.mp k.isLt
    calc a k.val * s ^ k.val
        = a k.val * s ^ k.val * 1 := by ring
      _ = a k.val * s ^ k.val * ∑ m ∈ Finset.range (d - k.val + 1),
            s ^ m * (1 - s) ^ (d - k.val - m) * (Nat.choose (d - k.val) m : ℝ) := by rw [← hpow]
      _ = ∑ m ∈ Finset.range (d - k.val + 1),
            (a k.val * (Nat.choose (d - k.val) m : ℝ)) * (s ^ (k.val + m) * (1 - s) ^ (d - (k.val + m))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [pow_add, Nat.sub_add_eq]
          ring
      _ = ∑ j ∈ (Finset.univ : Finset (Fin (d + 1))).filter (fun j => k.val ≤ j.val),
            (a k.val * (Nat.choose (d - k.val) (j.val - k.val) : ℝ)) * (s ^ j.val * (1 - s) ^ (d - j.val)) := by
          refine Finset.sum_bij
            (fun m hm => ⟨k.val + m, by simp only [Finset.mem_range] at hm; omega⟩)
            (fun m hm => by
              simp only [Finset.mem_range] at hm
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              omega)
            (fun m₁ _ m₂ _ h => by
              have hval := congrArg Fin.val h
              dsimp only at hval
              omega)
            (fun j hj => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              refine ⟨j.val - k.val, ?_, ?_⟩
              · simp only [Finset.mem_range]; omega
              · ext; dsimp only; omega)
            (fun m _ => by
              dsimp only
              have : k.val + m - k.val = m := by omega
              rw [this])
      _ = ∑ j : Fin (d + 1),
            if k.val ≤ j.val then
              (a k.val * (Nat.choose (d - k.val) (j.val - k.val) : ℝ)) * (s ^ j.val * (1 - s) ^ (d - j.val))
            else 0 := by
          rw [Finset.sum_filter]
  calc ∑ k : Fin (d + 1), a k.val * s ^ k.val
      = ∑ k : Fin (d + 1), ∑ j : Fin (d + 1),
          if k.val ≤ j.val then
            (a k.val * (Nat.choose (d - k.val) (j.val - k.val) : ℝ)) * (s ^ j.val * (1 - s) ^ (d - j.val))
          else 0 := Finset.sum_congr rfl fun k _ => hterm k
    _ = ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
          if k.val ≤ j.val then
            (a k.val * (Nat.choose (d - k.val) (j.val - k.val) : ℝ)) * (s ^ j.val * (1 - s) ^ (d - j.val))
          else 0 := Finset.sum_comm
    _ = ∑ j : Fin (d + 1),
          (∑ k : Fin (j.val + 1), a k.val * (Nat.choose (d - k.val) (j.val - k.val) : ℝ))
          * (s ^ j.val * (1 - s) ^ (d - j.val)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, ← Finset.sum_filter]
        refine Finset.sum_bij
          (fun k hk => ⟨k.val, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun k₁ _ k₂ _ h => by
            dsimp only at h
            exact Fin.ext (congrArg (@Fin.val (j.val + 1)) h))
          (fun k _ => by
            refine ⟨⟨k.val, by have := k.isLt; have := j.isLt; omega⟩, ?_, by ext; rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact Nat.lt_succ_iff.mp k.isLt)
          (fun _ _ => rfl)

/-- Check that all unscaled Bernstein coefficients of `p` at degree `d` are `≥ 0`. -/
def checkPolyBernNonneg (d : ℕ) (p : Array ℤ) : Bool :=
  allBelow (d + 1) fun j => decide (0 ≤ bernCoeffInt d p j)

/-- Check that all unscaled Bernstein coefficients of `p` at degree `d` are `> 0`. -/
def checkPolyBernPos (d : ℕ) (p : Array ℤ) : Bool :=
  allBelow (d + 1) fun j => decide (0 < bernCoeffInt d p j)

theorem polyEvalD_nonneg_of_bern {d : ℕ} {p : Array ℤ}
    (h : checkPolyBernNonneg d p = true) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ polyEvalD d p s := by
  unfold polyEvalD
  rw [poly_eq_unscaled_bernstein (fun k => (arrGetInt p k : ℝ)) s]
  rw [checkPolyBernNonneg, allBelow_iff] at h
  refine Finset.sum_nonneg fun j _ => ?_
  have hj : 0 ≤ bernCoeffInt d p j.val := of_decide_eq_true (h j.val j.isLt)
  have hcast : (bernCoeffInt d p j.val : ℝ)
      = ∑ k : Fin (j.val + 1), (arrGetInt p k.val : ℝ) * (Nat.choose (d - k.val) (j.val - k.val) : ℝ) := by
    unfold bernCoeffInt
    rw [sumUpTo_cast_eq_finset_sum]
    refine Finset.sum_congr rfl fun k _ => by push_cast; rfl
  rw [← hcast]
  have hjR : (0 : ℝ) ≤ (bernCoeffInt d p j.val : ℝ) := by exact_mod_cast hj
  exact mul_nonneg hjR (mul_nonneg (pow_nonneg hs0 _) (pow_nonneg (sub_nonneg.mpr hs1) _))

theorem polyEvalD_pos_of_bern {d : ℕ} {p : Array ℤ}
    (h : checkPolyBernPos d p = true) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < polyEvalD d p s := by
  unfold polyEvalD
  rw [poly_eq_unscaled_bernstein (fun k => (arrGetInt p k : ℝ)) s]
  rw [checkPolyBernPos, allBelow_iff] at h
  have hsum1 : ∑ j : Fin (d + 1), (Nat.choose d j.val : ℝ) * (s ^ j.val * (1 - s) ^ (d - j.val)) = 1 := by
    have h1 := add_pow s (1 - s) d
    have hadd : s + (1 - s) = 1 := by ring
    rw [hadd, one_pow] at h1
    rw [Fin.sum_univ_eq_sum_range (fun j => (Nat.choose d j : ℝ) * (s ^ j * (1 - s) ^ (d - j)))]
    trans (∑ m ∈ Finset.range (d + 1), s ^ m * (1 - s) ^ (d - m) * (Nat.choose d m : ℝ))
    · refine Finset.sum_congr rfl fun j _ => by ring
    · exact h1.symm
  have hex : ∃ j : Fin (d + 1), 0 < s ^ j.val * (1 - s) ^ (d - j.val) := by
    by_contra hall
    push_neg at hall
    have hzero : ∑ j : Fin (d + 1), (Nat.choose d j.val : ℝ) * (s ^ j.val * (1 - s) ^ (d - j.val)) ≤ 0 := by
      refine Finset.sum_nonpos fun j _ => ?_
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hall j)
    linarith
  rcases hex with ⟨j₀, hj₀⟩
  refine Finset.sum_pos' (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · have hj : 0 < bernCoeffInt d p j.val := of_decide_eq_true (h j.val j.isLt)
    have hcast : (bernCoeffInt d p j.val : ℝ)
        = ∑ k : Fin (j.val + 1), (arrGetInt p k.val : ℝ) * (Nat.choose (d - k.val) (j.val - k.val) : ℝ) := by
      unfold bernCoeffInt; rw [sumUpTo_cast_eq_finset_sum]
      refine Finset.sum_congr rfl fun k _ => by push_cast; rfl
    rw [← hcast]
    have hjR : (0 : ℝ) < (bernCoeffInt d p j.val : ℝ) := by exact_mod_cast hj
    exact mul_nonneg (le_of_lt hjR) (mul_nonneg (pow_nonneg hs0 _) (pow_nonneg (sub_nonneg.mpr hs1) _))
  · have hj : 0 < bernCoeffInt d p j₀.val := of_decide_eq_true (h j₀.val j₀.isLt)
    have hcast : (bernCoeffInt d p j₀.val : ℝ)
        = ∑ k : Fin (j₀.val + 1), (arrGetInt p k.val : ℝ) * (Nat.choose (d - k.val) (j₀.val - k.val) : ℝ) := by
      unfold bernCoeffInt; rw [sumUpTo_cast_eq_finset_sum]
      refine Finset.sum_congr rfl fun k _ => by push_cast; rfl
    rw [← hcast]
    have hjR : (0 : ℝ) < (bernCoeffInt d p j₀.val : ℝ) := by exact_mod_cast hj
    exact mul_pos hjR hj₀

/-- Matrix-polynomial Bernstein nonnegativity using unscaled integer Bernstein control matrices
`B_j[r,c] = ∑_{k=0}^j M_k[r,c] * C(d - k, j - k)` certified by `bareissPsdCheck`. -/
theorem gramQuad_poly_nonneg_of_bernstein {n d : ℕ}
    (M : Fin (d + 1) → Fin n → Fin n → ℝ)
    (B : Fin (d + 1) → Array ℤ)
    (hB_eq : ∀ (j : Fin (d + 1)) (r c : Fin n),
      (matGet n (B j) r.val c.val : ℝ)
        = ∑ k : Fin (j.val + 1), M ⟨k.val, by omega⟩ r c * (Nat.choose (d - k.val) (j.val - k.val) : ℝ))
    (hB_psd : ∀ j : Fin (d + 1), bareissPsdCheck n (B j) = true)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (u : Fin n → H) :
    0 ≤ ∑ k : Fin (d + 1), s ^ k.val * gramQuad (M k) u := by
  have hid : (∑ k : Fin (d + 1), s ^ k.val * gramQuad (M k) u)
      = ∑ j : Fin (d + 1),
          (s ^ j.val * (1 - s) ^ (d - j.val))
          * gramQuad (fun r c : Fin n => (matGet n (B j) r.val c.val : ℝ)) u := by
    have h1 : (∑ k : Fin (d + 1), s ^ k.val * gramQuad (M k) u)
        = ∑ k : Fin (d + 1), gramQuad (M k) u * s ^ k.val :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [h1]
    have h2 := @poly_eq_unscaled_bernstein d (fun k => if hk : k < d + 1 then gramQuad (M ⟨k, hk⟩) u else 0) s
    have hlhs : (∑ k : Fin (d + 1), (if hk : k.val < d + 1 then gramQuad (M ⟨k.val, hk⟩) u else 0) * s ^ k.val)
        = ∑ k : Fin (d + 1), gramQuad (M k) u * s ^ k.val := by
      refine Finset.sum_congr rfl fun k _ => by simp [k.isLt]
    rw [← hlhs, h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    congr 1
    unfold gramQuad gramQuadF
    simp_rw [hB_eq j, Finset.sum_mul]
    calc ∑ k : Fin (j.val + 1),
            (if hk : k.val < d + 1 then ∑ r : Fin n, ∑ c : Fin n, M ⟨k.val, hk⟩ r c * inner ℝ (u r) (u c) else 0)
            * (Nat.choose (d - k.val) (j.val - k.val) : ℝ)
        = ∑ k : Fin (j.val + 1), ∑ r : Fin n, ∑ c : Fin n,
            M ⟨k.val, by omega⟩ r c * (Nat.choose (d - k.val) (j.val - k.val) : ℝ) * inner ℝ (u r) (u c) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk : k.val < d + 1 := by omega
          rw [dif_pos hk, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ r : Fin n, ∑ k : Fin (j.val + 1), ∑ c : Fin n,
            M ⟨k.val, by omega⟩ r c * (Nat.choose (d - k.val) (j.val - k.val) : ℝ) * inner ℝ (u r) (u c) :=
          Finset.sum_comm
      _ = ∑ r : Fin n, ∑ c : Fin n, ∑ k : Fin (j.val + 1),
            M ⟨k.val, by omega⟩ r c * (Nat.choose (d - k.val) (j.val - k.val) : ℝ) * inner ℝ (u r) (u c) :=
          Finset.sum_congr rfl fun r _ => Finset.sum_comm
  rw [hid]
  refine Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (pow_nonneg hs0 _) (pow_nonneg (sub_nonneg.mpr hs1) _))
      (gramQuad_nonneg_of_bareissPsdCheck (hB_psd j) u)

/-- Nullspace quotient lemma: if `M` is symmetric, `M * ker = 0`, and `ker idx = 1`,
then `gramQuad M u` equals the reduced `(n - 1) × (n - 1)` quadratic form on `idx.succAbove`
evaluated at the shifted basis `v i = u i - ker i • u idx`. -/
theorem gramQuad_eq_reduced_of_nullvec {n : ℕ}
    (M : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hsym : ∀ i j, M i j = M j i)
    (ker : Fin (n + 1) → ℝ)
    (hker : ∀ i, ∑ j : Fin (n + 1), M i j * ker j = 0)
    (idx : Fin (n + 1)) (hidx : ker idx = 1)
    (u : Fin (n + 1) → H) :
    gramQuad M u
      = gramQuad (fun i j : Fin n => M (idx.succAbove i) (idx.succAbove j))
          (fun i : Fin n => u (idx.succAbove i) - ker (idx.succAbove i) • u idx) := by
  let v : Fin (n + 1) → H := fun i => u i - ker i • u idx
  have hv_idx : v idx = 0 := by simp [v, hidx]
  have hshift : gramQuad M v = gramQuad M u := by
    unfold gramQuad gramQuadF
    have hexp : ∀ i j : Fin (n + 1),
        M i j * inner ℝ (v i) (v j)
          = M i j * inner ℝ (u i) (u j)
            - (M i j * ker j) * inner ℝ (u i) (u idx)
            - (M i j * ker i) * inner ℝ (u idx) (u j)
            + (ker i * (M i j * ker j)) * inner ℝ (u idx) (u idx) := by
      intro i j
      simp only [v, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ht1 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (M i j * ker j) * inner ℝ (u i) (u idx) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_mul, hker i, zero_mul]
    have ht2 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (M i j * ker i) * inner ℝ (u idx) (u j) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hsym_j : ∑ i : Fin (n + 1), M i j * ker i = 0 := by
        simpa [hsym] using hker j
      rw [← Finset.sum_mul, hsym_j, zero_mul]
    have ht3 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (ker i * (M i j * ker j)) * inner ℝ (u idx) (u idx) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hker i, mul_zero, zero_mul]
    rw [ht1, ht2, ht3]
    ring
  rw [← hshift]
  unfold gramQuad gramQuadF
  rw [Fin.sum_univ_succAbove _ idx]
  simp only [hv_idx, inner_zero_left, mul_zero, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succAbove _ idx]
  simp only [hv_idx, inner_zero_right, mul_zero, zero_add]
  rfl

/-- Positivstellensatz `deg_t = 0` directly from `gramQuad` nonnegativity of `M0` (2n × 2n) and `Ms` (n × n). -/
theorem gramQuad_pstell_deg0_nonneg {n : ℕ}
    (Q0 Q1 Q2 Ms : Fin n → Fin n → ℝ)
    (M0 : Fin (2 * n) → Fin (2 * n) → ℝ)
    (hM0 : ∀ v : Fin (2 * n) → H, 0 ≤ gramQuad M0 v)
    (hMs : ∀ v : Fin n → H, 0 ≤ gramQuad Ms v)
    (h00 : ∀ i j : Fin n, Q0 i j = M0 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
    (h01 : ∀ i j : Fin n,
      Q1 i j = M0 ⟨i.val, by omega⟩ ⟨n + j.val, by omega⟩
        + M0 ⟨n + i.val, by omega⟩ ⟨j.val, by omega⟩ + Ms i j)
    (h02 : ∀ i j : Fin n, Q2 i j = M0 ⟨n + i.val, by omega⟩ ⟨n + j.val, by omega⟩ - Ms i j)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (u : Fin n → H) :
    0 ≤ gramQuad Q0 u + s * gramQuad Q1 u + s ^ 2 * gramQuad Q2 u := by
  let v : Fin (2 * n) → H := fun k =>
    if h : k.val < n then u ⟨k.val, h⟩ else s • u ⟨k.val - n, by omega⟩
  have h1 : 0 ≤ gramQuad M0 v := hM0 v
  have h2 : 0 ≤ s * (1 - s) * gramQuad Ms u :=
    mul_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hs1)) (hMs u)
  have hsplit : ∀ f : Fin (2 * n) → ℝ,
      ∑ k : Fin (2 * n), f k
        = (∑ i : Fin n, f ⟨i.val, by omega⟩) + (∑ i : Fin n, f ⟨n + i.val, by omega⟩) := by
    intro f
    have h2n : 2 * n = n + n := by omega
    have hl : (∑ k : Fin (2 * n), f k)
        = ∑ k ∈ Finset.range (2 * n), if hk : k < 2 * n then f ⟨k, hk⟩ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => if hk : k < 2 * n then f ⟨k, hk⟩ else 0)]
      refine Finset.sum_congr rfl fun k _ => by simp [k.isLt]
    rw [hl, show Finset.range (2 * n) = Finset.range (n + n) from congrArg Finset.range h2n,
        Finset.sum_range_add]
    congr 1
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => by
        simp [show i.val < 2 * n by omega]
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => by
        simp [show n + i.val < 2 * n by omega]
  have hid : gramQuad Q0 u + s * gramQuad Q1 u + s ^ 2 * gramQuad Q2 u
      = gramQuad M0 v + s * (1 - s) * gramQuad Ms u := by
    unfold gramQuad gramQuadF
    rw [hsplit]
    simp_rw [hsplit]
    have hv0 : ∀ i : Fin n, v ⟨i.val, by omega⟩ = u i := fun i => by
      simp [v, i.isLt]
    have hv1 : ∀ i : Fin n, v ⟨n + i.val, by omega⟩ = s • u i := fun i => by
      have hnot : ¬ (n + i.val < n) := by omega
      simp [v, hnot]
    simp_rw [hv0, hv1, real_inner_smul_left, real_inner_smul_right,
        Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h00 i j, h01 i j, h02 i j]
    ring
  linarith

/-- Nonnegativity of a Gram quadratic form is preserved by reindexing its basis. -/
theorem gramQuadF_nonneg_of_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (M : κ → κ → ℝ)
    (hM : ∀ v : κ → H, 0 ≤ gramQuadF M v) (u : ι → H) :
    0 ≤ gramQuadF (fun i j => M (e i) (e j)) u := by
  have heq : gramQuadF (fun i j => M (e i) (e j)) u
      = gramQuadF M (fun k => u (e.symm k)) := by
    unfold gramQuadF
    refine Fintype.sum_equiv e _ _ fun i => ?_
    refine Fintype.sum_equiv e _ _ fun j => ?_
    simp
  rw [heq]
  exact hM _

/-- Exact Positivstellensatz `deg_t = 2` soundness on `t ≥ 0, s ∈ [0, 1]` (`rational_core.py`). -/
theorem gramQuadF_pstell_deg2_nonneg {n : ℕ}
    (Q : Fin 3 → Fin 3 → Fin n → Fin n → ℝ)
    (M0 : (Fin 4 × Fin n) → (Fin 4 × Fin n) → ℝ)
    (Mt Ms : (Fin 2 × Fin n) → (Fin 2 × Fin n) → ℝ)
    (Mts : Fin n → Fin n → ℝ)
    (hM0 : ∀ v : Fin 4 × Fin n → H, 0 ≤ gramQuadF M0 v)
    (hMt : ∀ v : Fin 2 × Fin n → H, 0 ≤ gramQuadF Mt v)
    (hMs : ∀ v : Fin 2 × Fin n → H, 0 ≤ gramQuadF Ms v)
    (hMts : ∀ v : Fin n → H, 0 ≤ gramQuad Mts v)
    (h00 : ∀ i j, Q 0 0 i j = M0 (0, i) (0, j))
    (h20 : ∀ i j, Q 2 0 i j = M0 (1, i) (1, j))
    (h02 : ∀ i j, Q 0 2 i j = M0 (2, i) (2, j) - Ms (0, i) (0, j))
    (h22 : ∀ i j, Q 2 2 i j = M0 (3, i) (3, j) - Ms (1, i) (1, j))
    (h10 : ∀ i j, Q 1 0 i j = M0 (0, i) (1, j) + M0 (1, i) (0, j) + Mt (0, i) (0, j))
    (h01 : ∀ i j, Q 0 1 i j = M0 (0, i) (2, j) + M0 (2, i) (0, j) + Ms (0, i) (0, j))
    (h21 : ∀ i j, Q 2 1 i j = M0 (1, i) (3, j) + M0 (3, i) (1, j) + Ms (1, i) (1, j))
    (h12 : ∀ i j, Q 1 2 i j = (M0 (2, i) (3, j) + M0 (3, i) (2, j)) + Mt (1, i) (1, j)
        - (Ms (0, i) (1, j) + Ms (1, i) (0, j)) - Mts i j)
    (h11 : ∀ i j, Q 1 1 i j = (M0 (0, i) (3, j) + M0 (3, i) (0, j) + M0 (1, i) (2, j) + M0 (2, i) (1, j))
        + (Mt (0, i) (1, j) + Mt (1, i) (0, j))
        + (Ms (0, i) (1, j) + Ms (1, i) (0, j)) + Mts i j)
    {t s : ℝ} (ht0 : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (u : Fin n → H) :
    0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, t ^ (a : ℕ) * s ^ (b : ℕ) * gramQuad (Q a b) u := by
  let v0 : Fin 4 × Fin n → H := fun ⟨p, i⟩ => match p with
    | 0 => u i
    | 1 => t • u i
    | 2 => s • u i
    | 3 => (t * s) • u i
  let vt : Fin 2 × Fin n → H := fun ⟨p, i⟩ => if p = 0 then u i else s • u i
  let vs : Fin 2 × Fin n → H := fun ⟨p, i⟩ => if p = 0 then u i else t • u i
  have h1 : 0 ≤ gramQuadF M0 v0 := hM0 v0
  have h2 : 0 ≤ t * gramQuadF Mt vt := mul_nonneg ht0 (hMt vt)
  have h3 : 0 ≤ s * (1 - s) * gramQuadF Ms vs :=
    mul_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hs1)) (hMs vs)
  have h4 : 0 ≤ t * s * (1 - s) * gramQuad Mts u :=
    mul_nonneg (mul_nonneg (mul_nonneg ht0 hs0) (sub_nonneg.mpr hs1))
      (hMts u)
  have hid : (∑ a : Fin 3, ∑ b : Fin 3, t ^ (a : ℕ) * s ^ (b : ℕ) * gramQuad (Q a b) u)
      = gramQuadF M0 v0 + t * gramQuadF Mt vt + s * (1 - s) * gramQuadF Ms vs
        + t * s * (1 - s) * gramQuad Mts u := by
    unfold gramQuad gramQuadF
    simp_rw [Fintype.sum_prod_type]
    have h4swap : ∀ F : Fin 4 → Fin 4 → Fin n → Fin n → ℝ,
        (∑ p : Fin 4, ∑ i : Fin n, ∑ q : Fin 4, ∑ j : Fin n, F p q i j)
          = ∑ p : Fin 4, ∑ q : Fin 4, ∑ i : Fin n, ∑ j : Fin n, F p q i j := fun F => by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    have h2swap : ∀ F : Fin 2 → Fin 2 → Fin n → Fin n → ℝ,
        (∑ p : Fin 2, ∑ i : Fin n, ∑ q : Fin 2, ∑ j : Fin n, F p q i j)
          = ∑ p : Fin 2, ∑ q : Fin 2, ∑ i : Fin n, ∑ j : Fin n, F p q i j := fun F => by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    rw [h4swap, h2swap, h2swap]
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_two, Fin.isValue,
        Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, mul_add,
        Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [v0, vt, vs, Fin.isValue]
    simp_rw [real_inner_smul_left, real_inner_smul_right]
    rw [h00 i j, h01 i j, h02 i j, h10 i j, h11 i j, h12 i j, h20 i j, h21 i j, h22 i j]
    ring
  linarith

/-- Flat-matrix quadratic Positivstellensatz soundness for Bareiss-certified blocks.
The block order is `[1, t, s, t*s]` for `M0`, `[1, s]` for `Mt`, and `[1, t]` for `Ms`. -/
theorem gramQuad_pstell_deg2_nonneg {n : ℕ}
    (Q : Fin 3 → Fin 3 → Fin n → Fin n → ℝ)
    (M0 : Fin (4 * n) → Fin (4 * n) → ℝ)
    (Mt Ms : Fin (2 * n) → Fin (2 * n) → ℝ)
    (Mts : Fin n → Fin n → ℝ)
    (hM0 : ∀ v : Fin (4 * n) → H, 0 ≤ gramQuad M0 v)
    (hMt : ∀ v : Fin (2 * n) → H, 0 ≤ gramQuad Mt v)
    (hMs : ∀ v : Fin (2 * n) → H, 0 ≤ gramQuad Ms v)
    (hMts : ∀ v : Fin n → H, 0 ≤ gramQuad Mts v)
    (h00 : ∀ i j, Q 0 0 i j = M0 (finProdFinEquiv (0, i)) (finProdFinEquiv (0, j)))
    (h20 : ∀ i j, Q 2 0 i j = M0 (finProdFinEquiv (1, i)) (finProdFinEquiv (1, j)))
    (h02 : ∀ i j, Q 0 2 i j = M0 (finProdFinEquiv (2, i)) (finProdFinEquiv (2, j)) - Ms (finProdFinEquiv (0, i)) (finProdFinEquiv (0, j)))
    (h22 : ∀ i j, Q 2 2 i j = M0 (finProdFinEquiv (3, i)) (finProdFinEquiv (3, j)) - Ms (finProdFinEquiv (1, i)) (finProdFinEquiv (1, j)))
    (h10 : ∀ i j, Q 1 0 i j = M0 (finProdFinEquiv (0, i)) (finProdFinEquiv (1, j)) + M0 (finProdFinEquiv (1, i)) (finProdFinEquiv (0, j)) + Mt (finProdFinEquiv (0, i)) (finProdFinEquiv (0, j)))
    (h01 : ∀ i j, Q 0 1 i j = M0 (finProdFinEquiv (0, i)) (finProdFinEquiv (2, j)) + M0 (finProdFinEquiv (2, i)) (finProdFinEquiv (0, j)) + Ms (finProdFinEquiv (0, i)) (finProdFinEquiv (0, j)))
    (h21 : ∀ i j, Q 2 1 i j = M0 (finProdFinEquiv (1, i)) (finProdFinEquiv (3, j)) + M0 (finProdFinEquiv (3, i)) (finProdFinEquiv (1, j)) + Ms (finProdFinEquiv (1, i)) (finProdFinEquiv (1, j)))
    (h12 : ∀ i j, Q 1 2 i j = (M0 (finProdFinEquiv (2, i)) (finProdFinEquiv (3, j)) + M0 (finProdFinEquiv (3, i)) (finProdFinEquiv (2, j))) + Mt (finProdFinEquiv (1, i)) (finProdFinEquiv (1, j))
        - (Ms (finProdFinEquiv (0, i)) (finProdFinEquiv (1, j)) + Ms (finProdFinEquiv (1, i)) (finProdFinEquiv (0, j))) - Mts i j)
    (h11 : ∀ i j, Q 1 1 i j = (M0 (finProdFinEquiv (0, i)) (finProdFinEquiv (3, j)) + M0 (finProdFinEquiv (3, i)) (finProdFinEquiv (0, j)) + M0 (finProdFinEquiv (1, i)) (finProdFinEquiv (2, j)) + M0 (finProdFinEquiv (2, i)) (finProdFinEquiv (1, j)))
        + (Mt (finProdFinEquiv (0, i)) (finProdFinEquiv (1, j)) + Mt (finProdFinEquiv (1, i)) (finProdFinEquiv (0, j)))
        + (Ms (finProdFinEquiv (0, i)) (finProdFinEquiv (1, j)) + Ms (finProdFinEquiv (1, i)) (finProdFinEquiv (0, j))) + Mts i j)
    {t s : ℝ} (ht0 : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (u : Fin n → H) :
    0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, t ^ (a : ℕ) * s ^ (b : ℕ) * gramQuad (Q a b) u := by
  apply gramQuadF_pstell_deg2_nonneg Q
    (fun i j => M0 (finProdFinEquiv i) (finProdFinEquiv j))
    (fun i j => Mt (finProdFinEquiv i) (finProdFinEquiv j))
    (fun i j => Ms (finProdFinEquiv i) (finProdFinEquiv j)) Mts
    (gramQuadF_nonneg_of_equiv finProdFinEquiv M0 hM0)
    (gramQuadF_nonneg_of_equiv finProdFinEquiv Mt hMt)
    (gramQuadF_nonneg_of_equiv finProdFinEquiv Ms hMs) hMts
    h00
    h20
    h02
    h22
    h10
    h01
    h21
    h12
    h11
    ht0 hs0 hs1 u

end UnscaledBernsteinAndKernel

end DrsConjecture
