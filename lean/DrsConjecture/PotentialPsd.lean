import DrsConjecture.IntLdlt

/-!
Integer Positivstellensatz certificates for the potential engine.  All matrices
use one common positive scale, cleared by the exporter.  This module checks
identities and positive semidefiniteness; it does not trust the exporter.
-/

namespace DrsConjecture

/-- The coefficient array is indexed by `a,b,i,j`, with both polynomial
degrees bounded by two.  Missing entries are zero, as for `matGet`. -/
structure IntegerPstellData where
  n : ℕ
  Q : Array ℤ
  M0 : Array ℤ
  Mt : Array ℤ
  Ms : Array ℤ
  Mts : Array ℤ

def pstellQEntry (c : IntegerPstellData) (a b i j : ℕ) : ℤ :=
  c.Q.getD (((a * 3 + b) * c.n + i) * c.n + j) 0

/-- Coefficients of the quadratic Positivstellensatz decomposition.  Blocks of
`M0` correspond to `[1,t,s,t*s]`, of `Mt` to `[1,s]`, and of `Ms` to `[1,t]`. -/
def pstell2Entry (c : IntegerPstellData) (a b i j : ℕ) : ℤ :=
  let m0 (p q : ℕ) := matGet (4 * c.n) c.M0 (p * c.n + i) (q * c.n + j)
  let mt (p q : ℕ) := matGet (2 * c.n) c.Mt (p * c.n + i) (q * c.n + j)
  let ms (p q : ℕ) := matGet (2 * c.n) c.Ms (p * c.n + i) (q * c.n + j)
  let mts := matGet c.n c.Mts i j
  match a, b with
  | 0, 0 => m0 0 0
  | 2, 0 => m0 1 1
  | 0, 2 => m0 2 2 - ms 0 0
  | 2, 2 => m0 3 3 - ms 1 1
  | 1, 0 => m0 0 1 + m0 1 0 + mt 0 0
  | 0, 1 => m0 0 2 + m0 2 0 + ms 0 0
  | 2, 1 => m0 1 3 + m0 3 1 + ms 1 1
  | 1, 2 => m0 2 3 + m0 3 2 + mt 1 1 - (ms 0 1 + ms 1 0) - mts
  | 1, 1 => m0 0 3 + m0 3 0 + m0 1 2 + m0 2 1
      + (mt 0 1 + mt 1 0) + (ms 0 1 + ms 1 0) + mts
  | _, _ => 0

def checkPstell2 (c : IntegerPstellData) : Bool :=
  bareissPsdCheck (4 * c.n) c.M0 && bareissPsdCheck (2 * c.n) c.Mt &&
  bareissPsdCheck (2 * c.n) c.Ms && bareissPsdCheck c.n c.Mts &&
  allBelow 3 fun a => allBelow 3 fun b => allPairs c.n fun i j =>
    decide (pstellQEntry c a b i j = pstell2Entry c a b i j)

/-- Constant-in-`t` decomposition, using `M0` of size `2n` and `Ms` of size `n`.
The `Mt` and `Mts` fields do not participate in this certificate. -/
def pstell0Entry (c : IntegerPstellData) (b i j : ℕ) : ℤ :=
  let m0 (p q : ℕ) := matGet (2 * c.n) c.M0 (p * c.n + i) (q * c.n + j)
  let ms := matGet c.n c.Ms i j
  match b with
  | 0 => m0 0 0
  | 1 => m0 0 1 + m0 1 0 + ms
  | 2 => m0 1 1 - ms
  | _ => 0

def checkPstell0 (c : IntegerPstellData) : Bool :=
  bareissPsdCheck (2 * c.n) c.M0 && bareissPsdCheck c.n c.Ms &&
  allBelow 3 fun b => allPairs c.n fun i j =>
    decide (pstellQEntry c 0 b i j = pstell0Entry c b i j)

section Soundness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem checkPstell2_sound (c : IntegerPstellData) (hc : checkPstell2 c = true)
    {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (u : Fin c.n → H) :
    0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, t ^ a.val * s ^ b.val *
      gramQuad (fun i j : Fin c.n => (pstellQEntry c a.val b.val i.val j.val : ℝ)) u := by
  simp only [checkPstell2, Bool.and_eq_true, allBelow_iff, allPairs_iff] at hc
  obtain ⟨⟨⟨⟨h0, htM⟩, hsM⟩, hts⟩, heq⟩ := hc
  have heqR (a b : Fin 3) (i j : Fin c.n) :
      (pstellQEntry c a.val b.val i.val j.val : ℝ)
        = (pstell2Entry c a.val b.val i.val j.val : ℝ) := by
    exact_mod_cast of_decide_eq_true (heq a.val a.isLt b.val b.isLt i j)
  apply gramQuad_pstell_deg2_nonneg
    (fun a b i j => (pstellQEntry c a.val b.val i.val j.val : ℝ))
    (fun i j => (matGet (4 * c.n) c.M0 i.val j.val : ℝ))
    (fun i j => (matGet (2 * c.n) c.Mt i.val j.val : ℝ))
    (fun i j => (matGet (2 * c.n) c.Ms i.val j.val : ℝ))
    (fun i j => (matGet c.n c.Mts i.val j.val : ℝ))
    (gramQuad_nonneg_of_bareissPsdCheck h0)
    (gramQuad_nonneg_of_bareissPsdCheck htM)
    (gramQuad_nonneg_of_bareissPsdCheck hsM)
    (gramQuad_nonneg_of_bareissPsdCheck hts)
    (by intro i j; simpa [pstell2Entry, finProdFinEquiv, Nat.add_comm, Nat.mul_comm] using heqR 0 0 i j)
    (by intro i j; simpa [pstell2Entry, finProdFinEquiv, Nat.add_comm, Nat.mul_comm] using heqR 2 0 i j)
    (by intro i j; simpa [pstell2Entry, finProdFinEquiv, Nat.add_comm, Nat.mul_comm] using heqR 0 2 i j)
    (by intro i j; simpa [pstell2Entry, finProdFinEquiv, Nat.add_comm, Nat.mul_comm] using heqR 2 2 i j)
    (by intro i j; simpa [pstell2Entry, finProdFinEquiv, Nat.add_comm, Nat.mul_comm] using heqR 1 0 i j)
    (by intro i j; simpa [pstell2Entry, finProdFinEquiv, Nat.add_comm, Nat.mul_comm] using heqR 0 1 i j)
    (by intro i j; simpa [pstell2Entry, finProdFinEquiv, Nat.add_comm, Nat.mul_comm] using heqR 2 1 i j)
    (by intro i j; simpa [pstell2Entry, finProdFinEquiv, Nat.add_comm, Nat.mul_comm] using heqR 1 2 i j)
    (by intro i j; simpa [pstell2Entry, finProdFinEquiv, Nat.add_comm, Nat.mul_comm] using heqR 1 1 i j)
    ht hs0 hs1 u

theorem checkPstell0_sound (c : IntegerPstellData) (hc : checkPstell0 c = true)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (u : Fin c.n → H) :
    0 ≤ ∑ b : Fin 3, s ^ b.val *
      gramQuad (fun i j : Fin c.n => (pstellQEntry c 0 b.val i.val j.val : ℝ)) u := by
  simp only [checkPstell0, Bool.and_eq_true, allBelow_iff, allPairs_iff] at hc
  obtain ⟨⟨h0, hsM⟩, heq⟩ := hc
  have heqR (b : Fin 3) (i j : Fin c.n) :
      (pstellQEntry c 0 b.val i.val j.val : ℝ)
        = (pstell0Entry c b.val i.val j.val : ℝ) := by
    exact_mod_cast of_decide_eq_true (heq b.val b.isLt i j)
  simpa only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one, one_mul] using
    gramQuad_pstell_deg0_nonneg
      (fun i j : Fin c.n => (pstellQEntry c 0 0 i.val j.val : ℝ))
      (fun i j : Fin c.n => (pstellQEntry c 0 1 i.val j.val : ℝ))
      (fun i j : Fin c.n => (pstellQEntry c 0 2 i.val j.val : ℝ))
      (fun i j : Fin c.n => (matGet c.n c.Ms i.val j.val : ℝ))
      (fun i j => (matGet (2 * c.n) c.M0 i.val j.val : ℝ))
      (gramQuad_nonneg_of_bareissPsdCheck h0)
      (gramQuad_nonneg_of_bareissPsdCheck hsM)
      (by intro i j; simpa [pstell0Entry] using heqR 0 i j)
      (by intro i j; simpa [pstell0Entry] using heqR 1 i j)
      (by intro i j; simpa [pstell0Entry] using heqR 2 i j)
      hs0 hs1 u

end Soundness

end DrsConjecture
