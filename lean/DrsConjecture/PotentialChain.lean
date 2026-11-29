import DrsConjecture.Normalization
import Mathlib.Data.Fin.VecNotation

open scoped RealInnerProductSpace

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A suffix of a canonical orbit is again a canonical orbit.  The global
minimizer and the smoothness and relaxation parameters are unchanged. -/
def CanonicalDrs.shift (C : CanonicalDrs H) (offset : ℕ) : CanonicalDrs H where
  f := C.f
  grad := C.grad
  dom := C.dom
  g := C.g
  r := C.r
  lam := C.lam
  w k := C.w (offset + k)
  x k := C.x (offset + k)
  y k := C.y (offset + k)
  a k := C.a (offset + k)
  ξ k := C.ξ (offset + k)
  d k := C.d (offset + k)
  hr := C.hr
  hlam := C.hlam
  hf := C.hf
  hf0 := C.hf0
  hgrad0 := C.hgrad0
  h0dom := C.h0dom
  hg0 := C.hg0
  hg0_sub := C.hg0_sub
  ha_def k := C.ha_def (offset + k)
  hx_def k := C.hx_def (offset + k)
  hy_def k := C.hy_def (offset + k)
  hd_def k := C.hd_def (offset + k)
  hy_sub k := C.hy_sub (offset + k)
  hw_upd k := by simpa only [Nat.add_assoc] using C.hw_upd (offset + k)

/-- The seven quadratic features in the exact certificate model. -/
noncomputable def potentialFeatures (C : CanonicalDrs H) (j : ℕ) : Fin 7 → ℝ :=
  let b := C.a (j + 1)
  let v := C.a (j + 1) - C.a j
  ![2 * inner ℝ (C.w (j + 1)) b, 2 * inner ℝ (C.w (j + 1)) v,
    2 * inner ℝ (C.d j) b, 2 * inner ℝ (C.d j) v,
    ‖b‖ ^ 2, 2 * inner ℝ b v, ‖v‖ ^ 2]

/-- The three redistributed function-value features.  The factor 2 matches
the function-value normalization in the rational certificate model. -/
noncomputable def potentialFunctionValues (C : CanonicalDrs H) (j : ℕ) : Fin 3 → ℝ :=
  ![2 * C.f (C.x j), 2 * C.f (C.x (j + 1)), 2 * C.f (C.y j)]

/-- General seven-feature potential with coefficients depending on polynomial
time and relaxation.  This is the common interpretation of all four link kinds. -/
noncomputable def U_general_at (C : CanonicalDrs H)
    (coeff : Fin 7 → ℝ → ℝ → ℝ) (fval : Fin 3 → ℝ → ℝ → ℝ)
    (k : ℝ) (j : ℕ) : ℝ :=
  ‖C.w (j + 1)‖ ^ 2
    + 2 * k * C.lam * (C.f (C.y j) + C.g (C.y j))
    + k * C.lam * (k * C.lam + 2 * (1 - C.lam)) * ‖C.d j‖ ^ 2
    + ∑ i : Fin 7, coeff i k C.lam * potentialFeatures C j i
    + ∑ i : Fin 3, fval i k C.lam * potentialFunctionValues C j i

/-- Coefficients of the unredistributed over-relaxed potential. -/
noncomputable def overCoefficients (i : Fin 7) (k lam : ℝ) : ℝ :=
  ![-1 / 2, -1 / 8, 7 / 8 + k * lam / 2, -23 / 8 + 3 * k / 2,
    2 - 3 * k / 8, -15 / 8 + 3 * k / 8, 17 / 4] i

/-- Compatible redistributed feature coefficients. -/
noncomputable def redistributedCoefficients (p q : ℝ) (i : Fin 7) (k lam : ℝ) : ℝ :=
  ![p, 0, k * lam * (1 / 2 + p), k * q, 0, k / 2, 0] i

/-- Function-value coefficients called `FVAL_SHARED` by the exporter. -/
noncomputable def sharedFunctionCoefficients (i : Fin 3) (k lam : ℝ) : ℝ :=
  ![k * (lam - 1 / 2), k / 2, -k * lam] i

/-- The over-relaxed potential with the polynomial time parameter `k` kept
separate from the local orbit index `j`.  Canonical gradients are the half-step
gradients used by the rational certificate model. -/
noncomputable def U_over_at (C : CanonicalDrs H) (k : ℝ) (j : ℕ) : ℝ :=
  let b := C.a (j + 1)
  let v := C.a (j + 1) - C.a j
  ‖C.w (j + 1)‖ ^ 2
    + 2 * k * C.lam * (C.f (C.y j) + C.g (C.y j))
    + k * C.lam * (k * C.lam + 2 * (1 - C.lam)) * ‖C.d j‖ ^ 2
    - inner ℝ (C.w (j + 1)) b
    - 1 / 4 * inner ℝ (C.w (j + 1)) v
    + (7 / 4 + k * C.lam) * inner ℝ (C.d j) b
    + (-23 / 4 + 3 * k) * inner ℝ (C.d j) v
    + (2 - 3 / 8 * k) * ‖b‖ ^ 2
    + (-15 / 4 + 3 / 4 * k) * inner ℝ b v
    + 17 / 4 * ‖v‖ ^ 2

/-- The compatible two-parameter redistributed potential.  Its function-value
terms agree with `FVAL_SHARED` after undoing the certificate model's factor 2. -/
noncomputable def U_redistributed_at (C : CanonicalDrs H) (p q k : ℝ) (j : ℕ) : ℝ :=
  let b := C.a (j + 1)
  let v := C.a (j + 1) - C.a j
  ‖C.w (j + 1)‖ ^ 2
    + k * C.lam * (k * C.lam + 2 * (1 - C.lam)) * ‖C.d j‖ ^ 2
    + 2 * k * ((C.lam - 1 / 2) * C.f (C.x j)
      + 1 / 2 * C.f (C.x (j + 1)) + C.lam * C.g (C.y j))
    + 2 * p * inner ℝ (C.w (j + 1)) b
    + 2 * k * C.lam * (1 / 2 + p) * inner ℝ (C.d j) b
    + 2 * k * q * inner ℝ (C.d j) v
    + k * inner ℝ b v

/-- Global over-relaxed potential at the zero-based orbit index `j`.
Thus the certificate's `startup-6` establishes a bound at `j = 5`. -/
noncomputable def U_over (C : CanonicalDrs H) (j : ℕ) : ℝ :=
  U_over_at C ((j : ℝ) + 1) j

/-- Global redistributed potential at the zero-based orbit index `j`. -/
noncomputable def U_redistributed (C : CanonicalDrs H) (p q : ℝ) (j : ℕ) : ℝ :=
  U_redistributed_at C p q ((j : ℝ) + 1) j

theorem U_over_at_eq_general (C : CanonicalDrs H) (k : ℝ) (j : ℕ) :
    U_over_at C k j = U_general_at C overCoefficients (fun _ _ _ => 0) k j := by
  simp [U_over_at, U_general_at, overCoefficients, potentialFeatures,
    Fin.sum_univ_succ]
  ring

theorem U_redistributed_at_eq_general (C : CanonicalDrs H) (p q k : ℝ) (j : ℕ) :
    U_redistributed_at C p q k j =
      U_general_at C (redistributedCoefficients p q) sharedFunctionCoefficients k j := by
  simp [U_redistributed_at, U_general_at, redistributedCoefficients,
    sharedFunctionCoefficients, potentialFeatures, potentialFunctionValues, Fin.sum_univ_succ]
  ring

@[simp] theorem U_general_at_shift (C : CanonicalDrs H)
    (coeff : Fin 7 → ℝ → ℝ → ℝ) (fval : Fin 3 → ℝ → ℝ → ℝ)
    (offset j : ℕ) (k : ℝ) :
    U_general_at (C.shift offset) coeff fval k j =
      U_general_at C coeff fval k (offset + j) := by
  simp only [U_general_at, potentialFeatures, potentialFunctionValues,
    CanonicalDrs.shift, Nat.add_assoc]

@[simp] theorem U_over_at_shift (C : CanonicalDrs H) (offset j : ℕ) (k : ℝ) :
    U_over_at (C.shift offset) k j = U_over_at C k (offset + j) := by
  simp only [U_over_at, CanonicalDrs.shift, Nat.add_assoc]

@[simp] theorem U_redistributed_at_shift (C : CanonicalDrs H)
    (offset j : ℕ) (p q k : ℝ) :
    U_redistributed_at (C.shift offset) p q k j =
      U_redistributed_at C p q k (offset + j) := by
  simp only [U_redistributed_at, CanonicalDrs.shift, Nat.add_assoc]

/-- Stitch an augmented finite bridge chain to an unaugmented infinite tail.
The conclusion includes intermediate bridge indices: nonnegative corrections
can be dropped before applying the terminal inequality. -/
theorem potential_chain_induction (U correction target : ℕ → ℝ) (R : ℝ)
    {m K : ℕ} (hmK : m ≤ K)
    (hstart : U m + correction m ≤ R)
    (hbridge : ∀ k, m ≤ k → k < K →
      U (k + 1) + correction (k + 1) ≤ U k + correction k)
    (hcorr : ∀ k, m ≤ k → k ≤ K → 0 ≤ correction k)
    (hend : correction K = 0)
    (hstep : ∀ k, K ≤ k → U (k + 1) ≤ U k)
    (hterminal : ∀ k, m ≤ k → target k ≤ U k)
    {n : ℕ} (hmn : m ≤ n) : target n ≤ R := by
  have hprefix : ∀ k, m ≤ k → k ≤ K → U k + correction k ≤ R := by
    intro k hmk
    induction hmk with
    | refl => exact fun _ => hstart
    | @step k hmk ih =>
      intro hk
      exact le_trans (hbridge k hmk (by omega)) (ih (by omega))
  apply le_trans (hterminal n hmn)
  by_cases hnK : n ≤ K
  · exact le_trans (le_add_of_nonneg_right (hcorr n hmn hnK)) (hprefix n hmn hnK)
  · have hKn : K ≤ n := by omega
    have hK : U K ≤ R := by simpa only [hend, add_zero] using hprefix K hmK le_rfl
    have htail : ∀ k, K ≤ k → U k ≤ U K := by
      intro k hk
      induction hk with
      | refl => exact le_rfl
      | step hk ih => exact le_trans (hstep _ hk) ih
    exact le_trans (htail n hKn) hK

/-- The bridge-free specialization for one startup and a uniform tail. -/
theorem potential_tail_induction (U target : ℕ → ℝ) (R : ℝ) {m : ℕ}
    (hstart : U m ≤ R)
    (hstep : ∀ k, m ≤ k → U (k + 1) ≤ U k)
    (hterminal : ∀ k, m ≤ k → target k ≤ U k)
    {n : ℕ} (hmn : m ≤ n) : target n ≤ R := by
  apply potential_chain_induction U (fun _ => 0) target R (m := m) (K := m)
      le_rfl (by simpa only [add_zero] using hstart)
      (fun k hmk hkm => False.elim (Nat.not_lt_of_ge hmk hkm))
      (fun _ _ _ => le_rfl) rfl hstep hterminal hmn

/-- Canonical DRS form of the chain theorem, with the actual gradient correction
and final rate.  The startup and terminal indices use the zero-based orbit. -/
theorem canonical_potential_chain_induction (C : CanonicalDrs H)
    (U δ : ℕ → ℝ) {m K : ℕ} (hmK : m ≤ K)
    (hstart : U m + δ m * ‖C.a m‖ ^ 2 ≤ ‖C.w 0‖ ^ 2)
    (hbridge : ∀ k, m ≤ k → k < K →
      U (k + 1) + δ (k + 1) * ‖C.a (k + 1)‖ ^ 2 ≤ U k + δ k * ‖C.a k‖ ^ 2)
    (hδ : ∀ k, m ≤ k → k ≤ K → 0 ≤ δ k)
    (hend : δ K = 0)
    (hstep : ∀ k, K ≤ k → U (k + 1) ≤ U k)
    (hterminal : ∀ k, m ≤ k →
      4 * (1 + (k : ℝ) * C.lam) * (C.f (C.y k) + C.g (C.y k)) ≤ U k)
    {n : ℕ} (hmn : m ≤ n) :
    4 * (1 + (n : ℝ) * C.lam) * (C.f (C.y n) + C.g (C.y n)) ≤ ‖C.w 0‖ ^ 2 := by
  exact potential_chain_induction U (fun k => δ k * ‖C.a k‖ ^ 2)
    (fun k => 4 * (1 + (k : ℝ) * C.lam) * (C.f (C.y k) + C.g (C.y k)))
    (‖C.w 0‖ ^ 2) hmK hstart hbridge
    (fun k hmk hkK => mul_nonneg (hδ k hmk hkK) (sq_nonneg _))
    (by simp only [hend, zero_mul]) hstep hterminal hmn

end DrsConjecture
