import DrsConjecture.IntLdlt
import DrsConjecture.Normalization
import DrsConjecture.TailDeterminant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped RealInnerProductSpace

namespace DrsConjecture

section TrajectoryCoords

/-- Integer constant-in-`s` coordinate of `2 * loD • w_i` in basis `trajU`. -/
def wCoord0 (n : ℕ) (loN loD : ℤ) (i k : ℕ) : ℤ :=
  if k = 0 then 2 * loD
  else if (1 ≤ k ∧ k < 1 + i) ∨ (1 + n ≤ k ∧ k < 1 + n + i) then -loN
  else 0

/-- Integer linear-in-`s` coordinate of `2 * loD • w_i` in basis `trajU`. -/
def wCoord1 (n : ℕ) (dlN : ℤ) (i k : ℕ) : ℤ :=
  if (1 ≤ k ∧ k < 1 + i) ∨ (1 + n ≤ k ∧ k < 1 + n + i) then -dlN
  else 0

/-- Integer constant-in-`s` coordinate of `2 * loD • x_i` in basis `trajU`. -/
def xCoord0 (n : ℕ) (loN loD : ℤ) (i k : ℕ) : ℤ :=
  wCoord0 n loN loD i k - (if k = 1 + i then loD else 0)

/-- Integer constant-in-`s` coordinate of `2 * loD • y_i` in basis `trajU`. -/
def yCoord0 (n : ℕ) (loN loD : ℤ) (i k : ℕ) : ℤ :=
  wCoord0 n loN loD i k
    - (if k = 1 + i then 2 * loD else 0)
    - (if k = 1 + n + i then loD else 0)

/-- Point position constant-in-`s` coordinate (index `0` is origin `0`,
for `isF`: `1..n` are `x_0..x_{n-1}` and `n+1` is `y_{n-1}`;
for `!isF`: `1..n` are `y_0..y_{n-1}`). -/
def ptPos0 (n : ℕ) (loN loD : ℤ) (isF : Bool) (idx k : ℕ) : ℤ :=
  if idx = 0 then 0
  else if isF then
    if idx ≤ n then xCoord0 n loN loD (idx - 1) k
    else yCoord0 n loN loD (n - 1) k
  else yCoord0 n loN loD (idx - 1) k

/-- Point position linear-in-`s` coordinate. -/
def ptPos1 (n : ℕ) (dlN : ℤ) (isF : Bool) (idx k : ℕ) : ℤ :=
  if idx = 0 then 0
  else if isF then
    if idx ≤ n then wCoord1 n dlN (idx - 1) k
    else wCoord1 n dlN (n - 1) k
  else wCoord1 n dlN (idx - 1) k

/-- Basis index of the scaled gradient `2 • grad` (or `2 • ξ`) for a trajectory point (`none` for `0`). -/
def ptGradIdx (n : ℕ) (isF : Bool) (idx : ℕ) : Option ℕ :=
  if idx = 0 then none
  else if isF then
    if idx ≤ n then some idx else some (2 * n + 1)
  else some (n + idx)

/-- Basis index of the scaled function value `2 * f` (or `2 * g`) for a trajectory point (`none` for `0`). -/
def ptFvIdx (n : ℕ) (isF : Bool) (idx : ℕ) : Option ℕ :=
  if idx = 0 then none
  else if isF then
    if idx ≤ n then some (idx - 1) else some (2 * n)
  else some (n + idx - 1)

/-- Indicator `1` if `opt = some k`, else `0`. -/
def optDelta (opt : Option ℕ) (k : ℕ) : ℤ :=
  match opt with
  | none => 0
  | some m => if k = m then 1 else 0

/-- Constant-in-`s` symmetric Gram matrix entry of `-S_row * I_row` (where `S_row = 4 * rhoN * loD`).
Adding this matrix (multiplied by `w ≥ 0`) cancels the negative Gram part of `I_row`. -/
def rowMat0 (n : ℕ) (loN loD rhoN rhoD : ℤ) (isF : Bool) (idxI idxJ r col : ℕ) : ℤ :=
  let gi := ptGradIdx n isF idxI
  let gj := ptGradIdx n isF idxJ
  let dr := optDelta gj r
  let dc := optDelta gj col
  let dp0c := ptPos0 n loN loD isF idxI col - ptPos0 n loN loD isF idxJ col
  let dp0r := ptPos0 n loN loD isF idxI r - ptPos0 n loN loD isF idxJ r
  let lin := rhoN * (dr * dp0c + dc * dp0r)
  if isF then
    let dgr := optDelta gi r - dr
    let dgc := optDelta gi col - dc
    lin + rhoD * loD * dgr * dgc
  else lin

/-- Linear-in-`s` symmetric Gram matrix entry of `-S_row * I_row`. -/
def rowMat1 (n : ℕ) (dlN rhoN : ℤ) (isF : Bool) (idxI idxJ r col : ℕ) : ℤ :=
  let gj := ptGradIdx n isF idxJ
  let dr := optDelta gj r
  let dc := optDelta gj col
  let dp1c := ptPos1 n dlN isF idxI col - ptPos1 n dlN isF idxJ col
  let dp1r := ptPos1 n dlN isF idxI r - ptPos1 n dlN isF idxJ r
  rhoN * (dr * dp1c + dc * dp1r)

/-- Coefficient of function-value basis slot `j` in `val_i - val_j` (`∈ {-1, 0, 1}`). -/
def rowFvDiff (n : ℕ) (isF : Bool) (idxI idxJ j : ℕ) : ℤ :=
  optDelta (ptFvIdx n isF idxI) j - optDelta (ptFvIdx n isF idxJ) j

theorem rowMat0_symm (n : ℕ) (loN loD rhoN rhoD : ℤ) (isF : Bool) (idxI idxJ r col : ℕ) :
    rowMat0 n loN loD rhoN rhoD isF idxI idxJ r col =
      rowMat0 n loN loD rhoN rhoD isF idxI idxJ col r := by
  unfold rowMat0
  by_cases hf : isF = true <;> simp only [hf, ↓reduceIte, Bool.false_eq_true] <;> ring

theorem rowMat1_symm (n : ℕ) (dlN rhoN : ℤ) (isF : Bool) (idxI idxJ r col : ℕ) :
    rowMat1 n dlN rhoN isF idxI idxJ r col =
      rowMat1 n dlN rhoN isF idxI idxJ col r := by
  unfold rowMat1
  ring

section HilbertTrajectory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unified Hilbert-space vector basis `u : Fin dim → H` (`dim = 2*n+1` or `2*n+2`). -/
def trajU (C : CanonicalDrs H) (n dim : ℕ) (k : Fin dim) : H :=
  if k.val = 0 then C.w 0
  else if k.val < 1 + n then (2 : ℝ) • C.a (k.val - 1)
  else if k.val < 1 + 2 * n then (2 : ℝ) • C.ξ (k.val - 1 - n)
  else (2 : ℝ) • C.grad (C.y (n - 1))

/-- Unified function-value basis `fv : Fin nv → ℝ` (`nv = 2*n` or `2*n+1`). -/
def trajFV (C : CanonicalDrs H) (n nv : ℕ) (j : Fin nv) : ℝ :=
  if j.val < n then 2 * C.f (C.x j.val)
  else if j.val < 2 * n then 2 * C.g (C.y (j.val - n))
  else 2 * C.f (C.y (n - 1))

/-- Exact affine representation of `2 * loD • C.w i` in basis `trajU C n dim`. -/
theorem traj_w_eq (C : CanonicalDrs H) {n dim : ℕ} (hdim : 2 * n + 1 ≤ dim)
    {loN dlN loD : ℤ} (hloD : 0 < loD) {s : ℝ}
    (hlam : C.lam = ((loN : ℝ) + s * (dlN : ℝ)) / (loD : ℝ))
    {i : ℕ} (hi : i ≤ n) :
    ((2 * loD : ℤ) : ℝ) • C.w i
      = ∑ k : Fin dim,
          ((wCoord0 n loN loD i k.val : ℝ) + s * (wCoord1 n dlN i k.val : ℝ)) • trajU C n dim k := by
  have hloD_ne : (loD : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hloD)
  induction i with
  | zero =>
    have h0lt : 0 < dim := by omega
    rw [Finset.sum_eq_single ⟨0, h0lt⟩]
    · simp [wCoord0, wCoord1, trajU]
    · intro k _ hk
      have hne : k.val ≠ 0 := fun h => hk (Fin.ext h)
      have hnot : ¬ (1 + n ≤ k.val ∧ k.val < 1 + n) := by omega
      simp [wCoord0, wCoord1, hne, hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ m ih =>
    have hm : m < n := Nat.lt_of_succ_le hi
    have ihm := ih (Nat.le_of_succ_le hi)
    have hstep : ((2 * loD : ℤ) : ℝ) • C.w (m + 1)
        = ((2 * loD : ℤ) : ℝ) • C.w m
          + (-((loN : ℝ) + s * (dlN : ℝ))) • ((2 : ℝ) • C.a m)
          + (-((loN : ℝ) + s * (dlN : ℝ))) • ((2 : ℝ) • C.ξ m) := by
      rw [C.hw_upd m, C.d_eq_a_add_xi m, smul_sub, smul_smul, smul_add, smul_smul, smul_smul,
          hlam]
      have hcoeff : ((2 * loD : ℤ) : ℝ) * (((loN : ℝ) + s * (dlN : ℝ)) / (loD : ℝ))
          = ((loN : ℝ) + s * (dlN : ℝ)) * 2 := by
        push_cast; field_simp [hloD_ne]
      rw [hcoeff]
      simp only [neg_mul, neg_smul]
      abel
    rw [hstep, ihm]
    let k1 : Fin dim := ⟨1 + m, by omega⟩
    let k2 : Fin dim := ⟨1 + n + m, by omega⟩
    have hk1_u : trajU C n dim k1 = (2 : ℝ) • C.a m := by
      simp [trajU, k1, show 1 + m < 1 + n by omega]
    have hk2_u : trajU C n dim k2 = (2 : ℝ) • C.ξ m := by
      have h2 : ¬ (1 + n + m < 1 + n) := by omega
      have h3 : 1 + n + m < 1 + 2 * n := by omega
      have hsub : 1 + n + m - 1 - n = m := by omega
      simp [trajU, k2, h2, h3, hsub]
    rw [← hk1_u, ← hk2_u]
    have hdelta : ∀ k : Fin dim,
        ((wCoord0 n loN loD (m + 1) k.val : ℝ) + s * (wCoord1 n dlN (m + 1) k.val : ℝ)) • trajU C n dim k
          = ((wCoord0 n loN loD m k.val : ℝ) + s * (wCoord1 n dlN m k.val : ℝ)) • trajU C n dim k
            + (if k = k1 then (-((loN : ℝ) + s * (dlN : ℝ))) • trajU C n dim k1 else 0)
            + (if k = k2 then (-((loN : ℝ) + s * (dlN : ℝ))) • trajU C n dim k2 else 0) := by
      intro k
      by_cases h1 : k = k1
      · subst h1
        have hne12 : k1 ≠ k2 := by intro h; have := congrArg Fin.val h; simp [k1, k2] at this; omega
        simp only [↓reduceIte, hne12, add_zero]
        have hw0m : wCoord0 n loN loD m k1.val = 0 := by simp [wCoord0, k1]; omega
        have hw1m : wCoord1 n dlN m k1.val = 0 := by simp [wCoord1, k1]; omega
        have hw0s : wCoord0 n loN loD (m + 1) k1.val = -loN := by simp [wCoord0, k1]
        have hw1s : wCoord1 n dlN (m + 1) k1.val = -dlN := by simp [wCoord1, k1]
        rw [hw0m, hw1m, hw0s, hw1s]
        simp only [Int.cast_zero, Int.cast_neg, mul_zero, add_zero, zero_smul, zero_add]
        congr 1; ring
      · by_cases h2 : k = k2
        · subst h2
          simp only [h1, ↓reduceIte, add_zero]
          have hw0m : wCoord0 n loN loD m k2.val = 0 := by simp [wCoord0, k2]
          have hw1m : wCoord1 n dlN m k2.val = 0 := by simp [wCoord1, k2]
          have hw0s : wCoord0 n loN loD (m + 1) k2.val = -loN := by
            simp only [wCoord0, k2]
            rw [if_neg (by omega), if_pos (Or.inr ⟨by omega, by omega⟩)]
          have hw1s : wCoord1 n dlN (m + 1) k2.val = -dlN := by
            simp only [wCoord1, k2]
            rw [if_pos (Or.inr ⟨by omega, by omega⟩)]
          rw [hw0m, hw1m, hw0s, hw1s]
          simp only [Int.cast_zero, Int.cast_neg, mul_zero, add_zero, zero_smul, zero_add]
          congr 1; ring
        · simp only [h1, h2, ↓reduceIte, add_zero]
          have hne1 : k.val ≠ 1 + m := fun h => h1 (Fin.ext h)
          have hne2 : k.val ≠ 1 + n + m := fun h => h2 (Fin.ext h)
          have hw0eq : wCoord0 n loN loD (m + 1) k.val = wCoord0 n loN loD m k.val := by
            unfold wCoord0
            by_cases hk0 : k.val = 0
            · simp [hk0]
            · simp only [hk0, ↓reduceIte]
              congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
          have hw1eq : wCoord1 n dlN (m + 1) k.val = wCoord1 n dlN m k.val := by
            unfold wCoord1
            congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
          rw [hw0eq, hw1eq]
    simp_rw [hdelta, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact affine representation of `2 * loD • C.x i` in basis `trajU C n dim`. -/
theorem traj_x_eq (C : CanonicalDrs H) {n dim : ℕ} (hdim : 2 * n + 1 ≤ dim)
    {loN dlN loD : ℤ} (hloD : 0 < loD) {s : ℝ}
    (hlam : C.lam = ((loN : ℝ) + s * (dlN : ℝ)) / (loD : ℝ))
    {i : ℕ} (hi : i < n) :
    ((2 * loD : ℤ) : ℝ) • C.x i
      = ∑ k : Fin dim,
          ((xCoord0 n loN loD i k.val : ℝ) + s * (wCoord1 n dlN i k.val : ℝ)) • trajU C n dim k := by
  rw [C.hx_def i, smul_sub, traj_w_eq C hdim hloD hlam (le_of_lt hi)]
  let k1 : Fin dim := ⟨1 + i, by omega⟩
  have hk1_u : trajU C n dim k1 = (2 : ℝ) • C.a i := by
    simp [trajU, k1, show 1 + i < 1 + n by omega]
  have ha : ((2 * loD : ℤ) : ℝ) • C.a i = (loD : ℝ) • trajU C n dim k1 := by
    rw [hk1_u, smul_smul]; congr 1; push_cast; ring
  rw [ha]
  have hterm : ∀ k : Fin dim,
      ((xCoord0 n loN loD i k.val : ℝ) + s * (wCoord1 n dlN i k.val : ℝ)) • trajU C n dim k
        = ((wCoord0 n loN loD i k.val : ℝ) + s * (wCoord1 n dlN i k.val : ℝ)) • trajU C n dim k
          - (if k = k1 then (loD : ℝ) • trajU C n dim k1 else 0) := by
    intro k
    by_cases h1 : k = k1
    · subst h1
      simp only [xCoord0, k1, ↓reduceIte, Int.cast_sub]
      rw [← sub_smul]; congr 1; ring
    · have hne : k.val ≠ 1 + i := fun h => h1 (Fin.ext h)
      simp only [xCoord0, h1, hne, ↓reduceIte, sub_zero]
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact affine representation of `2 * loD • C.y i` in basis `trajU C n dim`. -/
theorem traj_y_eq (C : CanonicalDrs H) {n dim : ℕ} (hdim : 2 * n + 1 ≤ dim)
    {loN dlN loD : ℤ} (hloD : 0 < loD) {s : ℝ}
    (hlam : C.lam = ((loN : ℝ) + s * (dlN : ℝ)) / (loD : ℝ))
    {i : ℕ} (hi : i < n) :
    ((2 * loD : ℤ) : ℝ) • C.y i
      = ∑ k : Fin dim,
          ((yCoord0 n loN loD i k.val : ℝ) + s * (wCoord1 n dlN i k.val : ℝ)) • trajU C n dim k := by
  have hy_eq : C.y i = C.w i - (2 : ℝ) • C.a i - C.ξ i := by
    rw [C.hy_def i, C.hx_def i, two_smul, two_smul]; abel
  rw [hy_eq, smul_sub, smul_sub, traj_w_eq C hdim hloD hlam (le_of_lt hi)]
  let k1 : Fin dim := ⟨1 + i, by omega⟩
  let k2 : Fin dim := ⟨1 + n + i, by omega⟩
  have hk1_u : trajU C n dim k1 = (2 : ℝ) • C.a i := by
    simp [trajU, k1, show 1 + i < 1 + n by omega]
  have hk2_u : trajU C n dim k2 = (2 : ℝ) • C.ξ i := by
    have h2 : ¬ (1 + n + i < 1 + n) := by omega
    have h3 : 1 + n + i < 1 + 2 * n := by omega
    have hsub : 1 + n + i - 1 - n = i := by omega
    simp [trajU, k2, h2, h3, hsub]
  have ha : ((2 * loD : ℤ) : ℝ) • ((2 : ℝ) • C.a i) = ((2 * loD : ℤ) : ℝ) • trajU C n dim k1 := by
    rw [hk1_u]
  have hxi : ((2 * loD : ℤ) : ℝ) • C.ξ i = (loD : ℝ) • trajU C n dim k2 := by
    rw [hk2_u, smul_smul]; congr 1; push_cast; ring
  rw [ha, hxi]
  have hterm : ∀ k : Fin dim,
      ((yCoord0 n loN loD i k.val : ℝ) + s * (wCoord1 n dlN i k.val : ℝ)) • trajU C n dim k
        = ((wCoord0 n loN loD i k.val : ℝ) + s * (wCoord1 n dlN i k.val : ℝ)) • trajU C n dim k
          - (if k = k1 then ((2 * loD : ℤ) : ℝ) • trajU C n dim k1 else 0)
          - (if k = k2 then (loD : ℝ) • trajU C n dim k2 else 0) := by
    intro k
    have hne12 : k1 ≠ k2 := by intro h; have := congrArg Fin.val h; simp [k1, k2] at this; omega
    by_cases h1 : k = k1
    · subst h1
      have hne2 : k1.val ≠ 1 + n + i := by simp [k1]; omega
      simp only [yCoord0, k1, ↓reduceIte, hne12, hne2, sub_zero, Int.cast_sub]
      rw [← sub_smul]; congr 1; push_cast; ring
    · by_cases h2 : k = k2
      · subst h2
        have hne1 : k2.val ≠ 1 + i := by simp [k2]; omega
        simp only [yCoord0, k2, h1, hne1, ↓reduceIte, sub_zero, Int.cast_sub]
        rw [← sub_smul]; congr 1; ring
      · have hne1 : k.val ≠ 1 + i := fun h => h1 (Fin.ext h)
        have hne2 : k.val ≠ 1 + n + i := fun h => h2 (Fin.ext h)
        simp only [yCoord0, h1, h2, hne1, hne2, ↓reduceIte, sub_zero]
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Hilbert-space point corresponding to `(isF, idx)`. -/
def trajPt (C : CanonicalDrs H) (n : ℕ) (isF : Bool) (idx : ℕ) : H :=
  if idx = 0 then 0
  else if isF then
    if idx ≤ n then C.x (idx - 1) else C.y (n - 1)
  else C.y (idx - 1)

/-- Hilbert-space scaled gradient (`2 • grad` or `2 • ξ`) corresponding to `(isF, idx)`. -/
def trajGrad (C : CanonicalDrs H) (n : ℕ) (isF : Bool) (idx : ℕ) : H :=
  if idx = 0 then 0
  else if isF then
    if idx ≤ n then (2 : ℝ) • C.a (idx - 1) else (2 : ℝ) • C.grad (C.y (n - 1))
  else (2 : ℝ) • C.ξ (idx - 1)

/-- Scaled function value (`2 * f` or `2 * g`) corresponding to `(isF, idx)`. -/
def trajVal (C : CanonicalDrs H) (n : ℕ) (isF : Bool) (idx : ℕ) : ℝ :=
  if idx = 0 then 0
  else if isF then
    if idx ≤ n then 2 * C.f (C.x (idx - 1)) else 2 * C.f (C.y (n - 1))
  else 2 * C.g (C.y (idx - 1))

/-- Check that `(isF, idx)` is in bounds for `(n, dim, nv)`. -/
def validPt (n dim nv : ℕ) (isF : Bool) (idx : ℕ) : Prop :=
  if isF then
    (idx ≤ n) ∨ (idx = n + 1 ∧ 1 ≤ n ∧ 2 * n + 2 ≤ dim ∧ 2 * n + 1 ≤ nv)
  else idx ≤ n

theorem trajPt_eq (C : CanonicalDrs H) {n dim nv : ℕ} (hdim : 2 * n + 1 ≤ dim)
    {loN dlN loD : ℤ} (hloD : 0 < loD) {s : ℝ}
    (hlam : C.lam = ((loN : ℝ) + s * (dlN : ℝ)) / (loD : ℝ))
    {isF : Bool} {idx : ℕ} (hv : validPt n dim nv isF idx) :
    ((2 * loD : ℤ) : ℝ) • trajPt C n isF idx
      = ∑ k : Fin dim,
          ((ptPos0 n loN loD isF idx k.val : ℝ) + s * (ptPos1 n dlN isF idx k.val : ℝ)) • trajU C n dim k := by
  by_cases h0 : idx = 0
  · subst h0; simp [trajPt, ptPos0, ptPos1]
  · cases isF
    · simp only [validPt, Bool.false_eq_true, ↓reduceIte] at hv
      simp only [trajPt, ptPos0, ptPos1, h0, Bool.false_eq_true, ↓reduceIte]
      exact traj_y_eq C hdim hloD hlam (by omega)
    · simp only [validPt, ↓reduceIte] at hv
      by_cases hle : idx ≤ n
      · simp only [trajPt, ptPos0, ptPos1, h0, hle, ↓reduceIte]
        exact traj_x_eq C hdim hloD hlam (by omega)
      · rcases hv with hle' | ⟨heq, hn1, _, _⟩
        · exact absurd hle' hle
        · simp only [trajPt, ptPos0, ptPos1, h0, hle, ↓reduceIte]
          exact traj_y_eq C hdim hloD hlam (by omega)

theorem trajGrad_eq (C : CanonicalDrs H) {n dim nv : ℕ} (hdim : 2 * n + 1 ≤ dim)
    {isF : Bool} {idx : ℕ} (hv : validPt n dim nv isF idx) :
    trajGrad C n isF idx
      = ∑ k : Fin dim, (optDelta (ptGradIdx n isF idx) k.val : ℝ) • trajU C n dim k := by
  by_cases h0 : idx = 0
  · subst h0; simp [trajGrad, ptGradIdx, optDelta]
  · cases isF
    · simp only [validPt, Bool.false_eq_true, ↓reduceIte] at hv
      simp only [trajGrad, ptGradIdx, optDelta, h0, Bool.false_eq_true, ↓reduceIte]
      let k0 : Fin dim := ⟨n + idx, by omega⟩
      rw [Finset.sum_eq_single k0]
      · have h2 : ¬ (n + idx < 1 + n) := by omega
        have h3 : n + idx < 1 + 2 * n := by omega
        have hsub : n + idx - 1 - n = idx - 1 := by omega
        simp [k0, trajU, h0, h2, h3, hsub]
      · intro k _ hk
        have hne : k.val ≠ n + idx := fun h => hk (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [validPt, ↓reduceIte] at hv
      by_cases hle : idx ≤ n
      · simp only [trajGrad, ptGradIdx, optDelta, h0, hle, ↓reduceIte]
        let k0 : Fin dim := ⟨idx, by omega⟩
        rw [Finset.sum_eq_single k0]
        · simp [k0, trajU, h0, show idx < 1 + n by omega]
        · intro k _ hk
          have hne : k.val ≠ idx := fun h => hk (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rcases hv with hle' | ⟨_, hn1, hdim2, _⟩
        · exact absurd hle' hle
        · simp only [trajGrad, ptGradIdx, optDelta, h0, hle, ↓reduceIte]
          let k0 : Fin dim := ⟨2 * n + 1, by omega⟩
          rw [Finset.sum_eq_single k0]
          · have h2 : ¬ (2 * n + 1 < 1 + n) := by omega
            have h3 : ¬ (2 * n + 1 < 1 + 2 * n) := by omega
            simp [k0, trajU, h2, h3]
          · intro k _ hk
            have hne : k.val ≠ 2 * n + 1 := fun h => hk (Fin.ext h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h

theorem trajVal_eq (C : CanonicalDrs H) {n dim nv : ℕ} (hnv : 2 * n ≤ nv)
    {isF : Bool} {idx : ℕ} (hv : validPt n dim nv isF idx) :
    trajVal C n isF idx
      = ∑ j : Fin nv, (optDelta (ptFvIdx n isF idx) j.val : ℝ) * trajFV C n nv j := by
  by_cases h0 : idx = 0
  · subst h0; simp [trajVal, ptFvIdx, optDelta]
  · cases isF
    · simp only [validPt, Bool.false_eq_true, ↓reduceIte] at hv
      simp only [trajVal, ptFvIdx, optDelta, h0, Bool.false_eq_true, ↓reduceIte]
      let j0 : Fin nv := ⟨n + idx - 1, by omega⟩
      rw [Finset.sum_eq_single j0]
      · have h1 : ¬ (n + idx - 1 < n) := by omega
        have h2 : n + idx - 1 < 2 * n := by omega
        have hsub : n + idx - 1 - n = idx - 1 := by omega
        simp [j0, trajFV, h1, h2, hsub]
      · intro j _ hj
        have hne : j.val ≠ n + idx - 1 := fun h => hj (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [validPt, ↓reduceIte] at hv
      by_cases hle : idx ≤ n
      · simp only [trajVal, ptFvIdx, optDelta, h0, hle, ↓reduceIte]
        let j0 : Fin nv := ⟨idx - 1, by omega⟩
        rw [Finset.sum_eq_single j0]
        · simp [j0, trajFV, show idx - 1 < n by omega]
        · intro j _ hj
          have hne : j.val ≠ idx - 1 := fun h => hj (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rcases hv with hle' | ⟨_, hn1, _, hnv2⟩
        · exact absurd hle' hle
        · simp only [trajVal, ptFvIdx, optDelta, h0, hle, ↓reduceIte]
          let j0 : Fin nv := ⟨2 * n, by omega⟩
          rw [Finset.sum_eq_single j0]
          · have h1 : ¬ (2 * n < n) := by omega
            simp [j0, trajFV, h1]
          · intro j _ hj
            have hne : j.val ≠ 2 * n := fun h => hj (Fin.ext h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h

/-- Bilinear inner-product identity for symmetric rank-2 Gram matrices. -/
theorem gramQuad_sym_rank2 {dim : ℕ} (a b : Fin dim → ℝ) (u : Fin dim → H) :
    gramQuad (fun r c => a r * b c + a c * b r) u
      = 2 * inner ℝ (∑ r : Fin dim, a r • u r) (∑ c : Fin dim, b c • u c) := by
  have h1 : inner ℝ (∑ r : Fin dim, a r • u r) (∑ c : Fin dim, b c • u c)
      = ∑ r : Fin dim, ∑ c : Fin dim, (a r * b c) * inner ℝ (u r) (u c) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have h2 : (∑ r : Fin dim, ∑ c : Fin dim, (a c * b r) * inner ℝ (u r) (u c))
      = ∑ r : Fin dim, ∑ c : Fin dim, (a r * b c) * inner ℝ (u r) (u c) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    rw [real_inner_comm (u c) (u r)]
  unfold gramQuad gramQuadF
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [h2, h1]
  ring

/-- Rank-1 outer-product Gram identity. -/
theorem gramQuad_rank1 {dim : ℕ} (a : Fin dim → ℝ) (u : Fin dim → H) :
    gramQuad (fun r c => a r * a c) u = ‖∑ r : Fin dim, a r • u r‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  unfold gramQuad gramQuadF
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- Fundamental exact integer-scaled interpolation inequality (`S_row = 4 * rhoN * loD`):
for every valid trajectory pair `(isF, idxI, idxJ)`,
`0 ≤ S_row * (val_i - val_j) - gramQuad (rowMat0) u - s * gramQuad (rowMat1) u`. -/
theorem interp_row_nonneg (C : CanonicalDrs H) {n dim nv : ℕ}
    (hdim : 2 * n + 1 ≤ dim) (hnv : 2 * n ≤ nv)
    {loN dlN loD rhoN rhoD : ℤ} (hloD : 0 < loD) (hrhoN : 0 < rhoN) (hrhoD : 0 < rhoD)
    {s : ℝ}
    (hr : C.r = (rhoN : ℝ) / (rhoD : ℝ))
    (hlam : C.lam = ((loN : ℝ) + s * (dlN : ℝ)) / (loD : ℝ))
    {isF : Bool} {idxI idxJ : ℕ}
    (hvi : validPt n dim nv isF idxI) (hvj : validPt n dim nv isF idxJ) :
    0 ≤ ((4 * rhoN * loD : ℤ) : ℝ) * (∑ j : Fin nv, (rowFvDiff n isF idxI idxJ j.val : ℝ) * trajFV C n nv j)
        - gramQuad (fun r c : Fin dim => (rowMat0 n loN loD rhoN rhoD isF idxI idxJ r.val c.val : ℝ)) (trajU C n dim)
        - s * gramQuad (fun r c : Fin dim => (rowMat1 n dlN rhoN isF idxI idxJ r.val c.val : ℝ)) (trajU C n dim) := by
  let u := trajU C n dim
  let fv := trajFV C n nv
  have hloD_pos : (0 : ℝ) < (loD : ℝ) := by exact_mod_cast hloD
  have hrhoN_pos : (0 : ℝ) < (rhoN : ℝ) := by exact_mod_cast hrhoN
  have hrhoD_pos : (0 : ℝ) < (rhoD : ℝ) := by exact_mod_cast hrhoD
  -- Rewrite `fv` difference
  have hfv_eq : (∑ j : Fin nv, (rowFvDiff n isF idxI idxJ j.val : ℝ) * fv j)
      = trajVal C n isF idxI - trajVal C n isF idxJ := by
    rw [trajVal_eq C hnv hvi, trajVal_eq C hnv hvj, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold rowFvDiff; push_cast; ring
  -- Rewrite position difference
  have hdp : ((2 * loD : ℤ) : ℝ) • (trajPt C n isF idxI - trajPt C n isF idxJ)
      = (∑ c : Fin dim, ((ptPos0 n loN loD isF idxI c.val - ptPos0 n loN loD isF idxJ c.val : ℤ) : ℝ) • u c)
        + s • (∑ c : Fin dim, ((ptPos1 n dlN isF idxI c.val - ptPos1 n dlN isF idxJ c.val : ℤ) : ℝ) • u c) := by
    rw [smul_sub, trajPt_eq C hdim hloD hlam hvi, trajPt_eq C hdim hloD hlam hvj,
        ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_smul, ← sub_smul, ← add_smul]
    congr 1; push_cast; ring
  -- Rewrite linear Gram parts
  have hlin0 : gramQuad (fun r c : Fin dim =>
      (rhoN : ℝ) * ((optDelta (ptGradIdx n isF idxJ) r.val : ℝ)
          * ((ptPos0 n loN loD isF idxI c.val - ptPos0 n loN loD isF idxJ c.val : ℤ) : ℝ)
        + (optDelta (ptGradIdx n isF idxJ) c.val : ℝ)
          * ((ptPos0 n loN loD isF idxI r.val - ptPos0 n loN loD isF idxJ r.val : ℤ) : ℝ))) u
      = 2 * (rhoN : ℝ) * inner ℝ (trajGrad C n isF idxJ)
          (∑ c : Fin dim, ((ptPos0 n loN loD isF idxI c.val - ptPos0 n loN loD isF idxJ c.val : ℤ) : ℝ) • u c) := by
    have hpull : gramQuad (fun r c : Fin dim =>
        (rhoN : ℝ) * ((optDelta (ptGradIdx n isF idxJ) r.val : ℝ)
            * ((ptPos0 n loN loD isF idxI c.val - ptPos0 n loN loD isF idxJ c.val : ℤ) : ℝ)
          + (optDelta (ptGradIdx n isF idxJ) c.val : ℝ)
            * ((ptPos0 n loN loD isF idxI r.val - ptPos0 n loN loD isF idxJ r.val : ℤ) : ℝ))) u
        = (rhoN : ℝ) * gramQuad (fun r c : Fin dim =>
            (optDelta (ptGradIdx n isF idxJ) r.val : ℝ)
              * ((ptPos0 n loN loD isF idxI c.val - ptPos0 n loN loD isF idxJ c.val : ℤ) : ℝ)
            + (optDelta (ptGradIdx n isF idxJ) c.val : ℝ)
              * ((ptPos0 n loN loD isF idxI r.val - ptPos0 n loN loD isF idxJ r.val : ℤ) : ℝ)) u := by
      unfold gramQuad gramQuadF; simp_rw [Finset.mul_sum, mul_assoc]
    rw [hpull, gramQuad_sym_rank2, ← trajGrad_eq C hdim hvj]; ring
  have hlin1 : gramQuad (fun r c : Fin dim => (rowMat1 n dlN rhoN isF idxI idxJ r.val c.val : ℝ)) u
      = 2 * (rhoN : ℝ) * inner ℝ (trajGrad C n isF idxJ)
          (∑ c : Fin dim, ((ptPos1 n dlN isF idxI c.val - ptPos1 n dlN isF idxJ c.val : ℤ) : ℝ) • u c) := by
    have hpull : gramQuad (fun r c : Fin dim => (rowMat1 n dlN rhoN isF idxI idxJ r.val c.val : ℝ)) u
        = (rhoN : ℝ) * gramQuad (fun r c : Fin dim =>
            (optDelta (ptGradIdx n isF idxJ) r.val : ℝ)
              * ((ptPos1 n dlN isF idxI c.val - ptPos1 n dlN isF idxJ c.val : ℤ) : ℝ)
            + (optDelta (ptGradIdx n isF idxJ) c.val : ℝ)
              * ((ptPos1 n dlN isF idxI r.val - ptPos1 n dlN isF idxJ r.val : ℤ) : ℝ)) u := by
      unfold gramQuad gramQuadF rowMat1
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by push_cast; ring
    rw [hpull, gramQuad_sym_rank2, ← trajGrad_eq C hdim hvj]; ring
  have hlin_sum : 2 * (rhoN : ℝ) * inner ℝ (trajGrad C n isF idxJ)
        (∑ c : Fin dim, ((ptPos0 n loN loD isF idxI c.val - ptPos0 n loN loD isF idxJ c.val : ℤ) : ℝ) • u c)
      + s * (2 * (rhoN : ℝ) * inner ℝ (trajGrad C n isF idxJ)
        (∑ c : Fin dim, ((ptPos1 n dlN isF idxI c.val - ptPos1 n dlN isF idxJ c.val : ℤ) : ℝ) • u c))
      = ((4 * rhoN * loD : ℤ) : ℝ) * inner ℝ (trajGrad C n isF idxJ) (trajPt C n isF idxI - trajPt C n isF idxJ) := by
    have hin : inner ℝ (trajGrad C n isF idxJ) (((2 * loD : ℤ) : ℝ) • (trajPt C n isF idxI - trajPt C n isF idxJ))
        = inner ℝ (trajGrad C n isF idxJ)
            (∑ c : Fin dim, ((ptPos0 n loN loD isF idxI c.val - ptPos0 n loN loD isF idxJ c.val : ℤ) : ℝ) • u c)
          + s * inner ℝ (trajGrad C n isF idxJ)
            (∑ c : Fin dim, ((ptPos1 n dlN isF idxI c.val - ptPos1 n dlN isF idxJ c.val : ℤ) : ℝ) • u c) := by
      rw [hdp, inner_add_right, real_inner_smul_right]
    rw [real_inner_smul_right] at hin
    have hmul := congrArg (fun x => 2 * (rhoN : ℝ) * x) hin
    dsimp only at hmul
    push_cast at hmul ⊢
    linarith
  cases isF
  · -- Nonsmooth `g` subgradient inequality
    have hrow0 : gramQuad (fun r c : Fin dim => (rowMat0 n loN loD rhoN rhoD false idxI idxJ r.val c.val : ℝ)) u
        = 2 * (rhoN : ℝ) * inner ℝ (trajGrad C n false idxJ)
            (∑ c : Fin dim, ((ptPos0 n loN loD false idxI c.val - ptPos0 n loN loD false idxJ c.val : ℤ) : ℝ) • u c) := by
      rw [← hlin0]
      unfold gramQuad gramQuadF rowMat0
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by simp
    rw [hfv_eq, hrow0, hlin1]
    have hcomb : ((4 * rhoN * loD : ℤ) : ℝ) * (trajVal C n false idxI - trajVal C n false idxJ)
        - 2 * (rhoN : ℝ) * inner ℝ (trajGrad C n false idxJ)
            (∑ c : Fin dim, ((ptPos0 n loN loD false idxI c.val - ptPos0 n loN loD false idxJ c.val : ℤ) : ℝ) • u c)
        - s * (2 * (rhoN : ℝ) * inner ℝ (trajGrad C n false idxJ)
            (∑ c : Fin dim, ((ptPos1 n dlN false idxI c.val - ptPos1 n dlN false idxJ c.val : ℤ) : ℝ) • u c))
        = ((4 * rhoN * loD : ℤ) : ℝ) * (trajVal C n false idxI - trajVal C n false idxJ
            - inner ℝ (trajGrad C n false idxJ) (trajPt C n false idxI - trajPt C n false idxJ)) := by
      linarith [hlin_sum]
    rw [hcomb]
    refine mul_nonneg (by push_cast; positivity) ?_
    have hdom_i : trajPt C n false idxI ∈ C.dom := by
      by_cases h0 : idxI = 0
      · simp [trajPt, h0, C.h0dom]
      · simp [trajPt, h0, (C.hy_sub (idxI - 1)).1]
    have hsub_j : IsSubgradOn C.dom C.g (trajPt C n false idxJ)
        ((1 / 2 : ℝ) • trajGrad C n false idxJ) := by
      by_cases h0 : idxJ = 0
      · simp [trajPt, trajGrad, h0, C.hg0_sub]
      · simp only [trajPt, trajGrad, h0, Bool.false_eq_true, ↓reduceIte, smul_smul]
        norm_num
        exact C.hy_sub (idxJ - 1)
    have hval_i : trajVal C n false idxI = 2 * C.g (trajPt C n false idxI) := by
      by_cases h0 : idxI = 0 <;> simp [trajVal, trajPt, h0, C.hg0]
    have hval_j : trajVal C n false idxJ = 2 * C.g (trajPt C n false idxJ) := by
      by_cases h0 : idxJ = 0 <;> simp [trajVal, trajPt, h0, C.hg0]
    have hineq := hsub_j.2 (trajPt C n false idxI) hdom_i
    rw [real_inner_smul_left] at hineq
    rw [hval_i, hval_j]
    linarith
  · -- Smooth `f` cocoercive interpolation inequality
    have hsq : gramQuad (fun r c : Fin dim =>
        (rhoD : ℝ) * (loD : ℝ) *
          (((optDelta (ptGradIdx n true idxI) r.val : ℝ) - (optDelta (ptGradIdx n true idxJ) r.val : ℝ))
            * ((optDelta (ptGradIdx n true idxI) c.val : ℝ) - (optDelta (ptGradIdx n true idxJ) c.val : ℝ)))) u
        = (rhoD : ℝ) * (loD : ℝ) * ‖trajGrad C n true idxI - trajGrad C n true idxJ‖ ^ 2 := by
      have hpull : gramQuad (fun r c : Fin dim =>
          (rhoD : ℝ) * (loD : ℝ) *
            (((optDelta (ptGradIdx n true idxI) r.val : ℝ) - (optDelta (ptGradIdx n true idxJ) r.val : ℝ))
              * ((optDelta (ptGradIdx n true idxI) c.val : ℝ) - (optDelta (ptGradIdx n true idxJ) c.val : ℝ)))) u
          = (rhoD : ℝ) * (loD : ℝ) * gramQuad (fun r c : Fin dim =>
              ((optDelta (ptGradIdx n true idxI) r.val : ℝ) - (optDelta (ptGradIdx n true idxJ) r.val : ℝ))
                * ((optDelta (ptGradIdx n true idxI) c.val : ℝ) - (optDelta (ptGradIdx n true idxJ) c.val : ℝ))) u := by
        unfold gramQuad gramQuadF; simp_rw [Finset.mul_sum, mul_assoc]
      rw [hpull, gramQuad_rank1]
      congr 3
      rw [trajGrad_eq C hdim hvi, trajGrad_eq C hdim hvj, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by rw [sub_smul]
    have hrow0 : gramQuad (fun r c : Fin dim => (rowMat0 n loN loD rhoN rhoD true idxI idxJ r.val c.val : ℝ)) u
        = 2 * (rhoN : ℝ) * inner ℝ (trajGrad C n true idxJ)
            (∑ c : Fin dim, ((ptPos0 n loN loD true idxI c.val - ptPos0 n loN loD true idxJ c.val : ℤ) : ℝ) • u c)
          + (rhoD : ℝ) * (loD : ℝ) * ‖trajGrad C n true idxI - trajGrad C n true idxJ‖ ^ 2 := by
      rw [← hlin0, ← hsq]
      unfold gramQuad gramQuadF rowMat0
      simp only [↓reduceIte]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by push_cast; ring
    rw [hfv_eq, hrow0, hlin1]
    have hval_i : trajVal C n true idxI = 2 * C.f (trajPt C n true idxI) := by
      by_cases h0 : idxI = 0
      · simp [trajVal, trajPt, h0, C.hf0]
      · by_cases hle : idxI ≤ n <;> simp [trajVal, trajPt, h0, hle]
    have hval_j : trajVal C n true idxJ = 2 * C.f (trajPt C n true idxJ) := by
      by_cases h0 : idxJ = 0
      · simp [trajVal, trajPt, h0, C.hf0]
      · by_cases hle : idxJ ≤ n <;> simp [trajVal, trajPt, h0, hle]
    have hgrad_i : trajGrad C n true idxI = (2 : ℝ) • C.grad (trajPt C n true idxI) := by
      by_cases h0 : idxI = 0
      · simp [trajGrad, trajPt, h0, C.hgrad0]
      · by_cases hle : idxI ≤ n
        · simp [trajGrad, trajPt, h0, hle, C.ha_def]
        · simp [trajGrad, trajPt, h0, hle]
    have hgrad_j : trajGrad C n true idxJ = (2 : ℝ) • C.grad (trajPt C n true idxJ) := by
      by_cases h0 : idxJ = 0
      · simp [trajGrad, trajPt, h0, C.hgrad0]
      · by_cases hle : idxJ ≤ n
        · simp [trajGrad, trajPt, h0, hle, C.ha_def]
        · simp [trajGrad, trajPt, h0, hle]
    have hcoc := C.hf.2 (trajPt C n true idxI) (trajPt C n true idxJ)
    rw [hr] at hcoc
    have hmul_coc := mul_le_mul_of_nonneg_left hcoc (show (0 : ℝ) ≤ 8 * (rhoN : ℝ) * (loD : ℝ) by positivity)
    have hnorm2 : ‖trajGrad C n true idxI - trajGrad C n true idxJ‖ ^ 2
        = 4 * ‖C.grad (trajPt C n true idxI) - C.grad (trajPt C n true idxJ)‖ ^ 2 := by
      rw [hgrad_i, hgrad_j, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
      ring
    have hlhs_coc : (8 * (rhoN : ℝ) * (loD : ℝ)) *
          ((1 / (2 * ((rhoN : ℝ) / (rhoD : ℝ)))) * ‖C.grad (trajPt C n true idxI) - C.grad (trajPt C n true idxJ)‖ ^ 2)
        = (rhoD : ℝ) * (loD : ℝ) * ‖trajGrad C n true idxI - trajGrad C n true idxJ‖ ^ 2 := by
      rw [hnorm2]
      have hneN : (rhoN : ℝ) ≠ 0 := ne_of_gt hrhoN_pos
      have hneD : (rhoD : ℝ) ≠ 0 := ne_of_gt hrhoD_pos
      field_simp [hneN, hneD]; ring
    have hrhs_coc : (8 * (rhoN : ℝ) * (loD : ℝ)) *
          (C.f (trajPt C n true idxI) - C.f (trajPt C n true idxJ)
            - inner ℝ (C.grad (trajPt C n true idxJ)) (trajPt C n true idxI - trajPt C n true idxJ))
        = ((4 * rhoN * loD : ℤ) : ℝ) * (trajVal C n true idxI - trajVal C n true idxJ
            - inner ℝ (trajGrad C n true idxJ) (trajPt C n true idxI - trajPt C n true idxJ)) := by
      rw [hval_i, hval_j, hgrad_j, real_inner_smul_left]
      push_cast; ring
    rw [hlhs_coc, hrhs_coc] at hmul_coc
    linarith [hlin_sum, hmul_coc]

end HilbertTrajectory

end TrajectoryCoords

/-! ## Part 1: Fixed-Horizon Rational Bernstein Certificate Engine -/

section FixedHorizonEngine

structure FixedRow where
  isF : Bool
  idxI : ℕ
  idxJ : ℕ
  wS : Array ℤ

/-- Fast parser packing variable-length tuples `(isF_01, idxI, idxJ, len, w_0, ..., w_{len-1})`
from a single string literal into `Array FixedRow`. -/
def parseFixedRows (s : String) : Array FixedRow :=
  let a := parseIntArray s
  Id.run do
    let mut out : Array FixedRow := Array.empty
    let mut pos : ℕ := 0
    while pos + 4 ≤ a.size do
      let isF := arrGetInt a pos != 0
      let idxI := (arrGetInt a (pos + 1)).toNat
      let idxJ := (arrGetInt a (pos + 2)).toNat
      let len := (arrGetInt a (pos + 3)).toNat
      pos := pos + 4
      let mut wS : Array ℤ := Array.mkEmpty len
      for k in [:len] do
        wS := wS.push (arrGetInt a (pos + k))
      pos := pos + len
      out := out.push ⟨isF, idxI, idxJ, wS⟩
    return out

structure FixedCertData where
  n : ℕ
  loN : ℤ
  dlN : ℤ
  loD : ℤ
  rhoN : ℤ
  rhoD : ℤ
  degCom : ℕ
  degW : ℕ
  degM : ℕ
  comS : Array ℤ
  rows : Array FixedRow

/-- Function-value residual coefficient at slot `j` and `s`-power `k` (scaled by `4 * rhoN * loD`). -/
def fixedFPolyEntry (c : FixedCertData) (j k : ℕ) : ℤ :=
  let sRow := 4 * c.rhoN * c.loD
  let c0 := arrGetInt c.comS k
  let cm := if k = 0 then 0 else arrGetInt c.comS (k - 1)
  let tgt :=
    if j = 2 * c.n - 1 ∨ j = 2 * c.n then
      -8 * c.rhoN * ((c.loD + ((c.n - 1 : ℕ) : ℤ) * c.loN) * c0 + ((c.n - 1 : ℕ) : ℤ) * c.dlN * cm)
    else 0
  let sub := sumUpTo c.rows.size fun rIdx =>
    let rw := c.rows.getD rIdx ⟨true, 0, 0, #[]⟩
    sRow * rowFvDiff c.n rw.isF rw.idxI rw.idxJ j * arrGetInt rw.wS k
  tgt - sub

/-- Residual Gram matrix coefficient `M_k[r, col]` at `s`-power `k` (scaled by `4 * rhoN * loD`). -/
def fixedMatEntry (c : FixedCertData) (r col k : ℕ) : ℤ :=
  let sRow := 4 * c.rhoN * c.loD
  let tgt := if r = 0 ∧ col = 0 then sRow * arrGetInt c.comS k else 0
  let add := sumUpTo c.rows.size fun rIdx =>
    let rw := c.rows.getD rIdx ⟨true, 0, 0, #[]⟩
    let wk := arrGetInt rw.wS k
    let wm := if k = 0 then 0 else arrGetInt rw.wS (k - 1)
    let a0 := rowMat0 c.n c.loN c.loD c.rhoN c.rhoD rw.isF rw.idxI rw.idxJ r col
    let a1 := rowMat1 c.n c.dlN c.rhoN rw.isF rw.idxI rw.idxJ r col
    wk * a0 + wm * a1
  tgt + add

theorem fixedMatEntry_symm (c : FixedCertData) (r col k : ℕ) :
    fixedMatEntry c r col k = fixedMatEntry c col r k := by
  unfold fixedMatEntry
  dsimp only
  have htgt : (if r = 0 ∧ col = 0 then 4 * c.rhoN * c.loD * arrGetInt c.comS k else 0)
      = (if col = 0 ∧ r = 0 then 4 * c.rhoN * c.loD * arrGetInt c.comS k else 0) := by
    by_cases hr : r = 0 <;> by_cases hc : col = 0 <;> simp [hr, hc]
  rw [htgt]
  congr 1
  have hsum : ∀ m, sumUpTo m (fun rIdx =>
        let rw := c.rows.getD rIdx ⟨true, 0, 0, #[]⟩
        arrGetInt rw.wS k * rowMat0 c.n c.loN c.loD c.rhoN c.rhoD rw.isF rw.idxI rw.idxJ r col
          + (if k = 0 then 0 else arrGetInt rw.wS (k - 1)) * rowMat1 c.n c.dlN c.rhoN rw.isF rw.idxI rw.idxJ r col)
      = sumUpTo m (fun rIdx =>
        let rw := c.rows.getD rIdx ⟨true, 0, 0, #[]⟩
        arrGetInt rw.wS k * rowMat0 c.n c.loN c.loD c.rhoN c.rhoD rw.isF rw.idxI rw.idxJ col r
          + (if k = 0 then 0 else arrGetInt rw.wS (k - 1)) * rowMat1 c.n c.dlN c.rhoN rw.isF rw.idxI rw.idxJ col r) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [sumUpTo, ih]
      rw [rowMat0_symm, rowMat1_symm]
  exact hsum c.rows.size

/-- Index skipping `n + 1` (matches `Fin.succAbove ⟨n + 1, _⟩`). -/
def skipIdx (skip i : ℕ) : ℕ :=
  if i < skip then i else i + 1

/-- Unscaled integer Bernstein control matrix entry `B_j[r, col]` for reduced `M` (dropping `n + 1`). -/
def fixedBernEntry (c : FixedCertData) (j r col : ℕ) : ℤ :=
  let rr := skipIdx (c.n + 1) r
  let cc := skipIdx (c.n + 1) col
  sumUpTo (j + 1) fun k => fixedMatEntry c rr cc k * (Nat.choose (c.degM - k) (j - k) : ℤ)

/-- Materialize `B_j` as a flat `Array ℤ` for fast `bareissPsdCheck`. -/
def buildFixedBernMat (c : FixedCertData) (j : ℕ) : Array ℤ :=
  let rdim := 2 * c.n + 1
  Id.run do
    let mut out := Array.mkEmpty (rdim * rdim)
    for r in [:rdim] do
      for col in [:rdim] do
        out := out.push (fixedBernEntry c j r col)
    return out

/-- Equality kernel constant-in-`s` integer vector `ker0` (at scale `loD`). -/
def fixedKer0 (c : FixedCertData) (col : ℕ) : ℤ :=
  if col = 0 then c.loD + ((c.n - 1 : ℕ) : ℤ) * c.loN
  else if c.n + 1 ≤ col ∧ col < 2 * c.n + 1 then c.loD
  else 0

/-- Equality kernel linear-in-`s` integer vector `ker1` (at scale `loD`). -/
def fixedKer1 (c : FixedCertData) (col : ℕ) : ℤ :=
  if col = 0 then ((c.n - 1 : ℕ) : ℤ) * c.dlN else 0

/-- Coefficient of `s^k` in row `r` of `M(s) * ker(s)`. -/
def fixedKerRowCoeff (c : FixedCertData) (r k : ℕ) : ℤ :=
  sumUpTo (2 * c.n + 2) fun col =>
    let mk := if k ≤ c.degM then fixedMatEntry c r col k else 0
    let mm := if 0 < k ∧ k - 1 ≤ c.degM then fixedMatEntry c r col (k - 1) else 0
    mk * fixedKer0 c col + mm * fixedKer1 c col

/-- Complete pure-integer checker for a fixed-horizon Bernstein certificate. -/
def checkFixedCert (c : FixedCertData) : Bool :=
  let dim := 2 * c.n + 2
  let nv := 2 * c.n + 1
  let rdim := 2 * c.n + 1
  decide (1 ≤ c.n) &&
  decide (0 < c.loD) &&
  decide (0 < c.dlN) &&
  decide (0 < c.rhoN) &&
  decide (0 < c.rhoD) &&
  decide (c.degCom ≤ c.degM) &&
  decide (c.degW + 1 ≤ c.degM) &&
  decide (c.comS.size ≤ c.degCom + 1) &&
  checkPolyBernPos c.degCom c.comS &&
  allBelow c.rows.size (fun rIdx =>
    let rw := c.rows.getD rIdx ⟨true, 0, 0, #[]⟩
    let okIdx :=
      if rw.isF then decide (rw.idxI ≤ c.n + 1 ∧ rw.idxJ ≤ c.n + 1)
      else decide (rw.idxI ≤ c.n ∧ rw.idxJ ≤ c.n)
    okIdx && decide (rw.wS.size ≤ c.degW + 1) && checkPolyBernNonneg c.degW rw.wS) &&
  allBelow nv (fun j =>
    allBelow (c.degM + 2) (fun k => decide (fixedFPolyEntry c j k = 0))) &&
  allBelow dim (fun r =>
    allBelow (c.degM + 2) (fun k => decide (fixedKerRowCoeff c r k = 0))) &&
  allBelow (c.degM + 1) (fun j =>
    let Bj := buildFixedBernMat c j
    allPairs rdim (fun r col => decide (matGet rdim Bj r col = fixedBernEntry c j r col)) &&
    bareissPsdCheck rdim Bj)

/-- Helper: `arrGetInt a k = 0` when `a.size ≤ k`. -/
theorem arrGetInt_eq_zero_of_ge {a : Array ℤ} {k : ℕ} (hk : a.size ≤ k) :
    arrGetInt a k = 0 := by
  unfold arrGetInt Array.getD
  have hnot : ¬ (k < a.size) := by omega
  simp [hnot]

/-- Helper: multiplying a polynomial `p` of degree `≤ d` by `(c0 + s * c1)` equals evaluating the
shifted coefficient array up to degree `d + 1`. -/
theorem polyEval_mul_affine {d : ℕ} (p : Array ℤ) (hp : p.size ≤ d + 1) (c0 c1 s : ℝ) :
    (c0 + s * c1) * polyEvalD d p s
      = ∑ k : Fin (d + 2),
          (c0 * (arrGetInt p k.val : ℝ)
            + c1 * (if k.val = 0 then (0 : ℝ) else (arrGetInt p (k.val - 1) : ℝ))) * s ^ k.val := by
  unfold polyEvalD
  have hlast : (arrGetInt p (d + 1) : ℝ) = 0 := by
    rw [arrGetInt_eq_zero_of_ge (by omega)]; simp
  have h1 : c0 * (∑ k : Fin (d + 1), (arrGetInt p k.val : ℝ) * s ^ k.val)
      = ∑ k : Fin (d + 2), (c0 * (arrGetInt p k.val : ℝ)) * s ^ k.val := by
    symm
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, hlast, mul_zero, zero_mul, add_zero, Fin.val_castSucc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h2 : (s * c1) * (∑ k : Fin (d + 1), (arrGetInt p k.val : ℝ) * s ^ k.val)
      = ∑ k : Fin (d + 2),
          (c1 * (if k.val = 0 then (0 : ℝ) else (arrGetInt p (k.val - 1) : ℝ))) * s ^ k.val := by
    symm
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, mul_zero, zero_mul, zero_add, Fin.val_succ,
        Nat.succ_ne_zero, Nat.add_sub_cancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
  rw [add_mul, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Extending `polyEvalD` from `d` to any larger `D ≥ d` when `p.size ≤ d + 1`. -/
theorem polyEvalD_extend {d D : ℕ} (hD : d ≤ D) (p : Array ℤ) (hp : p.size ≤ d + 1) (s : ℝ) :
    polyEvalD d p s = polyEvalD D p s := by
  unfold polyEvalD
  symm
  rw [Fin.sum_univ_eq_sum_range (fun k => (arrGetInt p k : ℝ) * s ^ k),
      Fin.sum_univ_eq_sum_range (fun k => (arrGetInt p k : ℝ) * s ^ k)]
  have hsplit : D + 1 = (d + 1) + (D - d) := by omega
  rw [show Finset.range (D + 1) = Finset.range ((d + 1) + (D - d)) from congrArg Finset.range hsplit,
      Finset.sum_range_add]
  have hzero : ∑ x ∈ Finset.range (D - d), (arrGetInt p (d + 1 + x) : ℝ) * s ^ (d + 1 + x) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [arrGetInt_eq_zero_of_ge (by omega)]
    simp
  rw [hzero, add_zero]

/-- Pure-kernel soundness of `checkFixedCert` across arbitrary real Hilbert spaces `H`. -/
theorem fixedCert_sound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : FixedCertData) (hc : checkFixedCert c = true)
    (C : CanonicalDrs H)
    (hr : C.r = (c.rhoN : ℝ) / (c.rhoD : ℝ))
    (hlo : (c.loN : ℝ) / (c.loD : ℝ) ≤ C.lam)
    (hhi : C.lam ≤ ((c.loN + c.dlN : ℤ) : ℝ) / (c.loD : ℝ)) :
    4 * (1 + ((c.n - 1 : ℕ) : ℝ) * C.lam) * (C.f (C.y (c.n - 1)) + C.g (C.y (c.n - 1)))
      ≤ ‖C.w 0‖ ^ 2 := by
  -- Unpack all checked conditions from `hc`
  unfold checkFixedCert at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn1, hloD⟩, hdlN⟩, hrhoN⟩, hrhoD⟩, hdegCom⟩, hdegW⟩, hcomSz⟩, hcomPos⟩, hrowsOk⟩, hfBal⟩, hkerOk⟩, hbernOk⟩
  rw [allBelow_iff] at hrowsOk hfBal hkerOk hbernOk
  have hloD_pos : (0 : ℝ) < (c.loD : ℝ) := by exact_mod_cast hloD
  have hdlN_pos : (0 : ℝ) < (c.dlN : ℝ) := by exact_mod_cast hdlN
  have hrhoN_pos : (0 : ℝ) < (c.rhoN : ℝ) := by exact_mod_cast hrhoN
  have hrhoD_pos : (0 : ℝ) < (c.rhoD : ℝ) := by exact_mod_cast hrhoD
  -- Define `s ∈ [0, 1]` with `C.lam = (loN + s * dlN) / loD`
  set s : ℝ := (C.lam * (c.loD : ℝ) - (c.loN : ℝ)) / (c.dlN : ℝ)
  have hs0 : 0 ≤ s := by
    have h1 : (c.loN : ℝ) ≤ C.lam * (c.loD : ℝ) := (div_le_iff₀ hloD_pos).mp hlo
    dsimp only [s]; exact div_nonneg (sub_nonneg.mpr h1) (le_of_lt hdlN_pos)
  have hs1 : s ≤ 1 := by
    have h1 : C.lam * (c.loD : ℝ) ≤ ((c.loN + c.dlN : ℤ) : ℝ) := (le_div_iff₀ hloD_pos).mp hhi
    push_cast at h1
    dsimp only [s]
    rw [div_le_one hdlN_pos]
    linarith
  have hlam : C.lam = ((c.loN : ℝ) + s * (c.dlN : ℝ)) / (c.loD : ℝ) := by
    dsimp only [s]
    have hdl_ne : (c.dlN : ℝ) ≠ 0 := ne_of_gt hdlN_pos
    have hlo_ne : (c.loD : ℝ) ≠ 0 := ne_of_gt hloD_pos
    field_simp [hdl_ne, hlo_ne]; ring
  let dim := 2 * c.n + 2
  let nv := 2 * c.n + 1
  let rdim := 2 * c.n + 1
  let u := trajU C c.n dim
  let fv := trajFV C c.n nv
  set comVal := polyEvalD c.degCom c.comS s
  have hcom_pos : 0 < comVal := polyEvalD_pos_of_bern hcomPos hs0 hs1
  have hsRow_pos : (0 : ℝ) < ((4 * c.rhoN * c.loD : ℤ) : ℝ) := by push_cast; positivity
  -- Helper: row validity and nonnegativity of each row's weighted slack
  let rowSlack (rIdx : Fin c.rows.size) : ℝ :=
    let rw := c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩
    ((4 * c.rhoN * c.loD : ℤ) : ℝ) * (∑ j : Fin nv, (rowFvDiff c.n rw.isF rw.idxI rw.idxJ j.val : ℝ) * fv j)
      - gramQuad (fun r col : Fin dim => (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD rw.isF rw.idxI rw.idxJ r.val col.val : ℝ)) u
      - s * gramQuad (fun r col : Fin dim => (rowMat1 c.n c.dlN c.rhoN rw.isF rw.idxI rw.idxJ r.val col.val : ℝ)) u
  have hrow_valid : ∀ rIdx : Fin c.rows.size,
      let rw := c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩
      validPt c.n dim nv rw.isF rw.idxI ∧ validPt c.n dim nv rw.isF rw.idxJ
        ∧ rw.wS.size ≤ c.degW + 1 ∧ checkPolyBernNonneg c.degW rw.wS = true := by
    intro rIdx
    have hri := hrowsOk rIdx.val rIdx.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hri
    rcases hri with ⟨⟨hok, hsz⟩, hbn⟩
    refine ⟨?_, ?_, hsz, hbn⟩
    · cases hF : (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
      · simp only [hF, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
        simp only [validPt, Bool.false_eq_true, ↓reduceIte]; exact hok.1
      · simp only [hF, ↓reduceIte, decide_eq_true_eq] at hok
        simp only [validPt, ↓reduceIte]
        by_cases hle : (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI ≤ c.n
        · exact Or.inl hle
        · exact Or.inr ⟨by omega, hn1, le_rfl, le_rfl⟩
    · cases hF : (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
      · simp only [hF, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
        simp only [validPt, Bool.false_eq_true, ↓reduceIte]; exact hok.2
      · simp only [hF, ↓reduceIte, decide_eq_true_eq] at hok
        simp only [validPt, ↓reduceIte]
        by_cases hle : (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ ≤ c.n
        · exact Or.inl hle
        · exact Or.inr ⟨by omega, hn1, le_rfl, le_rfl⟩
  have hslacks_nn : 0 ≤ ∑ rIdx : Fin c.rows.size,
      polyEvalD c.degW (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS s * rowSlack rIdx := by
    refine Finset.sum_nonneg fun rIdx _ => ?_
    rcases hrow_valid rIdx with ⟨hvi, hvj, _, hbn⟩
    refine mul_nonneg (polyEvalD_nonneg_of_bern hbn hs0 hs1) ?_
    exact interp_row_nonneg C (by omega) (by omega) hloD hrhoN hrhoD hr hlam hvi hvj
  -- Nonnegativity of the residual matrix polynomial `∑ k ≤ degM, s^k * gramQuad M_k u`
  let M_full (k : Fin (c.degM + 1)) (r col : Fin dim) : ℝ :=
    (fixedMatEntry c r.val col.val k.val : ℝ)
  let M_eval (r col : Fin dim) : ℝ :=
    ∑ k : Fin (c.degM + 1), s ^ k.val * M_full k r col
  have hM_eval_nn : 0 ≤ gramQuad M_eval u := by
    have hsym : ∀ r col : Fin dim, M_eval r col = M_eval col r := fun r col => by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [M_full]; rw [fixedMatEntry_symm]
    let kerR (col : Fin dim) : ℝ :=
      ((fixedKer0 c col.val : ℝ) + s * (fixedKer1 c col.val : ℝ)) / (c.loD : ℝ)
    have hker : ∀ r : Fin dim, ∑ col : Fin dim, M_eval r col * kerR col = 0 := by
      intro r
      have h0 : ∑ k : Fin (c.degM + 2), (fixedKerRowCoeff c r.val k.val : ℝ) * s ^ k.val = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hk := hkerOk r.val r.isLt
        rw [allBelow_iff] at hk
        have hzero : fixedKerRowCoeff c r.val k.val = 0 := of_decide_eq_true (hk k.val k.isLt)
        rw [hzero]; simp
      have hexp : (∑ col : Fin dim, M_eval r col * kerR col)
          = (∑ k : Fin (c.degM + 2), (fixedKerRowCoeff c r.val k.val : ℝ) * s ^ k.val) / (c.loD : ℝ) := by
        have hlhs : (∑ col : Fin dim, M_eval r col * kerR col) * (c.loD : ℝ)
            = ∑ k : Fin (c.degM + 2), (fixedKerRowCoeff c r.val k.val : ℝ) * s ^ k.val := by
          have hker_mul : ∀ col : Fin dim,
              M_eval r col * kerR col * (c.loD : ℝ)
                = M_eval r col * ((fixedKer0 c col.val : ℝ) + s * (fixedKer1 c col.val : ℝ)) := by
            intro col; dsimp only [kerR]; field_simp [ne_of_gt hloD_pos]
          rw [Finset.sum_mul]
          simp_rw [hker_mul]
          have hcol_poly : ∀ col : Fin dim,
              M_eval r col * ((fixedKer0 c col.val : ℝ) + s * (fixedKer1 c col.val : ℝ))
                = ∑ k : Fin (c.degM + 2),
                    ((if k.val ≤ c.degM then (fixedMatEntry c r.val col.val k.val : ℝ) else 0) * (fixedKer0 c col.val : ℝ)
                      + (if 0 < k.val ∧ k.val - 1 ≤ c.degM then (fixedMatEntry c r.val col.val (k.val - 1) : ℝ) else 0) * (fixedKer1 c col.val : ℝ))
                    * s ^ k.val := by
            intro col
            dsimp only [M_eval, M_full]
            rw [mul_add, Finset.sum_mul, Finset.sum_mul]
            have hA : (∑ k : Fin (c.degM + 1), s ^ k.val * (fixedMatEntry c r.val col.val k.val : ℝ) * (fixedKer0 c col.val : ℝ))
                = ∑ k : Fin (c.degM + 2),
                    ((if k.val ≤ c.degM then (fixedMatEntry c r.val col.val k.val : ℝ) else 0) * (fixedKer0 c col.val : ℝ)) * s ^ k.val := by
              symm
              rw [Fin.sum_univ_castSucc]
              have hnot : ¬ (c.degM + 1 ≤ c.degM) := by omega
              simp only [Fin.val_last, hnot, ↓reduceIte, zero_mul, add_zero, Fin.val_castSucc]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hle : k.val ≤ c.degM := Nat.lt_succ_iff.mp k.isLt
              simp only [hle, ↓reduceIte]; ring
            have hB : (∑ k : Fin (c.degM + 1), s ^ k.val * (fixedMatEntry c r.val col.val k.val : ℝ) * (s * (fixedKer1 c col.val : ℝ)))
                = ∑ k : Fin (c.degM + 2),
                    ((if 0 < k.val ∧ k.val - 1 ≤ c.degM then (fixedMatEntry c r.val col.val (k.val - 1) : ℝ) else 0) * (fixedKer1 c col.val : ℝ)) * s ^ k.val := by
              symm
              rw [Fin.sum_univ_succ]
              simp only [Fin.val_zero, lt_self_iff_false, false_and, ↓reduceIte, zero_mul, zero_add,
                  Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel, true_and]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hle : k.val ≤ c.degM := Nat.lt_succ_iff.mp k.isLt
              simp only [hle, ↓reduceIte, pow_succ]; ring
            rw [hA, hB, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
          simp_rw [hcol_poly]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          unfold fixedKerRowCoeff
          rw [sumUpTo_cast_eq_finset_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun col _ => ?_
          by_cases hk1 : k.val ≤ c.degM <;> by_cases hk2 : 0 < k.val ∧ k.val - 1 ≤ c.degM <;>
            simp [hk1, hk2]
        rw [← hlhs, mul_div_cancel_right₀ _ (ne_of_gt hloD_pos)]
      rw [hexp, h0, zero_div]
    let idxDrop : Fin dim := ⟨c.n + 1, by omega⟩
    have hidx_one : kerR idxDrop = 1 := by
      dsimp only [kerR, fixedKer0, fixedKer1, idxDrop]
      have h2 : c.n + 1 ≤ c.n + 1 ∧ c.n + 1 < 2 * c.n + 1 := by omega
      simp [h2, ne_of_gt hloD_pos]
    have hred := gramQuad_eq_reduced_of_nullvec M_eval hsym kerR hker idxDrop hidx_one u
    rw [hred]
    have hsucc : ∀ i : Fin rdim, (idxDrop.succAbove i).val = skipIdx (c.n + 1) i.val := by
      intro i
      unfold Fin.succAbove skipIdx
      by_cases h : i.castSucc < idxDrop
      · have hlt : i.val < c.n + 1 := h
        simp [h, hlt]
      · have hge : ¬ (i.val < c.n + 1) := h
        simp [h, hge]
    let v : Fin rdim → H := fun i => u (idxDrop.succAbove i) - kerR (idxDrop.succAbove i) • u idxDrop
    let M_red (k : Fin (c.degM + 1)) (r col : Fin rdim) : ℝ :=
      M_full k (idxDrop.succAbove r) (idxDrop.succAbove col)
    have hpull_s : gramQuad (fun r col : Fin rdim => M_eval (idxDrop.succAbove r) (idxDrop.succAbove col)) v
        = ∑ k : Fin (c.degM + 1), s ^ k.val * gramQuad (M_red k) v := by
      unfold gramQuad gramQuadF
      dsimp only [M_eval, M_red]
      calc ∑ r : Fin rdim, ∑ col : Fin rdim,
              (∑ k : Fin (c.degM + 1), s ^ k.val * M_full k (idxDrop.succAbove r) (idxDrop.succAbove col)) * inner ℝ (v r) (v col)
          = ∑ r : Fin rdim, ∑ col : Fin rdim, ∑ k : Fin (c.degM + 1),
              s ^ k.val * (M_full k (idxDrop.succAbove r) (idxDrop.succAbove col) * inner ℝ (v r) (v col)) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun col _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ r : Fin rdim, ∑ k : Fin (c.degM + 1), ∑ col : Fin rdim,
              s ^ k.val * (M_full k (idxDrop.succAbove r) (idxDrop.succAbove col) * inner ℝ (v r) (v col)) :=
            Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ = ∑ k : Fin (c.degM + 1), ∑ r : Fin rdim, ∑ col : Fin rdim,
              s ^ k.val * (M_full k (idxDrop.succAbove r) (idxDrop.succAbove col) * inner ℝ (v r) (v col)) :=
            Finset.sum_comm
        _ = ∑ k : Fin (c.degM + 1), s ^ k.val *
              ∑ r : Fin rdim, ∑ col : Fin rdim, M_full k (idxDrop.succAbove r) (idxDrop.succAbove col) * inner ℝ (v r) (v col) := by
            refine Finset.sum_congr rfl fun k _ => by simp_rw [← Finset.mul_sum]
    rw [hpull_s]
    refine gramQuad_poly_nonneg_of_bernstein M_red (fun j => buildFixedBernMat c j.val) ?_ ?_ hs0 hs1 v
    · intro j r col
      have hbj := hbernOk j.val j.isLt
      simp only [Bool.and_eq_true, allPairs_iff, decide_eq_true_eq] at hbj
      have heq := hbj.1 r col
      rw [heq]
      unfold fixedBernEntry
      rw [sumUpTo_cast_eq_finset_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [M_red, M_full]
      rw [hsucc r, hsucc col]
      push_cast; rfl
    · intro j
      have hbj := hbernOk j.val j.isLt
      simp only [Bool.and_eq_true] at hbj
      exact hbj.2
  -- Master algebraic identity:
  -- `(4 * rhoN * loD) * comVal * (‖w 0‖^2 - 4*(1 + (n-1)*lam)*(f(y_{n-1}) + g(y_{n-1})))`
  -- `= (∑ rIdx, w_r(s) * rowSlack rIdx) + gramQuad M_eval u`
  have hmaster : ((4 * c.rhoN * c.loD : ℤ) : ℝ) * comVal *
        (‖C.w 0‖ ^ 2 - 4 * (1 + ((c.n - 1 : ℕ) : ℝ) * C.lam) * (C.f (C.y (c.n - 1)) + C.g (C.y (c.n - 1))))
      = (∑ rIdx : Fin c.rows.size, polyEvalD c.degW (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS s * rowSlack rIdx)
        + gramQuad M_eval u := by
    -- 1. Function-value balance equals `0`
    have hf_zero : ∑ j : Fin nv, (∑ k : Fin (c.degM + 2), (fixedFPolyEntry c j.val k.val : ℝ) * s ^ k.val) * fv j = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hfj := hfBal j.val j.isLt
      rw [allBelow_iff] at hfj
      have hinner : ∑ k : Fin (c.degM + 2), (fixedFPolyEntry c j.val k.val : ℝ) * s ^ k.val = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hk : fixedFPolyEntry c j.val k.val = 0 := of_decide_eq_true (hfj k.val k.isLt)
        rw [hk]; simp
      rw [hinner, zero_mul]
    have hf_expand : (∑ j : Fin nv, (∑ k : Fin (c.degM + 2), (fixedFPolyEntry c j.val k.val : ℝ) * s ^ k.val) * fv j)
        = ((4 * c.rhoN * c.loD : ℤ) : ℝ) * comVal *
            (-(4 * (1 + ((c.n - 1 : ℕ) : ℝ) * C.lam) * (C.f (C.y (c.n - 1)) + C.g (C.y (c.n - 1)))))
          - ∑ rIdx : Fin c.rows.size, polyEvalD c.degW (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS s *
              (((4 * c.rhoN * c.loD : ℤ) : ℝ) * (∑ j : Fin nv,
                (rowFvDiff c.n (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                  (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                  (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ j.val : ℝ) * fv j)) := by
      -- Split `fixedFPolyEntry` into `tgt` and `-sub`
      have hsplit : ∀ j : Fin nv,
          (∑ k : Fin (c.degM + 2), (fixedFPolyEntry c j.val k.val : ℝ) * s ^ k.val) * fv j
            = (if j.val = 2 * c.n - 1 ∨ j.val = 2 * c.n then
                (-8 * (c.rhoN : ℝ) * (((c.loD : ℝ) + ((c.n - 1 : ℕ) : ℝ) * (c.loN : ℝ))
                  + s * (((c.n - 1 : ℕ) : ℝ) * (c.dlN : ℝ))) * comVal) * fv j else 0)
              - ∑ rIdx : Fin c.rows.size,
                  polyEvalD c.degW (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS s *
                    (((4 * c.rhoN * c.loD : ℤ) : ℝ) *
                      (rowFvDiff c.n (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                        (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                        (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ j.val : ℝ) * fv j) := by
        intro j
        unfold fixedFPolyEntry
        simp_rw [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, sub_mul]
        congr 1
        · by_cases hj : j.val = 2 * c.n - 1 ∨ j.val = 2 * c.n
          · simp only [hj, ↓reduceIte]
            have hpa := polyEval_mul_affine (d := c.degM) c.comS (by omega)
              (-8 * (c.rhoN : ℝ) * ((c.loD : ℝ) + ((c.n - 1 : ℕ) : ℝ) * (c.loN : ℝ)))
              (-8 * (c.rhoN : ℝ) * (((c.n - 1 : ℕ) : ℝ) * (c.dlN : ℝ))) s
            rw [← polyEvalD_extend hdegCom c.comS hcomSz s] at hpa
            have hsum_eq : (∑ k : Fin (c.degM + 2),
                  ((-8 * c.rhoN * ((c.loD + ((c.n - 1 : ℕ) : ℤ) * c.loN) * arrGetInt c.comS k.val
                    + ((c.n - 1 : ℕ) : ℤ) * c.dlN * (if k.val = 0 then 0 else arrGetInt c.comS (k.val - 1))) : ℤ) : ℝ) * s ^ k.val)
                = (-8 * (c.rhoN : ℝ) * (((c.loD : ℝ) + ((c.n - 1 : ℕ) : ℝ) * (c.loN : ℝ))
                    + s * (((c.n - 1 : ℕ) : ℝ) * (c.dlN : ℝ))) * comVal) := by
              have hl : (-8 * (c.rhoN : ℝ) * (((c.loD : ℝ) + ((c.n - 1 : ℕ) : ℝ) * (c.loN : ℝ))
                    + s * (((c.n - 1 : ℕ) : ℝ) * (c.dlN : ℝ))) * comVal)
                  = (-8 * (c.rhoN : ℝ) * ((c.loD : ℝ) + ((c.n - 1 : ℕ) : ℝ) * (c.loN : ℝ))
                    + s * (-8 * (c.rhoN : ℝ) * (((c.n - 1 : ℕ) : ℝ) * (c.dlN : ℝ)))) * polyEvalD c.degCom c.comS s := by
                dsimp only [comVal]; ring
              rw [hl, hpa]
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hk0 : k.val = 0 <;> simp [hk0] <;> ring
            rw [hsum_eq]
          · simp [hj]
        · simp_rw [sumUpTo_cast_eq_finset_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun rIdx _ => ?_
          have hsz := (hrow_valid rIdx).2.2.1
          rw [polyEvalD_extend (show c.degW ≤ c.degM + 1 by omega) _ hsz s]
          unfold polyEvalD
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by push_cast; ring
      simp_rw [hsplit, Finset.sum_sub_distrib]
      congr 1
      · let j1 : Fin nv := ⟨2 * c.n - 1, by omega⟩
        let j2 : Fin nv := ⟨2 * c.n, by omega⟩
        have hne : j1 ≠ j2 := by intro h; have := congrArg Fin.val h; simp [j1, j2] at this; omega
        have hsum2 : (∑ j : Fin nv, if j.val = 2 * c.n - 1 ∨ j.val = 2 * c.n then
              (-8 * (c.rhoN : ℝ) * (((c.loD : ℝ) + ((c.n - 1 : ℕ) : ℝ) * (c.loN : ℝ))
                + s * (((c.n - 1 : ℕ) : ℝ) * (c.dlN : ℝ))) * comVal) * fv j else 0)
            = (-8 * (c.rhoN : ℝ) * (((c.loD : ℝ) + ((c.n - 1 : ℕ) : ℝ) * (c.loN : ℝ))
                + s * (((c.n - 1 : ℕ) : ℝ) * (c.dlN : ℝ))) * comVal) * (fv j1 + fv j2) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j1),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j2⟩)]
          have hrest : ∑ j ∈ (Finset.univ.erase j1).erase j2,
              (if j.val = 2 * c.n - 1 ∨ j.val = 2 * c.n then
                (-8 * (c.rhoN : ℝ) * (((c.loD : ℝ) + ((c.n - 1 : ℕ) : ℝ) * (c.loN : ℝ))
                  + s * (((c.n - 1 : ℕ) : ℝ) * (c.dlN : ℝ))) * comVal) * fv j else 0) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            simp only [Finset.mem_erase] at hj
            have h1 : j.val ≠ 2 * c.n - 1 := fun h => hj.2.1 (Fin.ext h)
            have h2 : j.val ≠ 2 * c.n := fun h => hj.1 (Fin.ext h)
            simp [h1, h2]
          rw [hrest, add_zero]
          simp only [j1, j2, true_or, or_true, ↓reduceIte]; ring
        rw [hsum2]
        have hfv1 : fv j1 = 2 * C.g (C.y (c.n - 1)) := by
          have h1 : ¬ (2 * c.n - 1 < c.n) := by omega
          have h2 : 2 * c.n - 1 < 2 * c.n := by omega
          have h3 : 2 * c.n - 1 - c.n = c.n - 1 := by omega
          simp [fv, trajFV, j1, h1, h2, h3]
        have hfv2 : fv j2 = 2 * C.f (C.y (c.n - 1)) := by
          have h1 : ¬ (2 * c.n < c.n) := by omega
          simp [fv, trajFV, j2, h1]
        rw [hfv1, hfv2, hlam]
        have hlo_ne : (c.loD : ℝ) ≠ 0 := ne_of_gt hloD_pos
        push_cast; field_simp [hlo_ne]; ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun rIdx _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    -- 2. Quadratic matrix balance: `gramQuad M_eval u = (4*rhoN*loD)*comVal*‖w 0‖^2 + ∑ w_r(s)*(rowMat0 + s*rowMat1)`
    have hm_expand : gramQuad M_eval u
        = ((4 * c.rhoN * c.loD : ℤ) : ℝ) * comVal * ‖C.w 0‖ ^ 2
          + ∑ rIdx : Fin c.rows.size, polyEvalD c.degW (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS s *
              (gramQuad (fun r col : Fin dim => (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                  (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                  (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                  (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)) u
                + s * gramQuad (fun r col : Fin dim => (rowMat1 c.n c.dlN c.rhoN
                  (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                  (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                  (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)) u) := by
      have hentry : ∀ r col : Fin dim,
          M_eval r col
            = (if r.val = 0 ∧ col.val = 0 then ((4 * c.rhoN * c.loD : ℤ) : ℝ) * comVal else 0)
              + ∑ rIdx : Fin c.rows.size,
                  polyEvalD c.degW (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS s *
                    ((rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                        (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                        (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                        (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)
                      + s * (rowMat1 c.n c.dlN c.rhoN
                        (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                        (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                        (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)) := by
        intro r col
        dsimp only [M_eval, M_full]
        unfold fixedMatEntry
        dsimp only
        rw [Finset.sum_congr rfl (fun k _ => by rw [Int.cast_add, mul_add]), Finset.sum_add_distrib]
        congr 1
        · by_cases hrc : r.val = 0 ∧ col.val = 0
          · simp only [hrc, and_self, ↓reduceIte]
            dsimp only [comVal]
            rw [polyEvalD_extend hdegCom c.comS hcomSz s]
            unfold polyEvalD
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by push_cast; ring
          · simp only [hrc, ↓reduceIte, Int.cast_zero, mul_zero, Finset.sum_const_zero]
        · simp_rw [sumUpTo_cast_eq_finset_sum, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun rIdx _ => ?_
          have hsz := (hrow_valid rIdx).2.2.1
          have hpa := polyEval_mul_affine (d := c.degW)
            (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS hsz
            (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
              (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
              (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
              (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)
            (rowMat1 c.n c.dlN c.rhoN
              (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
              (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
              (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ) s
          have hpad : (∑ k : Fin (c.degM + 1), s ^ k.val *
                ((arrGetInt (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS k.val : ℝ) *
                    (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)
                  + (if k.val = 0 then (0 : ℝ) else (arrGetInt (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS (k.val - 1) : ℝ)) *
                    (rowMat1 c.n c.dlN c.rhoN
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)))
              = ∑ k : Fin (c.degW + 2),
                ((rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                    (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                    (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                    (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ) *
                    (arrGetInt (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS k.val : ℝ)
                  + (rowMat1 c.n c.dlN c.rhoN
                    (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                    (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                    (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ) *
                    (if k.val = 0 then (0 : ℝ) else (arrGetInt (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS (k.val - 1) : ℝ))) * s ^ k.val := by
            rw [Fin.sum_univ_eq_sum_range (fun k => s ^ k *
                ((arrGetInt (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS k : ℝ) *
                    (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)
                  + (if k = 0 then (0 : ℝ) else (arrGetInt (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS (k - 1) : ℝ)) *
                    (rowMat1 c.n c.dlN c.rhoN
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ))),
                Fin.sum_univ_eq_sum_range (fun k =>
                  ((rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ) *
                      (arrGetInt (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS k : ℝ)
                    + (rowMat1 c.n c.dlN c.rhoN
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ) *
                      (if k = 0 then (0 : ℝ) else (arrGetInt (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS (k - 1) : ℝ))) * s ^ k)]
            have hsp : c.degM + 1 = (c.degW + 2) + (c.degM - c.degW - 1) := by omega
            rw [hsp, Finset.sum_range_add]
            have htail : ∑ x ∈ Finset.range (c.degM - c.degW - 1), s ^ (c.degW + 2 + x) *
                ((arrGetInt (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS (c.degW + 2 + x) : ℝ) *
                    (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)
                  + (if c.degW + 2 + x = 0 then (0 : ℝ) else (arrGetInt (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS (c.degW + 2 + x - 1) : ℝ)) *
                    (rowMat1 c.n c.dlN c.rhoN
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)) = 0 := by
              refine Finset.sum_eq_zero fun x _ => ?_
              rw [arrGetInt_eq_zero_of_ge (by omega), arrGetInt_eq_zero_of_ge (by omega)]
              simp
            rw [htail, add_zero]
            refine Finset.sum_congr rfl fun k _ => by ring
          have hcast_eq : (∑ k : Fin (c.degM + 1), s ^ k.val *
                (((arrGetInt (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS k.val *
                    rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val
                  + (if k.val = 0 then 0 else arrGetInt (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS (k.val - 1)) *
                    rowMat1 c.n c.dlN c.rhoN
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val) : ℤ) : ℝ))
              = ∑ k : Fin (c.degM + 1), s ^ k.val *
                ((arrGetInt (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS k.val : ℝ) *
                    (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)
                  + (if k.val = 0 then (0 : ℝ) else (arrGetInt (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS (k.val - 1) : ℝ)) *
                    (rowMat1 c.n c.dlN c.rhoN
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk0 : k.val = 0 <;> simp [hk0]
          rw [hcast_eq, hpad, ← hpa]; ring
      unfold gramQuad gramQuadF
      simp_rw [hentry, add_mul, Finset.sum_add_distrib]
      congr 1
      · let z0 : Fin dim := ⟨0, by omega⟩
        rw [Finset.sum_eq_single z0]
        · rw [Finset.sum_eq_single z0]
          · simp [z0, u, trajU]
          · intro col _ hcol
            have hne : col.val ≠ 0 := fun h => hcol (Fin.ext h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r _ hr0
          have hne : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        have hswap2 : ∀ r : Fin dim,
            (∑ col : Fin dim, ∑ rIdx : Fin c.rows.size,
              polyEvalD c.degW (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS s *
                ((rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                    (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                    (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                    (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)
                  + s * (rowMat1 c.n c.dlN c.rhoN
                    (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                    (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                    (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)) * inner ℝ (u r) (u col))
            = ∑ rIdx : Fin c.rows.size, ∑ col : Fin dim,
              polyEvalD c.degW (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS s *
                ((rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                    (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                    (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                    (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)
                  + s * (rowMat1 c.n c.dlN c.rhoN
                    (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                    (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                    (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)) * inner ℝ (u r) (u col) :=
          fun _ => Finset.sum_comm
        calc ∑ col : Fin dim, ∑ r : Fin dim, ∑ rIdx : Fin c.rows.size,
                polyEvalD c.degW (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS s *
                  ((rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)
                    + s * (rowMat1 c.n c.dlN c.rhoN
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)) * inner ℝ (u r) (u col)
            = ∑ r : Fin dim, ∑ col : Fin dim, ∑ rIdx : Fin c.rows.size,
                polyEvalD c.degW (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS s *
                  ((rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)
                    + s * (rowMat1 c.n c.dlN c.rhoN
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)) * inner ℝ (u r) (u col) :=
              Finset.sum_comm
          _ = ∑ r : Fin dim, ∑ rIdx : Fin c.rows.size, ∑ col : Fin dim,
                polyEvalD c.degW (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS s *
                  ((rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)
                    + s * (rowMat1 c.n c.dlN c.rhoN
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)) * inner ℝ (u r) (u col) :=
              Finset.sum_congr rfl fun r _ => hswap2 r
          _ = ∑ rIdx : Fin c.rows.size, ∑ r : Fin dim, ∑ col : Fin dim,
                polyEvalD c.degW (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS s *
                  ((rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)
                    + s * (rowMat1 c.n c.dlN c.rhoN
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                      (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)) * inner ℝ (u r) (u col) :=
              Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun rIdx _ => ?_
              rw [mul_add, Finset.mul_sum, Finset.mul_sum]
              simp_rw [Finset.mul_sum]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun col _ => by ring
    -- Combine `hf_zero`, `hf_expand`, and `hm_expand`
    have hsum_slacks : (∑ rIdx : Fin c.rows.size, polyEvalD c.degW (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS s * rowSlack rIdx)
        = (∑ rIdx : Fin c.rows.size, polyEvalD c.degW (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS s *
            (((4 * c.rhoN * c.loD : ℤ) : ℝ) * (∑ j : Fin nv,
              (rowFvDiff c.n (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ j.val : ℝ) * fv j)))
          - ∑ rIdx : Fin c.rows.size, polyEvalD c.degW (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).wS s *
              (gramQuad (fun r col : Fin dim => (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                  (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                  (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                  (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)) u
                + s * gramQuad (fun r col : Fin dim => (rowMat1 c.n c.dlN c.rhoN
                  (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).isF
                  (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxI
                  (c.rows.getD rIdx.val ⟨true, 0, 0, #[]⟩).idxJ r.val col.val : ℝ)) u) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun rIdx _ => by dsimp only [rowSlack]; ring
    linarith [hf_zero, hf_expand, hm_expand, hsum_slacks]
  have hprod_nn : 0 ≤ ((4 * c.rhoN * c.loD : ℤ) : ℝ) * comVal *
      (‖C.w 0‖ ^ 2 - 4 * (1 + ((c.n - 1 : ℕ) : ℝ) * C.lam) * (C.f (C.y (c.n - 1)) + C.g (C.y (c.n - 1)))) := by
    rw [hmaster]; exact add_nonneg hslacks_nn hM_eval_nn
  have hrem_nn : 0 ≤ ‖C.w 0‖ ^ 2 - 4 * (1 + ((c.n - 1 : ℕ) : ℝ) * C.lam) * (C.f (C.y (c.n - 1)) + C.g (C.y (c.n - 1))) :=
    nonneg_of_mul_nonneg_right hprod_nn (mul_pos hsRow_pos hcom_pos)
  linarith

end FixedHorizonEngine

/-! ## Part 2: `deg_t = 0` Corrected Startup Certificate Engine (`V_pot` / `W_pot`) -/

section CorrectedStartupEngine

structure LinkRow where
  isF : Bool
  idxI : ℕ
  idxJ : ℕ
  mu0 : ℤ
  mu1 : ℤ

/-- Fast parser packing flat 5-tuples `(isF_01, idxI, idxJ, mu0, mu1)` from a string literal
into `Array LinkRow`. Elaborates as a single string literal AST node. -/
def parseLinkRows (s : String) : Array LinkRow :=
  let a := parseIntArray s
  let n := a.size / 5
  Id.run do
    let mut out := Array.mkEmpty n
    for i in [:n] do
      let base := 5 * i
      let isF := arrGetInt a base != 0
      let idxI := (arrGetInt a (base + 1)).toNat
      let idxJ := (arrGetInt a (base + 2)).toNat
      let mu0 := arrGetInt a (base + 3)
      let mu1 := arrGetInt a (base + 4)
      out := out.push ⟨isF, idxI, idxJ, mu0, mu1⟩
    return out

structure CorrectedCertData where
  n : ℕ
  ka : ℕ
  loN : ℤ
  dlN : ℤ
  loD : ℤ
  rhoN : ℤ
  rhoD : ℤ
  Sw : ℤ
  SM : ℤ
  rows : Array LinkRow
  M0 : Array ℤ
  Ms : Array ℤ

/-- Function-value balance residual at slot `j` for `s^0` (`b = 0`) or `s^1` (`b = 1`). -/
def corrFBalEntry (c : CorrectedCertData) (b j : ℕ) : ℤ :=
  let m := c.n - 1
  let sBase := 4 * c.rhoN * c.loD * c.loD
  let tgt :=
    if j = m ∨ j = c.n + m then
      let coef := if b = 0 then c.loN else c.dlN
      (-4 * c.rhoN * c.loD * (m : ℤ) * coef) * c.Sw
    else 0
  let sub := sumUpTo c.rows.size fun rIdx =>
    let rw := c.rows.getD rIdx ⟨true, 0, 0, 0, 0⟩
    let w := if b = 0 then rw.mu0 else rw.mu1 - rw.mu0
    w * sBase * rowFvDiff c.n rw.isF rw.idxI rw.idxJ j
  tgt - sub

/-- Residual Gram matrix entry `Q_b[r, col]` (`b ∈ {0, 1, 2}`, scaled by `S_base * Sw`). -/
def corrQEntry (c : CorrectedCertData) (b r col : ℕ) : ℤ :=
  let m := c.n - 1
  let sBase := 4 * c.rhoN * c.loD * c.loD
  let dr : ℤ := if r = 1 + m ∨ r = 1 + c.n + m then 1 else 0
  let dc : ℤ := if col = 1 + m ∨ col = 1 + c.n + m then 1 else 0
  let wr0 := wCoord0 c.n c.loN c.loD m r
  let wc0 := wCoord0 c.n c.loN c.loD m col
  let wr1 := wCoord1 c.n c.dlN m r
  let wc1 := wCoord1 c.n c.dlN m col
  let cD0 := (m : ℤ) * c.loN * ((m : ℤ) * c.loN + 2 * c.loD)
  let cD1 := 2 * (m : ℤ) * c.dlN * ((m : ℤ) * c.loN + c.loD)
  let cD2 := (m : ℤ) * (m : ℤ) * c.dlN * c.dlN
  let tgt :=
    if b = 0 then
      (if r = 0 ∧ col = 0 then sBase else 0)
        - c.rhoN * wr0 * wc0 - c.rhoN * cD0 * dr * dc
        + (if r = 1 + m ∧ col = 1 + m then (c.ka : ℤ) * c.loN * c.rhoD * c.loD else 0)
    else if b = 1 then
      -c.rhoN * (wr0 * wc1 + wr1 * wc0) - c.rhoN * cD1 * dr * dc
        + (if r = 1 + m ∧ col = 1 + m then (c.ka : ℤ) * c.dlN * c.rhoD * c.loD else 0)
    else
      -c.rhoN * wr1 * wc1 - c.rhoN * cD2 * dr * dc
  let add := sumUpTo c.rows.size fun rIdx =>
    let rw := c.rows.getD rIdx ⟨true, 0, 0, 0, 0⟩
    let a0 := c.loD * rowMat0 c.n c.loN c.loD c.rhoN c.rhoD rw.isF rw.idxI rw.idxJ r col
    let a1 := c.loD * rowMat1 c.n c.dlN c.rhoN rw.isF rw.idxI rw.idxJ r col
    let dmu := rw.mu1 - rw.mu0
    if b = 0 then rw.mu0 * a0
    else if b = 1 then rw.mu0 * a1 + dmu * a0
    else dmu * a1
  tgt * c.Sw + add

/-- Pure-integer checker for a `deg_t = 0` corrected startup certificate (`V_pot` / `W_pot`). -/
def checkCorrectedCert (c : CorrectedCertData) : Bool :=
  let dim := 2 * c.n + 1
  let nv := 2 * c.n
  let sBase := 4 * c.rhoN * c.loD * c.loD
  let rhsFac := sBase * c.Sw
  decide (2 ≤ c.n) &&
  decide (0 < c.loD) &&
  decide (0 < c.dlN) &&
  decide (0 < c.rhoN) &&
  decide (0 < c.rhoD) &&
  decide (0 < c.Sw) &&
  decide (0 < c.SM) &&
  allBelow c.rows.size (fun rIdx =>
    let rw := c.rows.getD rIdx ⟨true, 0, 0, 0, 0⟩
    decide (rw.idxI ≤ c.n ∧ rw.idxJ ≤ c.n ∧ 0 ≤ rw.mu0 ∧ 0 ≤ rw.mu1)) &&
  bareissPsdCheck (2 * dim) c.M0 &&
  bareissPsdCheck dim c.Ms &&
  allBelow nv (fun j =>
    decide (corrFBalEntry c 0 j = 0) && decide (corrFBalEntry c 1 j = 0)) &&
  allPairs dim (fun r col =>
    decide (c.SM * corrQEntry c 0 r col = rhsFac * matGet (2 * dim) c.M0 r col) &&
    decide (c.SM * corrQEntry c 1 r col = rhsFac *
      (matGet (2 * dim) c.M0 r (dim + col) + matGet (2 * dim) c.M0 (dim + r) col + matGet dim c.Ms r col)) &&
    decide (c.SM * corrQEntry c 2 r col = rhsFac *
      (matGet (2 * dim) c.M0 (dim + r) (dim + col) - matGet dim c.Ms r col)))

/-- Pure-kernel soundness of `checkCorrectedCert` for any `ka : ℕ`. -/
theorem correctedCert_sound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : CorrectedCertData) (hc : checkCorrectedCert c = true)
    (C : CanonicalDrs H)
    (hr : C.r = (c.rhoN : ℝ) / (c.rhoD : ℝ))
    (hlo : (c.loN : ℝ) / (c.loD : ℝ) ≤ C.lam)
    (hhi : C.lam ≤ ((c.loN + c.dlN : ℤ) : ℝ) / (c.loD : ℝ)) :
    ‖C.w (c.n - 1)‖ ^ 2
      + 2 * (((c.n - 1 : ℕ) : ℝ) * C.lam) * (C.f (C.x (c.n - 1)) + C.g (C.y (c.n - 1)))
      + (((c.n - 1 : ℕ) : ℝ) * C.lam) * (((c.n - 1 : ℕ) : ℝ) * C.lam + 2) * ‖C.d (c.n - 1)‖ ^ 2
      - ((c.ka : ℝ) * C.lam / C.r) * ‖C.a (c.n - 1)‖ ^ 2
      ≤ ‖C.w 0‖ ^ 2 := by
  unfold checkCorrectedCert at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn2, hloD⟩, hdlN⟩, hrhoN⟩, hrhoD⟩, hSw⟩, hSM⟩, hrowsOk⟩, hM0Psd⟩, hMsPsd⟩, hfBal⟩, hQOk⟩
  rw [allBelow_iff] at hrowsOk hfBal
  rw [allPairs_iff] at hQOk
  have hloD_pos : (0 : ℝ) < (c.loD : ℝ) := by exact_mod_cast hloD
  have hdlN_pos : (0 : ℝ) < (c.dlN : ℝ) := by exact_mod_cast hdlN
  have hrhoN_pos : (0 : ℝ) < (c.rhoN : ℝ) := by exact_mod_cast hrhoN
  have hrhoD_pos : (0 : ℝ) < (c.rhoD : ℝ) := by exact_mod_cast hrhoD
  have hSw_pos : (0 : ℝ) < (c.Sw : ℝ) := by exact_mod_cast hSw
  have hSM_pos : (0 : ℝ) < (c.SM : ℝ) := by exact_mod_cast hSM
  set s : ℝ := (C.lam * (c.loD : ℝ) - (c.loN : ℝ)) / (c.dlN : ℝ)
  have hs0 : 0 ≤ s := by
    have h1 : (c.loN : ℝ) ≤ C.lam * (c.loD : ℝ) := (div_le_iff₀ hloD_pos).mp hlo
    dsimp only [s]; exact div_nonneg (sub_nonneg.mpr h1) (le_of_lt hdlN_pos)
  have hs1 : s ≤ 1 := by
    have h1 : C.lam * (c.loD : ℝ) ≤ ((c.loN + c.dlN : ℤ) : ℝ) := (le_div_iff₀ hloD_pos).mp hhi
    push_cast at h1
    dsimp only [s]; rw [div_le_one hdlN_pos]; linarith
  have hlam : C.lam = ((c.loN : ℝ) + s * (c.dlN : ℝ)) / (c.loD : ℝ) := by
    dsimp only [s]; field_simp [ne_of_gt hdlN_pos, ne_of_gt hloD_pos]; ring
  let dim := 2 * c.n + 1
  let nv := 2 * c.n
  let m := c.n - 1
  let u := trajU C c.n dim
  let fv := trajFV C c.n nv
  let sBase : ℝ := ((4 * c.rhoN * c.loD * c.loD : ℤ) : ℝ)
  have hsBase_pos : 0 < sBase := by dsimp only [sBase]; push_cast; positivity
  -- 1. Positivstellensatz `deg_t = 0` gives `0 ≤ gramQuad Q0 u + s * gramQuad Q1 u + s^2 * gramQuad Q2 u`
  let Q0 (r col : Fin dim) : ℝ := (corrQEntry c 0 r.val col.val : ℝ)
  let Q1 (r col : Fin dim) : ℝ := (corrQEntry c 1 r.val col.val : ℝ)
  let Q2 (r col : Fin dim) : ℝ := (corrQEntry c 2 r.val col.val : ℝ)
  let scaleM : ℝ := (sBase * (c.Sw : ℝ)) / (c.SM : ℝ)
  have hscaleM_pos : 0 < scaleM := div_pos (mul_pos hsBase_pos hSw_pos) hSM_pos
  have hQ_nn : 0 ≤ gramQuad Q0 u + s * gramQuad Q1 u + s ^ 2 * gramQuad Q2 u := by
    refine gramQuad_pstell_deg0_nonneg Q0 Q1 Q2
      (fun r col : Fin dim => scaleM * (matGet dim c.Ms r.val col.val : ℝ))
      (fun r col : Fin (2 * dim) => scaleM * (matGet (2 * dim) c.M0 r.val col.val : ℝ))
      ?_ ?_ ?_ ?_ ?_ hs0 hs1 u
    · intro v
      have h1 := gramQuad_nonneg_of_bareissPsdCheck hM0Psd v
      have h2 : gramQuad (fun r col : Fin (2 * dim) => scaleM * (matGet (2 * dim) c.M0 r.val col.val : ℝ)) v
          = scaleM * gramQuad (fun r col : Fin (2 * dim) => (matGet (2 * dim) c.M0 r.val col.val : ℝ)) v := by
        unfold gramQuad gramQuadF; simp_rw [Finset.mul_sum, mul_assoc]
      rw [h2]; exact mul_nonneg (le_of_lt hscaleM_pos) h1
    · intro v
      have h1 := gramQuad_nonneg_of_bareissPsdCheck hMsPsd v
      have h2 : gramQuad (fun r col : Fin dim => scaleM * (matGet dim c.Ms r.val col.val : ℝ)) v
          = scaleM * gramQuad (fun r col : Fin dim => (matGet dim c.Ms r.val col.val : ℝ)) v := by
        unfold gramQuad gramQuadF; simp_rw [Finset.mul_sum, mul_assoc]
      rw [h2]; exact mul_nonneg (le_of_lt hscaleM_pos) h1
    · intro r col
      have hq := hQOk r col
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      have heq : (c.SM : ℝ) * (corrQEntry c 0 r.val col.val : ℝ)
          = sBase * (c.Sw : ℝ) * (matGet (2 * dim) c.M0 r.val col.val : ℝ) := by
        dsimp only [sBase]; exact_mod_cast hq.1.1
      dsimp only [Q0, scaleM]
      have hSM_ne : (c.SM : ℝ) ≠ 0 := ne_of_gt hSM_pos
      field_simp [hSM_ne]; linarith
    · intro r col
      have hq := hQOk r col
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      have heq : (c.SM : ℝ) * (corrQEntry c 1 r.val col.val : ℝ)
          = sBase * (c.Sw : ℝ) *
            ((matGet (2 * dim) c.M0 r.val (dim + col.val) : ℝ)
              + (matGet (2 * dim) c.M0 (dim + r.val) col.val : ℝ)
              + (matGet dim c.Ms r.val col.val : ℝ)) := by
        dsimp only [sBase]; exact_mod_cast hq.1.2
      dsimp only [Q1, scaleM]
      have hSM_ne : (c.SM : ℝ) ≠ 0 := ne_of_gt hSM_pos
      field_simp [hSM_ne]; linarith
    · intro r col
      have hq := hQOk r col
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      have heq : (c.SM : ℝ) * (corrQEntry c 2 r.val col.val : ℝ)
          = sBase * (c.Sw : ℝ) *
            ((matGet (2 * dim) c.M0 (dim + r.val) (dim + col.val) : ℝ)
              - (matGet dim c.Ms r.val col.val : ℝ)) := by
        dsimp only [sBase]; exact_mod_cast hq.2
      dsimp only [Q2, scaleM]
      have hSM_ne : (c.SM : ℝ) ≠ 0 := ne_of_gt hSM_pos
      field_simp [hSM_ne]; linarith
  -- 2. Weighted interpolation slacks are nonnegative
  let rowSlack (rIdx : Fin c.rows.size) : ℝ :=
    let rw := c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩
    sBase * (∑ j : Fin nv, (rowFvDiff c.n rw.isF rw.idxI rw.idxJ j.val : ℝ) * fv j)
      - (c.loD : ℝ) * gramQuad (fun r col : Fin dim => (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD rw.isF rw.idxI rw.idxJ r.val col.val : ℝ)) u
      - s * ((c.loD : ℝ) * gramQuad (fun r col : Fin dim => (rowMat1 c.n c.dlN c.rhoN rw.isF rw.idxI rw.idxJ r.val col.val : ℝ)) u)
  let rowW (rIdx : Fin c.rows.size) : ℝ :=
    let rw := c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩
    (1 - s) * (rw.mu0 : ℝ) + s * (rw.mu1 : ℝ)
  have hslacks_nn : 0 ≤ ∑ rIdx : Fin c.rows.size, rowW rIdx * rowSlack rIdx := by
    refine Finset.sum_nonneg fun rIdx _ => ?_
    have hri := hrowsOk rIdx.val rIdx.isLt
    simp only [decide_eq_true_eq] at hri
    rcases hri with ⟨hi_le, hj_le, hmu0, hmu1⟩
    have hw_nn : 0 ≤ rowW rIdx := by
      dsimp only [rowW]
      have h0 : (0 : ℝ) ≤ ((c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).mu0 : ℝ) := by exact_mod_cast hmu0
      have h1 : (0 : ℝ) ≤ ((c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).mu1 : ℝ) := by exact_mod_cast hmu1
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs1) h0) (mul_nonneg hs0 h1)
    have hvi : validPt c.n dim nv (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
        (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI := by
      unfold validPt; split_ifs <;> [exact Or.inl hi_le; exact hi_le]
    have hvj : validPt c.n dim nv (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
        (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ := by
      unfold validPt; split_ifs <;> [exact Or.inl hj_le; exact hj_le]
    have hbase := interp_row_nonneg C (by omega) (by omega) hloD hrhoN hrhoD hr hlam hvi hvj
    have hsl : 0 ≤ rowSlack rIdx := by
      have hmul := mul_nonneg (le_of_lt hloD_pos) hbase
      have heq : rowSlack rIdx = (c.loD : ℝ) *
          (((4 * c.rhoN * c.loD : ℤ) : ℝ) * (∑ j : Fin nv, (rowFvDiff c.n
              (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
              (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
              (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ j.val : ℝ) * fv j)
            - gramQuad (fun r col : Fin dim => (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)) u
            - s * gramQuad (fun r col : Fin dim => (rowMat1 c.n c.dlN c.rhoN
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)) u) := by
        dsimp only [rowSlack, sBase]; push_cast; ring
      rw [heq]; exact hmul
    exact mul_nonneg hw_nn hsl
  -- 3. Vector norm identities for `C.w m`, `C.d m`, `C.a m`, `C.w 0`
  have hw0_gram : gramQuad (fun r col : Fin dim => if r.val = 0 ∧ col.val = 0 then (1 : ℝ) else 0) u = ‖C.w 0‖ ^ 2 := by
    let z0 : Fin dim := ⟨0, by omega⟩
    unfold gramQuad gramQuadF
    rw [Finset.sum_eq_single z0]
    · rw [Finset.sum_eq_single z0]
      · simp [z0, u, trajU]
      · intro col _ hcol; simp [show col.val ≠ 0 from fun h => hcol (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr0; simp [show r.val ≠ 0 from fun h => hr0 (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hwm_gram : ((2 * c.loD : ℤ) : ℝ) ^ 2 * ‖C.w m‖ ^ 2
      = gramQuad (fun r col : Fin dim =>
          ((wCoord0 c.n c.loN c.loD m r.val : ℝ) + s * (wCoord1 c.n c.dlN m r.val : ℝ))
          * ((wCoord0 c.n c.loN c.loD m col.val : ℝ) + s * (wCoord1 c.n c.dlN m col.val : ℝ))) u := by
    rw [gramQuad_rank1, ← traj_w_eq C (by omega) hloD hlam (by omega : m ≤ c.n),
        norm_smul, Real.norm_of_nonneg (by push_cast; positivity), mul_pow]
  have hdm_gram : 4 * ‖C.d m‖ ^ 2
      = gramQuad (fun r col : Fin dim =>
          (if r.val = 1 + m ∨ r.val = 1 + c.n + m then (1 : ℝ) else 0)
          * (if col.val = 1 + m ∨ col.val = 1 + c.n + m then (1 : ℝ) else 0)) u := by
    rw [gramQuad_rank1]
    let k1 : Fin dim := ⟨1 + m, by omega⟩
    let k2 : Fin dim := ⟨1 + c.n + m, by omega⟩
    have hne : k1 ≠ k2 := by intro h; have := congrArg Fin.val h; simp [k1, k2] at this; omega
    have hsum : (∑ r : Fin dim, (if r.val = 1 + m ∨ r.val = 1 + c.n + m then (1 : ℝ) else 0) • u r)
        = (2 : ℝ) • C.d m := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k1),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k2⟩)]
      have hrest : ∑ r ∈ (Finset.univ.erase k1).erase k2,
          (if r.val = 1 + m ∨ r.val = 1 + c.n + m then (1 : ℝ) else 0) • u r = 0 := by
        refine Finset.sum_eq_zero fun r hr' => ?_
        simp only [Finset.mem_erase] at hr'
        have h1 : r.val ≠ 1 + m := fun h => hr'.2.1 (Fin.ext h)
        have h2 : r.val ≠ 1 + c.n + m := fun h => hr'.1 (Fin.ext h)
        simp [h1, h2]
      rw [hrest, add_zero]
      have hu1 : u k1 = (2 : ℝ) • C.a m := by simp [u, trajU, k1, m, show 1 + (c.n - 1) < 1 + c.n by omega]
      have hu2 : u k2 = (2 : ℝ) • C.ξ m := by
        have h2 : ¬ (1 + c.n + m < 1 + c.n) := by omega
        have h3 : 1 + c.n + m < 1 + 2 * c.n := by omega
        have h4 : 1 + c.n + m - 1 - c.n = m := by omega
        simp [u, trajU, k2, h2, h3, h4]
      simp only [k1, k2, true_or, or_true, ↓reduceIte, one_smul, hu1, hu2, C.d_eq_a_add_xi m, smul_add]
    rw [hsum, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow]; ring
  have ham_gram : 4 * ‖C.a m‖ ^ 2
      = gramQuad (fun r col : Fin dim => if r.val = 1 + m ∧ col.val = 1 + m then (1 : ℝ) else 0) u := by
    let k1 : Fin dim := ⟨1 + m, by omega⟩
    unfold gramQuad gramQuadF
    rw [Finset.sum_eq_single k1]
    · rw [Finset.sum_eq_single k1]
      · have hu1 : u k1 = (2 : ℝ) • C.a m := by simp [u, trajU, k1, m, show 1 + (c.n - 1) < 1 + c.n by omega]
        simp only [k1, and_self, ↓reduceIte, one_mul, hu1, real_inner_self_eq_norm_sq,
            norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow]; ring
      · intro col _ hcol; simp [show col.val ≠ 1 + m from fun h => hcol (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr1; simp [show r.val ≠ 1 + m from fun h => hr1 (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- 4. Function-value balance identity
  have hf_zero : ∑ j : Fin nv, ((corrFBalEntry c 0 j.val : ℝ) + s * (corrFBalEntry c 1 j.val : ℝ)) * fv j = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hfj := hfBal j.val j.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfj
    rw [hfj.1, hfj.2]; simp
  have hf_expand : (∑ j : Fin nv, ((corrFBalEntry c 0 j.val : ℝ) + s * (corrFBalEntry c 1 j.val : ℝ)) * fv j)
      = (sBase * (c.Sw : ℝ)) * (-(2 * ((m : ℝ) * C.lam) * (C.f (C.x m) + C.g (C.y m))))
        - ∑ rIdx : Fin c.rows.size, rowW rIdx *
            (sBase * (∑ j : Fin nv, (rowFvDiff c.n
              (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
              (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
              (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ j.val : ℝ) * fv j)) := by
    have hterm : ∀ j : Fin nv,
        ((corrFBalEntry c 0 j.val : ℝ) + s * (corrFBalEntry c 1 j.val : ℝ)) * fv j
          = (if j.val = m ∨ j.val = c.n + m then
              (-4 * (c.rhoN : ℝ) * (c.loD : ℝ) * (m : ℝ) * ((c.loN : ℝ) + s * (c.dlN : ℝ)) * (c.Sw : ℝ)) * fv j else 0)
            - ∑ rIdx : Fin c.rows.size,
                rowW rIdx * (sBase * (rowFvDiff c.n
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ j.val : ℝ) * fv j) := by
      intro j
      unfold corrFBalEntry
      dsimp only
      simp only [↓reduceIte, one_ne_zero]
      simp_rw [Int.cast_sub, sumUpTo_cast_eq_finset_sum]
      have hsub : (∑ rIdx : Fin c.rows.size,
            ((((c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).mu0 * (4 * c.rhoN * c.loD * c.loD) *
                rowFvDiff c.n (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ j.val : ℤ) : ℝ)
            + s * ((((c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).mu1 - (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).mu0)
                * (4 * c.rhoN * c.loD * c.loD) *
                rowFvDiff c.n (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ j.val : ℤ) : ℝ))) * fv j
          = ∑ rIdx : Fin c.rows.size,
              rowW rIdx * (sBase * (rowFvDiff c.n
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ j.val : ℝ) * fv j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun rIdx _ => by dsimp only [rowW, sBase]; push_cast; ring
      dsimp only [m]
      by_cases hj : j.val = c.n - 1 ∨ j.val = c.n + (c.n - 1)
      · simp only [hj, ↓reduceIte]
        rw [← hsub, Finset.sum_add_distrib, ← Finset.mul_sum]
        push_cast; ring
      · simp only [hj, ↓reduceIte, zero_sub]
        rw [← hsub, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    congr 1
    · let j1 : Fin nv := ⟨m, by omega⟩
      let j2 : Fin nv := ⟨c.n + m, by omega⟩
      have hne : j1 ≠ j2 := by intro h; have := congrArg Fin.val h; simp [j1, j2] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j1),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j2⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase j1).erase j2,
          (if j.val = m ∨ j.val = c.n + m then
            (-4 * (c.rhoN : ℝ) * (c.loD : ℝ) * (m : ℝ) * ((c.loN : ℝ) + s * (c.dlN : ℝ)) * (c.Sw : ℝ)) * fv j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_erase] at hj
        have h1 : j.val ≠ m := fun h => hj.2.1 (Fin.ext h)
        have h2 : j.val ≠ c.n + m := fun h => hj.1 (Fin.ext h)
        simp [h1, h2]
      rw [hrest, add_zero]
      have hfv1 : fv j1 = 2 * C.f (C.x m) := by simp [fv, trajFV, j1, show m < c.n by omega]
      have hfv2 : fv j2 = 2 * C.g (C.y m) := by
        have h1 : ¬ (c.n + m < c.n) := by omega
        have h2 : c.n + m < 2 * c.n := by omega
        have h3 : c.n + m - c.n = m := by omega
        simp [fv, trajFV, j2, h1, h2, h3]
      simp only [j1, j2, true_or, or_true, ↓reduceIte, hfv1, hfv2]
      rw [hlam]; dsimp only [sBase]; push_cast
      field_simp [ne_of_gt hloD_pos]; ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun rIdx _ => by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
  -- 5. Quadratic matrix identity for `Q0 + s Q1 + s^2 Q2`
  have hQ_expand : gramQuad Q0 u + s * gramQuad Q1 u + s ^ 2 * gramQuad Q2 u
      = (sBase * (c.Sw : ℝ)) *
          (‖C.w 0‖ ^ 2 - ‖C.w m‖ ^ 2
            - ((m : ℝ) * C.lam) * ((m : ℝ) * C.lam + 2) * ‖C.d m‖ ^ 2
            + ((c.ka : ℝ) * C.lam / C.r) * ‖C.a m‖ ^ 2)
        + ∑ rIdx : Fin c.rows.size, rowW rIdx *
            ((c.loD : ℝ) * gramQuad (fun r col : Fin dim => (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)) u
              + s * ((c.loD : ℝ) * gramQuad (fun r col : Fin dim => (rowMat1 c.n c.dlN c.rhoN
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)) u)) := by
    have hentry : ∀ r col : Fin dim,
        Q0 r col + s * Q1 r col + s ^ 2 * Q2 r col
          = (sBase * (c.Sw : ℝ)) * (if r.val = 0 ∧ col.val = 0 then (1 : ℝ) else 0)
            - (c.rhoN : ℝ) * (c.Sw : ℝ) *
                (((wCoord0 c.n c.loN c.loD m r.val : ℝ) + s * (wCoord1 c.n c.dlN m r.val : ℝ))
                  * ((wCoord0 c.n c.loN c.loD m col.val : ℝ) + s * (wCoord1 c.n c.dlN m col.val : ℝ)))
            - (c.rhoN : ℝ) * (c.Sw : ℝ) *
                (((m : ℝ) * ((c.loN : ℝ) + s * (c.dlN : ℝ))) * ((m : ℝ) * ((c.loN : ℝ) + s * (c.dlN : ℝ)) + 2 * (c.loD : ℝ))) *
                ((if r.val = 1 + m ∨ r.val = 1 + c.n + m then (1 : ℝ) else 0)
                  * (if col.val = 1 + m ∨ col.val = 1 + c.n + m then (1 : ℝ) else 0))
            + ((c.ka : ℝ) * ((c.loN : ℝ) + s * (c.dlN : ℝ)) * (c.rhoD : ℝ) * (c.loD : ℝ) * (c.Sw : ℝ)) *
                (if r.val = 1 + m ∧ col.val = 1 + m then (1 : ℝ) else 0)
            + ∑ rIdx : Fin c.rows.size, rowW rIdx *
                ((c.loD : ℝ) * (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)
                  + s * ((c.loD : ℝ) * (rowMat1 c.n c.dlN c.rhoN
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ))) := by
      intro r col
      dsimp only [Q0, Q1, Q2]
      unfold corrQEntry
      dsimp only
      simp only [↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      simp_rw [Int.cast_add, Int.cast_mul, sumUpTo_cast_eq_finset_sum]
      have hrows_eq : (∑ k : Fin c.rows.size,
            (((c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).mu0 *
              (c.loD * rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).isF (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val) : ℤ) : ℝ))
          + s * (∑ k : Fin c.rows.size,
            (((c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).mu0 *
                (c.loD * rowMat1 c.n c.dlN c.rhoN
                  (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).isF (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).idxI
                  (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val)
              + ((c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).mu1 - (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).mu0) *
                (c.loD * rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                  (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).isF (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).idxI
                  (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val) : ℤ) : ℝ))
          + s ^ 2 * (∑ k : Fin c.rows.size,
            ((((c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).mu1 - (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).mu0) *
              (c.loD * rowMat1 c.n c.dlN c.rhoN
                (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).isF (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val) : ℤ) : ℝ))
          = ∑ rIdx : Fin c.rows.size, rowW rIdx *
              ((c.loD : ℝ) * (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)
                + s * ((c.loD : ℝ) * (rowMat1 c.n c.dlN c.rhoN
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ))) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun rIdx _ => by dsimp only [rowW]; push_cast; ring
      have hite : ∀ (P : Prop) [Decidable P] (a : ℤ),
          ((if P then a else 0 : ℤ) : ℝ) = (a : ℝ) * (if P then (1 : ℝ) else 0) := fun P _ a => by
        split_ifs <;> simp
      have htgt_eq :
          ((((if r.val = 0 ∧ col.val = 0 then 4 * c.rhoN * c.loD * c.loD else 0)
              - c.rhoN * wCoord0 c.n c.loN c.loD m r.val * wCoord0 c.n c.loN c.loD m col.val
              - c.rhoN * ((m : ℤ) * c.loN * ((m : ℤ) * c.loN + 2 * c.loD)) *
                (if r.val = 1 + m ∨ r.val = 1 + c.n + m then (1 : ℤ) else 0) *
                (if col.val = 1 + m ∨ col.val = 1 + c.n + m then (1 : ℤ) else 0)
              + (if r.val = 1 + m ∧ col.val = 1 + m then (c.ka : ℤ) * c.loN * c.rhoD * c.loD else 0) : ℤ) : ℝ) * (c.Sw : ℝ))
          + s * ((((-c.rhoN * (wCoord0 c.n c.loN c.loD m r.val * wCoord1 c.n c.dlN m col.val
                + wCoord1 c.n c.dlN m r.val * wCoord0 c.n c.loN c.loD m col.val)
              - c.rhoN * (2 * (m : ℤ) * c.dlN * ((m : ℤ) * c.loN + c.loD)) *
                (if r.val = 1 + m ∨ r.val = 1 + c.n + m then (1 : ℤ) else 0) *
                (if col.val = 1 + m ∨ col.val = 1 + c.n + m then (1 : ℤ) else 0)
              + (if r.val = 1 + m ∧ col.val = 1 + m then (c.ka : ℤ) * c.dlN * c.rhoD * c.loD else 0) : ℤ) : ℝ) * (c.Sw : ℝ)))
          + s ^ 2 * ((((-c.rhoN * wCoord1 c.n c.dlN m r.val * wCoord1 c.n c.dlN m col.val
              - c.rhoN * ((m : ℤ) * (m : ℤ) * c.dlN * c.dlN) *
                (if r.val = 1 + m ∨ r.val = 1 + c.n + m then (1 : ℤ) else 0) *
                (if col.val = 1 + m ∨ col.val = 1 + c.n + m then (1 : ℤ) else 0) : ℤ) : ℝ) * (c.Sw : ℝ)))
          = (sBase * (c.Sw : ℝ)) * (if r.val = 0 ∧ col.val = 0 then (1 : ℝ) else 0)
            - (c.rhoN : ℝ) * (c.Sw : ℝ) *
                (((wCoord0 c.n c.loN c.loD m r.val : ℝ) + s * (wCoord1 c.n c.dlN m r.val : ℝ))
                  * ((wCoord0 c.n c.loN c.loD m col.val : ℝ) + s * (wCoord1 c.n c.dlN m col.val : ℝ)))
            - (c.rhoN : ℝ) * (c.Sw : ℝ) *
                (((m : ℝ) * ((c.loN : ℝ) + s * (c.dlN : ℝ))) * ((m : ℝ) * ((c.loN : ℝ) + s * (c.dlN : ℝ)) + 2 * (c.loD : ℝ))) *
                ((if r.val = 1 + m ∨ r.val = 1 + c.n + m then (1 : ℝ) else 0)
                  * (if col.val = 1 + m ∨ col.val = 1 + c.n + m then (1 : ℝ) else 0))
            + ((c.ka : ℝ) * ((c.loN : ℝ) + s * (c.dlN : ℝ)) * (c.rhoD : ℝ) * (c.loD : ℝ) * (c.Sw : ℝ)) *
                (if r.val = 1 + m ∧ col.val = 1 + m then (1 : ℝ) else 0) := by
        dsimp only [sBase]
        simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, hite]
        push_cast
        ring
      linarith [hrows_eq, htgt_eq]
    have hsum_Q : gramQuad Q0 u + s * gramQuad Q1 u + s ^ 2 * gramQuad Q2 u
        = gramQuad (fun r col : Fin dim => Q0 r col + s * Q1 r col + s ^ 2 * Q2 r col) u := by
      unfold gramQuad gramQuadF
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun col _ => by ring
    rw [hsum_Q]
    unfold gramQuad gramQuadF
    have pull_const : ∀ (K : ℝ) (F : Fin dim → Fin dim → ℝ),
        (∑ r : Fin dim, ∑ col : Fin dim, K * F r col * inner ℝ (u r) (u col))
          = K * (∑ r : Fin dim, ∑ col : Fin dim, F r col * inner ℝ (u r) (u col)) := by
      intro K F
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun col _ => by ring
    simp_rw [hentry, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, pull_const]
    have h1 : (∑ r : Fin dim, ∑ col : Fin dim, (if r.val = 0 ∧ col.val = 0 then (1 : ℝ) else 0) * inner ℝ (u r) (u col))
        = ‖C.w 0‖ ^ 2 := hw0_gram
    have h2 : (∑ r : Fin dim, ∑ col : Fin dim,
          ((wCoord0 c.n c.loN c.loD m r.val : ℝ) + s * (wCoord1 c.n c.dlN m r.val : ℝ))
          * ((wCoord0 c.n c.loN c.loD m col.val : ℝ) + s * (wCoord1 c.n c.dlN m col.val : ℝ))
          * inner ℝ (u r) (u col))
        = ((2 * c.loD : ℤ) : ℝ) ^ 2 * ‖C.w m‖ ^ 2 := hwm_gram.symm
    have h3 : (∑ r : Fin dim, ∑ col : Fin dim,
          ((if r.val = 1 + m ∨ r.val = 1 + c.n + m then (1 : ℝ) else 0)
            * (if col.val = 1 + m ∨ col.val = 1 + c.n + m then (1 : ℝ) else 0)) * inner ℝ (u r) (u col))
        = 4 * ‖C.d m‖ ^ 2 := hdm_gram.symm
    have h4 : (∑ r : Fin dim, ∑ col : Fin dim,
          (if r.val = 1 + m ∧ col.val = 1 + m then (1 : ℝ) else 0) * inner ℝ (u r) (u col))
        = 4 * ‖C.a m‖ ^ 2 := ham_gram.symm
    have h5 : (∑ r : Fin dim, ∑ col : Fin dim,
          (∑ rIdx : Fin c.rows.size, rowW rIdx *
            ((c.loD : ℝ) * (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)
              + s * ((c.loD : ℝ) * (rowMat1 c.n c.dlN c.rhoN
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)))) * inner ℝ (u r) (u col))
        = ∑ rIdx : Fin c.rows.size, rowW rIdx *
            ((c.loD : ℝ) * (∑ r : Fin dim, ∑ col : Fin dim, (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ) * inner ℝ (u r) (u col))
              + s * ((c.loD : ℝ) * (∑ r : Fin dim, ∑ col : Fin dim, (rowMat1 c.n c.dlN c.rhoN
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ) * inner ℝ (u r) (u col)))) := by
      simp_rw [Finset.sum_mul]
      calc ∑ r : Fin dim, ∑ col : Fin dim, ∑ rIdx : Fin c.rows.size,
              rowW rIdx *
                ((c.loD : ℝ) * (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)
                  + s * ((c.loD : ℝ) * (rowMat1 c.n c.dlN c.rhoN
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ))) * inner ℝ (u r) (u col)
          = ∑ r : Fin dim, ∑ rIdx : Fin c.rows.size, ∑ col : Fin dim,
              rowW rIdx *
                ((c.loD : ℝ) * (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)
                  + s * ((c.loD : ℝ) * (rowMat1 c.n c.dlN c.rhoN
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ))) * inner ℝ (u r) (u col) :=
            Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ = ∑ rIdx : Fin c.rows.size, ∑ r : Fin dim, ∑ col : Fin dim,
              rowW rIdx *
                ((c.loD : ℝ) * (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)
                  + s * ((c.loD : ℝ) * (rowMat1 c.n c.dlN c.rhoN
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ))) * inner ℝ (u r) (u col) :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun rIdx _ => ?_
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun col _ => by ring
    have h2_exp : (∑ r : Fin dim, ∑ col : Fin dim,
          ((wCoord0 c.n c.loN c.loD m r.val : ℝ) *
              ((wCoord0 c.n c.loN c.loD m col.val : ℝ) + s * (wCoord1 c.n c.dlN m col.val : ℝ))
            + s * (wCoord1 c.n c.dlN m r.val : ℝ) *
              ((wCoord0 c.n c.loN c.loD m col.val : ℝ) + s * (wCoord1 c.n c.dlN m col.val : ℝ)))
          * inner ℝ (u r) (u col))
        = ((2 * c.loD : ℤ) : ℝ) ^ 2 * ‖C.w m‖ ^ 2 := by
      rw [← h2]; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun col _ => by ring
    rw [h1, h2_exp, h3, h4, h5]
    rw [hlam, hr]; dsimp only [sBase]; push_cast
    field_simp [ne_of_gt hloD_pos, ne_of_gt hrhoN_pos, ne_of_gt hrhoD_pos]
    ring
  -- 6. Combine `hf_zero`, `hf_expand`, `hQ_expand`
  have hsum_slacks : (∑ rIdx : Fin c.rows.size, rowW rIdx * rowSlack rIdx)
      = (∑ rIdx : Fin c.rows.size, rowW rIdx *
          (sBase * (∑ j : Fin nv, (rowFvDiff c.n
            (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
            (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
            (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ j.val : ℝ) * fv j)))
        - ∑ rIdx : Fin c.rows.size, rowW rIdx *
            ((c.loD : ℝ) * gramQuad (fun r col : Fin dim => (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)) u
              + s * ((c.loD : ℝ) * gramQuad (fun r col : Fin dim => (rowMat1 c.n c.dlN c.rhoN
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)) u)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun rIdx _ => by dsimp only [rowSlack]; ring
  have htotal : (sBase * (c.Sw : ℝ)) *
      (‖C.w 0‖ ^ 2
        - (‖C.w m‖ ^ 2
          + 2 * ((m : ℝ) * C.lam) * (C.f (C.x m) + C.g (C.y m))
          + ((m : ℝ) * C.lam) * ((m : ℝ) * C.lam + 2) * ‖C.d m‖ ^ 2
          - ((c.ka : ℝ) * C.lam / C.r) * ‖C.a m‖ ^ 2))
      = (∑ rIdx : Fin c.rows.size, rowW rIdx * rowSlack rIdx)
        + (gramQuad Q0 u + s * gramQuad Q1 u + s ^ 2 * gramQuad Q2 u) := by
    linarith [hf_zero, hf_expand, hQ_expand, hsum_slacks]
  have hprod_nn : 0 ≤ (sBase * (c.Sw : ℝ)) *
      (‖C.w 0‖ ^ 2
        - (‖C.w m‖ ^ 2
          + 2 * ((m : ℝ) * C.lam) * (C.f (C.x m) + C.g (C.y m))
          + ((m : ℝ) * C.lam) * ((m : ℝ) * C.lam + 2) * ‖C.d m‖ ^ 2
          - ((c.ka : ℝ) * C.lam / C.r) * ‖C.a m‖ ^ 2)) := by
    rw [htotal]; exact add_nonneg hslacks_nn hQ_nn
  have hrem_nn := nonneg_of_mul_nonneg_right hprod_nn (mul_pos hsBase_pos hSw_pos)
  linarith

/-- Specialization to shifted potential startup `W_pot C (c.n - 1) ≤ ‖C.w 0‖^2`. -/
theorem correctedCert_sound_W {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : CorrectedCertData) (hc : checkCorrectedCert c = true) (hka : c.ka = c.n - 2)
    (C : CanonicalDrs H)
    (hr : C.r = (c.rhoN : ℝ) / (c.rhoD : ℝ))
    (hlo : (c.loN : ℝ) / (c.loD : ℝ) ≤ C.lam)
    (hhi : C.lam ≤ ((c.loN + c.dlN : ℤ) : ℝ) / (c.loD : ℝ)) :
    W_pot C (c.n - 1) ≤ ‖C.w 0‖ ^ 2 := by
  have hn2 : 2 ≤ c.n := by
    unfold checkCorrectedCert at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1.1.1.1.1.1.1.1.1.1
  have h := correctedCert_sound c hc C hr hlo hhi
  unfold W_pot E_pot
  have hxa : C.x (c.n - 1) + C.a (c.n - 1) = C.w (c.n - 1) := by rw [C.hx_def (c.n - 1)]; abel
  have hka_cast : (c.ka : ℝ) = ((c.n - 1 : ℕ) : ℝ) - 1 := by
    rw [hka]
    have h1 : c.n - 2 + 1 = c.n - 1 := by omega
    have h2 : ((c.n - 2 : ℕ) : ℝ) + 1 = ((c.n - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  rw [hxa, ← hka_cast]
  exact h

/-- Specialization to scaled potential startup `V_pot C (c.n - 1) ≤ ‖C.w 0‖^2`. -/
theorem correctedCert_sound_V {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : CorrectedCertData) (hc : checkCorrectedCert c = true) (hka : c.ka = c.n - 1)
    (C : CanonicalDrs H)
    (hr : C.r = (c.rhoN : ℝ) / (c.rhoD : ℝ))
    (hlo : (c.loN : ℝ) / (c.loD : ℝ) ≤ C.lam)
    (hhi : C.lam ≤ ((c.loN + c.dlN : ℤ) : ℝ) / (c.loD : ℝ)) :
    V_pot C (c.n - 1) ≤ ‖C.w 0‖ ^ 2 := by
  have h := correctedCert_sound c hc C hr hlo hhi
  unfold V_pot E_pot
  have hxa : C.x (c.n - 1) + C.a (c.n - 1) = C.w (c.n - 1) := by rw [C.hx_def (c.n - 1)]; abel
  have hkaR : (c.ka : ℝ) = ((c.n - 1 : ℕ) : ℝ) := by exact_mod_cast hka
  rw [hkaR] at h
  rw [hxa]
  exact h

end CorrectedStartupEngine

end DrsConjecture
