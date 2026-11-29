import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped RealInnerProductSpace

namespace DrsConjecture

section GramKernel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Dimension-free Hilbert-space Gram quadratic form over any finite index type `ι`. -/
def gramQuadF {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) (u : ι → H) : ℝ :=
  ∑ i : ι, ∑ j : ι, M i j * inner ℝ (u i) (u j)

/-- Sum of `D k * ‖∑ i, L i k • u (σ i)‖^2` equals `gramQuadF M u` whenever
`M (σ i) (σ j) = ∑ k, L i k * D k * L j k` (dimension-free Corollary 1.2). -/
theorem gramQuadF_eq_ldlt_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ι → ℝ) (σ : Equiv.Perm ι) (L : ι → ι → ℝ) (D : ι → ℝ)
    (hfac : ∀ i j : ι, M (σ i) (σ j) = ∑ k : ι, L i k * D k * L j k)
    (u : ι → H) :
    gramQuadF M u = ∑ k : ι, D k * ‖∑ i : ι, L i k • u (σ i)‖ ^ 2 := by
  have hperm : gramQuadF M u =
      ∑ i : ι, ∑ j : ι, M (σ i) (σ j) * inner ℝ (u (σ i)) (u (σ j)) := by
    unfold gramQuadF
    rw [← Equiv.sum_comp σ (fun i' => ∑ j', M i' j' * inner ℝ (u i') (u j'))]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Equiv.sum_comp σ (fun j' => M (σ i) j' * inner ℝ (u (σ i)) (u j'))).symm
  rw [hperm]
  simp_rw [hfac]
  have hswap : (∑ i : ι, ∑ j : ι, (∑ k : ι, L i k * D k * L j k) * inner ℝ (u (σ i)) (u (σ j)))
      = ∑ k : ι, D k * ∑ i : ι, ∑ j : ι, (L i k * L j k) * inner ℝ (u (σ i)) (u (σ j)) := by
    calc (∑ i : ι, ∑ j : ι, (∑ k : ι, L i k * D k * L j k) * inner ℝ (u (σ i)) (u (σ j)))
        = ∑ i : ι, ∑ j : ι, ∑ k : ι, D k * ((L i k * L j k) * inner ℝ (u (σ i)) (u (σ j))) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i : ι, ∑ k : ι, ∑ j : ι, D k * ((L i k * L j k) * inner ℝ (u (σ i)) (u (σ j))) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : ι, ∑ i : ι, ∑ j : ι, D k * ((L i k * L j k) * inner ℝ (u (σ i)) (u (σ j))) :=
            Finset.sum_comm
      _ = ∑ k : ι, D k * ∑ i : ι, ∑ j : ι, (L i k * L j k) * inner ℝ (u (σ i)) (u (σ j)) := by
            refine Finset.sum_congr rfl fun k _ => by
              simp_rw [← Finset.mul_sum]
  rw [hswap]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have hnorm : ‖∑ i : ι, L i k • u (σ i)‖ ^ 2
      = inner ℝ (∑ i : ι, L i k • u (σ i)) (∑ j : ι, L j k • u (σ j)) := by
    rw [real_inner_self_eq_norm_sq]
  rw [hnorm, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- Predicate wrapping `P M Pᵀ = L D Lᵀ` with `D ≥ 0` on any finite index type `ι`. -/
def IsLdltPsdF {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ι → ι → ℝ) : Prop :=
  ∃ (σ : Equiv.Perm ι) (L : ι → ι → ℝ) (D : ι → ℝ),
    (∀ k, 0 ≤ D k) ∧ (∀ i j, M (σ i) (σ j) = ∑ k, L i k * D k * L j k)

/-- Exact rational/real `P M Pᵀ = L D Lᵀ` certificate implies `0 ≤ gramQuadF M u` in ANY
real Hilbert space `H` (Corollary 1.2). -/
theorem gramQuadF_nonneg_of_ldlt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ι → ℝ) (σ : Equiv.Perm ι) (L : ι → ι → ℝ) (D : ι → ℝ)
    (hD : ∀ k : ι, 0 ≤ D k)
    (hfac : ∀ i j : ι, M (σ i) (σ j) = ∑ k : ι, L i k * D k * L j k)
    (u : ι → H) :
    0 ≤ gramQuadF M u := by
  rw [gramQuadF_eq_ldlt_sum M σ L D hfac u]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hD k) (sq_nonneg _)

theorem gramQuadF_nonneg_of_isLdltPsd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → ι → ℝ} (hM : IsLdltPsdF M) (u : ι → H) : 0 ≤ gramQuadF M u := by
  rcases hM with ⟨σ, L, D, hD, hfac⟩
  exact gramQuadF_nonneg_of_ldlt M σ L D hD hfac u

/-- Convenience specialization of `gramQuadF` to `Fin n`. -/
abbrev gramQuad {n : ℕ} (M : Fin n → Fin n → ℝ) (u : Fin n → H) : ℝ :=
  gramQuadF M u

abbrev IsLdltPsd {n : ℕ} (M : Fin n → Fin n → ℝ) : Prop :=
  IsLdltPsdF M

/-- Nonnegativity of `s ↦ gramQuad (M s) u` on `s ∈ [0, 1]` from Bernstein control matrices. -/
theorem gramQuad_bernstein_nonneg {n d : ℕ} (C : Fin (d + 1) → Fin n → Fin n → ℝ)
    (hC : ∀ b : Fin (d + 1), IsLdltPsd (C b))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (u : Fin n → H) :
    0 ≤ gramQuad (fun i j => ∑ b : Fin (d + 1),
      (Nat.choose d b : ℝ) * s ^ (b : ℕ) * (1 - s) ^ (d - (b : ℕ)) * C b i j) u := by
  have hsum : gramQuad (fun i j => ∑ b : Fin (d + 1),
      (Nat.choose d b : ℝ) * s ^ (b : ℕ) * (1 - s) ^ (d - (b : ℕ)) * C b i j) u
      = ∑ b : Fin (d + 1),
          ((Nat.choose d b : ℝ) * s ^ (b : ℕ) * (1 - s) ^ (d - (b : ℕ))) * gramQuad (C b) u := by
    unfold gramQuad gramQuadF
    calc ∑ i : Fin n, ∑ j : Fin n, (∑ b : Fin (d + 1),
            (Nat.choose d b : ℝ) * s ^ (b : ℕ) * (1 - s) ^ (d - (b : ℕ)) * C b i j) * inner ℝ (u i) (u j)
        = ∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin (d + 1),
            ((Nat.choose d b : ℝ) * s ^ (b : ℕ) * (1 - s) ^ (d - (b : ℕ))) * (C b i j * inner ℝ (u i) (u j)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ i : Fin n, ∑ b : Fin (d + 1), ∑ j : Fin n,
            ((Nat.choose d b : ℝ) * s ^ (b : ℕ) * (1 - s) ^ (d - (b : ℕ))) * (C b i j * inner ℝ (u i) (u j)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ b : Fin (d + 1), ∑ i : Fin n, ∑ j : Fin n,
            ((Nat.choose d b : ℝ) * s ^ (b : ℕ) * (1 - s) ^ (d - (b : ℕ))) * (C b i j * inner ℝ (u i) (u j)) :=
          Finset.sum_comm
      _ = ∑ b : Fin (d + 1),
            ((Nat.choose d b : ℝ) * s ^ (b : ℕ) * (1 - s) ^ (d - (b : ℕ))) * ∑ i : Fin n, ∑ j : Fin n, C b i j * inner ℝ (u i) (u j) := by
          refine Finset.sum_congr rfl fun b _ => by simp_rw [← Finset.mul_sum]
  rw [hsum]
  refine Finset.sum_nonneg fun b _ => mul_nonneg ?_ (gramQuadF_nonneg_of_isLdltPsd (hC b) u)
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs0 _)) (pow_nonneg (sub_nonneg.mpr hs1) _)

/-- Exact Positivstellensatz `deg_t = 0` soundness on `s ∈ [0, 1]` (`rational_core.py`). -/
theorem gramQuad_positivstellensatz_deg0_nonneg {n : ℕ}
    (Q0 Q1 Q2 Ms : Fin n → Fin n → ℝ)
    (M0 : (Fin 2 × Fin n) → (Fin 2 × Fin n) → ℝ)
    (hM0 : IsLdltPsdF M0) (hMs : IsLdltPsd Ms)
    (h00 : ∀ i j, Q0 i j = M0 (0, i) (0, j))
    (h01 : ∀ i j, Q1 i j = M0 (0, i) (1, j) + M0 (1, i) (0, j) + Ms i j)
    (h02 : ∀ i j, Q2 i j = M0 (1, i) (1, j) - Ms i j)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (u : Fin n → H) :
    0 ≤ gramQuad Q0 u + s * gramQuad Q1 u + s ^ 2 * gramQuad Q2 u := by
  let v : Fin 2 × Fin n → H := fun ⟨p, i⟩ => if p = 0 then u i else s • u i
  have h1 : 0 ≤ gramQuadF M0 v := gramQuadF_nonneg_of_isLdltPsd hM0 v
  have h2 : 0 ≤ s * (1 - s) * gramQuad Ms u :=
    mul_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hs1)) (gramQuadF_nonneg_of_isLdltPsd hMs u)
  have hid : gramQuad Q0 u + s * gramQuad Q1 u + s ^ 2 * gramQuad Q2 u
      = gramQuadF M0 v + s * (1 - s) * gramQuad Ms u := by
    unfold gramQuad gramQuadF
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two]
    have hsmul : ∀ i j : Fin n,
        M0 (0, i) (0, j) * inner ℝ (v (0, i)) (v (0, j))
        + M0 (0, i) (1, j) * inner ℝ (v (0, i)) (v (1, j))
        + (M0 (1, i) (0, j) * inner ℝ (v (1, i)) (v (0, j))
        + M0 (1, i) (1, j) * inner ℝ (v (1, i)) (v (1, j)))
        = (M0 (0, i) (0, j) + s * (M0 (0, i) (1, j) + M0 (1, i) (0, j)) + s ^ 2 * M0 (1, i) (1, j))
          * inner ℝ (u i) (u j) := by
      intro i j
      simp [v, real_inner_smul_left, real_inner_smul_right]
      ring
    calc ∑ i : Fin n, ∑ j : Fin n, Q0 i j * inner ℝ (u i) (u j)
        + s * ∑ i : Fin n, ∑ j : Fin n, Q1 i j * inner ℝ (u i) (u j)
        + s ^ 2 * ∑ i : Fin n, ∑ j : Fin n, Q2 i j * inner ℝ (u i) (u j)
        = ∑ i : Fin n, ∑ j : Fin n,
            (Q0 i j + s * Q1 i j + s ^ 2 * Q2 i j) * inner ℝ (u i) (u j) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin n, ∑ j : Fin n,
            ((M0 (0, i) (0, j) + s * (M0 (0, i) (1, j) + M0 (1, i) (0, j)) + s ^ 2 * M0 (1, i) (1, j))
              * inner ℝ (u i) (u j) + s * (1 - s) * (Ms i j * inner ℝ (u i) (u j))) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [h00 i j, h01 i j, h02 i j]
          ring
      _ = (∑ i : Fin n, (∑ j : Fin n, M0 (0, i) (0, j) * inner ℝ (v (0, i)) (v (0, j))
            + ∑ j : Fin n, M0 (0, i) (1, j) * inner ℝ (v (0, i)) (v (1, j)))
          + ∑ i : Fin n, (∑ j : Fin n, M0 (1, i) (0, j) * inner ℝ (v (1, i)) (v (0, j))
            + ∑ j : Fin n, M0 (1, i) (1, j) * inner ℝ (v (1, i)) (v (1, j))))
          + s * (1 - s) * ∑ i : Fin n, ∑ j : Fin n, Ms i j * inner ℝ (u i) (u j) := by
          simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
          have hstep : ∀ i j : Fin n,
              (M0 (0, i) (0, j) + s * (M0 (0, i) (1, j) + M0 (1, i) (0, j)) + s ^ 2 * M0 (1, i) (1, j))
                * inner ℝ (u i) (u j)
              = M0 (0, i) (0, j) * inner ℝ (v (0, i)) (v (0, j))
                + M0 (0, i) (1, j) * inner ℝ (v (0, i)) (v (1, j))
                + (M0 (1, i) (0, j) * inner ℝ (v (1, i)) (v (0, j))
                + M0 (1, i) (1, j) * inner ℝ (v (1, i)) (v (1, j))) := fun i j => (hsmul i j).symm
          simp_rw [hstep, Finset.sum_add_distrib]
  linarith

/-- Exact Positivstellensatz `deg_t = 2` soundness on `t ≥ 0, s ∈ [0, 1]` (`rational_core.py`). -/
theorem gramQuad_positivstellensatz_deg2_nonneg {n : ℕ}
    (Q : Fin 3 → Fin 3 → Fin n → Fin n → ℝ)
    (M0 : (Fin 4 × Fin n) → (Fin 4 × Fin n) → ℝ)
    (Mt Ms : (Fin 2 × Fin n) → (Fin 2 × Fin n) → ℝ)
    (Mts : Fin n → Fin n → ℝ)
    (hM0 : IsLdltPsdF M0) (hMt : IsLdltPsdF Mt) (hMs : IsLdltPsdF Ms) (hMts : IsLdltPsd Mts)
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
  have h1 : 0 ≤ gramQuadF M0 v0 := gramQuadF_nonneg_of_isLdltPsd hM0 v0
  have h2 : 0 ≤ t * gramQuadF Mt vt := mul_nonneg ht0 (gramQuadF_nonneg_of_isLdltPsd hMt vt)
  have h3 : 0 ≤ s * (1 - s) * gramQuadF Ms vs :=
    mul_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hs1)) (gramQuadF_nonneg_of_isLdltPsd hMs vs)
  have h4 : 0 ≤ t * s * (1 - s) * gramQuad Mts u :=
    mul_nonneg (mul_nonneg (mul_nonneg ht0 hs0) (sub_nonneg.mpr hs1))
      (gramQuadF_nonneg_of_isLdltPsd hMts u)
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

end GramKernel

end DrsConjecture
