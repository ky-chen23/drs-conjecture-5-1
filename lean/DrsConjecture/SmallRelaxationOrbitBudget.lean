import DrsConjecture.SmallRelaxationEstimates
import DrsConjecture.SmallQuadraticBudget

namespace DrsConjecture

structure SmallWeights where
  l : ℝ
  r : ℝ
  c : ℝ
  τ : ℝ
  K : ℕ

namespace SmallWeights

def T (w : SmallWeights) := (w.K:ℝ)*w.l
noncomputable def θ (w : SmallWeights) (i : ℕ) :=
  smallTaperTheta w.c w.τ (2+2*w.T) ((i:ℝ)*w.l)
def h (w : SmallWeights) (i : ℕ) := smallAnchorWeight w.l w.K (i+1)
noncomputable def z (w : SmallWeights) (i : ℕ) := w.θ i * (((i:ℝ)+1)*w.l)
noncomputable def p (w : SmallWeights) (i : ℕ) := ((i:ℝ)+1)*smallP w.l w.r (w.θ i) i
noncomputable def b (w : SmallWeights) (i : ℕ) :=
  ((i:ℝ)+1)*smallBeta w.l w.r (w.θ i) (w.θ i * smallAnchorWeight w.l w.K i) i

def Valid (w : SmallWeights) (κ : ℝ) : Prop :=
  0 < κ ∧ (∀ i < w.K, 0 < w.b i) ∧ (∀ i < w.K, 0 < w.p i) ∧
    ∃ diag : ℝ, (∀ i < w.K, w.z i / w.b i ≤ diag) ∧
      diag + Real.sqrt (smallBudgetSB (fun i : Fin w.K => w.b i) (fun i => w.z i) / 2) +
      smallBudgetZ (fun i : Fin w.K => w.b i) (fun i => w.z i) / (4*κ) +
      smallBudgetSD (fun i : Fin w.K => w.b i) (fun i => w.p i)
        (fun i => w.z i) (fun i => w.h i) / 4 ≤ 1

end SmallWeights

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem small_rate_of_cross_bound (C : CanonicalDrs H) (w : SmallWeights) (κ : ℝ)
    (hl : w.l = C.lam) (hr : C.r ≤ w.r) (hc : 0 ≤ w.c) (hc4 : w.c < 4)
    (hτ : 0 < w.τ) (hκ : κ ≤ smallKappa w.T C.r)
    (hcross :
      (∑ i ∈ Finset.range w.K, w.z i * inner ℝ (smallB C i)
        ((∑ j ∈ Finset.Ico i w.K, (w.h j • smallD C j + smallB C j)) - smallAnchor C w.K w.K)) ≤
        (∑ i ∈ Finset.range w.K, w.b i*‖smallB C i‖^2) +
        (∑ i ∈ Finset.range w.K, w.p i*‖smallD C i‖^2) + κ*‖smallAnchor C w.K w.K‖^2) :
    4*(1+(w.K:ℝ)*C.lam)*(C.f (C.y w.K)+C.g (C.y w.K)) ≤ ‖C.w 0‖^2 := by
  let C' := C.widenSmooth hr
  have hl0 : 0 < w.l := hl.symm ▸ C.hlam
  have ht (i : ℕ) (hi : i ≤ w.K) : (i:ℝ)*w.l ≤ w.T := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hl0.le
  have hT : 0 ≤ w.T := mul_nonneg (Nat.cast_nonneg _) hl0.le
  have θbounds (i : ℕ) (hi : i ≤ w.K) := smallTaperTheta_bounds hc hτ
    (mul_nonneg (Nat.cast_nonneg i) hl0.le) (ht i hi)
  have θ0 (i : ℕ) (hi : i ≤ w.K) : 0 ≤ w.θ i := (θbounds i hi).1
  have θ2 (i : ℕ) (hi : i < w.K) : w.θ i < 2 := by
    apply lt_of_le_of_lt (θbounds i hi.le).2
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have θdec (i : ℕ) (hi : i < w.K) : w.θ (i+1) ≤ w.θ i := by
    apply smallTaper_antitone hc hτ (by positivity)
    · push_cast; linarith
    · have := ht (i+1) hi
      linarith
  have h : (∑ i ∈ Finset.range w.K, (w.z i * inner ℝ (smallB C i) (smallAnchor C w.K i)
    + w.p i*‖smallD C i‖^2 + w.b i*‖smallB C i‖^2)) ≤ E_pot C 0-E_pot C w.K
    := by
      simp only [SmallWeights.z, SmallWeights.p, SmallWeights.b, hl]
      exact small_weighted_energy C' w.K w.θ θ0 θ2 θdec
  have heq (i : ℕ) (hi : i < w.K) : smallAnchor C w.K i =
      -((∑ j ∈ Finset.Ico i w.K, (w.h j • smallD C j + smallB C j)) - smallAnchor C w.K w.K) := by
    rw [neg_sub, small_anchor_backwards C hi.le]
    simp only [SmallWeights.h, hl]
  have ha :
      (∑ i ∈ Finset.range w.K, w.z i*inner ℝ (smallB C i) (smallAnchor C w.K i)) =
      -(∑ i ∈ Finset.range w.K, w.z i*inner ℝ (smallB C i)
        ((∑ j ∈ Finset.Ico i w.K, (w.h j • smallD C j+smallB C j))-smallAnchor C w.K w.K)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [heq i (Finset.mem_range.mp hi), inner_neg_right, mul_neg]
  simp only [Finset.sum_add_distrib, ha] at h
  simp only [Finset.sum_add_distrib] at hcross
  have term := small_terminal_energy C w.K
  dsimp only at term
  rw [← small_anchor_terminal] at term
  have ht' : w.T = (w.K:ℝ)*C.lam := by simp only [SmallWeights.T, hl]
  rw [ht'] at hκ
  have init : E_pot C 0 ≤ ‖C.w 0‖^2 := by
    simpa only [V_pot, Nat.cast_zero, zero_mul, zero_div, sub_zero] using (V_pot_zero C).le
  linarith only [h, hcross, term, mul_le_mul_of_nonneg_right hκ (sq_nonneg ‖smallAnchor C w.K w.K‖), init]

theorem small_rate_of_budget (C : CanonicalDrs H) (w : SmallWeights) (κ : ℝ)
    (hl : w.l = C.lam) (hr : C.r ≤ w.r) (hc : 0 ≤ w.c) (hc4 : w.c < 4)
    (hτ : 0 < w.τ) (hκ : κ ≤ smallKappa w.T C.r) (hv : w.Valid κ) :
    4*(1+(w.K:ℝ)*C.lam)*(C.f (C.y w.K)+C.g (C.y w.K)) ≤ ‖C.w 0‖^2 := by
  obtain ⟨hk, hb, hp, diag, hd, hbudget⟩ := hv
  apply small_rate_of_cross_bound C w κ hl hr hc hc4 hτ hκ
  apply small_quadratic_budget_range w.K w.b w.p w.z w.h (smallB C) (smallD C)
    (smallAnchor C w.K w.K) κ diag hb hp _ _ hk hd hbudget
  · intro i hi
    have hpos : 0 < w.l := hl.symm ▸ C.hlam
    have ht : (i:ℝ)*w.l ≤ w.T := mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) hpos.le
    exact mul_nonneg (smallTaperTheta_bounds hc hτ (mul_nonneg (Nat.cast_nonneg i) hpos.le) ht).1
      (by positivity)
  · intro i hi
    have hpos : 0 < w.l := hl.symm ▸ C.hlam
    have ht := mul_le_mul_of_nonneg_right (show ((i+1:ℕ):ℝ) ≤ (w.K:ℝ) by exact_mod_cast hi) hpos.le
    unfold SmallWeights.h smallAnchorWeight
    nlinarith [mul_nonneg (Nat.cast_nonneg w.K) hpos.le]

end DrsConjecture
