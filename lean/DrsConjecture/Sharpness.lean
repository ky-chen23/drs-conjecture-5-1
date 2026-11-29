import DrsConjecture.Basic

namespace DrsConjecture

section Sharpness

/-- Exact global 1D tightness construction for Theorem 1.1:
for EVERY `γ > 0`, `L > 0`, `lam > 0`, `n : ℕ` (`N = n + 1`), and `R > 0`,
`f ≡ 0` and `g(z) = τ |z|` with `τ = R / (2 γ (1 + n λ))`, `w 0 = R`, `s = 0`
forms a valid `DrsOrbit ℝ` attaining EXACT equality
`F(y n) - F(s) = R^2 / (4 γ (1 + n λ))`. -/
theorem drs_global_sharpness (γ L lam R : ℝ) (hγ : 0 < γ) (hL : 0 < L) (hlam : 0 < lam)
    (hR : 0 < R) (n : ℕ) :
    ∃ O : DrsOrbit ℝ,
      O.γ = γ ∧ O.L = L ∧ O.lam = lam ∧ O.w 0 - O.wStar = R ∧
      O.f (O.y n) + O.g (O.y n) - (O.f O.s + O.g O.s)
        = R ^ 2 / (4 * γ * (1 + (n : ℝ) * lam)) := by
  let τ : ℝ := R / (2 * γ * (1 + (n : ℝ) * lam))
  have hAn : (0 : ℝ) < 1 + (n : ℝ) * lam := by positivity
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  let prox_abs : ℝ → ℝ := fun z =>
    if z > γ * τ then z - γ * τ else if z < -(γ * τ) then z + γ * τ else 0
  let w_rec : ℕ → ℝ := Nat.rec R (fun _ prev => prev + lam * (prox_abs prev - prev))
  let y_rec : ℕ → ℝ := fun k => prox_abs (w_rec k)
  let ξ_rec : ℕ → ℝ := fun k => (w_rec k - y_rec k) / γ
  refine ⟨{
    f := fun _ => 0
    grad := fun _ => 0
    dom := Set.univ
    g := fun z => τ * |z|
    γ := γ
    L := L
    lam := lam
    s := 0
    w := w_rec
    x := w_rec
    y := y_rec
    ξ := ξ_rec
    hγ := hγ
    hlam := hlam
    hf := convexSmooth_zero hL
    hs_opt := ⟨Set.mem_univ 0, fun z _ => by simp; exact mul_nonneg (le_of_lt hτ_pos) (abs_nonneg z)⟩
    hx_prox := fun k => by simp
    hy_prox := fun k => by
      refine ⟨⟨Set.mem_univ _, fun z _ => ?_⟩, ?_⟩
      · -- Soft-thresholding subgradient inequality
        dsimp only [y_rec, ξ_rec, prox_abs]
        have hin : ∀ a b : ℝ, inner ℝ a b = b * a := fun a b => by simp [RCLike.inner_apply]
        simp_rw [hin]
        split_ifs with h1 h2
        · -- w_k > γ τ => y = w_k - γ τ, ξ = τ
          have hxi : (w_rec k - (w_rec k - γ * τ)) / γ = τ := by field_simp [ne_of_gt hγ]; ring
          rw [hxi, abs_of_pos (show 0 < w_rec k - γ * τ by linarith)]
          have hza : z ≤ |z| := le_abs_self z
          nlinarith [le_of_lt hτ_pos]
        · -- w_k < -γ τ => y = w_k + γ τ, ξ = -τ
          have hxi : (w_rec k - (w_rec k + γ * τ)) / γ = -τ := by field_simp [ne_of_gt hγ]; ring
          rw [hxi, abs_of_neg (show w_rec k + γ * τ < 0 by linarith)]
          have hza : -z ≤ |z| := neg_le_abs z
          nlinarith [le_of_lt hτ_pos]
        · -- |w_k| ≤ γ τ => y = 0, |ξ| = |w_rec k| / γ ≤ τ
          push_neg at h1 h2
          simp only [sub_zero, abs_zero, mul_zero]
          have hle : |z * (w_rec k / γ)| ≤ τ * |z| := by
            rw [abs_mul, abs_div, abs_of_pos hγ, mul_comm |z| _]
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg z)
            rw [div_le_iff₀ hγ, abs_le]
            exact ⟨by linarith, by linarith⟩
          exact le_trans (le_abs_self _) hle
      · -- 2 x - w - y = γ ξ
        dsimp only [y_rec, ξ_rec]
        rw [smul_eq_mul, smul_eq_mul]
        field_simp [ne_of_gt hγ]
        ring
    hw_upd := fun k => rfl
  }, rfl, rfl, rfl, by simp [DrsOrbit.wStar, w_rec], ?_⟩
  -- Prove exact trajectory formula `w_rec k = R - k * lam * γ * τ` for all `k ≤ n`:
  have htraj : ∀ k ≤ n, w_rec k = R - (k : ℝ) * lam * γ * τ := by
    intro k hk
    induction k with
    | zero => simp [w_rec]
    | succ k ih =>
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have hw_k := ih hk'
      have hgt : γ * τ < w_rec k := by
        rw [hw_k]
        have hR_eq : R = 2 * γ * τ * (1 + (n : ℝ) * lam) := by
          dsimp [τ]; field_simp [ne_of_gt hγ, ne_of_gt hAn]
        have hkn : (k : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_succ_le hk
        have hpos_nk : (0 : ℝ) < (2 * (n : ℝ) - (k : ℝ)) * lam :=
          mul_pos (by linarith) hlam
        have hgt_id : R - (k : ℝ) * lam * γ * τ - γ * τ
            = γ * τ * (1 + (2 * (n : ℝ) - (k : ℝ)) * lam) := by
          rw [hR_eq]; ring
        have hmul : 0 < γ * τ * (1 + (2 * (n : ℝ) - (k : ℝ)) * lam) :=
          mul_pos (mul_pos hγ hτ_pos) (by linarith)
        linarith
      change w_rec k + lam * (prox_abs (w_rec k) - w_rec k) = R - ((k + 1 : ℕ) : ℝ) * lam * γ * τ
      dsimp only [prox_abs]
      rw [if_pos hgt, hw_k]
      push_cast
      ring
  have hwn := htraj n le_rfl
  have hgtn : γ * τ < w_rec n := by
    rw [hwn]
    have hR_eq : R = 2 * γ * τ * (1 + (n : ℝ) * lam) := by
      dsimp [τ]; field_simp [ne_of_gt hγ, ne_of_gt hAn]
    have hgtn_id : R - (n : ℝ) * lam * γ * τ - γ * τ
        = γ * τ * (1 + (n : ℝ) * lam) := by
      rw [hR_eq]; ring
    have hmul : 0 < γ * τ * (1 + (n : ℝ) * lam) := mul_pos (mul_pos hγ hτ_pos) hAn
    linarith
  dsimp only [y_rec, prox_abs]
  rw [if_pos hgtn, hwn]
  have hyn_pos : 0 < R - (n : ℝ) * lam * γ * τ - γ * τ := by linarith
  simp only [abs_zero, mul_zero, zero_add, sub_zero]
  rw [abs_of_pos hyn_pos]
  have hR_eq : R = 2 * γ * τ * (1 + (n : ℝ) * lam) := by
    dsimp [τ]; field_simp [ne_of_gt hγ, ne_of_gt hAn]
  have hyn_eq : R - (n : ℝ) * lam * γ * τ - γ * τ = R / 2 := by linarith
  rw [hyn_eq]
  dsimp [τ]
  field_simp [ne_of_gt hγ, ne_of_gt hAn]
  ring

end Sharpness

end DrsConjecture
