import DrsConjecture.Basic

namespace DrsConjecture

/-- Relaxed proximal-point data in an arbitrary real inner product space. -/
structure RppaOrbit (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  dom : Set H
  g : H → ℝ
  γ : ℝ
  lam : ℝ
  s : H
  w : ℕ → H
  y : ℕ → H
  ξ : ℕ → H
  hγ : 0 < γ
  hlam : 0 < lam
  hs : IsSubgradOn dom g s 0
  hy : ∀ k, IsSubgradOn dom g (y k) (ξ k) ∧ w k-y k = γ • ξ k
  hw : ∀ k, w (k+1) = w k + lam • (y k-w k)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The zero smooth summand allows choosing γL = 1 independently of γ. -/
noncomputable def RppaOrbit.toDrs (P : RppaOrbit H) : DrsOrbit H where
  f _ := 0
  grad _ := 0
  dom := P.dom
  g := P.g
  γ := P.γ
  L := 1/P.γ
  lam := P.lam
  s := P.s
  x := P.w
  w := P.w
  y := P.y
  ξ := P.ξ
  hγ := P.hγ
  hlam := P.hlam
  hf := convexSmooth_zero (one_div_pos.mpr P.hγ)
  hs_opt := by simpa using P.hs
  hx_prox _ := by simp
  hy_prox k := ⟨(P.hy k).1, by simpa [two_smul] using (P.hy k).2⟩
  hw_upd := P.hw

theorem RppaOrbit.smooth_cap (P : RppaOrbit H) : P.toDrs.γ * P.toDrs.L ≤ 2*Real.sqrt 2-1 := by
  change P.γ*(1/P.γ) ≤ _
  rw [mul_one_div_cancel P.hγ.ne']
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

end DrsConjecture
