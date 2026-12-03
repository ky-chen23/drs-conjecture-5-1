import DrsConjecture.StarGeometry

namespace DrsConjecture.SmallStarAnalytic
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The contribution at one vertex of the star after the interpolation
multipliers have been subtracted. The last two terms telescope after summing
over vertices and restore the common displacement at the terminal vertex. -/
def localResidual (i m l C b : ℝ) (a h d z Z : H) :=
  (2*C/m)*‖h‖^2 + 2*inner ℝ h ((1/rho) • a+(1/m) • Z) +
    (2-l+b)*‖z‖^2-l*b*inner ℝ z Z + ‖a‖^2/rho + 2*inner ℝ a z +
    2*l*(inner ℝ d Z-(i+1)*inner ℝ d z) + (2*l*m-l+2)*‖d‖^2

private theorem local_identity (i m l : ℝ) (hm : 0 < m) (hl : 0 < l)
    (x a h d z Z : H) (fx fk gy gk : ℝ) :
    let C := (m+i)/rho-1/l
    let f := 2*i/m
    let b := 2*(i+1/l)/m
    let ai := a+h
    let di := d+z
    let w := x+ai
    let xk := x-(l • (Z+m • d)-h)
    let y := x-di
    let yk := xk-d
    let u := di-ai
    let v := d-a
    ‖w‖^2-‖w-l • di‖^2 =
      l*(2*(fk+gk) + localResidual i m l C b a h d z Z +
        2*((inner ℝ ai x-fx-(1/(2*rho))*‖ai‖^2)+(inner ℝ u y-gy)) +
        (2+f)*(fx-fk-inner ℝ a (x-xk)-(1/(2*rho))*‖ai-a‖^2) +
        f*(fk-fx-inner ℝ ai (xk-x)-(1/(2*rho))*‖a-ai‖^2) +
        (2+b)*(gy-gk-inner ℝ v (y-yk)) + b*(gk-gy-inner ℝ u (yk-y))) := by
  dsimp only [localResidual]
  simp only [← real_inner_self_eq_norm_sq, inner_add_right, inner_sub_right, inner_add_left,
    inner_sub_left, real_inner_smul_right, real_inner_comm]
  unfold rho
  field_simp [hl.ne', hm.ne']
  ring

private theorem position_difference (C : CanonicalDrs H) {k i : ℕ} (hi : i ≤ k) :
    C.x i-C.x k = C.lam • ((∑ j ∈ Finset.Ico i k, (C.d j-C.d k)) +
      ((k:ℝ)-i) • C.d k) - (C.a i-C.a k) := by
  have h (j : ℕ) : C.w (j+1)-C.w j = -(C.lam • C.d j) := by rw [C.hw_upd]; abel
  have hs := Finset.sum_Ico_sub C.w hi
  simp_rw [h, Finset.sum_neg_distrib, ← Finset.smul_sum] at hs
  have hc : (∑ j ∈ Finset.Ico i k, (C.d j-C.d k)) + ((k:ℝ)-i) • C.d k =
      ∑ j ∈ Finset.Ico i k, C.d j := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, ← Nat.cast_smul_eq_nsmul ℝ,
      Nat.cast_sub hi, sub_add_cancel]
  rw [hc, C.hx_def i, C.hx_def k]
  abel_nf at hs ⊢
  linear_combination (norm := abel) hs

namespace Band
variable {k : ℕ} (B : Band k)

/-- Unscaled reduction from the orbit to the star residual for each vertex. -/
theorem local_lower (O : CanonicalDrs H) (hl : O.lam=B.l) (hr : O.r=rho) (i : Fin k) :
    let Z := ∑ j ∈ Finset.Ico i.val k, (O.d j-O.d k)
    B.l*(2*(O.f (O.x k)+O.g (O.y k)) + localResidual (i:ℝ) (B.m i) B.l B.C (B.b i)
      (O.a k) (O.a i-O.a k) (O.d k) (O.d i-O.d k) Z) ≤ ‖O.w i‖^2-‖O.w (i.val+1)‖^2 := by
  intro Z
  have hs := local_identity (i:ℝ) (B.m i) B.l (B.mpos i) B.hl (O.x i) (O.a k) (O.a i-O.a k)
    (O.d k) (O.d i-O.d k) Z (O.f (O.x i)) (O.f (O.x k)) (O.g (O.y i)) (O.g (O.y k))
  dsimp only at hs
  have hx : O.x i-(B.l • (Z+B.m i • O.d k)-(O.a i-O.a k)) = O.x k := by
    have h := position_difference O i.isLt.le
    rw [hl] at h
    change O.x i-O.x k = B.l • (Z+B.m i • O.d k)-(O.a i-O.a k) at h
    rw [← h]; abel
  have hxi (j : ℕ) : O.d j-O.a j=O.ξ j := by rw [O.d_eq_a_add_xi]; abel
  have hy (j : ℕ) : O.x j-O.d j=O.y j := by rw [O.hd_def]; abel
  have hwi : O.x i+O.a i=O.w i := by rw [O.hx_def]; abel
  have hC : (B.m i+(i:ℝ))/rho-1/B.l=B.C := by rw [B.C_eq]; unfold m; ring
  rw [show O.a k+(O.a i-O.a k)=O.a i by abel,
      show O.d k+(O.d i-O.d k)=O.d i by abel, hwi, hx, hy, hy, hxi, hxi, hC, ← B.b_eq,
      ← hl, ← O.hw_upd] at hs
  have hf0 := O.J_cocoercive (O.x i)
  have hf := O.hf.2 (O.x i) (O.x k)
  have hb := O.hf.2 (O.x k) (O.x i)
  simp only [← O.ha_def, hr] at hf0 hf hb
  have hg := (O.hy_sub k).2 _ (O.hy_sub i).1
  have hgb := (O.hy_sub i).2 _ (O.hy_sub k).1
  have h0 := add_nonneg (sub_nonneg.mpr hf0) (O.I_nonneg i)
  have hfm : 0 ≤ 2*(i:ℝ)/B.m i := div_nonneg (by positivity) (B.mpos i).le
  have hbm : 0 ≤ B.b i := by rw [B.b_eq]; have := B.hl; have := B.mpos i; positivity
  rw [← hl, hs]
  apply mul_le_mul_of_nonneg_left _ O.hlam.le
  linarith only [h0, mul_nonneg (add_nonneg (by norm_num : (0:ℝ) ≤ 2) hfm) (sub_nonneg.mpr hf),
    mul_nonneg hfm (sub_nonneg.mpr hb), mul_nonneg (add_nonneg (by norm_num : (0:ℝ) ≤ 2) hbm) (sub_nonneg.mpr hg),
    mul_nonneg hbm (sub_nonneg.mpr hgb)]

end Band
end
end DrsConjecture.SmallStarAnalytic
