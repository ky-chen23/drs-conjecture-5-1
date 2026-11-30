import DrsConjecture.SmallEndpointTerminal

namespace DrsConjecture

open SmallNumerics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The endpoint verifier uses the full triangular Frobenius estimate for
gradient-gradient cross terms. -/
theorem endpoint_rate_of_enclosures (C : CanonicalDrs H) (K : ℕ)
    (hr : C.r ≤ 2*Real.sqrt 2-1) (hK : 0 < K) (v : EndpointValues)
    (har : 0 ≤ v.rootArg) (hd : 0 < v.denom) (hval : endpointRealFinal v ≤ 3799923/4000000)
    (hp : ∀ i < K, 0 < smallP C.lam (11/6) ((endpointOrbitWeights C.lam K).θ i) i)
    (hf : let w := endpointOrbitWeights C.lam K
      smallBudgetSF (fun i : Fin K => w.b i) (fun i => w.z i) ≤
        (25/24/(v.denom:ℝ))^2*(v.rootArg:ℝ))
    (hz : let w := endpointOrbitWeights C.lam K
      smallBudgetZ (fun i : Fin K => w.b i) (fun i => w.z i)/(4*smallKappa w.T C.r) ≤
        (25/24)*(v.terminal:ℝ))
    (hs : let w := endpointOrbitWeights C.lam K
      smallBudgetSD (fun i : Fin K => w.b i) (fun i => w.p i) (fun i => w.z i) (fun i => w.h i) ≤
        (25/24)*(v.sd:ℝ)) :
    4*(1+(K:ℝ)*C.lam)*(C.f (C.y K)+C.g (C.y K)) ≤ ‖C.w 0‖^2 := by
  let w := endpointOrbitWeights C.lam K
  let κ := smallKappa w.T C.r
  have hr' : C.r ≤ 11/6 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hT : 0 < w.T := mul_pos (by exact_mod_cast hK : 0 < (K:ℝ)) C.hlam
  have hκ : 0 < κ := by
    have hk := smallKappa_lower hT.le C.hr.le hr
    by_contra! h
    linarith only [hk,hT,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 5*(2+w.T) by positivity) h]
  have hb (i : ℕ) (hi : i < K) : 0 < w.b i := (show 0 < ((i:ℝ)+1)*(24/25) by positivity).trans_le
    (endpoint_orbit_row C.lam K i C.hlam hi).1
  have hbud := endpoint_budget_of_enclosures (fun i : Fin K => w.b i) (fun i => w.p i)
    (fun i => w.z i) (fun i => w.h i) κ v (fun i => hb i i.isLt) har hd hf hz hs hval
  apply small_rate_of_cross_bound C w κ rfl hr' (by norm_num [w,endpointOrbitWeights])
    (by norm_num [w,endpointOrbitWeights]) (by norm_num [w,endpointOrbitWeights]) le_rfl
  apply small_quadratic_budget_frobenius_range K w.b w.p w.z w.h (smallB C) (smallD C)
    (smallAnchor C K K) κ hb _ _ _ hκ hbud
  · exact fun i hi => mul_pos (by positivity : 0 < (i:ℝ)+1) (hp i hi)
  · intro i hi
    have ht : (i:ℝ)*C.lam ≤ w.T := mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) C.hlam.le
    have hθ := (smallTaperTheta_bounds (by norm_num : 0 ≤ (33:ℝ)/17)
      (by norm_num : 0 < (11:ℝ)/4) (mul_nonneg (Nat.cast_nonneg i) C.hlam.le) ht).1
    exact mul_nonneg hθ (mul_nonneg (by positivity) C.hlam.le)
  · intro i hi
    have ht : ((i+1:ℕ):ℝ)*C.lam ≤ (K:ℝ)*C.lam :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hi) C.hlam.le
    change 0 ≤ 2+2*(K:ℝ)*C.lam-((i+1:ℕ):ℝ)*C.lam
    nlinarith [mul_nonneg (Nat.cast_nonneg K) C.hlam.le]

end DrsConjecture
