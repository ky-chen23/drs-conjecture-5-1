import DrsConjecture.SmallRelaxationEstimates
import DrsConjecture.SmallQuadraticBudget
import DrsConjecture.SmallEndpoint

namespace DrsConjecture

/-- Clipping the endpoint taper at the backward-anchor pole costs at most
one twenty-fifth of the diagonal dissipation. -/
theorem endpoint_beta_base_lower {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    24/25 ≤ 2*t/(11/6)-2+(1+1/(11/6))*
      smallTaperWeight (33/17) (11/4) (2+2*T) t := by
  have hT := ht.trans htT
  have hH : 0 < 2+2*T := by linarith
  have horig : 1 ≤ 2*t/(11/6)-2+3*max 0 (1-t/(11/4)) := by
    by_cases h : t ≤ 11/4
    · rw [max_eq_right (by apply sub_nonneg.mpr; apply (div_le_one (by norm_num)).mpr; exact h)]
      norm_num
      ring_nf
      norm_num
    · rw [max_eq_left (by apply sub_nonpos.mpr; apply (one_le_div (by norm_num)).mpr; linarith)]
      norm_num
      linarith
  unfold smallTaperWeight
  by_cases hshort : 2+2*T ≤ 11/4
  · rw [min_eq_right hshort]
    have htτ : t ≤ 11/4 := by linarith
    have htH : t ≤ 2+2*T := by linarith
    have hτ0 : 0 ≤ 1-t/(11/4) := sub_nonneg.mpr ((div_le_one (by norm_num)).mpr htτ)
    have hH0 : 0 ≤ 1-t/(2+2*T) := sub_nonneg.mpr ((div_le_one hH).mpr htH)
    have hloss := smallTaper_short_loss ht htT hshort (Or.inl ⟨rfl, rfl⟩)
    rw [max_eq_right hτ0] at horig
    rw [max_eq_right hH0]
    norm_num at horig hloss ⊢
    nlinarith only [horig, hloss]
  · rw [min_eq_left (le_of_not_ge hshort)]
    norm_num at horig ⊢
    nlinarith only [horig]

theorem endpoint_beta_lower (l T : ℝ) (i : ℕ) (hl : 0 ≤ l)
    (hi : (i:ℝ)*l ≤ T) :
    let θ := smallTaperTheta (33/17) (11/4) (2+2*T) ((i:ℝ)*l)
    24/25 ≤ smallBeta l (11/6) θ (θ*(2+2*T-(i:ℝ)*l)) i := by
  intro θ
  have ht : 0 ≤ (i:ℝ)*l := mul_nonneg (Nat.cast_nonneg _) hl
  have hT := ht.trans hi
  have hden : 0 < 2+2*T-(i:ℝ)*l := by linarith
  have hθ := smallTaperTheta_bounds (by norm_num : (0:ℝ) ≤ 33/17)
    (by norm_num : (0:ℝ) < 11/4) ht hi
  have hθ2 : θ ≤ 2 := by
    apply hθ.2.trans
    apply (div_le_iff₀ (by linarith : (0:ℝ) < 2+2*T)).mpr
    linarith
  have hprod : θ*(2+2*T-(i:ℝ)*l) =
      smallTaperWeight (33/17) (11/4) (2+2*T) ((i:ℝ)*l) := by
    dsimp only [θ, smallTaperTheta]
    exact div_mul_cancel₀ _ hden.ne'
  unfold smallBeta
  rw [hprod]
  have hbase := endpoint_beta_base_lower ht hi
  have hextra := div_nonneg (mul_nonneg (sub_nonneg.mpr hθ2) hl)
    (by norm_num : (0:ℝ) ≤ 2*(11/6))
  linarith only [hbase, hextra]

/-- Rearranging the Frobenius coefficient exposes the prefix cap at each
time step, which is what the mesh integrator encloses. -/
theorem smallBudgetSF_prefix {K : ℕ} (b z : Fin K → ℝ) :
    smallBudgetSF b z = ∑ j, (∑ i, if i ≤ j then z i^2/b i else 0)/b j := by
  unfold smallBudgetSF
  rw [small_upper_pairs_sum (fun i j => z i^2/(b i*b j)), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs
  · ring
  · simp

theorem smallBudgetSD_prefix {K : ℕ} (b p z h : Fin K → ℝ) :
    smallBudgetSD b p z h =
      ∑ j, h j^2/p j * (∑ i, if i ≤ j then z i^2/b i else 0) := by
  unfold smallBudgetSD
  rw [small_upper_pairs_sum (fun i j => h j^2*z i^2/(b i*p j)), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs
  · ring
  · simp

/-- Turn the three real coefficient enclosures into the outward-rounded
endpoint budget. The factor 25/24 accounts for the clipped short-time taper. -/
theorem endpoint_budget_of_enclosures {K : ℕ} (b p z h : Fin K → ℝ) (κ : ℝ)
    (v : SmallNumerics.EndpointValues) (hb : ∀ i, 0 < b i)
    (ha : 0 ≤ v.rootArg) (hd : 0 < v.denom)
    (hf : smallBudgetSF b z ≤ (25/24/(v.denom:ℝ))^2*(v.rootArg:ℝ))
    (hz : smallBudgetZ b z/(4*κ) ≤ (25/24)*(v.terminal:ℝ))
    (hs : smallBudgetSD b p z h ≤ (25/24)*(v.sd:ℝ))
    (hv : SmallNumerics.endpointRealFinal v ≤ 3799923/4000000) :
    Real.sqrt (smallBudgetSF b z) + smallBudgetZ b z/(4*κ) +
      smallBudgetSD b p z h/4 ≤ 1 := by
  have haR : (0:ℝ) ≤ (v.rootArg:ℝ) := by exact_mod_cast ha
  have hdR : (0:ℝ) < (v.denom:ℝ) := by exact_mod_cast hd
  have hsf : 0 ≤ smallBudgetSF b z := Finset.sum_nonneg (fun ij _ =>
    div_nonneg (sq_nonneg _) (mul_pos (hb _) (hb _)).le)
  have hroot : Real.sqrt (smallBudgetSF b z) ≤
      (25/24)*Real.sqrt (v.rootArg:ℝ)/(v.denom:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hsf, div_pow, mul_pow, Real.sq_sqrt haR]
    convert hf using 1; ring
  calc
    _ ≤ (25/24)*SmallNumerics.endpointRealFinal v := by
      unfold SmallNumerics.endpointRealFinal
      linear_combination hroot + hz + hs / 4
    _ ≤ (25/24)*(3799923/4000000) := mul_le_mul_of_nonneg_left hv (by norm_num)
    _ ≤ 1 := by norm_num

/-- The unbounded endpoint cell uses its left endpoint for the Frobenius
root: this quotient decreases throughout T ≥ 128. -/
theorem endpoint_tail_root_mono {L T G : ℝ} (hL : 128 ≤ L) (hLT : L ≤ T)
    (hG : 0 ≤ G) :
    Real.sqrt (G*T)/(2+2*T-11/4) ≤ Real.sqrt (G*L)/(2+2*L-11/4) := by
  have hL0 : 0 ≤ L := by linarith
  have hT0 : 0 ≤ T := hL0.trans hLT
  have hdL : 0 < 2+2*L-11/4 := by linarith
  have hdT : 0 < 2+2*T-11/4 := by linarith
  apply (div_le_div_iff₀ hdT hdL).mpr
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hdT.le)
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hG hT0), Real.sq_sqrt (mul_nonneg hG hL0)]
  have hcoef : 0 ≤ 4*L*T-(2-11/4)^2 := by
    have hprod := mul_le_mul hL hLT hL0 hL0
    nlinarith
  have heq : L*(2+2*T-11/4)^2-T*(2+2*L-11/4)^2 =
      (T-L)*(4*L*T-(2-11/4)^2) := by ring
  have hh := mul_nonneg hG (mul_nonneg (sub_nonneg.mpr hLT) hcoef)
  rw [← heq] at hh
  nlinarith only [hh]

noncomputable def endpointDenomReal (τ T : ℝ) : ℝ := 2+2*T-min τ T

theorem endpointDenomReal_pos {τ T : ℝ} (hT : 0 ≤ T) : 0 < endpointDenomReal τ T := by
  unfold endpointDenomReal
  linarith [min_le_right τ T]

theorem endpointDenomReal_mono {τ L T : ℝ} (hLT : L ≤ T) :
    endpointDenomReal τ L ≤ endpointDenomReal τ T := by
  unfold endpointDenomReal
  by_cases hτL : τ ≤ L
  · rw [min_eq_left hτL, min_eq_left (hτL.trans hLT)]
    linarith
  · rw [min_eq_right (le_of_not_ge hτL)]
    by_cases hτT : τ ≤ T
    · rw [min_eq_left hτT]
      linarith
    · rw [min_eq_right (le_of_not_ge hτT)]
      linarith

private theorem endpoint_terminal_ratio_long {τ L T : ℝ}
    (hτ : 0 ≤ τ) (hτL : τ ≤ L) (hLT : L ≤ T) :
    (2+T)/(2+2*T-τ)^2 ≤ (2+L)/(2+2*L-τ)^2 := by
  obtain ⟨a, ha, rfl⟩ := exists_nonneg_add_of_le hτL
  obtain ⟨d, hd, rfl⟩ := exists_nonneg_add_of_le hLT
  have hp : 0 < 2+2*(τ+a)-τ := by linarith
  have hp' : 0 < 2+2*(τ+a+d)-τ := by linarith
  rw [div_le_div_iff₀ (sq_pos_of_pos hp') (sq_pos_of_pos hp), ← sub_nonneg]
  ring_nf
  positivity

/-- The exact-r-star Schur lower bound leaves this decreasing terminal
quotient; hence a time cell can use its left endpoint. -/
theorem endpoint_terminal_ratio_mono {τ L T : ℝ} (hτ : 0 ≤ τ)
    (hL : 0 ≤ L) (hLT : L ≤ T) :
    (2+T)/(endpointDenomReal τ T)^2 ≤ (2+L)/(endpointDenomReal τ L)^2 := by
  have hT := hL.trans hLT
  by_cases hτL : τ ≤ L
  · simpa only [endpointDenomReal, min_eq_left hτL, min_eq_left (hτL.trans hLT)] using
      endpoint_terminal_ratio_long hτ hτL hLT
  have hLτ := le_of_not_ge hτL
  have hshort (x : ℝ) (hx : 0 ≤ x) (hxτ : x ≤ τ) :
      (2+x)/(endpointDenomReal τ x)^2 = 1/(2+x) := by
    rw [endpointDenomReal, min_eq_right hxτ, show 2+2*x-x = 2+x by ring]
    field_simp [show 2+x ≠ 0 by linarith]
  by_cases hτT : τ ≤ T
  · calc
      _ ≤ (2+τ)/(endpointDenomReal τ τ)^2 := by
        simpa only [endpointDenomReal, min_eq_left hτT, min_self] using
          endpoint_terminal_ratio_long hτ le_rfl hτT
      _ ≤ _ := by
        rw [hshort τ hτ le_rfl, hshort L hL hLτ]
        exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  · rw [hshort T hT (le_of_not_ge hτT), hshort L hL hLτ]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

end DrsConjecture
