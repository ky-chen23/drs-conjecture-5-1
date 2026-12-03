import DrsConjecture.StarGeometry

namespace DrsConjecture.SmallStarAnalytic
noncomputable section

def avgTail (x w : ℝ) :=
  (mean₁ w+x)/2 - (3/4)*(2*mean₂ x w+3*x*mean₁ w+x^2)/6

def avgProduct (g x w : ℝ) := g-(g*(3/4)+1)*mean₁ w+(3/4)*mean₂ x w

def avgRank (x t : ℝ) :=
  let d := delta x t
  let v := V x t
  ((2*d-(1+x)*v)*((1+x)/2-(3/4)*(1+x)*(2+x)/6) +
    v*((1+x)*(2+x)/6-(3/4)*(1+x)^2/4))/(2*d)

namespace Band
variable {k : ℕ} (B : Band k)

private theorem sum_tail (i : Fin k) :
    (∑ j, suffixEntry i j*B.v j) = B.m i*tailMean B.x (B.w i) := by
  simp only [v, w, suffixEntry, Fin.le_def, ite_mul, one_mul, zero_mul]
  rw [fin_sum_from i (fun j => witness (position B.x j))]
  exact suffix_witness (by simpa only [mul_comm] using B.xk) i.isLt.le

private theorem bv (j : Fin k) :
    B.b j*B.v j = 2*(B.g-B.w j)*(1-(3/4)*B.w j) := by
  have h := (B.xpos.trans_le (B.wrange j).1).ne'
  unfold b v witness
  field_simp [h]

private theorem sum_bv (i : Fin k) :
    (∑ j, suffixEntry j i*(B.b j*B.v j)) = 2*((i:ℝ)+1)*avgProduct B.g B.x (B.w i) := by
  simp only [B.bv, w, Fin.le_def, suffixEntry, ite_mul, one_mul, zero_mul]
  rw [fin_sum_through i (fun j => 2*(B.g-position B.x j)*(1-(3/4)*position B.x j))]
  have eq (j : ℕ) : 2*(B.g-position B.x j)*(1-3/4*position B.x j) =
      2*B.g+(-(3/2)*B.g-2)*position B.x j+(3/2)*(position B.x j)^2 := by ring
  simp_rw [eq, prefix_quadratic]
  unfold avgProduct
  ring

private theorem sum_harmonic (i : Fin k) :
    (∑ s, suffixEntry s i*((1/(2*B.C*B.m s))*(∑ j, suffixEntry s j*B.v j))) =
      ((i:ℝ)+1)/(2*B.C)*avgTail B.x (B.w i) := by
  simp_rw [B.sum_tail]
  have eq (s : Fin k) : 1/(2*B.C*B.m s)*(B.m s*tailMean B.x (B.w s)) =
      tailMean B.x (B.w s)/(2*B.C) := by field_simp [(B.mpos s).ne']
  simp_rw [eq]
  simp only [w, Fin.le_def, suffixEntry, ite_mul, one_mul, zero_mul]
  rw [fin_sum_through i (fun j => tailMean B.x (position B.x j)/(2*B.C)), ← Finset.sum_div]
  have he (w : ℝ) : tailMean B.x w =
      (B.x/2-B.x^2/8)+(1/2-3*B.x/8)*w+(-1/4)*w^2 := by unfold tailMean; ring
  simp_rw [he, prefix_quadratic]
  unfold avgTail
  ring

private theorem sum_pv :
    (∑ j, B.p' j*B.v j) = (k:ℝ)*avgRank B.x B.t := by
  let e := 1/(2*D B.x B.t)
  let a := 1-(1+B.x)*e
  have h (j : Fin k) : B.p' j*B.v j =
      a*B.w j+(e-3/4*a)*(B.w j)^2+(-3/4*e)*(B.w j)^3 := by
    unfold p' v witness p a e
    ring
  simp_rw [h, w]
  rw [Fin.sum_univ_eq_sum_range (fun j => a*position B.x j+
      (e-3/4*a)*(position B.x j)^2+(-3/4*e)*(position B.x j)^3), full_cubic
        (by simpa only [mul_comm] using B.xk)]
  unfold avgRank a e D
  field_simp [B.delta_pos.ne', B.V_pos.ne']
  ring

/-- The row action, scaled by a strictly positive common denominator. -/
theorem row_identity (i : Fin k) :
    (2*V B.x B.t*U B.x*delta B.x B.t*pivot B.x B.t) *
      (∑ j, schur B.l B.C B.A B.m B.b B.p' i j*B.v j) = rowAction B.x (B.w i) B.t := by
  rw [schur_mul, B.sum_tail, B.sum_bv, B.sum_harmonic, B.sum_pv]
  have hm : B.m i = (k:ℝ)*B.w i := by rw [B.wx]; linear_combination (-(B.m i))*B.xk
  have hi : (i:ℝ)+1 = (k:ℝ)*(1+B.x-B.w i) := by unfold w position; linear_combination (-(1+(i:ℝ)))*B.xk
  rw [hm, hi]
  have hL := B.l_eq
  rw [hL]
  have hc : B.x*(k:ℝ)=1 := B.xk
  generalize hx : B.x = x at *
  -- Keep the four scalar polynomials opaque while clearing the Schur pivots.
  unfold b v witness C A p' g
  rw [hx]
  unfold rowAction tailMean avgProduct avgTail mean₁ mean₂ avgRank p D scaledPivot
  have hd := B.delta_pos
  have hv := B.V_pos
  have hu := B.U_pos
  have hP := B.pivot_pos
  rw [hx] at hd hv hu hP
  have hw := (B.xpos.trans_le (B.wrange i).1).ne'
  generalize hw' : B.w i = w₀ at hw ⊢
  generalize hd' : delta x B.t = d at hd ⊢
  generalize hv' : V x B.t = v₀ at hv ⊢
  generalize hu' : U x = u₀ at hu ⊢
  generalize hP' : pivot x B.t = P at hP ⊢
  have hx' : x = 1/(k:ℝ) := by rw [← hx]; rfl
  rw [hx']
  field_simp [B.kpos.ne', hv.ne', hu.ne', hd.ne', hP.ne', hw, show rho ≠ 0 by norm_num [rho]]
  ring

theorem schur_nonneg (z : Fin k → H) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    0 ≤ gramQuadF (schur B.l B.C B.A B.m B.b B.p') z := by
  refine gramQuadF_nonneg_of_weighted_rows _ B.v (schur_symm B.l B.C B.A B.m B.b B.p')
    (fun i j h => (B.off_neg i j h).le) B.vpos (fun i => ?_) z
  have h := (B.parameters.1 (B.w i) (B.wrange i).1 (B.wrange i).2)
  rw [← B.row_identity] at h
  have hs : 0 < 2*V B.x B.t*U B.x*delta B.x B.t*pivot B.x B.t :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) B.V_pos) B.U_pos) B.delta_pos) B.pivot_pos
  exact (pos_of_mul_pos_right h hs.le).le

end Band
end
end DrsConjecture.SmallStarAnalytic
