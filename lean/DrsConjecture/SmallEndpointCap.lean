import DrsConjecture.SmallEndpointEstimates

namespace DrsConjecture

/-- Polynomial antiderivative of `(x+2δ)*(1-x/τ)^2`. Its use below is purely
algebraic: no integration theorem or numerical quadrature is assumed. -/
noncomputable def endpointCapPrimitive (δ τ x : ℝ) : ℝ :=
  x^2/2+2*δ*x-2*(x^3/3+δ*x^2)/τ+(x^4/4+2*δ*x^3/3)/τ^2

noncomputable def endpointCapArea (δ τ u : ℝ) : ℝ :=
  (min u δ)^2/2+δ*min u δ + endpointCapPrimitive δ τ (min τ (max 0 (u-δ)))

noncomputable def endpointDiscreteCap (c τ l : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, l * (((i:ℝ)+1)*l) * (c*max 0 (1-(i:ℝ)*l/τ))^2

theorem endpointCapPrimitive_increment {δ τ x y : ℝ}
    (hδ : 0 ≤ δ) (hτ : 0 < τ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ τ) :
    (y-x)*(x+2*δ)*(1-y/τ)^2 ≤ endpointCapPrimitive δ τ y-endpointCapPrimitive δ τ x := by
  let d := y-x
  let w := τ-y
  have hd : 0 ≤ d := sub_nonneg.mpr hxy
  have hw : 0 ≤ w := sub_nonneg.mpr hy
  have hid : τ^2 * (endpointCapPrimitive δ τ y-endpointCapPrimitive δ τ x-
      (y-x)*(x+2*δ)*(1-y/τ)^2) =
      (x+2*δ)*(w*d^2+d^3/3) + w^2*d^2/2+w*d^3/3+d^4/12 := by
    dsimp only [endpointCapPrimitive, d, w]
    field_simp [hτ.ne']
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right (a := τ^2)
  · rw [hid]
    positivity
  · exact sq_pos_of_pos hτ

theorem endpointCapPrimitive_mono {δ τ x y : ℝ}
    (hδ : 0 ≤ δ) (hτ : 0 < τ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ τ) :
    endpointCapPrimitive δ τ x ≤ endpointCapPrimitive δ τ y := by
  have h := endpointCapPrimitive_increment hδ hτ hx hxy hy
  have hn : 0 ≤ (y-x)*(x+2*δ)*(1-y/τ)^2 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (by linarith)) (sq_nonneg _)
  linarith

theorem endpointCapArea_mono {δ τ u v : ℝ} (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (hu : 0 ≤ u) (huv : u ≤ v) : endpointCapArea δ τ u ≤ endpointCapArea δ τ v := by
  have hx0 : 0 ≤ min u δ := le_min hu hδ
  have hxy : min u δ ≤ min v δ := min_le_min_right _ huv
  have hy0 := hx0.trans hxy
  have hz0 : 0 ≤ min τ (max 0 (u-δ)) := le_min hτ.le (le_max_left _ _)
  have hzle : min τ (max 0 (u-δ)) ≤ min τ (max 0 (v-δ)) :=
    min_le_min_left _ (max_le_max_left _ (by linarith))
  have hP := endpointCapPrimitive_mono hδ hτ hz0 hzle (min_le_left _ _)
  have hsq := (sq_le_sq₀ hx0 hy0).mpr hxy
  have hlin := mul_le_mul_of_nonneg_left hxy hδ
  unfold endpointCapArea
  linarith only [hP, hsq, hlin]

theorem endpointCapArea_zero (δ τ : ℝ) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) :
    endpointCapArea δ τ 0 = 0 := by
  simp [endpointCapArea, endpointCapPrimitive, min_eq_left hδ,
    max_eq_left (by linarith : -δ ≤ 0), min_eq_right hτ]

theorem endpointCapArea_low {δ τ u : ℝ} (hτ : 0 ≤ τ) (hu : u ≤ δ) :
    endpointCapArea δ τ u = u^2/2+δ*u := by
  simp [endpointCapArea, endpointCapPrimitive, min_eq_left hu,
    max_eq_left (sub_nonpos.mpr hu), min_eq_right hτ]

theorem endpointCapArea_mid {δ τ u : ℝ} (hu : δ ≤ u) (huτ : u-δ ≤ τ) :
    endpointCapArea δ τ u = 3*δ^2/2+endpointCapPrimitive δ τ (u-δ) := by
  rw [endpointCapArea, min_eq_right hu, max_eq_right (sub_nonneg.mpr hu), min_eq_right huτ]
  ring

/-- Algebraic rectangle comparison for the full shifted cap. It remains
valid when a step crosses the shift boundary. -/
theorem endpointCapArea_increment {δ τ l t : ℝ} (hl : 0 ≤ l) (hlδ : l ≤ δ)
    (hτ : 0 < τ) (ht : 0 ≤ t) :
    l*(t+l)*(max 0 (1-t/τ))^2 ≤ endpointCapArea δ τ (t+l)-endpointCapArea δ τ t := by
  have hδ := hl.trans hlδ
  by_cases htτ : τ ≤ t
  · rw [max_eq_left (by have := (one_le_div hτ).mpr htτ; linarith), zero_pow (by decide), mul_zero]
    exact sub_nonneg.mpr (endpointCapArea_mono hδ hτ ht (by linarith))
  have htτ' : t ≤ τ := le_of_not_ge htτ
  have ha0 : 0 ≤ 1-t/τ := sub_nonneg.mpr ((div_le_one hτ).mpr htτ')
  have ha1 : (1-t/τ)^2 ≤ 1 := by
    have hdiv := div_nonneg ht hτ.le
    nlinarith
  rw [max_eq_right ha0]
  have hleft : l*(t+l)*(1-t/τ)^2 ≤ l*(t+l) := by
    simpa using mul_le_mul_of_nonneg_left ha1 (mul_nonneg hl (add_nonneg ht hl))
  by_cases huδ : t+l ≤ δ
  · rw [endpointCapArea_low hτ.le huδ, endpointCapArea_low hτ.le (by linarith)]
    have hextra := mul_nonneg hl (show 0 ≤ δ-l/2 by linarith)
    nlinarith only [hleft, hextra]
  have huδ' : δ ≤ t+l := le_of_not_ge huδ
  have huτ : t+l-δ ≤ τ := by linarith
  have hb0 : 0 ≤ 1-(t+l-δ)/τ := sub_nonneg.mpr ((div_le_one hτ).mpr huτ)
  have hab : (1-t/τ)^2 ≤ (1-(t+l-δ)/τ)^2 := by
    apply (sq_le_sq₀ ha0 hb0).mpr
    have hdiv := div_le_div_of_nonneg_right (show t+l-δ ≤ t by linarith) hτ.le
    linarith
  by_cases hδt : δ ≤ t
  · rw [endpointCapArea_mid huδ' huτ, endpointCapArea_mid hδt (by linarith)]
    have hp := endpointCapPrimitive_increment hδ hτ (sub_nonneg.mpr hδt)
      (show t-δ ≤ t+l-δ by linarith) huτ
    have hcoef : l*(t+l) ≤ l*(t+δ) := mul_le_mul_of_nonneg_left (by linarith) hl
    have hrect := mul_le_mul hcoef hab (sq_nonneg _) (mul_nonneg hl (add_nonneg ht hδ))
    nlinarith only [hp, hrect]
  · have htδ : t ≤ δ := le_of_not_ge hδt
    rw [endpointCapArea_mid huδ' huτ, endpointCapArea_low hτ.le htδ]
    have hp := endpointCapPrimitive_increment hδ hτ (le_refl (0:ℝ))
      (sub_nonneg.mpr huδ') huτ
    have hP0 : endpointCapPrimitive δ τ 0 = 0 := by simp [endpointCapPrimitive]
    rw [hP0, sub_zero] at hp
    have hcoef : (t+l-δ)*(t+l) ≤ (t+l-δ)*(2*δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr huδ')
    have hrect := mul_le_mul hcoef hab (sq_nonneg _)
      (mul_nonneg (sub_nonneg.mpr huδ') (by linarith : 0 ≤ 2*δ))
    have hlin : (δ-t)*(t+l)*(1-t/τ)^2 ≤ (δ-t)*(t+l) := by
      simpa using mul_le_mul_of_nonneg_left ha1
        (mul_nonneg (sub_nonneg.mpr htδ) (add_nonneg ht hl))
    have hlin' : (δ-t)*(t+l) ≤ 3*δ^2/2-(t^2/2+δ*t) := by
      have h1 := mul_nonneg (sub_nonneg.mpr htδ) (show 0 ≤ δ-l by linarith)
      nlinarith [sq_nonneg (δ-t)]
    nlinarith only [hp, hrect, hlin, hlin']

/-- Exact telescoping of the algebraic cap increments. -/
theorem endpoint_discrete_cap_area {δ τ l c : ℝ} (hl : 0 ≤ l) (hlδ : l ≤ δ)
    (hτ : 0 < τ) (n : ℕ) :
    endpointDiscreteCap c τ l n ≤ c^2*endpointCapArea δ τ ((n:ℝ)*l) := by
  have hδ := hl.trans hlδ
  induction n with
  | zero => simp [endpointDiscreteCap, endpointCapArea_zero δ τ hδ hτ.le]
  | succ n ih =>
    have hc := endpointCapArea_increment hl hlδ hτ (mul_nonneg (Nat.cast_nonneg n) hl)
    have hm := mul_le_mul_of_nonneg_left hc (sq_nonneg c)
    have heq : ((n+1:ℕ):ℝ)*l = (n:ℝ)*l+l := by push_cast; ring
    rw [heq]
    rw [endpointDiscreteCap, Finset.sum_range_succ]
    change endpointDiscreteCap c τ l n + _ ≤ _
    nlinarith only [ih, hm]

theorem endpoint_discrete_cap_quadratic {δ τ l c : ℝ} (hl : 0 ≤ l) (hlδ : l ≤ δ)
    (hτ : 0 < τ) (n : ℕ) :
    endpointDiscreteCap c τ l n ≤ c^2*((n:ℝ)*l)*((n:ℝ)*l+δ)/2 := by
  have hfinite (k : ℕ) : endpointDiscreteCap c τ l k ≤
      c^2*((k:ℝ)*l)*((k:ℝ)*l+l)/2 := by
    induction k with
    | zero => simp [endpointDiscreteCap]
    | succ k ih =>
      have ht : 0 ≤ (k:ℝ)*l := mul_nonneg (Nat.cast_nonneg _) hl
      have hw : max 0 (1-(k:ℝ)*l/τ) ≤ 1 := max_le (by norm_num) (by have hh := div_nonneg ht hτ.le; linarith)
      have hsq := (sq_le_sq₀ (le_max_left _ _) (by norm_num : (0:ℝ) ≤ 1)).mpr hw
      have hm := mul_le_mul_of_nonneg_left hsq
        (mul_nonneg (mul_nonneg hl (mul_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ)+1) hl)) (sq_nonneg c))
      rw [endpointDiscreteCap, Finset.sum_range_succ]
      change endpointDiscreteCap c τ l k + _ ≤ _
      push_cast
      nlinarith only [ih, hm]
  apply (hfinite n).trans
  have hm := mul_le_mul_of_nonneg_left (show (n:ℝ)*l+l ≤ (n:ℝ)*l+δ by linarith)
    (mul_nonneg (sq_nonneg c) (mul_nonneg (Nat.cast_nonneg n) hl))
  linarith only [hm]

noncomputable def endpointCapReal (c δ τ u : ℝ) : ℝ :=
  min (c^2*endpointCapArea δ τ u) (c^2*u*(u+δ)/2)

theorem endpoint_discrete_cap_bound {δ τ l c : ℝ} (hl : 0 ≤ l) (hlδ : l ≤ δ)
    (hτ : 0 < τ) (n : ℕ) :
    endpointDiscreteCap c τ l n ≤ endpointCapReal c δ τ ((n:ℝ)*l) :=
  le_min (endpoint_discrete_cap_area hl hlδ hτ n) (endpoint_discrete_cap_quadratic hl hlδ hτ n)

theorem endpointCapReal_mono {c δ τ u v : ℝ} (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (hu : 0 ≤ u) (huv : u ≤ v) : endpointCapReal c δ τ u ≤ endpointCapReal c δ τ v := by
  apply min_le_min
  · exact mul_le_mul_of_nonneg_left (endpointCapArea_mono hδ hτ hu huv) (sq_nonneg c)
  · have hp := mul_le_mul huv (show u+δ ≤ v+δ by linarith) (by linarith : 0 ≤ u+δ) (hu.trans huv)
    have hh := mul_le_mul_of_nonneg_left hp (sq_nonneg c)
    nlinarith only [hh]

theorem endpointCapReal_nonneg {c δ τ u : ℝ} (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (hu : 0 ≤ u) : 0 ≤ endpointCapReal c δ τ u := by
  have ha := endpointCapArea_mono hδ hτ (le_refl (0:ℝ)) hu
  rw [endpointCapArea_zero δ τ hδ hτ.le] at ha
  exact le_min (mul_nonneg (sq_nonneg _) ha) (by positivity)

noncomputable def endpointDensityReal (c δ τ a b : ℝ) : ℝ :=
  if a = 0 then c^2*(b+2*δ)/2
  else min (c^2*(b+2*δ)/2) (endpointCapReal c δ τ (b+δ)/a)

/-- The cap at the end of a uniform step is controlled by the density of
every mesh cell that intersects that step. -/
theorem endpoint_discrete_density {c δ τ l a b x : ℝ} (hl : 0 < l) (hlδ : l ≤ δ)
    (hτ : 0 < τ) (ha : 0 ≤ a) (n : ℕ) (hn : 0 < n)
    (hx0 : (n:ℝ)*l-l ≤ x) (hx1 : x ≤ (n:ℝ)*l) (hax : a ≤ x) (hxb : x ≤ b) :
    endpointDiscreteCap c τ l n / ((n:ℝ)*l) ≤ endpointDensityReal c δ τ a b := by
  have hδ := hl.le.trans hlδ
  have hu : 0 < (n:ℝ)*l := mul_pos (by exact_mod_cast hn) hl
  have hquad : endpointDiscreteCap c τ l n / ((n:ℝ)*l) ≤ c^2*(b+2*δ)/2 := by
    apply (div_le_iff₀ hu).mpr
    apply (endpoint_discrete_cap_quadratic hl.le hlδ hτ n).trans
    have htime : (n:ℝ)*l+δ ≤ b+2*δ := by linarith
    have hm := mul_le_mul_of_nonneg_left htime (mul_nonneg (sq_nonneg c) hu.le)
    nlinarith only [hm]
  unfold endpointDensityReal
  split_ifs with hz
  · exact hquad
  · apply le_min hquad
    have ha0 : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
    have hau : a ≤ (n:ℝ)*l := hax.trans hx1
    have huv : (n:ℝ)*l ≤ b+δ := by linarith
    have hcap := (endpoint_discrete_cap_bound (c := c) hl.le hlδ hτ n).trans
      (endpointCapReal_mono hδ hτ hu.le huv)
    have hcap0 := endpointCapReal_nonneg (c := c) hδ hτ (hu.le.trans huv)
    exact (div_le_div_of_nonneg_right hcap hu.le).trans
      (div_le_div_of_nonneg_left hcap0 ha0 hau)

theorem endpointCapArea_saturated {δ τ u : ℝ} (hτ : 0 ≤ τ) (hu : τ+δ ≤ u) :
    endpointCapArea δ τ u = 3*δ^2/2+endpointCapPrimitive δ τ τ := by
  unfold endpointCapArea
  rw [min_eq_right (by linarith : δ ≤ u), max_eq_right (by linarith : 0 ≤ u-δ),
    min_eq_left (by linarith : τ ≤ u-δ)]
  ring

theorem endpointCapReal_saturated {c δ τ E u : ℝ} (hτ : 0 ≤ τ) (hE : τ+δ ≤ E)
    (hquad : endpointCapArea δ τ E ≤ E*(E+δ)/2) (hu : E ≤ u) :
    endpointCapReal c δ τ u ≤ endpointCapReal c δ τ E := by
  have hq := mul_le_mul_of_nonneg_left hquad (sq_nonneg c)
  have he : endpointCapReal c δ τ E = c^2*endpointCapArea δ τ E := by
    apply min_eq_left
    nlinarith only [hq]
  rw [he]
  apply (min_le_left _ _).trans
  rw [endpointCapArea_saturated hτ (hE.trans hu), endpointCapArea_saturated hτ hE]

/-- All prefix caps, including arbitrarily long trajectories, lie below a
saturated endpoint cap. -/
theorem endpoint_cap_before_saturated_end {c δ τ l E : ℝ}
    (hl : 0 ≤ l) (hlδ : l ≤ δ) (hτ : 0 < τ)
    (hE : τ+δ ≤ E) (hquad : endpointCapArea δ τ E ≤ E*(E+δ)/2) (n : ℕ) :
    endpointDiscreteCap c τ l n ≤ endpointCapReal c δ τ E := by
  apply (endpoint_discrete_cap_bound hl hlδ hτ n).trans
  by_cases hn : (n:ℝ)*l ≤ E
  · exact endpointCapReal_mono (hl.trans hlδ) hτ (mul_nonneg (Nat.cast_nonneg _) hl) hn
  · exact endpointCapReal_saturated hτ.le hE hquad (le_of_not_ge hn)

theorem endpoint_cap_1024_saturation :
    (11/4:ℝ)+1/64 ≤ 1024 ∧
      endpointCapArea (1/64) (11/4) 1024 ≤ 1024*(1024+1/64)/2 := by
  constructor
  · norm_num
  · norm_num [endpointCapArea, endpointCapPrimitive]

end DrsConjecture
