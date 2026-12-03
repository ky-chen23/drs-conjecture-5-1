import DrsConjecture.SmallStarPolynomials
import DrsConjecture.WeightedRows
import DrsConjecture.TailDeterminant

namespace DrsConjecture.SmallStarAnalytic

noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The first horizon crossing 3, including the integral boundary case. -/
theorem crossing {l : ℝ} (hl : 0 < l) (hi : l ≤ 1/3) :
    let n := ⌈3/l⌉₊
    9 ≤ n ∧ 3 ≤ (n:ℝ)*l ∧ ((n-1 : ℕ):ℝ)*l < 3 := by
  intro n
  have ha : 3/l ≤ (n:ℝ) := Nat.le_ceil _
  have h8 : (8:ℝ) < 3/l := (lt_div_iff₀ hl).mpr (by linarith)
  have hn : 8 < n := Nat.lt_ceil.mpr (by exact_mod_cast h8)
  exact ⟨hn, (div_le_iff₀ hl).mp ha, (lt_div_iff₀ hl).mp (Nat.lt_ceil.mp (by omega : n-1<n))⟩

/-- Completing any of the positive Hilbert-space pivots. -/
theorem complete_square {a : ℝ} (ha : 0 < a) (u z : H) :
    a*‖u‖^2 + 2*inner ℝ u z + ‖z‖^2/a = ‖a • u+z‖^2/a := by
  field_simp [ha.ne']
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_right, real_inner_comm]
  ring

def D (x t : ℝ) := delta x t / V x t
def scaledPivot (x t : ℝ) := pivot x t / (4*rho*delta x t)
def p (x t w : ℝ) := 1-(1+x-w)/(2*D x t)

private theorem interval_pos {x t w : ℝ} (hx : 0 < x)
    (hc : x ≤ 1/9 ∨ (x = 1/8 ∧ t = 0)) (ht : 0 ≤ t ∧ t ≤ 1)
    (hw : x ≤ w ∧ w ≤ 1) :
    0 < delta x t ∧ 0 < pivot x t ∧ 0 < offGap x t ∧ 0 < rowAction x w t := by
  have hx1 : x < 1 := by rcases hc with h|⟨h,_⟩ <;> linarith
  let y := (w-x)/(1-x)
  have hy : 0 ≤ y ∧ y ≤ 1 := ⟨div_nonneg (sub_nonneg.mpr hw.1) (by linarith),
    (div_le_one (by linarith : 0 < 1-x)).mpr (by linarith [hw.2])⟩
  have he : x+(1-x)*y = w := by dsimp [y]; field_simp [(sub_pos.mpr hx1).ne']; ring
  rcases hc with h|⟨rfl,rfl⟩
  · generalize hu : 9*x = u
    have hu' : 0 ≤ u ∧ u ≤ 1 := by constructor <;> linarith
    have hux : u/9=x := by linarith
    exact ⟨hux ▸ delta_bulk u y t hu' hy ht, hux ▸ pivot_bulk u y t hu' hy ht,
      hux ▸ offGap_bulk u y t hu' hy ht, by simpa only [hux, he] using rowAction_bulk u y t hu' hy ht⟩
  · exact ⟨delta_eight, pivot_eight, offGap_eight, he ▸ rowAction_eight y hy⟩

/-- The scalar conditions in the physical coordinates x = 1/k, L = kλ. -/
theorem star_parameter_signs {k : ℕ} {l : ℝ} (hk : 8 ≤ k) (hl : 0 < l)
    (hl3 : l ≤ 1/3) (hstart : 3 ≤ ((k:ℝ)+1)*l) (hprev : (k:ℝ)*l ≤ 3) :
    let x : ℝ := 1/k
    let t : ℝ := (((k:ℝ)+1)*l-3)/(3*x)
    (∀ w, x ≤ w → w ≤ 1 → 0 < rowAction x w t) ∧
    0 < delta x t ∧ 0 < pivot x t ∧ 0 < offGap x t ∧
    (k:ℝ)*l = V x t / U x := by
  intro x t
  have hkr : (8:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hx : 0 < x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := (div_le_one hk0).mpr (by linarith)
  have hxk : x*(k:ℝ) = 1 := by dsimp [x]; field_simp
  have ht : 0 ≤ t ∧ t ≤ 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hstart) (by positivity)
    · apply (div_le_one (by positivity : 0 < 3*x)).mpr
      have h : l ≤ 3*x := by apply (le_of_mul_le_mul_right ?_ hk0); nlinarith only [hprev, hxk]
      linarith only [hprev, h]
  have hc : x ≤ 1/9 ∨ (x = 1/8 ∧ t = 0) := by
    rcases eq_or_lt_of_le hk with h | h
    · subst k
      have he : l=1/3 := by norm_num at hstart; linarith
      right; norm_num [x, t, he]
    · left
      have h9 : (9:ℝ) ≤ k := by exact_mod_cast h
      dsimp only [x]; exact one_div_le_one_div_of_le (by norm_num) h9
  have hs (w : ℝ) (hw : x ≤ w) (hi : w ≤ 1) := interval_pos hx hc ht ⟨hw, hi⟩
  have hz := hs x le_rfl hx1
  refine ⟨fun w hw hi => (hs w hw hi).2.2.2, hz.1, hz.2.1, hz.2.2.1, ?_⟩
  unfold V U
  dsimp only [t, x]
  field_simp [hk0.ne', show (1:ℝ)*k+1 ≠ 0 by positivity, show (k:ℝ)+1 ≠ 0 by positivity]
  ring

/-- The harmonic sum in an off-diagonal entry is nonnegative. The product
of the two rank-one factors may have either sign. -/
theorem off_diagonal_neg {k l m i x t a e pi pj : ℝ}
    (hk : 0 < k) (hl : 0 ≤ l) (hm : 0 < m) (hmK : m ≤ k) (hi : 0 ≤ i)
    (ha : 0 < a) (he : 0 ≤ e)
    (hD : 0 < D x t) (hhalf : D x t ≤ 1/2) (hsmall : x ≤ 2*D x t)
    (hpi : 1 - 1/(2*D x t) ≤ pi ∧ pi ≤ 1-x/(2*D x t))
    (hpj : 1 - 1/(2*D x t) ≤ pj ∧ pj ≤ 1-x/(2*D x t))
    (hgap : (1-x/(2*D x t))*(1/(2*D x t)-1) < a) :
    -(1+i*l)/m-e-pi*pj/(k*a) < 0 := by
  let lo := 1-1/(2*D x t)
  let hi' := 1-x/(2*D x t)
  have hlo : lo ≤ 0 := by unfold lo; rw [sub_nonpos, le_div_iff₀ (by positivity)]; linarith
  have hhi : 0 ≤ hi' := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hsmall)
  have hp : lo*hi' ≤ pi*pj := by
    by_cases hp : 0 ≤ pi
    · exact (mul_le_mul_of_nonpos_left hpi.2 hlo).trans
        (by simpa [lo, mul_comm] using mul_le_mul_of_nonneg_right hpj.1 hp)
    · exact (mul_le_mul_of_nonneg_right hpi.1 hhi).trans
        (mul_le_mul_of_nonpos_left hpj.2 (le_of_not_ge hp))
  have hneg : -a < pi*pj := by dsimp [lo, hi'] at hp; linarith only [hp, hgap]
  have h1 : 1/k ≤ (1+i*l)/m := by
    apply (div_le_div_iff₀ hk hm).mpr
    nlinarith [mul_nonneg (mul_nonneg hi hl) hk.le]
  have h2 : -(1/k) < pi*pj/(k*a) := by
    apply (lt_div_iff₀ (mul_pos hk ha)).mpr
    calc -(1/k)*(k*a) = -a := by field_simp
         _ < _ := hneg
  rw [neg_div]
  linarith only [h1, h2, he]

end
end DrsConjecture.SmallStarAnalytic
