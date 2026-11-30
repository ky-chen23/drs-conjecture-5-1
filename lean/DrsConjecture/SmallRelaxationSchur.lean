import DrsConjecture.TailDeterminant

namespace DrsConjecture

/-- Numerator and positive denominator of the three-point terminal Schur complement. -/
def smallKappaNum (T r : ℝ) : ℝ :=
  T^3 + (10-2*r)*T^2 + 2*(11-3*r-r^2)*T + 2*(8-(1+r)^2)

def smallKappaDen (T r : ℝ) : ℝ :=
  T^3 + (10+r)*T^2 + (22+4*r)*T + 14 + 4*r

noncomputable def smallKappa (T r : ℝ) : ℝ := smallKappaNum T r / smallKappaDen T r

theorem smallKappaDen_pos {T r : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r) : 0 < smallKappaDen T r := by
  unfold smallKappaDen
  positivity

/-- The terminal lower bound holds up to and including the exact threshold;
the constant term at the threshold is zero. -/
theorem smallKappa_lower {T r : ℝ} (hT : 0 ≤ T) (hr0 : 0 ≤ r)
    (hr : r ≤ 2 * Real.sqrt 2 - 1) : 2*T ≤ 5*(2+T)*smallKappa T r := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hcap : r ≤ 11/6 := by nlinarith [Real.sqrt_nonneg 2]
  have hsq : (1+r)^2 ≤ 8 := by
    have h := sq_le_sq' (by nlinarith [Real.sqrt_nonneg 2] : -(2 * Real.sqrt 2) ≤ 1+r)
      (by linarith : 1+r ≤ 2 * Real.sqrt 2)
    nlinarith
  have h0 : 0 ≤ 20*(8-(1+r)^2) := by linarith
  have h1 : 0 ≤ 262-88*r-30*r^2 := by nlinarith
  have h2 : 0 ≤ 166-58*r-10*r^2 := by nlinarith
  have h3 : 0 ≤ 40-12*r := by linarith
  unfold smallKappa
  rw [← mul_div_assoc, le_div_iff₀ (smallKappaDen_pos hT hr0)]
  unfold smallKappaDen smallKappaNum
  nlinarith only [h0, mul_nonneg h1 hT, mul_nonneg h2 (sq_nonneg T),
    mul_nonneg h3 (pow_nonneg hT 3), pow_nonneg hT 4]


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Eliminate the two vector variables of a real symmetric three-point form
by completing squares. The remaining coefficient acts on the anchor q. -/
private theorem schur_three (q a c : H) (A B C D : ℝ)
    (hC : 0 < C) (hA : 0 < A-B^2/C) :
    (1-D^2/C-(1-B*D/C)^2/(A-B^2/C))*‖q‖^2 ≤
      ‖q‖^2 + A*‖a‖^2 + C*‖c‖^2 + 2*inner ℝ q a +
        2*B*inner ℝ a c + 2*D*inner ℝ q c := by
  let P := A-B^2/C
  let F := 1-B*D/C
  have hP : 0 < P := hA
  have hfirst := mul_nonneg hC.le (sq_nonneg ‖c + (B/C) • a + (D/C) • q‖)
  have hsecond := mul_nonneg hP.le (sq_nonneg ‖a + (F/P) • q‖)
  have expand (x y : H) (b : ℝ) : ‖x + b • y‖^2 =
      ‖x‖^2 + 2*b*inner ℝ x y + b^2*‖y‖^2 := by
    rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right]
    ring
  rw [expand, expand, inner_add_left, real_inner_smul_left] at hfirst
  rw [expand] at hsecond
  rw [real_inner_comm a c, real_inner_comm q c, real_inner_comm q a] at hfirst
  rw [real_inner_comm q a] at hsecond
  change (1-D^2/C-F^2/P)*‖q‖^2 ≤ _
  have heq : (‖q‖^2 + A*‖a‖^2 + C*‖c‖^2 + 2*inner ℝ q a +
        2*B*inner ℝ a c + 2*D*inner ℝ q c) - (1-D^2/C-F^2/P)*‖q‖^2 =
      C * (‖c‖^2 + 2*(B/C)*inner ℝ a c + (B/C)^2*‖a‖^2 +
        2*(D/C)*(inner ℝ q c + B/C*inner ℝ q a) + (D/C)^2*‖q‖^2) +
      P * (‖a‖^2 + 2*(F/P)*inner ℝ q a + (F/P)^2*‖q‖^2) := by
    field_simp [ne_of_gt hC, ne_of_gt hP]
    dsimp only [P,F]
    field_simp [ne_of_gt hC]
    ring
  linarith only [heq, hfirst, hsecond]

/-- The quadratic part of the three-point terminal identity controls its anchor
in every real inner product space. -/
theorem small_terminal_schur (q a c : H) {T r : ℝ} (hT : 0 ≤ T) (hr : 0 < r) :
    let k := 4*(1+T)/(2+T)
    smallKappa T r * ‖q‖^2 ≤ ‖q + a - (k/2) • c‖^2 +
      ((3*T+4)/r)*‖a‖^2 + k*(1-(1+T)/r)*inner ℝ a c +
      (2*(1+T)/r-k^2/4)*‖c‖^2 := by
  intro k
  let A := 1+(3*T+4)/r
  let B := -(k/2)*((1+T)/r)
  let C := 2*(1+T)/r
  let D := -(k/2)
  have h1 : 0 < 1+T := by linarith
  have h2 : 0 < 2+T := by linarith
  have hd := smallKappaDen_pos hT hr.le
  have hC : 0 < C := by dsimp only [C]; positivity
  have hpivot : A-B^2/C = smallKappaDen T r / ((2+T)^2*r) := by
    dsimp only [A,B,C,k,smallKappaDen]
    field_simp [hr.ne',h1.ne',h2.ne']
    ring
  have hA : 0 < A-B^2/C := by rw [hpivot]; positivity
  have hcoeff : 1-D^2/C-(1-B*D/C)^2/(A-B^2/C) = smallKappa T r := by
    rw [hpivot]
    unfold smallKappa
    dsimp only [B,C,D,k]
    field_simp [hr.ne',h1.ne',h2.ne',hd.ne']
    unfold smallKappaDen smallKappaNum
    ring
  have h := schur_three q a c A B C D hC hA
  rw [hcoeff] at h
  rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left, real_inner_smul_right,
    real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  dsimp only [A,B,C,D] at h
  linarith only [h]


/-- At every iterate the actual energy pays for the terminal anchor with
coefficient κ, including times below the scaled-potential terminal threshold. -/
theorem small_terminal_energy (C : CanonicalDrs H) (i : ℕ) :
    let T := (i : ℝ)*C.lam
    smallKappa T C.r * ‖C.x i - (T+2) • C.d i‖^2 ≤
      E_pot C i - 4*(1+T)*(C.f (C.y i)+C.g (C.y i)) := by
  intro T
  let x := C.x i
  let y := C.y i
  let d := C.d i
  let a := C.a i
  let c := C.grad y
  let r := C.r
  let q := x - (T+2) • d
  let k := 4*(1+T)/(2+T)
  have hr : 0 < r := C.hr
  have hT : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) C.hlam.le
  have ht2 : 0 < 2+T := by linarith
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hxy : y = x-d := by dsimp [y,x,d]; rw [C.hd_def]; abel
  have hξ : C.ξ i = d-a := by dsimp [d,a]; rw [C.d_eq_a_add_xi]; abel
  have s₀ := sub_nonneg.mpr (C.J_cocoercive x)
  have s₁ := sub_nonneg.mpr (C.f_cocoercive_zero x)
  have ha : C.grad x = a := (C.ha_def i).symm
  rw [ha] at s₀ s₁
  have s₂ := sub_nonneg.mpr (C.J_cocoercive y)
  have s₃ := sub_nonneg.mpr (C.hf.2 x y)
  rw [ha, show x-y = d by rw [hxy]; abel] at s₃
  have s₄ := C.I_nonneg i
  rw [hξ] at s₄
  have h := small_terminal_schur q a c hT hr
  let R := ‖q+a-(k/2) • c‖^2 + ((3*T+4)/r)*‖a‖^2 +
    k*(1-(1+T)/r)*inner ℝ a c + (2*(1+T)/r-k^2/4)*‖c‖^2
  change smallKappa T r * ‖q‖^2 ≤ R at h
  apply h.trans
  have E : E_pot C i - 4*(1+T)*(C.f y + C.g y) =
      R + 2*(2+T)*(inner ℝ a x-C.f x-(1/(2*r))*‖a‖^2)
        + k*(C.f x-(1/(2*r))*‖a‖^2)
        + k*(inner ℝ c y-C.f y-(1/(2*r))*‖c‖^2)
        + (k*(1+T))*(C.f x-C.f y-inner ℝ c d-(1/(2*r))*‖a-c‖^2)
        + 2*(2+T)*(inner ℝ (d-a) y-C.g y) := by
    change ‖x+a‖^2 + 2*T*(C.f x+C.g y) + T*(T+2)*‖d‖^2 - _ = _
    dsimp only [R,q]
    rw [hxy]
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm]
    dsimp only [k]
    field_simp [hr.ne', ht2.ne']
    ring
  rw [E]
  have w := (mul_pos (by norm_num : (0:ℝ)<2) ht2).le
  have w' := mul_nonneg hk (by linarith : 0 ≤ 1+T)
  linarith only [mul_nonneg w s₀, mul_nonneg hk s₁, mul_nonneg hk s₂,
    mul_nonneg w' s₃, mul_nonneg w s₄]


/-- In the two rational smoothness caps used by the grid, κ increases
in elapsed time. Substitution v = u+d makes every coefficient nonnegative. -/
theorem smallKappa_mono_time {u v r : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hr : r = 11/6 ∨ r = 64/35) : smallKappa u r ≤ smallKappa v r := by
  obtain ⟨d, hd, rfl⟩ := exists_nonneg_add_of_le huv
  have hr0 : 0 ≤ r := by rcases hr with rfl|rfl <;> norm_num
  rw [smallKappa, smallKappa, div_le_div_iff₀ (smallKappaDen_pos hu hr0)
    (smallKappaDen_pos (add_nonneg hu hd) hr0), ← sub_nonneg]
  unfold smallKappaNum smallKappaDen
  rcases hr with rfl|rfl <;> ring_nf <;> positivity

/-- At fixed nonnegative time the terminal coefficient decreases with r. -/
theorem smallKappa_antitone_parameter {T r ρ : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r)
    (hρ : r ≤ ρ) : smallKappa T ρ ≤ smallKappa T r := by
  obtain ⟨d, hd, rfl⟩ := exists_nonneg_add_of_le hρ
  rw [smallKappa, smallKappa, div_le_div_iff₀ (smallKappaDen_pos hT (add_nonneg hr hd))
    (smallKappaDen_pos hT hr), ← sub_nonneg]
  unfold smallKappaNum smallKappaDen
  ring_nf
  positivity

end DrsConjecture
