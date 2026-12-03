import DrsConjecture.TwoStepBlocks

namespace DrsConjecture.TwoStep

noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Smooth and nonsmooth interpolation edges on the first two iterates. -/
structure Rows where
  f01 : ℝ
  f02 : ℝ
  f03 : ℝ
  f10 : ℝ
  f12 : ℝ
  f13 : ℝ
  f20 : ℝ
  f21 : ℝ
  f23 : ℝ
  g01 : ℝ
  g02 : ℝ
  g12 : ℝ
  g21 : ℝ

def Rows.Nonneg (r : Rows) : Prop :=
  0 ≤ r.f01 ∧ 0 ≤ r.f02 ∧ 0 ≤ r.f03 ∧ 0 ≤ r.f10 ∧ 0 ≤ r.f12 ∧ 0 ≤ r.f13 ∧ 0 ≤ r.f20 ∧ 0 ≤ r.f21 ∧ 0 ≤ r.f23 ∧ 0 ≤ r.g01 ∧ 0 ≤ r.g02 ∧ 0 ≤ r.g12 ∧ 0 ≤ r.g21

def Rows.dot (m r : Rows) :=
  m.f01*r.f01 + m.f02*r.f02 + m.f03*r.f03 + m.f10*r.f10 + m.f12*r.f12 + m.f13*r.f13 + m.f20*r.f20 + m.f21*r.f21 + m.f23*r.f23 + m.g01*r.g01 + m.g02*r.g02 + m.g12*r.g12 + m.g21*r.g21

theorem Rows.dot_nonneg {m r : Rows} (hm : m.Nonneg) (hr : r.Nonneg) : 0 ≤ m.dot r := by
  obtain ⟨mf01, mf02, mf03, mf10, mf12, mf13, mf20, mf21, mf23, mg01, mg02, mg12, mg21⟩ := hm
  obtain ⟨rf01, rf02, rf03, rf10, rf12, rf13, rf20, rf21, rf23, rg01, rg02, rg12, rg21⟩ := hr
  unfold Rows.dot
  positivity

private def smooth (s : ℝ) (x y a b : H) (f g : ℝ) :=
  f-g-inner ℝ b (x-y)-(s/2)*‖a-b‖^2

private def nonsmooth (x y b : H) (f g : ℝ) := f-g-inner ℝ b (x-y)

/-- Realize the interpolation rows in the six trajectory vectors. -/
private def slacks (l s : ℝ) (w a b c u v : H) (fx fxx fyy gy gyy : ℝ) : Rows :=
  let x := w-a
  let xx := w-l • (a+u)-b
  let y := x-a-u
  let yy := xx-b-v
  {
    f01 := smooth s 0 x 0 a 0 fx
    f02 := smooth s 0 xx 0 b 0 fxx
    f03 := smooth s 0 yy 0 c 0 fyy
    f10 := smooth s x 0 a 0 fx 0
    f12 := smooth s x xx a b fx fxx
    f13 := smooth s x yy a c fx fyy
    f20 := smooth s xx 0 b 0 fxx 0
    f21 := smooth s xx x b a fxx fx
    f23 := smooth s xx yy b c fxx fyy
    g01 := nonsmooth 0 y u 0 gy
    g02 := nonsmooth 0 yy v 0 gyy
    g12 := nonsmooth y yy v gy gyy
    g21 := nonsmooth yy y u gyy gy
  }

private theorem actual_slacks (C : CanonicalDrs H) :
    (slacks C.lam (1/C.r) (C.w 0) (C.a 0) (C.a 1) (C.grad (C.y 1)) (C.ξ 0) (C.ξ 1)
      (C.f (C.x 0)) (C.f (C.x 1)) (C.f (C.y 1)) (C.g (C.y 0)) (C.g (C.y 1))).Nonneg := by
  have hx := C.hx_def 0
  have hxx : C.x 1 = C.w 0-C.lam • (C.a 0+C.ξ 0)-C.a 1 := by
    rw [C.hx_def 1, C.hw_upd 0, C.d_eq_a_add_xi]
  have hy (k : ℕ) : C.y k = C.x k-C.a k-C.ξ k := by
    rw [C.hy_def, C.hx_def, two_smul]
    abel
  have hf (x y : H) : 0 ≤ smooth (1/C.r) x y (C.grad x) (C.grad y) (C.f x) (C.f y) := by
    unfold smooth
    rw [show 1/C.r/2 = 1/(2*C.r) by ring]
    exact sub_nonneg.mpr (C.hf.2 x y)
  have hg (x y e : H) (hx' : x ∈ C.dom) (hy' : IsSubgradOn C.dom C.g y e) :
      0 ≤ nonsmooth x y e (C.g x) (C.g y) :=
    sub_nonneg.mpr (hy'.2 x hx')
  simp only [Rows.Nonneg, slacks, ← hx, ← hxx, ← hy]
  rw [C.ha_def 0, C.ha_def 1]
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · simpa only [C.hf0, C.hgrad0] using hf 0 (C.x 0)
  · simpa only [C.hf0, C.hgrad0] using hf 0 (C.x 1)
  · simpa only [C.hf0, C.hgrad0] using hf 0 (C.y 1)
  · simpa only [C.hf0, C.hgrad0] using hf (C.x 0) 0
  · exact hf (C.x 0) (C.x 1)
  · exact hf (C.x 0) (C.y 1)
  · simpa only [C.hf0, C.hgrad0] using hf (C.x 1) 0
  · exact hf (C.x 1) (C.x 0)
  · exact hf (C.x 1) (C.y 1)
  · simpa only [C.hg0] using hg 0 (C.y 0) _ C.h0dom (C.hy_sub 0)
  · simpa only [C.hg0] using hg 0 (C.y 1) _ C.h0dom (C.hy_sub 1)
  · exact hg (C.y 0) (C.y 1) _ (C.hy_sub 0).1 (C.hy_sub 1)
  · exact hg (C.y 1) (C.y 0) _ (C.hy_sub 1).1 (C.hy_sub 0)

private def den (l : ℝ) := 2*(1+l)*(1+2*l)

namespace Over

private def weights (l : ℝ) : Rows :=
  let h := 1+l
  let j := 1+2*l
  {
    f01 := j*l*(-l^2+9*l-3)
    f02 := 8*j^2
    f03 := j*(l^3-l^2+7*l+4)
    f10 := 2*den l
    f12 := 8*j
    f13 := j*(l^3+l^2-3*l+2)
    f20 := 0
    f21 := den l*(l^2-5*l+7)
    f23 := den l*(-l^2+5*l+1)
    g01 := 8*l*h^2
    g02 := 8*h^3
    g12 := 8*l*h^2
    g21 := 0
  }

private theorem weights_nonneg {l : ℝ} (hl : 1 ≤ l) (hi : l ≤ 2) : (weights l).Nonneg := by
  have h0 : 0 ≤ l := by linarith
  have h1 : 0 ≤ -l^2+9*l-3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) h0]
  have h2 : 0 ≤ l^3-l^2+7*l+4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg l)]
  have h3 : 0 ≤ l^3+l^2-3*l+2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg l), sq_nonneg (l-1)]
  have h4 : 0 ≤ l^2-5*l+7 := by nlinarith [sq_nonneg (l-5/2)]
  have h5 : 0 ≤ -l^2+5*l+1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) h0]
  unfold Rows.Nonneg weights den
  exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
    by positivity, le_rfl, by positivity, by positivity, by positivity, by positivity, by positivity, le_rfl⟩

set_option maxHeartbeats 4000000 in
private theorem identity (l : ℝ) (w a b c u v : H) (fx fxx fyy gy gyy : ℝ) :
    let j := 1+2*l
    let m := weights l
    let center := (1/2 : ℝ) • (m.f01 • a + m.f02 • b + m.f03 • c + m.g01 • u + m.g02 • v)
    44*(den l)^2*(‖w‖^2-4*(1+l)*(fyy+gyy)) =
      44*den l*(m.dot (slacks l (6/11) w a b c u v fx fxx fyy gy gyy)) +
      44*‖den l • w - center‖^2 +
      44*16*l*(1+l)^3*(1+l-l^2)*‖(u-v)+(j/8) • (a-c)‖^2 +
      form3 (m00 (l-1)) (m01 (l-1)) (m02 (l-1)) (m11 (l-1)) (m12 (l-1)) (m22 (l-1)) (j • a) (j • b) (j • c) := by
  intro j m center
  dsimp only [center, j, m, weights, den, Rows.dot, slacks, smooth, nonsmooth, form3, m00, m01, m02, m11, m12, m22]
  simp only [← real_inner_self_eq_norm_sq, inner_add_right, inner_sub_right, inner_zero_right, inner_zero_left, inner_add_left, inner_sub_left, real_inner_smul_right, real_inner_comm]
  ring

theorem bound (C : CanonicalDrs H) (hl : 1 ≤ C.lam) (hphi : C.lam ≤ (1+Real.sqrt 5)/2) (hr : C.r = 11/6) :
    4*(1+C.lam)*(C.f (C.y 1)+C.g (C.y 1)) ≤ ‖C.w 0‖^2 := by
  let l := C.lam
  let j := 1+2*l
  let w := C.w 0
  let a := C.a 0
  let b := C.a 1
  let c := C.grad (C.y 1)
  let u := C.ξ 0
  let v := C.ξ 1
  have hpos : 0 < l := C.hlam
  have hi : l ≤ 2 := (hphi.trans phi_lt_5_3.le).trans (by norm_num)
  have hm := weights_nonneg hl hi
  have hD := golden_factor_nonneg hpos.le hphi
  have hs := actual_slacks C
  rw [hr] at hs
  norm_num only [div_div_eq_mul_div, one_mul] at hs
  have hw := Rows.dot_nonneg hm hs
  have hB := block_nonneg (l-1) (by dsimp [l]; linarith) (by linarith) (j • a) (j • b) (j • c)
  have hid := identity l w a b c u v (C.f (C.x 0)) (C.f (C.x 1)) (C.f (C.y 1)) (C.g (C.y 0)) (C.g (C.y 1))
  dsimp only at hid
  have hden : 0 < den l := by unfold den; positivity
  have hgap : 0 ≤ 44*(den l)^2*(‖w‖^2-4*(1+l)*(C.f (C.y 1)+C.g (C.y 1))) := by
    rw [hid]
    have hk : 0 ≤ 44*16*l*(1+l)^3*(1+l-l^2) := by positivity
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by positivity) hw) (mul_nonneg (by norm_num) (sq_nonneg _))) (mul_nonneg hk (sq_nonneg _))) hB
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hgap (by positivity))

end Over

namespace Under

private def weights (l : ℝ) : Rows :=
  let h := 1+l
  let j := 1+2*l
  {
    f01 := j*l*(4*l+1)
    f02 := j*(l^2+15*l+8)
    f03 := j*(l^2+6*l+4)
    f10 := 2*j*l*(l+3)
    f12 := j*(l^2+l+6)
    f13 := j*l^2
    f20 := 2*den l*(1-l)
    f21 := 3*den l
    f23 := den l*(3*l+2)
    g01 := 2*h*l*(5*l+3)
    g02 := 2*h*(3*l^2+9*l+4)
    g12 := 2*h*l*(5*l+3)+den l*(1-l)
    g21 := den l*(1-l)
  }

private theorem weights_nonneg {l : ℝ} (hl : 0 ≤ l) (hi : l ≤ 1) : (weights l).Nonneg := by
  have h := sub_nonneg.mpr hi
  unfold Rows.Nonneg weights den
  repeat' first | constructor | positivity

set_option maxHeartbeats 4000000 in
private theorem identity (l s : ℝ) (w a b c u v : H) (fx fxx fyy gy gyy : ℝ) :
    let j := 1+2*l
    let m := weights l
    let center := (1/2 : ℝ) • (m.f01 • a + m.f02 • b + m.f03 • c + m.g01 • u + m.g02 • v)
    4*(den l)^2*(‖w‖^2-4*(1+l)*(fyy+gyy)) =
      4*den l*(m.dot (slacks l s w a b c u v fx fxx fyy gy gyy)) +
      4*‖den l • w - center‖^2 +
      form4 (m00 l s) (m01 l s) (m02 l s) (m03 l s) (m11 l s) (m12 l s) (m13 l s) (m22 l s) (m23 l s) (m33 l s) (j • a) (j • b) (j • c) (u-v) := by
  intro j m center
  dsimp only [center, j, m, weights, den, Rows.dot, slacks, smooth, nonsmooth, form4, m00, m01, m02, m03, m11, m12, m13, m22, m23, m33]
  simp only [← real_inner_self_eq_norm_sq, inner_add_right, inner_sub_right, inner_zero_right, inner_zero_left, inner_sub_left, real_inner_smul_right, real_inner_comm]
  ring

theorem bound (C : CanonicalDrs H) (hi : C.lam ≤ 1) (hr : C.r = 2*Real.sqrt 2-1) :
    4*(1+C.lam)*(C.f (C.y 1)+C.g (C.y 1)) ≤ ‖C.w 0‖^2 := by
  let l := C.lam
  let j := 1+2*l
  let w := C.w 0
  let a := C.a 0
  let b := C.a 1
  let c := C.grad (C.y 1)
  let u := C.ξ 0
  let v := C.ξ 1
  have hpos : 0 < l := C.hlam
  let s : ℝ := 1/(2*Real.sqrt 2-1)
  have ⟨he, hlo, hhi⟩ := inverse_cap
  have hm := weights_nonneg hpos.le hi
  have hs := actual_slacks C
  rw [hr] at hs
  have hw := Rows.dot_nonneg hm hs
  have hB := block_nonneg l s hpos hi he hlo.le hhi.le (j • a) (j • b) (j • c) (u-v)
  have hid := identity l s w a b c u v (C.f (C.x 0)) (C.f (C.x 1)) (C.f (C.y 1)) (C.g (C.y 0)) (C.g (C.y 1))
  dsimp only at hid
  have hden : 0 < den l := by unfold den; positivity
  have hgap : 0 ≤ 4*(den l)^2*(‖w‖^2-4*(1+l)*(C.f (C.y 1)+C.g (C.y 1))) := by
    rw [hid]
    exact add_nonneg (add_nonneg (mul_nonneg (by positivity) hw) (mul_nonneg (by norm_num) (sq_nonneg _))) hB
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hgap (by positivity))

end Under

end
end DrsConjecture.TwoStep

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem canonical_two_step_bound (C : CanonicalDrs H)
    (hr : C.r ≤ 2*Real.sqrt 2-1) (hphi : C.lam ≤ (1+Real.sqrt 5)/2) :
    4*(1+C.lam)*(C.f (C.y 1)+C.g (C.y 1)) ≤ ‖C.w 0‖^2 := by
  rcases le_total C.lam 1 with hi | hl
  · exact TwoStep.Under.bound (C.widenSmooth hr) hi rfl
  · exact TwoStep.Over.bound (C.widenSmooth (hr.trans r_star_lt_11_6.le)) hl hphi rfl

theorem drs_two_step_bound (O : DrsOrbit H)
    (hr : O.γ*O.L ≤ 2*Real.sqrt 2-1) (hphi : O.lam ≤ (1+Real.sqrt 5)/2) :
    O.f (O.y 1)+O.g (O.y 1)-(O.f O.s+O.g O.s) ≤
      ‖O.w 0-O.wStar‖^2/(4*O.γ*(1+O.lam)) := by
  simpa using O.bound_of_canonical 1 (by simpa using canonical_two_step_bound O.toCanonical hr hphi)

end DrsConjecture
