import DrsConjecture.Normalization
import DrsConjecture.BernsteinBox

namespace DrsConjecture.TwoStep

noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def form2 (m00 m01 m11 : ℝ) (a b : H) : ℝ :=
  m00*inner ℝ a a + 2*m01*inner ℝ a b + m11*inner ℝ b b

def minor2 (m00 m01 m11 : ℝ) :=
  m00*m11 - m01*m01

theorem form2_nonneg (m00 m01 m11 : ℝ) (h1 : 0 < m00) (h2 : 0 < minor2 m00 m01 m11) (a b : H) :
    0 ≤ form2 m00 m01 m11 a b := by
  have hrem := mul_nonneg h2.le (real_inner_self_nonneg (x := b))
  have hid : m00*form2 m00 m01 m11 a b = ‖m00 • a + m01 • b‖^2 + (minor2 m00 m01 m11)*inner ℝ b b := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [form2, minor2, inner_add_left, inner_add_right, real_inner_smul_right, real_inner_comm]
    ring
  exact nonneg_of_mul_nonneg_right (hid.symm ▸ add_nonneg (sq_nonneg _) hrem) h1

noncomputable def form3 (m00 m01 m02 m11 m12 m22 : ℝ) (a b c : H) : ℝ :=
  m00*inner ℝ a a + 2*m01*inner ℝ a b + 2*m02*inner ℝ a c + m11*inner ℝ b b + 2*m12*inner ℝ b c + m22*inner ℝ c c

def minor3 (m00 m01 m02 m11 m12 m22 : ℝ) :=
  m00*m11*m22 - m00*m12*m12 - m01*m01*m22 + m01*m12*m02 + m02*m01*m12 - m02*m11*m02

theorem form3_nonneg (m00 m01 m02 m11 m12 m22 : ℝ) (h1 : 0 < m00) (h2 : 0 < minor2 m00 m01 m11) (h3 : 0 < minor3 m00 m01 m02 m11 m12 m22) (a b c : H) :
    0 ≤ form3 m00 m01 m02 m11 m12 m22 a b c := by
  have H2 : minor2 (m00*m11-m01*m01) (m00*m12-m01*m02) (m00*m22-m02*m02) = m00^1 * (minor3 m00 m01 m02 m11 m12 m22) := by unfold minor2 minor3; ring
  have hrem := form2_nonneg (m00*m11-m01*m01) (m00*m12-m01*m02) (m00*m22-m02*m02) (by simpa only [minor2] using h2) (by rw [H2]; positivity) b c
  have hid : m00*form3 m00 m01 m02 m11 m12 m22 a b c = ‖m00 • a + m01 • b + m02 • c‖^2 + form2 (m00*m11-m01*m01) (m00*m12-m01*m02) (m00*m22-m02*m02) b c := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [form3, form2, inner_add_left, inner_add_right, real_inner_smul_right, real_inner_comm]
    ring
  exact nonneg_of_mul_nonneg_right (hid.symm ▸ add_nonneg (sq_nonneg _) hrem) h1

noncomputable def form4 (m00 m01 m02 m03 m11 m12 m13 m22 m23 m33 : ℝ) (a b c z : H) : ℝ :=
  m00*inner ℝ a a + 2*m01*inner ℝ a b + 2*m02*inner ℝ a c + 2*m03*inner ℝ a z + m11*inner ℝ b b + 2*m12*inner ℝ b c + 2*m13*inner ℝ b z + m22*inner ℝ c c + 2*m23*inner ℝ c z + m33*inner ℝ z z

def minor4 (m00 m01 m02 m03 m11 m12 m13 m22 m23 m33 : ℝ) :=
  m00*m11*m22*m33 - m00*m11*m23*m23 - m00*m12*m12*m33 + m00*m12*m23*m13 + m00*m13*m12*m23 - m00*m13*m22*m13 - m01*m01*m22*m33 + m01*m01*m23*m23 + m01*m12*m02*m33 - m01*m12*m23*m03 - m01*m13*m02*m23 + m01*m13*m22*m03 + m02*m01*m12*m33 - m02*m01*m23*m13 - m02*m11*m02*m33 + m02*m11*m23*m03 + m02*m13*m02*m13 - m02*m13*m12*m03 - m03*m01*m12*m23 + m03*m01*m22*m13 + m03*m11*m02*m23 - m03*m11*m22*m03 - m03*m12*m02*m13 + m03*m12*m12*m03

theorem form4_nonneg (m00 m01 m02 m03 m11 m12 m13 m22 m23 m33 : ℝ) (h1 : 0 < m00) (h2 : 0 < minor2 m00 m01 m11) (h3 : 0 < minor3 m00 m01 m02 m11 m12 m22) (h4 : 0 < minor4 m00 m01 m02 m03 m11 m12 m13 m22 m23 m33) (a b c z : H) :
    0 ≤ form4 m00 m01 m02 m03 m11 m12 m13 m22 m23 m33 a b c z := by
  have H2 : minor2 (m00*m11-m01*m01) (m00*m12-m01*m02) (m00*m22-m02*m02) = m00^1 * (minor3 m00 m01 m02 m11 m12 m22) := by unfold minor2 minor3; ring
  have H3 : minor3 (m00*m11-m01*m01) (m00*m12-m01*m02) (m00*m13-m01*m03) (m00*m22-m02*m02) (m00*m23-m02*m03) (m00*m33-m03*m03) = m00^2 * (minor4 m00 m01 m02 m03 m11 m12 m13 m22 m23 m33) := by unfold minor3 minor4; ring
  have hrem := form3_nonneg (m00*m11-m01*m01) (m00*m12-m01*m02) (m00*m13-m01*m03) (m00*m22-m02*m02) (m00*m23-m02*m03) (m00*m33-m03*m03) (by simpa only [minor2] using h2) (by rw [H2]; positivity) (by rw [H3]; positivity) b c z
  have hid : m00*form4 m00 m01 m02 m03 m11 m12 m13 m22 m23 m33 a b c z = ‖m00 • a + m01 • b + m02 • c + m03 • z‖^2 + form3 (m00*m11-m01*m01) (m00*m12-m01*m02) (m00*m13-m01*m03) (m00*m22-m02*m02) (m00*m23-m02*m03) (m00*m33-m03*m03) b c z := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [form4, form3, inner_add_left, inner_add_right, real_inner_smul_right, real_inner_comm]
    ring
  exact nonneg_of_mul_nonneg_right (hid.symm ▸ add_nonneg (sq_nonneg _) hrem) h1

/-- The inverse sharp cap and the rational endpoints used after reduction. -/
theorem inverse_cap :
    let s : ℝ := 1/(2*Real.sqrt 2-1)
    7*s^2-2*s-1 = 0 ∧ 6/11 < s ∧ s < 11/20 := by
  intro s
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hr := r_star_pos
  have he : s = (1+2*Real.sqrt 2)/7 := by
    dsimp only [s]
    field_simp [hr.ne']
    nlinarith only [h]
  rw [he]
  have hn := Real.sqrt_nonneg 2
  refine ⟨by nlinarith only [h], ?_, ?_⟩
  · nlinarith only [h, hn, sq_nonneg (Real.sqrt 2 - 31/22)]
  · nlinarith only [h, sq_nonneg (Real.sqrt 2 - 57/40), hn]

theorem over_minor_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    2065 ≤ 2149+380*t+650*t^2+387*t^3-84*t^4+44*t^5 ∧
    10408 ≤ 14026+1583*t-3475*t^2+122*t^3-58*t^4-60*t^5-25*t^6 ∧
    839+2922*t ≤ 839+14051*t-5706*t^2-1174*t^3-2294*t^4-1655*t^5-300*t^6 := by
  have hpow (i : ℕ) : t^(i+1) ≤ t :=
    (pow_succ t i) ▸ mul_le_of_le_one_left h0 (pow_le_one₀ h0 h1)
  have h2 : t^2 ≤ t := hpow 1
  have h3 : t^3 ≤ t := hpow 2
  have h4 : t^4 ≤ t := hpow 3
  have h5 : t^5 ≤ t := hpow 4
  have h6 : t^6 ≤ t := hpow 5
  constructor
  · linarith only [h0, sq_nonneg t, pow_nonneg h0 3, h4, pow_nonneg h0 5, h1]
  constructor
  · linarith only [h2, h4, h5, h6, h1, h0, pow_nonneg h0 3]
  · linarith only [h2, h3, h4, h5, h6]

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace Over
def m00 (t : ℝ) := 44*t^5-84*t^4+387*t^3+650*t^2+380*t+2149
def m01 (t : ℝ) := 40*t^4-224*t^3+504*t^2+1040*t-1224
def m02 (t : ℝ) := -44*t^5+20*t^4-67*t^3-306*t^2+364*t+403
def m11 (t : ℝ) := -640*t^2+256*t+2368
def m12 (t : ℝ) := -40*t^4+224*t^3+520*t^2+48*t+8
def m22 (t : ℝ) := 44*t^5+44*t^4-61*t^3+74*t^2+236*t+117

def numerator1 (t : ℝ) := 44*t^5-84*t^4+387*t^3+650*t^2+380*t+2149

def numerator2 (t : ℝ) := -25*t^6-60*t^5-58*t^4+122*t^3-3475*t^2+1583*t+14026

theorem det2 (t : ℝ) :
    minor2 (m00 t) (m01 t) (m11 t) = 64*(t+2)^2 * numerator2 t := by
  unfold minor2 numerator2 m00 m01 m11
  ring

def numerator3 (t : ℝ) := -300*t^6-1655*t^5-2294*t^4-1174*t^3-5706*t^2+14051*t+839

theorem det3 (t : ℝ) :
    minor3 (m00 t) (m01 t) (m02 t) (m11 t) (m12 t) (m22 t) = 1024*(t+2)^5 * numerator3 t := by
  unfold minor3 numerator3 m00 m01 m02 m11 m12 m22
  ring

theorem block_nonneg (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (a b c : H) :
    0 ≤ form3 (m00 t) (m01 t) (m02 t) (m11 t) (m12 t) (m22 t) a b c := by
  obtain ⟨hp1, hp2, hp3⟩ := over_minor_bounds ht ht1
  have hn1 : 0 < numerator1 t := by unfold numerator1; linarith only [hp1, ht]
  have hn2 : 0 < numerator2 t := by unfold numerator2; linarith only [hp2, ht]
  have hn3 : 0 < numerator3 t := by unfold numerator3; linarith only [hp3, ht]
  apply form3_nonneg
  · exact hn1
  · rw [det2]; positivity
  · rw [det3]; positivity

end Over

namespace Under
def m00 (t s : ℝ) := 32*s*t^3+88*s*t^2+104*s*t+48*s-16*t^4-24*t^3-9*t^2+56*t+48
def m01 (t s : ℝ) := -4*s*t^3-32*s*t^2-76*s*t-48*s+4*t^4+7*t^3+41*t^2-28*t-48
def m02 (t s : ℝ) := -4*s*t^3-4*s*t^2+4*t^4+3*t^3+14*t^2+12*t
def m03 (t _s : ℝ) := -24*t^5-50*t^4-8*t^3+66*t^2+64*t+16
def m11 (t s : ℝ) := 16*s*t^3+144*s*t^2+240*s*t+112*s-t^4-14*t^3-97*t^2+48
def m12 (t s : ℝ) := -24*s*t^3-64*s*t^2-56*s*t-16*s-t^4+19*t^3+26*t^2+28*t+16
def m13 (t _s : ℝ) := 6*t^5+18*t^4+34*t^3-2*t^2-40*t-16
def m22 (t s : ℝ) := 32*s*t^3+96*s*t^2+96*s*t+32*s-t^4-12*t^3-44*t^2-48*t-16
def m23 (t _s : ℝ) := 6*t^5-4*t^4-30*t^3-28*t^2-8*t
def m33 (t _s : ℝ) := -36*t^6-96*t^5+8*t^4+240*t^3+268*t^2+112*t+16

def numerator1 (t s : ℝ) := 32*s*t^3+88*s*t^2+104*s*t+48*s-16*t^4-24*t^3-9*t^2+56*t+48

private def numerator1_boxCoeffs : List BernsteinBox.Term :=
  [(81589, [0, 0]), (240, [0, 1]), (124000, [1, 0]), (520, [1, 1]),
   (42900, [2, 0]), (440, [2, 1]), (-7200, [3, 0]), (160, [3, 1]),
   (-17600, [4, 0])]

private theorem numerator1_box_check : BernsteinBox.check [4, 1] numerator1_boxCoeffs = true := by
  decide +kernel

theorem numerator1_box (x y : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    0 < numerator1 x (6/11+(11/20-6/11)*y) := by
  have h := BernsteinBox.sound (xs := [x, y]) numerator1_box_check rfl (by simp_all)
  have he : BernsteinBox.eval numerator1_boxCoeffs [x, y] = 1100 * (numerator1 x (6/11+(11/20-6/11)*y)) - 11 := by
    norm_num [BernsteinBox.eval, BernsteinBox.monomial, numerator1_boxCoeffs, numerator1]
    ring
  rw [he] at h
  linarith only [h]

def numerator2 (t s : ℝ) := -28*s*t^5-247*s*t^4-446*s*t^3+229*s*t^2+1032*s*t+432*s+21*t^5+132*t^4+29*t^3-50*t^2+152*t+48

private def numerator2_boxCoeffs : List BernsteinBox.Term :=
  [(311989, [0, 0]), (2160, [0, 1]), (786400, [1, 0]), (5160, [1, 1]),
   (82400, [2, 0]), (1145, [2, 1]), (-235700, [3, 0]), (-2230, [3, 1]),
   (-3000, [4, 0]), (-1235, [4, 1]), (6300, [5, 0]), (-140, [5, 1])]

private theorem numerator2_box_check : BernsteinBox.check [5, 1] numerator2_boxCoeffs = true := by
  decide +kernel

theorem numerator2_box (x y : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    0 < numerator2 x (6/11+(11/20-6/11)*y) := by
  have h := BernsteinBox.sound (xs := [x, y]) numerator2_box_check rfl (by simp_all)
  have he : BernsteinBox.eval numerator2_boxCoeffs [x, y] = 1100 * (numerator2 x (6/11+(11/20-6/11)*y)) - 11 := by
    norm_num [BernsteinBox.eval, BernsteinBox.monomial, numerator2_boxCoeffs, numerator2]
    ring
  rw [he] at h
  linarith only [h]

theorem det2 (t s : ℝ) (hs : 7*s^2-2*s-1 = 0) :
    minor2 (m00 t s) (m01 t s) (m11 t s) = 64*(t+1)^2/7 * numerator2 t s := by
  have hs2 : s^2 = (2*s+1)/7 := by linarith only [hs]
  unfold minor2 numerator2 m00 m01 m11
  ring_nf
  simp only [hs2]
  ring

def numerator3 (t s : ℝ) := -280*s*t^4+1120*s*t^3+572*s*t^2-1180*s*t+288*s+203*t^4-763*t^3-631*t^2+1055*t+480

private def numerator3_boxCoeffs : List BernsteinBox.Term :=
  [(700789, [0, 0]), (1440, [0, 1]), (452500, [1, 0]), (-5900, [1, 1]),
   (-350900, [2, 0]), (2860, [2, 1]), (-167300, [3, 0]), (5600, [3, 1]),
   (55300, [4, 0]), (-1400, [4, 1])]

private theorem numerator3_box_check : BernsteinBox.check [4, 1] numerator3_boxCoeffs = true := by
  decide +kernel

theorem numerator3_box (x y : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    0 < numerator3 x (6/11+(11/20-6/11)*y) := by
  have h := BernsteinBox.sound (xs := [x, y]) numerator3_box_check rfl (by simp_all)
  have he : BernsteinBox.eval numerator3_boxCoeffs [x, y] = 1100 * (numerator3 x (6/11+(11/20-6/11)*y)) - 11 := by
    norm_num [BernsteinBox.eval, BernsteinBox.monomial, numerator3_boxCoeffs, numerator3]
    ring
  rw [he] at h
  linarith only [h]

theorem det3 (t s : ℝ) (hs : 7*s^2-2*s-1 = 0) :
    minor3 (m00 t s) (m01 t s) (m02 t s) (m11 t s) (m12 t s) (m22 t s) = 1024*t*(t+1)^5/49 * numerator3 t s := by
  have hs2 : s^2 = (2*s+1)/7 := by linarith only [hs]
  have hs3 : s^3 = (11*s+2)/49 := by rw [pow_succ, hs2]; linear_combination (2/49)*hs
  unfold minor3 numerator3 m00 m01 m02 m11 m12 m22
  ring_nf
  simp only [hs2, hs3]
  ring

def numerator4 (t s : ℝ) := 3829*s*t^8-531*s*t^7+15938*s*t^6+61886*s*t^5+12493*s*t^4-67571*s*t^3-43396*s*t^2-1272*s*t+2752*s-1344*t^8-1424*t^7-7116*t^6-26576*t^5-21400*t^4+19600*t^3+34820*t^2+16304*t+2496

private def numerator4_boxCoeffs : List BernsteinBox.Term :=
  [(4396789, [0, 0]), (13760, [0, 1]), (17171200, [1, 0]), (-6360, [1, 1]),
   (12264400, [2, 0]), (-216980, [2, 1]), (-18982600, [3, 0]), (-337855, [3, 1]),
   (-16044200, [4, 0]), (62465, [4, 1]), (7898000, [5, 0]), (309430, [5, 1]),
   (1735200, [6, 0]), (79690, [6, 1]), (-1885000, [7, 0]), (-2655, [7, 1]),
   (819000, [8, 0]), (19145, [8, 1])]

private theorem numerator4_box_check : BernsteinBox.check [8, 1] numerator4_boxCoeffs = true := by
  decide +kernel

theorem numerator4_box (x y : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    0 < numerator4 x (6/11+(11/20-6/11)*y) := by
  have h := BernsteinBox.sound (xs := [x, y]) numerator4_box_check rfl (by simp_all)
  have he : BernsteinBox.eval numerator4_boxCoeffs [x, y] = 1100 * (numerator4 x (6/11+(11/20-6/11)*y)) - 11 := by
    norm_num [BernsteinBox.eval, BernsteinBox.monomial, numerator4_boxCoeffs, numerator4]
    ring
  rw [he] at h
  linarith only [h]

theorem det4 (t s : ℝ) (hs : 7*s^2-2*s-1 = 0) :
    minor4 (m00 t s) (m01 t s) (m02 t s) (m03 t s) (m11 t s) (m12 t s) (m13 t s) (m22 t s) (m23 t s) (m33 t s) = 2048*t*(t+1)^6/49 * numerator4 t s := by
  have hs2 : s^2 = (2*s+1)/7 := by linarith only [hs]
  have hs3 : s^3 = (11*s+2)/49 := by rw [pow_succ, hs2]; linear_combination (2/49)*hs
  unfold minor4 numerator4 m00 m01 m02 m03 m11 m12 m13 m22 m23 m33
  ring_nf
  simp only [hs2, hs3]
  ring

theorem block_nonneg (t s : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (hs : 7*s^2-2*s-1 = 0) (hlo : 6/11 ≤ s) (hhi : s ≤ 11/20) (a b c z : H) :
    0 ≤ form4 (m00 t s) (m01 t s) (m02 t s) (m03 t s) (m11 t s) (m12 t s) (m13 t s) (m22 t s) (m23 t s) (m33 t s) a b c z := by
  let y := 220*(s-6/11)
  have hy : 0 ≤ y ∧ y ≤ 1 := by dsimp [y]; constructor <;> linarith
  have he : 6/11+(11/20-6/11)*y = s := by dsimp [y]; ring
  have hn1 := numerator1_box t y ⟨ht.le, ht1⟩ hy
  rw [he] at hn1
  have hn2 := numerator2_box t y ⟨ht.le, ht1⟩ hy
  rw [he] at hn2
  have hn3 := numerator3_box t y ⟨ht.le, ht1⟩ hy
  rw [he] at hn3
  have hn4 := numerator4_box t y ⟨ht.le, ht1⟩ hy
  rw [he] at hn4
  apply form4_nonneg
  · exact hn1
  · rw [det2 t s hs]; positivity
  · rw [det3 t s hs]; positivity
  · rw [det4 t s hs]; positivity

end Under

end
end DrsConjecture.TwoStep
