import DrsConjecture.BernsteinBox
import Mathlib.Tactic.Linarith

namespace DrsConjecture.SmallStarAnalytic

noncomputable section

def rho : ℝ := 64/35
def U (x : ℝ) := 1+x
def V (x t : ℝ) := 3*(1+x*t)
def delta (x t : ℝ) := V x t-rho*U x
def pivot (x t : ℝ) := 4*(2-x)*delta x t-(1+x)*V x t
def offGap (x t : ℝ) :=
  pivot x t * delta x t - rho*(2*delta x t-x*V x t)*(V x t-2*delta x t)
def witness (w : ℝ) := w*(1-3*w/4)

def rowAction (x w t : ℝ) :=
  let v := V x t
  let u := U x
  let d := delta x t
  let P := pivot x t
  let c : ℝ := 3/4
  let G := v+u
  let q := 1+x-w
  let mu := (1+w)/2
  let mu₂ := (1+w+w^2)/3+x*(1-w)/6
  let h := (w+x)/2-c*(w+x)*(2*w+x)/6
  let havg := (mu+x)/2-c*(2*mu₂+3*x*mu+x^2)/6
  let m₁ := (1+x)/2
  let m₂ := (1+x)*(2+x)/6
  let m₃ := (1+x)^2/4
  let K := (2*d-(1+x)*v)*(m₁-c*m₂)+v*(m₂-c*m₃)
  (2*G*u-v^2*x*w)*(1-c*w)*2*d*P
    -2*v*d*P*((G-v*w)*h+q*(G-(G*c+v)*mu+c*v*mu₂))
    -rho*q*havg*v^2*u*P-2*v*u*rho*(2*d-q*v)*K

theorem witness_pos {w : ℝ} (hw : 0 < w) (hi : w ≤ 1) : 0 < witness w :=
  mul_pos hw (by linarith)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def delta_bulkCoeffs : List BernsteinBox.Term :=
  [(7317, [0, 0, 0]), (-1280, [1, 0, 0]), (2100, [1, 0, 1])]

private theorem delta_bulk_check : BernsteinBox.check [1, 0, 1] delta_bulkCoeffs = true := by
  decide +kernel

theorem delta_bulk (u y t : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) :
    0 < delta (u/9) t := by
  have h := BernsteinBox.sound (xs := [u, y, t]) delta_bulk_check rfl (by simp_all)
  have he : BernsteinBox.eval delta_bulkCoeffs [u, y, t] = 6300 * (delta (u/9) t) - 63 := by
    norm_num [BernsteinBox.eval, BernsteinBox.monomial, delta_bulkCoeffs, delta, U, V, rho]
    ring
  rw [he] at h
  linarith only [h]

private def pivot_bulkCoeffs : List BernsteinBox.Term :=
  [(360693, [0, 0, 0]), (-140580, [1, 0, 0]), (132300, [1, 0, 1]), (5120, [2, 0, 0]),
   (-10500, [2, 0, 1])]

private theorem pivot_bulk_check : BernsteinBox.check [2, 0, 1] pivot_bulkCoeffs = true := by
  decide +kernel

theorem pivot_bulk (u y t : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) :
    0 < pivot (u/9) t := by
  have h := BernsteinBox.sound (xs := [u, y, t]) pivot_bulk_check rfl (by simp_all)
  have he : BernsteinBox.eval pivot_bulkCoeffs [u, y, t] = 56700 * (pivot (u/9) t) - 567 := by
    norm_num [BernsteinBox.eval, BernsteinBox.monomial, pivot_bulkCoeffs, pivot, delta, U, V, rho]
    ring
  rw [he] at h
  linarith only [h]

private def offGap_bulkCoeffs : List BernsteinBox.Term :=
  [(579911481, [0, 0, 0]), (-631483452, [1, 0, 0]), (685639080, [1, 0, 1]), (144919296, [2, 0, 0]),
   (-302452920, [2, 0, 1]), (148043700, [2, 0, 2]), (-2293760, [3, 0, 0]), (11907840, [3, 0, 1]),
   (-10539900, [3, 0, 2])]

private theorem offGap_bulk_check : BernsteinBox.check [3, 0, 2] offGap_bulkCoeffs = true := by
  decide +kernel

theorem offGap_bulk (u y t : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) :
    0 < offGap (u/9) t := by
  have h := BernsteinBox.sound (xs := [u, y, t]) offGap_bulk_check rfl (by simp_all)
  have he : BernsteinBox.eval offGap_bulkCoeffs [u, y, t] = 125023500 * (offGap (u/9) t) - 1250235 := by
    norm_num [BernsteinBox.eval, BernsteinBox.monomial, offGap_bulkCoeffs, offGap, pivot, delta, U, V, rho]
    ring
  rw [he] at h
  linarith only [h]

private def rowAction_bulkCoeffs : List BernsteinBox.Term :=
  [(62835284294793, [0, 0, 0]), (-22129458331680, [0, 1, 0]), (9407430407340, [0, 2, 0]), (-21502698073920, [0, 3, 0]),
   (-73931238276588, [1, 0, 0]), (30140132650857, [1, 0, 1]), (33845053919040, [1, 1, 0]), (8884460576880, [1, 1, 1]),
   (482960294775, [1, 2, 0]), (-8612764022835, [1, 2, 1]), (13145894637120, [1, 3, 0]), (-12653057511360, [1, 3, 1]),
   (22283658772182, [2, 0, 0]), (-33226816380597, [2, 0, 1]), (-3207366009225, [2, 0, 2]), (-8410075082640, [2, 1, 0]),
   (2298939364260, [2, 1, 1]), (15329511304380, [2, 1, 2]), (-3478448748915, [2, 2, 0]), (9470299877640, [2, 2, 1]),
   (-7178335676505, [2, 2, 2]), (-2164197813120, [2, 3, 0]), (5296213460160, [2, 3, 1]), (-2015394333120, [2, 3, 2]),
   (-2066851324458, [3, 0, 0]), (8836753531653, [3, 0, 1]), (-4110003785475, [3, 0, 2]), (-2438920037925, [3, 0, 3]),
   (233489193840, [3, 1, 0]), (-1369959238620, [3, 1, 1]), (-3516598241100, [3, 1, 2]), (3748111655400, [3, 1, 3]),
   (1075921495425, [3, 2, 0]), (-2929192370370, [3, 2, 1]), (3351537980910, [3, 2, 2]), (-1156854054825, [3, 2, 3]),
   (8729804160, [3, 3, 0]), (-619816095360, [3, 3, 1]), (690051337920, [3, 3, 2]), (-97218273600, [3, 3, 3]),
   (-10101652398, [4, 0, 0]), (-755186761107, [4, 0, 1]), (1590219849015, [4, 0, 2]), (-356973348375, [4, 0, 3]),
   (-159498730125, [4, 0, 4]), (91211022000, [4, 1, 0]), (139876189740, [4, 1, 1]), (-256525258500, [4, 1, 2]),
   (-449345175300, [4, 1, 3]), (212664973500, [4, 1, 4]), (-130427857665, [4, 2, 0]), (455373553320, [4, 2, 1]),
   (-632406523140, [4, 2, 2]), (400446698400, [4, 2, 3]), (-53166243375, [4, 2, 4]), (26233502400, [4, 3, 0]),
   (-19664104320, [4, 3, 1]), (-57581435520, [4, 3, 2]), (29319796800, [4, 3, 3]), (5697039744, [5, 0, 0]),
   (12350398698, [5, 0, 1]), (-130708726785, [5, 0, 2]), (138446558775, [5, 0, 3]), (-10970812125, [5, 0, 4]),
   (-8041103280, [5, 1, 0]), (10333472940, [5, 1, 1]), (58870351260, [5, 1, 2]), (-45083474100, [5, 1, 3]),
   (-16878172500, [5, 1, 4]), (6897214800, [5, 2, 0]), (-40822392555, [5, 2, 1]), (66400797330, [5, 2, 2]),
   (-53222503950, [5, 2, 3]), (16034263875, [5, 2, 4]), (-2111417280, [5, 3, 0]), (8744500800, [5, 3, 1]),
   (-4693127040, [5, 3, 2]), (-1714608000, [5, 3, 3]), (-92897280, [6, 0, 0]), (1108256256, [6, 0, 1]),
   (1802181150, [6, 0, 2]), (-9388371825, [6, 0, 3]), (5157219375, [6, 0, 4]), (197406720, [6, 1, 0]),
   (-2077261200, [6, 1, 1]), (633112200, [6, 1, 2]), (5895155700, [6, 1, 3]), (-2625493500, [6, 1, 4]),
   (-127733760, [6, 2, 0]), (1936373040, [6, 2, 1]), (-4426775955, [6, 2, 2]), (3700695600, [6, 2, 3]),
   (-1594049625, [6, 2, 4]), (46448640, [6, 3, 0]), (-564459840, [6, 3, 1]), (971611200, [6, 3, 2]),
   (-266716800, [6, 3, 3]), (-30965760, [7, 0, 1]), (66568320, [7, 0, 2]), (130249350, [7, 0, 3]),
   (-260465625, [7, 0, 4]), (64512000, [7, 1, 1]), (-190809360, [7, 1, 2]), (-14685300, [7, 1, 3]),
   (208372500, [7, 1, 4]), (-33546240, [7, 2, 1]), (169691760, [7, 2, 2]), (-166797225, [7, 2, 3]),
   (52093125, [7, 2, 4]), (10321920, [7, 3, 1]), (-47234880, [7, 3, 2]), (35985600, [7, 3, 3]),
   (2437120, [8, 1, 2]), (-4292400, [8, 1, 3]), (-2150400, [8, 2, 2]), (4410000, [8, 2, 3]),
   (573440, [8, 3, 2]), (-1176000, [8, 3, 3])]

private theorem rowAction_bulk_check : BernsteinBox.check [8, 3, 4] rowAction_bulkCoeffs = true := by
  decide +kernel

theorem rowAction_bulk (u y t : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) :
    0 < rowAction (u/9) ((u/9)+(1-(u/9))*y) t := by
  have h := BernsteinBox.sound (xs := [u, y, t]) rowAction_bulk_check rfl (by simp_all)
  have he : BernsteinBox.eval rowAction_bulkCoeffs [u, y, t] = 2460837550500 * (rowAction (u/9) ((u/9)+(1-(u/9))*y) t) - 24608375505 := by
    norm_num [BernsteinBox.eval, BernsteinBox.monomial, rowAction_bulkCoeffs, rowAction, pivot, delta, U, V, rho]
    ring
  rw [he] at h
  linarith only [h]

theorem delta_eight : 0 < delta (1/8) 0 := by norm_num [delta, U, V, rho]

theorem pivot_eight : 0 < pivot (1/8) 0 := by norm_num [pivot, delta, U, V, rho]

theorem offGap_eight : 0 < offGap (1/8) 0 := by norm_num [offGap, pivot, delta, U, V, rho]

private def rowAction_eightCoeffs : List BernsteinBox.Term :=
  [(280687454, [0]), (329228550, [1]), (392990535, [2]), (-536767560, [3])]

private theorem rowAction_eight_check : BernsteinBox.check [3] rowAction_eightCoeffs = true := by
  decide +kernel

theorem rowAction_eight (y : ℝ) (hy : 0 ≤ y ∧ y ≤ 1) :
    0 < rowAction (1/8) ((1/8)+(1-(1/8))*y) 0 := by
  have h := BernsteinBox.sound (xs := [y]) rowAction_eight_check rfl (by simp_all)
  have he : BernsteinBox.eval rowAction_eightCoeffs [y] = 140492800 * (rowAction (1/8) ((1/8)+(1-(1/8))*y) 0) - 1404928 := by
    norm_num [BernsteinBox.eval, BernsteinBox.monomial, rowAction_eightCoeffs, rowAction, pivot, delta, U, V, rho]
    ring
  rw [he] at h
  linarith only [h]

end
end DrsConjecture.SmallStarAnalytic
