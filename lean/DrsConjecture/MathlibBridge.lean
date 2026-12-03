import DrsConjecture.MainTheorem
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

open Set
open scoped RealInnerProductSpace

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {f g : H → ℝ} {grad : H → H} {dom : Set H} {L γ : ℝ}

private theorem line_deriv (x d : H) (t : ℝ) :
    HasDerivAt (fun u : ℝ => x + u • d) d t := by
  simpa using ((hasDerivAt_id t).smul_const d).const_add x

private theorem along_line (hf : ∀ z, HasFDerivAt f (innerSL ℝ (grad z)) z)
    (x d : H) (t : ℝ) :
    HasDerivAt (fun u : ℝ => f (x + u • d)) (inner ℝ (grad (x+t • d)) d) t :=
  (hf _).comp_hasDerivAt t (line_deriv x d t)

/-- At a minimizer of a sum with one convex summand, compare that summand
with its chord and differentiate the resulting upper bound from the right. -/
private theorem chord_optimality {h : H → ℝ} {s z : H} {a : ℝ}
    (hg : ConvexOn ℝ dom g) (hs : s ∈ dom) (hz : z ∈ dom)
    (hm : IsMinOn (fun x => h x + g x) dom s)
    (hd : HasDerivAt (fun t : ℝ => h (s+t • (z-s))) a 0) :
    0 ≤ a + (g z-g s) := by
  let F := fun t : ℝ => h (s+t • (z-s)) + t*(g z-g s)
  have hmin : IsMinOn F (Icc 0 1) 0 := by
    apply isMinOn_iff.mpr
    intro t ht
    have he : (1-t) • s + t • z = s+t • (z-s) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hc := hg.2 hs hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hm' := isMinOn_iff.mp hm _ (hg.1 hs hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))
    rw [he] at hc hm'
    simp only [smul_eq_mul] at hc
    simp only [F, zero_smul, add_zero, zero_mul]
    linarith
  have hd' : HasDerivAt F (a+(g z-g s)) 0 := by
    simpa [F] using hd.add ((hasDerivAt_id (0:ℝ)).mul_const (g z-g s))
  have ht : (1:ℝ) ∈ posTangentConeAt (Icc 0 1) 0 := by
    simpa using sub_mem_posTangentConeAt_of_segment_subset
      (show segment ℝ (0:ℝ) 1 ⊆ Icc 0 1 by rw [segment_eq_Icc zero_le_one])
  simpa using hmin.localize.hasFDerivWithinAt_nonneg hd'.hasFDerivAt.hasFDerivWithinAt ht

theorem subgrad_of_min_add_fderiv
    (hg : ConvexOn ℝ dom g) (hf : ∀ z, HasFDerivAt f (innerSL ℝ (grad z)) z)
    {s : H} (hs : s ∈ dom) (hm : IsMinOn (fun z => f z+g z) dom s) :
    IsSubgradOn dom g s (-grad s) := by
  refine ⟨hs, fun z hz => ?_⟩
  have hd := along_line hf s (z-s) 0
  simp only [zero_smul, add_zero] at hd
  have h := chord_optimality hg hs hz hm hd
  rw [inner_neg_left]; linarith

private theorem descent_lemma (hL : 0 < L)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (grad z)) z)
    (hlip : LipschitzWith (Real.toNNReal L) grad) (x d : H) :
    f (x+d) ≤ f x + inner ℝ (grad x) d + L/2*‖d‖^2 := by
  let F := fun t : ℝ => f (x+t • d) - t*inner ℝ (grad x) d - t^2*(L/2*‖d‖^2)
  have hd (t : ℝ) : HasDerivAt F
      (inner ℝ (grad (x+t • d)) d - inner ℝ (grad x) d - (2*t)*(L/2*‖d‖^2)) t := by
    simpa [F] using (((along_line hf x d t).sub ((hasDerivAt_id t).mul_const _)).sub
      (((hasDerivAt_id t).pow 2).mul_const (L/2*‖d‖^2)))
  have hanti : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    rw [(hd t).deriv, ← inner_sub_left]
    have hb := hlip.norm_sub_le (x+t • d) x
    rw [Real.coe_toNNReal _ hL.le, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht0] at hb
    nlinarith [real_inner_le_norm (grad (x+t • d)-grad x) d,
      mul_le_mul_of_nonneg_right hb (norm_nonneg d)]
  have h := hanti (show (0:ℝ) ∈ Ici 0 by simp) (show (1:ℝ) ∈ Ici 0 by simp) zero_le_one
  simp [F] at h
  linarith

/-- Convex smooth interpolation, including on incomplete real inner product spaces. -/
theorem convexSmooth_of_lipschitz_fderiv (hL : 0 < L) (hc : ConvexOn ℝ univ f)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (grad z)) z)
    (hlip : LipschitzWith (Real.toNNReal L) grad) : ConvexSmooth f grad L := by
  have hsupport (y z : H) : inner ℝ (grad y) (z-y) ≤ f z-f y := by
    have hm : IsMinOn (fun w => -f w+f w) univ y := by simp [isMinOn_iff]
    have h := chord_optimality hc (mem_univ y) (mem_univ z) hm (along_line hf y (z-y) 0).neg
    simp only [zero_smul, add_zero] at h
    linarith
  refine ⟨hL, fun x y => ?_⟩
  let v := grad x-grad y
  let d := -(1/L) • v
  have hu := descent_lemma hL hf hlip x d
  have hl := hsupport y (x+d)
  rw [show x+d-y = (x-y)+d by abel, inner_add_right] at hl
  have hnorm : ‖d‖^2 = (1/L)^2*‖v‖^2 := by simp [d, norm_smul, mul_pow, sq_abs]
  have hdiff : inner ℝ (grad x) d - inner ℝ (grad y) d = -(1/L)*‖v‖^2 := by
    rw [← inner_sub_left]; simp [d, v, real_inner_smul_right]
  rw [hnorm] at hu
  have hfactor : L/2*(1/L)^2 = 1/(2*L) := by field_simp
  rw [← mul_assoc, hfactor] at hu
  change 1/(2*L)*‖v‖^2 ≤ _
  rw [show 1/L = 2*(1/(2*L)) by ring] at hdiff
  linarith

/-- The gradient formulation uses the Riesz equivalence in Mathlib's HasGradientAt. -/
theorem convexSmooth_of_lipschitz_grad [CompleteSpace H] (hL : 0 < L) (hc : ConvexOn ℝ univ f)
    (hf : ∀ z, HasGradientAt f (grad z) z) (hlip : LipschitzWith (Real.toNNReal L) grad) :
    ConvexSmooth f grad L :=
  convexSmooth_of_lipschitz_fderiv hL hc (fun z => (hf z).hasFDerivAt) hlip

private theorem quadratic_line (x p d : H) :
    HasDerivAt (fun t : ℝ => (1/(2*γ))*‖x+t • d-p‖^2)
      ((1/(2*γ))*(2*inner ℝ (x-p) d)) 0 := by
  simpa using (((line_deriv x d 0).sub_const p).norm_sq.const_mul (1/(2*γ)))

theorem subgrad_of_prox_min (hγ : 0 < γ) (hg : ConvexOn ℝ dom g) {y p : H}
    (hy : y ∈ dom) (hm : IsMinOn (fun z => g z+(1/(2*γ))*‖z-p‖^2) dom y) :
    IsSubgradOn dom g y ((1/γ) • (p-y)) ∧ p-y = γ • ((1/γ) • (p-y)) := by
  refine ⟨⟨hy, fun z hz => ?_⟩, by simp [smul_smul, hγ.ne']⟩
  have hm' : IsMinOn (fun w => (1/(2*γ))*‖w-p‖^2+g w) dom y := by simpa [add_comm] using hm
  have h := chord_optimality hg hy hz hm' (quadratic_line y p (z-y))
  rw [real_inner_smul_left, ← neg_sub y p, inner_neg_left]
  rw [show 1/γ = 2*(1/(2*γ)) by ring]
  linarith

theorem smooth_prox_of_min_fderiv (hγ : 0 < γ)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (grad z)) z) {x w : H}
    (hm : IsMinOn (fun z => f z+(1/(2*γ))*‖z-w‖^2) univ x) : w = x+γ • grad x := by
  have h (d : H) : inner ℝ (grad x) d + (1/(2*γ))*(2*inner ℝ (x-w) d) = 0 := by
    have hmin : IsMinOn (fun t : ℝ => f (x+t • d)+(1/(2*γ))*‖x+t • d-w‖^2) univ 0 := by
      exact isMinOn_iff.mpr fun t _ => by simpa using isMinOn_iff.mp hm (x+t • d) (mem_univ _)
    have hd := (along_line hf x d 0).add (quadratic_line (γ := γ) x w d)
    simpa using (isLocalMinOn_univ_iff.mp hmin.localize).hasDerivAt_eq_zero hd
  let d := x + γ • grad x - w
  have hh := h d
  field_simp [hγ.ne'] at hh
  have hz : inner ℝ d d = 0 := by
    change inner ℝ (x + γ • grad x - w) d = 0
    rw [inner_sub_left, inner_add_left, real_inner_smul_left]
    rw [inner_sub_left] at hh
    linarith
  have := inner_self_eq_zero.mp hz
  exact (sub_eq_zero.mp this).symm

theorem smooth_prox_of_min [CompleteSpace H] (hγ : 0 < γ)
    (hf : ∀ z, HasGradientAt f (grad z) z) {x w : H}
    (hm : IsMinOn (fun z => f z+(1/(2*γ))*‖z-w‖^2) univ x) : w = x+γ • grad x :=
  smooth_prox_of_min_fderiv hγ (fun z => (hf z).hasFDerivAt) hm

theorem subgrad_of_min_add [CompleteSpace H] (hg : ConvexOn ℝ dom g)
    (hf : ∀ z, HasGradientAt f (grad z) z) {s : H} (hs : s ∈ dom)
    (hm : IsMinOn (fun z => f z+g z) dom s) : IsSubgradOn dom g s (-grad s) :=
  subgrad_of_min_add_fderiv hg (fun z => (hf z).hasFDerivAt) hs hm

/-- Build the orbit directly from two variational proximal minimizations. -/
noncomputable def DrsOrbit.ofVariational {lam : ℝ} (s : H) (w x y : ℕ → H)
    (hγ : 0 < γ) (hL : 0 < L) (hlam : 0 < lam) (hc : ConvexOn ℝ univ f)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (grad z)) z) (hlip : LipschitzWith (Real.toNNReal L) grad)
    (hg : ConvexOn ℝ dom g) (hs : s ∈ dom) (hm : IsMinOn (fun z => f z+g z) dom s)
    (hx : ∀ k, IsMinOn (fun z => f z+(1/(2*γ))*‖z-w k‖^2) univ (x k))
    (hy : ∀ k, y k ∈ dom)
    (hp : ∀ k, IsMinOn (fun z => g z+(1/(2*γ))*‖z-((2:ℝ) • x k-w k)‖^2) dom (y k))
    (hu : ∀ k, w (k+1) = w k+lam • (y k-x k)) : DrsOrbit H where
  f := f
  g := g
  dom := dom
  grad := grad
  s := s
  w := w
  x := x
  y := y
  ξ k := (1/γ) • ((2:ℝ) • x k-w k-y k)
  γ := γ
  L := L
  lam := lam
  hγ := hγ
  hlam := hlam
  hf := convexSmooth_of_lipschitz_fderiv hL hc hf hlip
  hs_opt := subgrad_of_min_add_fderiv hg hf hs hm
  hx_prox k := smooth_prox_of_min_fderiv hγ hf (hx k)
  hy_prox k := subgrad_of_prox_min hγ hg (hy k) (hp k)
  hw_upd := hu

theorem conjecture_5_1_of_mathlib [CompleteSpace H] {lam : ℝ} (s : H) (w x y : ℕ → H)
    (hγ : 0 < γ) (hL : 0 < L) (hlam : 0 < lam) (hc : ConvexOn ℝ univ f)
    (hf : ∀ z, HasGradientAt f (grad z) z) (hlip : LipschitzWith (Real.toNNReal L) grad)
    (hg : ConvexOn ℝ dom g) (hs : s ∈ dom) (hm : IsMinOn (fun z => f z+g z) dom s)
    (hx : ∀ k, IsMinOn (fun z => f z+(1/(2*γ))*‖z-w k‖^2) univ (x k))
    (hy : ∀ k, y k ∈ dom)
    (hp : ∀ k, IsMinOn (fun z => g z+(1/(2*γ))*‖z-((2:ℝ) • x k-w k)‖^2) dom (y k))
    (hu : ∀ k, w (k+1) = w k+lam • (y k-x k))
    (hr : γ*L ≤ 2*Real.sqrt 2-1) (hl : lam ≤ (1+Real.sqrt 5)/2) (N : ℕ) (hN : 1 ≤ N) :
    f (y (N-1))+g (y (N-1))-(f s+g s) ≤
      ‖w 0-(s+γ • grad s)‖^2/(4*γ*(1+((N-1:ℕ):ℝ)*lam)) :=
  conjecture_5_1 (DrsOrbit.ofVariational s w x y hγ hL hlam hc
    (fun z => (hf z).hasFDerivAt) hlip hg hs hm hx hy hp hu) hr hl N hN

end DrsConjecture
