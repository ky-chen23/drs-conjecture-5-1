import DrsConjecture.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace DrsConjecture

section Sharpness

/-- Exact global 1D tightness construction for Theorem 1.1:
for EVERY `γ > 0`, `L > 0`, `lam > 0`, `n : ℕ` (`N = n + 1`), and `R > 0`,
`f ≡ 0` and `g(z) = τ |z|` with `τ = R / (2 γ (1 + n λ))`, `w 0 = R`, `s = 0`
forms a valid `DrsOrbit ℝ` attaining EXACT equality
`F(y n) - F(s) = R^2 / (4 γ (1 + n λ))`. -/
theorem drs_global_sharpness (γ L lam R : ℝ) (hγ : 0 < γ) (hL : 0 < L) (hlam : 0 < lam)
    (hR : 0 < R) (n : ℕ) :
    ∃ O : DrsOrbit ℝ,
      O.γ = γ ∧ O.L = L ∧ O.lam = lam ∧ O.w 0 - O.wStar = R ∧
      O.f (O.y n) + O.g (O.y n) - (O.f O.s + O.g O.s)
        = R ^ 2 / (4 * γ * (1 + (n : ℝ) * lam)) := by
  let τ : ℝ := R / (2 * γ * (1 + (n : ℝ) * lam))
  have hAn : (0 : ℝ) < 1 + (n : ℝ) * lam := by positivity
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  let prox_abs : ℝ → ℝ := fun z =>
    if z > γ * τ then z - γ * τ else if z < -(γ * τ) then z + γ * τ else 0
  let w_rec : ℕ → ℝ := Nat.rec R (fun _ prev => prev + lam * (prox_abs prev - prev))
  let y_rec : ℕ → ℝ := fun k => prox_abs (w_rec k)
  let ξ_rec : ℕ → ℝ := fun k => (w_rec k - y_rec k) / γ
  refine ⟨{
    f := fun _ => 0
    grad := fun _ => 0
    dom := Set.univ
    g := fun z => τ * |z|
    γ := γ
    L := L
    lam := lam
    s := 0
    w := w_rec
    x := w_rec
    y := y_rec
    ξ := ξ_rec
    hγ := hγ
    hlam := hlam
    hf := convexSmooth_zero hL
    hs_opt := ⟨Set.mem_univ 0, fun z _ => by simp; exact mul_nonneg (le_of_lt hτ_pos) (abs_nonneg z)⟩
    hx_prox := fun k => by simp
    hy_prox := fun k => by
      refine ⟨⟨Set.mem_univ _, fun z _ => ?_⟩, ?_⟩
      · -- Soft-thresholding subgradient inequality
        dsimp only [y_rec, ξ_rec, prox_abs]
        have hin : ∀ a b : ℝ, inner ℝ a b = b * a := fun a b => by simp [RCLike.inner_apply]
        simp_rw [hin]
        split_ifs with h1 h2
        · -- w_k > γ τ => y = w_k - γ τ, ξ = τ
          have hxi : (w_rec k - (w_rec k - γ * τ)) / γ = τ := by field_simp [ne_of_gt hγ]; ring
          rw [hxi, abs_of_pos (show 0 < w_rec k - γ * τ by linarith)]
          have hza : z ≤ |z| := le_abs_self z
          nlinarith [le_of_lt hτ_pos]
        · -- w_k < -γ τ => y = w_k + γ τ, ξ = -τ
          have hxi : (w_rec k - (w_rec k + γ * τ)) / γ = -τ := by field_simp [ne_of_gt hγ]; ring
          rw [hxi, abs_of_neg (show w_rec k + γ * τ < 0 by linarith)]
          have hza : -z ≤ |z| := neg_le_abs z
          nlinarith [le_of_lt hτ_pos]
        · -- |w_k| ≤ γ τ => y = 0, |ξ| = |w_rec k| / γ ≤ τ
          push_neg at h1 h2
          simp only [sub_zero, abs_zero, mul_zero]
          have hle : |z * (w_rec k / γ)| ≤ τ * |z| := by
            rw [abs_mul, abs_div, abs_of_pos hγ, mul_comm |z| _]
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg z)
            rw [div_le_iff₀ hγ, abs_le]
            exact ⟨by linarith, by linarith⟩
          exact le_trans (le_abs_self _) hle
      · -- 2 x - w - y = γ ξ
        dsimp only [y_rec, ξ_rec]
        rw [smul_eq_mul, smul_eq_mul]
        field_simp [ne_of_gt hγ]
        ring
    hw_upd := fun k => rfl
  }, rfl, rfl, rfl, by simp [DrsOrbit.wStar, w_rec], ?_⟩
  -- Prove exact trajectory formula `w_rec k = R - k * lam * γ * τ` for all `k ≤ n`:
  have htraj : ∀ k ≤ n, w_rec k = R - (k : ℝ) * lam * γ * τ := by
    intro k hk
    induction k with
    | zero => simp [w_rec]
    | succ k ih =>
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have hw_k := ih hk'
      have hgt : γ * τ < w_rec k := by
        rw [hw_k]
        have hR_eq : R = 2 * γ * τ * (1 + (n : ℝ) * lam) := by
          dsimp [τ]; field_simp [ne_of_gt hγ, ne_of_gt hAn]
        have hkn : (k : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_succ_le hk
        have hpos_nk : (0 : ℝ) < (2 * (n : ℝ) - (k : ℝ)) * lam :=
          mul_pos (by linarith) hlam
        have hgt_id : R - (k : ℝ) * lam * γ * τ - γ * τ
            = γ * τ * (1 + (2 * (n : ℝ) - (k : ℝ)) * lam) := by
          rw [hR_eq]; ring
        have hmul : 0 < γ * τ * (1 + (2 * (n : ℝ) - (k : ℝ)) * lam) :=
          mul_pos (mul_pos hγ hτ_pos) (by linarith)
        linarith
      change w_rec k + lam * (prox_abs (w_rec k) - w_rec k) = R - ((k + 1 : ℕ) : ℝ) * lam * γ * τ
      dsimp only [prox_abs]
      rw [if_pos hgt, hw_k]
      push_cast
      ring
  have hwn := htraj n le_rfl
  have hgtn : γ * τ < w_rec n := by
    rw [hwn]
    have hR_eq : R = 2 * γ * τ * (1 + (n : ℝ) * lam) := by
      dsimp [τ]; field_simp [ne_of_gt hγ, ne_of_gt hAn]
    have hgtn_id : R - (n : ℝ) * lam * γ * τ - γ * τ
        = γ * τ * (1 + (n : ℝ) * lam) := by
      rw [hR_eq]; ring
    have hmul : 0 < γ * τ * (1 + (n : ℝ) * lam) := mul_pos (mul_pos hγ hτ_pos) hAn
    linarith
  dsimp only [y_rec, prox_abs]
  rw [if_pos hgtn, hwn]
  have hyn_pos : 0 < R - (n : ℝ) * lam * γ * τ - γ * τ := by linarith
  simp only [abs_zero, mul_zero, zero_add, sub_zero]
  rw [abs_of_pos hyn_pos]
  have hR_eq : R = 2 * γ * τ * (1 + (n : ℝ) * lam) := by
    dsimp [τ]; field_simp [ne_of_gt hγ, ne_of_gt hAn]
  have hyn_eq : R - (n : ℝ) * lam * γ * τ - γ * τ = R / 2 := by linarith
  rw [hyn_eq]
  dsimp [τ]
  field_simp [ne_of_gt hγ, ne_of_gt hAn]
  ring


private theorem sharp_angle (r : ℝ) (hr : 2*Real.sqrt 2-1 < r) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ 1 < 2*r*q*(1-q+q*((1-r)/(1+r))^2) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h1 : 1 < r := by linarith [show (1:ℝ) < Real.sqrt 2 by nlinarith [Real.sqrt_nonneg 2]]
  have hp : 0 < 1+r := by linarith
  by_cases h : r < 2
  · let q := (1+r)^2/(8*r)
    refine ⟨q, by dsimp [q]; positivity, ?_, ?_⟩
    · apply (div_lt_iff₀ (by linarith : 0 < 8*r)).mpr
      nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h)]
    · have he : 2*r*q*(1-q+q*((1-r)/(1+r))^2) = (1+r)^2/8 := by
        dsimp [q]; field_simp; ring
      rw [he]
      nlinarith [mul_self_lt_mul_self (by positivity : 0 ≤ 2*Real.sqrt 2) (by linarith : 2*Real.sqrt 2 < 1+r)]
  · refine ⟨1/2, by norm_num, by norm_num, ?_⟩
    have ht : 0 < ((1-r)/(1+r))^2 := sq_pos_of_ne_zero (div_ne_zero (by linarith) hp.ne')
    nlinarith [mul_pos (by linarith : 0 < r) ht]

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem plane_inner (x y : Plane) : inner ℝ x y = x 0*y 0+x 1*y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, mul_comm]

private theorem plane_norm (x : Plane) : ‖x‖^2 = (x 0)^2+(x 1)^2 := by
  rw [← real_inner_self_eq_norm_sq, plane_inner]; ring

/-- A rank-one quadratic followed by projection on an oblique line gives a
strict first-step violation for every stepsize product above the sharp cap. -/
theorem drs_stepsize_threshold_sharp (γ L lam : ℝ) (hγ : 0 < γ) (hL : 0 < L)
    (hlam : 0 < lam) (hr : 2*Real.sqrt 2-1 < γ*L) :
    ∃ O : DrsOrbit (EuclideanSpace ℝ (Fin 2)), O.γ = γ ∧ O.L = L ∧ O.lam = lam ∧
      ‖O.w 0-O.wStar‖^2/(4*O.γ) < O.f (O.y 0)+O.g (O.y 0)-(O.f O.s+O.g O.s) := by
  let r := γ*L
  let t := (1-r)/(1+r)
  obtain ⟨q,hq,hq1,hratio⟩ := sharp_angle r hr
  let a := Real.sqrt q
  let b := Real.sqrt (1-q)
  have ha : a^2 = q := Real.sq_sqrt hq.le
  have hb : b^2 = 1-q := Real.sq_sqrt (by linarith)
  let u : Plane := !₂[a,b]
  have unit : inner ℝ u u = 1 := by rw [plane_inner]; change a*a+b*b=1; nlinarith
  let grad := fun z : Plane => (!₂[L*z 0,0] : Plane)
  let X := fun w : Plane => (!₂[w 0/(1+r),w 1] : Plane)
  let P := fun p : Plane => inner ℝ u p • u
  let Y := fun w : Plane => P ((2:ℝ) • X w-w)
  let init : Plane := !₂[t*a,b]
  let w : ℕ → Plane := Nat.rec init (fun _ z => z+lam • (Y z-X z))
  let dom := Submodule.span ℝ ({u} : Set Plane)
  have hden : 0 < 1+r := by dsimp [r]; positivity
  have hres (v : Plane) : v = X v+γ • grad (X v) := by
    ext i
    fin_cases i
    · change v 0 = v 0/(1+r)+γ*(L*(v 0/(1+r)))
      field_simp; dsimp [r]
    · change v 1 = v 1+γ*0
      ring
  have hf : ConvexSmooth (fun z : Plane => L/2*(z 0)^2) grad L := by
    refine ⟨hL, fun x y => ?_⟩
    rw [plane_norm, plane_inner]
    change 1/(2*L)*((L*x 0-L*y 0)^2+(0-0:ℝ)^2) ≤
      L/2*(x 0)^2-L/2*(y 0)^2-(L*y 0*(x 0-y 0)+0*(x 1-y 1))
    apply le_of_eq; field_simp; ring
  have hproj (p : Plane) : IsSubgradOn (dom : Set Plane) (fun _ => 0) (P p) ((1/γ) • (p-P p)) := by
    refine ⟨dom.smul_mem _ (Submodule.mem_span_singleton_self _), fun z hz => ?_⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    have ho : inner ℝ (p-P p) u = 0 := by
      rw [inner_sub_left, real_inner_comm u p]
      rw [show P p = inner ℝ u p • u from rfl, real_inner_smul_left, unit]; ring
    rw [real_inner_smul_left, inner_sub_right, show P p = inner ℝ u p • u from rfl,
      real_inner_smul_right, real_inner_smul_right, ho]
    simp
  let O : DrsOrbit Plane := {
    f := fun z => L/2*(z 0)^2, grad := grad, dom := dom, g := fun _ => 0
    γ := γ, L := L, lam := lam, s := 0, w := w, x := fun k => X (w k), y := fun k => Y (w k)
    ξ := fun k => (1/γ) • ((2:ℝ) • X (w k)-w k-Y (w k))
    hγ := hγ, hlam := hlam, hf := hf
    hs_opt := ⟨dom.zero_mem, fun z _ => by rw [plane_inner]; change -(L*0)*_ + -0*_ ≤ (0:ℝ)-0; ring_nf; rfl⟩
    hx_prox k := hres _
    hy_prox k := ⟨hproj _, by simp [smul_smul, hγ.ne']⟩
    hw_upd k := rfl }
  refine ⟨O, rfl, rfl, rfl, ?_⟩
  have hg0 : grad 0 = 0 := by ext i; fin_cases i <;> simp [grad]
  have hd : inner ℝ u ((2:ℝ) • X init-init) = q*t^2+(1-q) := by
    rw [plane_inner]
    change a*(2*(t*a/(1+r))-t*a)+b*(2*b-b) = _
    have ht : 2*(t*a/(1+r))-t*a = a*t^2 := by dsimp [t]; field_simp; ring
    rw [ht]; nlinarith [congrArg (fun x : ℝ => x*t^2) ha]
  let D := q*t^2+(1-q)
  have hD : 0 < D := add_pos_of_nonneg_of_pos (mul_nonneg hq.le (sq_nonneg t)) (sub_pos.mpr hq1)
  have hw : ‖init‖^2 = D := by
    rw [plane_norm]; change (t*a)^2+b^2 = _
    rw [mul_pow, ha, hb]; dsimp [D]; ring
  have hy : Y init 0 = D*a := by change inner ℝ u ((2:ℝ) • X init-init)*a = _; rw [hd]
  change ‖init-(0+γ • grad 0)‖^2/(4*γ) < L/2*(Y init 0)^2+0-(L/2*(0:ℝ)^2+0)
  rw [hg0]; simp only [smul_zero, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, hw, hy]
  rw [mul_pow, ha]
  apply (div_lt_iff₀ (by positivity)).mpr
  have hh : 1 < 2*r*q*D := by dsimp [D,t]; linarith
  have hh' := mul_lt_mul_of_pos_right hh hD
  dsimp only [r] at hh'; nlinarith


/-- The asymmetric two-slope proximal map violates the second-horizon bound
at every relaxation above the golden ratio, for any positive smoothness cap. -/
theorem drs_relaxation_threshold_sharp (γ L lam : ℝ) (hγ : 0 < γ) (hL : 0 < L)
    (hφ : (1+Real.sqrt 5)/2 < lam) :
    ∃ O : DrsOrbit ℝ, O.γ = γ ∧ O.L = L ∧ O.lam = lam ∧
      ‖O.w 0-O.wStar‖^2/(4*O.γ*(1+O.lam)) <
        O.f (O.y 1)+O.g (O.y 1)-(O.f O.s+O.g O.s) := by
  let b := (lam-1)/2
  have hlam : 1 < lam := by linarith [bracket_37_25_lt_phi]
  have hb : 0 < b := by dsimp [b]; linarith
  let g := fun z : ℝ => max z (-b*z)
  let prox := fun w : ℝ => if γ < w then w-γ else if w < -γ*b then w+γ*b else 0
  let w : ℕ → ℝ := Nat.rec γ (fun _ u => u+lam*(prox u-u))
  have hg (u : ℝ) : IsSubgradOn Set.univ g (prox u) ((u-prox u)/γ) := by
    refine ⟨Set.mem_univ _, fun z _ => ?_⟩
    simp only [RCLike.inner_apply, conj_trivial]
    dsimp only [prox, g]
    split_ifs with h1 h2
    · rw [max_eq_left (show -b*(u-γ) ≤ u-γ by nlinarith [mul_pos hb (sub_pos.mpr h1)])]
      have he : (u-(u-γ))/γ = 1 := by field_simp; ring
      rw [he, mul_one]; linarith [le_max_left z (-b*z)]
    · have hu : u+γ*b < 0 := by linarith
      rw [max_eq_right (show u+γ*b ≤ -b*(u+γ*b) by nlinarith [mul_neg_of_pos_of_neg hb hu])]
      have he : (u-(u+γ*b))/γ = -b := by field_simp; ring
      rw [he]; linarith [le_max_right z (-b*z)]
    · simp only [sub_zero, mul_zero, max_self]
      have hi : u/γ ≤ 1 := (div_le_one hγ).mpr (le_of_not_gt h1)
      have lo : -b ≤ u/γ := (le_div_iff₀ hγ).mpr (by linarith)
      rcases le_total 0 z with hz | hz
      · exact (by simpa using mul_le_mul_of_nonneg_left hi hz : z*(u/γ) ≤ z).trans (le_max_left ..)
      · exact (by simpa [mul_comm] using mul_le_mul_of_nonpos_left lo hz : z*(u/γ) ≤ -b*z).trans (le_max_right ..)
  let O : DrsOrbit ℝ := {
    f := fun _ => 0, grad := fun _ => 0, dom := Set.univ, g := g
    γ := γ, L := L, lam := lam, s := 0, w := w, x := w, y := fun k => prox (w k)
    ξ := fun k => (w k-prox (w k))/γ
    hγ := hγ, hlam := by linarith, hf := convexSmooth_zero hL
    hs_opt := ⟨Set.mem_univ _, fun z _ => by
      simp [g]; by_cases hz : 0 ≤ z
      · exact Or.inl hz
      · exact Or.inr (mul_nonpos_of_nonneg_of_nonpos hb.le (le_of_not_ge hz))⟩
    hx_prox := fun k => by simp
    hy_prox := fun k => ⟨hg _, by simp only [smul_eq_mul]; field_simp; ring⟩
    hw_upd := fun _ => rfl }
  refine ⟨O, rfl, rfl, rfl, ?_⟩
  have hfirst : prox γ = 0 := by
    dsimp only [prox]
    rw [if_neg (lt_irrefl _), if_neg (by nlinarith [mul_pos hγ hb])]
  have hw : w 1 = -2*γ*b := by
    change γ+lam*(prox γ-γ) = _
    rw [hfirst]; dsimp [b]; ring
  have hy : prox (w 1) = -γ*b := by
    rw [hw]; dsimp only [prox]
    rw [if_neg (by nlinarith [mul_pos hγ hb]), if_pos (by nlinarith [mul_pos hγ hb])]; ring
  change ‖γ-(0+γ*(0:ℝ))‖^2/(4*γ*(1+lam)) < 0+g (prox (w 1))-(0+g 0)
  rw [hy]
  simp only [mul_zero, add_zero, sub_zero, Real.norm_eq_abs, sq_abs, g, max_self, zero_add]
  apply lt_of_lt_of_le _ (le_max_right ..)
  apply (div_lt_iff₀ (by positivity)).mpr
  have hlt : Real.sqrt 5 < 2*lam-1 := by linarith
  have hs := mul_self_lt_mul_self (Real.sqrt_nonneg 5) hlt
  have hpoly : 0 < lam^2-lam-1 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have hprod := mul_pos (mul_pos (sq_pos_of_pos hγ) (by linarith : 0 < lam)) hpoly
  dsimp [b]; nlinarith

end Sharpness

end DrsConjecture
