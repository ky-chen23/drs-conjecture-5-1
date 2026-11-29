import DrsConjecture.Normalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped RealInnerProductSpace

namespace DrsConjecture

section TailAndTerminal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unshifted discrete energy `E_k` at zero-based iterate `k` (`t = k * λ`). -/
def E_pot (C : CanonicalDrs H) (k : ℕ) : ℝ :=
  ‖C.x k + C.a k‖ ^ 2
    + 2 * ((k : ℝ) * C.lam) * (C.f (C.x k) + C.g (C.y k))
    + ((k : ℝ) * C.lam) * ((k : ℝ) * C.lam + 2) * ‖C.d k‖ ^ 2

/-- Scaled potential `V_k = E_k - (k * λ / r) ‖a_k‖^2`. -/
noncomputable def V_pot (C : CanonicalDrs H) (k : ℕ) : ℝ :=
  E_pot C k - ((k : ℝ) * C.lam / C.r) * ‖C.a k‖ ^ 2

/-- Shifted potential `W_k = E_k - ((k - 1) * λ / r) ‖a_k‖^2` (for `k ≥ 1`). -/
noncomputable def W_pot (C : CanonicalDrs H) (k : ℕ) : ℝ :=
  E_pot C k - (((k : ℝ) - 1) * C.lam / C.r) * ‖C.a k‖ ^ 2

/-- Initial scaled potential satisfies `V_0 = E_0 = ‖w_0‖^2`. -/
theorem V_pot_zero (C : CanonicalDrs H) : V_pot C 0 = ‖C.w 0‖ ^ 2 := by
  unfold V_pot E_pot
  have hxa : C.x 0 + C.a 0 = C.w 0 := by rw [C.hx_def 0]; abel
  simp [hxa]

/-- Whenever `k : ℕ`, `V_k ≤ W_k`. -/
theorem V_pot_le_W_pot (C : CanonicalDrs H) (k : ℕ) : V_pot C k ≤ W_pot C k := by
  unfold V_pot W_pot
  have h : 0 ≤ C.lam / C.r * ‖C.a k‖ ^ 2 :=
    mul_nonneg (div_nonneg (le_of_lt C.hlam) (le_of_lt C.hr)) (sq_nonneg _)
  have hid : (((k : ℝ) - 1) * C.lam / C.r) * ‖C.a k‖ ^ 2
      = ((k : ℝ) * C.lam / C.r) * ‖C.a k‖ ^ 2 - (C.lam / C.r) * ‖C.a k‖ ^ 2 := by ring
  linarith

/-- Three-point terminal inequality for `V_k`:
at smoothness cap `r = 11/6` (or `64/35`), if `t := k * λ ≥ 1`, then
`4 * (1 + k * λ) * (f (y k) + g (y k)) ≤ V_k`. -/
theorem three_point_terminal_scaled (C : CanonicalDrs H)
    (hr_eq : C.r = 11 / 6 ∨ C.r = 64 / 35) {k : ℕ} (ht : 1 ≤ (k : ℝ) * C.lam) :
    4 * (1 + (k : ℝ) * C.lam) * (C.f (C.y k) + C.g (C.y k)) ≤ V_pot C k := by
  set t := (k : ℝ) * C.lam
  set r := C.r
  set x := C.x k
  set y := C.y k
  set a := C.a k
  set d := C.d k
  set c := C.grad y
  set fx := C.f x
  set fy := C.f y
  set g := C.g y
  have hxy : y = x - d := by dsimp [y, x, d]; rw [C.hd_def k]; abel
  have hba : C.ξ k = d - a := by dsimp [d, a]; rw [C.d_eq_a_add_xi k]; abel
  have hrpos : 0 < r := C.hr
  have hrne : r ≠ 0 := ne_of_gt hrpos
  have ht0 : 0 ≤ t := by positivity
  have h2t : 0 < 2 + t := by linarith
  have h2tne : 2 + t ≠ 0 := ne_of_gt h2t
  set kT := 4 * (1 + t) / (2 + t)
  set hT := kT * (1 + t)
  set q := x - (t + 2) • d
  set A := (2 * t + 4) / r
  set B := (kT - hT / r) / 2
  set Ccoef := 2 * (1 + t) / r - kT ^ 2 / 4
  have hApos : 0 < A := by dsimp [A]; positivity
  have hAne : A ≠ 0 := ne_of_gt hApos
  set detScaled := 12 * t ^ 2 + (36 - 4 * r ^ 2 - 8 * r) * t + 4 * (8 - (1 + r) ^ 2)
  have hdet_pos : 0 < detScaled := by
    dsimp [detScaled]
    rcases hr_eq with hr1 | hr2
    · change r = 11 / 6 at hr1; rw [hr1]; nlinarith
    · change r = 64 / 35 at hr2; rw [hr2]; nlinarith
  have hschur : A * Ccoef - B ^ 2 = (1 + t) / (r ^ 2 * (2 + t) ^ 2) * detScaled := by
    dsimp [A, B, Ccoef, kT, hT, detScaled]
    field_simp [hrne, h2tne]
    ring
  have hs0 : 0 ≤ inner ℝ a x - fx - (1 / (2 * r)) * ‖a‖ ^ 2 := by
    have := C.J_cocoercive x; rw [← C.ha_def k] at this; linarith
  have hs1 : 0 ≤ fx - (1 / (2 * r)) * ‖a‖ ^ 2 := by
    have := C.f_cocoercive_zero x; rw [← C.ha_def k] at this; linarith
  have hs2 : 0 ≤ inner ℝ c y - fy - (1 / (2 * r)) * ‖c‖ ^ 2 := by
    have := C.J_cocoercive y; exact sub_nonneg.mpr this
  have hs3 : 0 ≤ fx - fy - inner ℝ c d - (1 / (2 * r)) * ‖a - c‖ ^ 2 := by
    have h1 := C.hf.2 x y
    have hxd : x - y = d := by rw [hxy]; abel
    rw [← C.ha_def k, hxd] at h1
    linarith
  have hs4 : 0 ≤ inner ℝ (d - a) y - g := by
    rw [← hba]; exact C.I_nonneg k
  have hsq1 : 0 ≤ ‖q + a - (kT / 2) • c‖ ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ A * ‖a + (B / A) • c‖ ^ 2 := mul_nonneg (le_of_lt hApos) (sq_nonneg _)
  have hsq3 : 0 ≤ (A * Ccoef - B ^ 2) / A * ‖c‖ ^ 2 := by
    have : 0 ≤ (A * Ccoef - B ^ 2) / A := by
      rw [hschur]
      exact div_nonneg (mul_nonneg (by positivity) (le_of_lt hdet_pos)) (le_of_lt hApos)
    exact mul_nonneg this (sq_nonneg _)
  have hid : V_pot C k - 4 * (1 + t) * (fy + g)
      = 2 * (2 + t) * (inner ℝ a x - fx - (1 / (2 * r)) * ‖a‖ ^ 2)
        + kT * (fx - (1 / (2 * r)) * ‖a‖ ^ 2)
        + kT * (inner ℝ c y - fy - (1 / (2 * r)) * ‖c‖ ^ 2)
        + hT * (fx - fy - inner ℝ c d - (1 / (2 * r)) * ‖a - c‖ ^ 2)
        + 2 * (2 + t) * (inner ℝ (d - a) y - g)
        + ‖q + a - (kT / 2) • c‖ ^ 2
        + A * ‖a + (B / A) • c‖ ^ 2
        + ((A * Ccoef - B ^ 2) / A) * ‖c‖ ^ 2 := by
    have hexp_xa : ‖x + a‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ a x + ‖a‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_comm a x]
    have hexp_q : ‖q + a - (kT / 2) • c‖ ^ 2
        = ‖x‖ ^ 2 + (t + 2) ^ 2 * ‖d‖ ^ 2 + ‖a‖ ^ 2 + (kT / 2) ^ 2 * ‖c‖ ^ 2
          - 2 * (t + 2) * inner ℝ d x + 2 * inner ℝ a x - kT * inner ℝ c x
          - 2 * (t + 2) * inner ℝ d a + kT * (t + 2) * inner ℝ c d - kT * inner ℝ c a := by
      have hqv : q + a - (kT / 2) • c = x - ((t + 2) • d - a + (kT / 2) • c) := by
        dsimp [q]; abel
      rw [hqv, norm_sub_sq_real]
      have h1 : ‖(t + 2) • d - a + (kT / 2) • c‖ ^ 2
          = (t + 2) ^ 2 * ‖d‖ ^ 2 + ‖a‖ ^ 2 + (kT / 2) ^ 2 * ‖c‖ ^ 2
            - 2 * (t + 2) * inner ℝ d a + kT * (t + 2) * inner ℝ c d - kT * inner ℝ c a := by
        rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
            Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, sq_abs]
        simp_rw [inner_sub_left, real_inner_smul_left, real_inner_smul_right, real_inner_comm a d,
            real_inner_comm a c, real_inner_comm d c]
        ring
      rw [h1, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm x d, real_inner_comm x a, real_inner_comm x c]
      ring
    have hexp_aBc : ‖a + (B / A) • c‖ ^ 2
        = ‖a‖ ^ 2 + 2 * (B / A) * inner ℝ c a + (B / A) ^ 2 * ‖c‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
          real_inner_comm a c]
      ring
    have hexp_ac : ‖a - c‖ ^ 2 = ‖a‖ ^ 2 - 2 * inner ℝ c a + ‖c‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm a c]
    have hy_in : inner ℝ (d - a) y = inner ℝ d x - ‖d‖ ^ 2 - inner ℝ a x + inner ℝ d a := by
      rw [hxy, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
          real_inner_comm a d]
      ring
    have hcy_in : inner ℝ c y = inner ℝ c x - inner ℝ c d := by
      rw [hxy, inner_sub_right]
    unfold V_pot E_pot
    change ‖x + a‖ ^ 2 + 2 * t * (fx + g) + t * (t + 2) * ‖d‖ ^ 2 - t / r * ‖a‖ ^ 2 - 4 * (1 + t) * (fy + g) = _
    rw [hexp_xa, hexp_q, hexp_aBc, hexp_ac, hy_in, hcy_in]
    field_simp [hAne]
    dsimp only [A, B, Ccoef, kT, hT]
    field_simp [hrne, h2tne]
    ring
  have hrem_nn : 0 ≤ V_pot C k - 4 * (1 + t) * (fy + g) := by
    rw [hid]
    have hw0 : 0 ≤ 2 * (2 + t) := by positivity
    have hw1 : 0 ≤ kT := by dsimp [kT]; positivity
    have hw3 : 0 ≤ hT := by dsimp [hT, kT]; positivity
    nlinarith
  linarith

/-- Shifted three-point terminal inequality (`W_k ≥ 4*(1 + k*λ)*(f(y_k) + g(y_k))` for `k * λ ≥ 1`). -/
theorem three_point_terminal_shifted (C : CanonicalDrs H)
    (hr_eq : C.r = 11 / 6 ∨ C.r = 64 / 35) {k : ℕ} (ht : 1 ≤ (k : ℝ) * C.lam) :
    4 * (1 + (k : ℝ) * C.lam) * (C.f (C.y k) + C.g (C.y k)) ≤ W_pot C k :=
  le_trans (three_point_terminal_scaled C hr_eq ht) (V_pot_le_W_pot C k)

/-- Combined nonnegativity of the six convex/cocoercive interpolation slacks in `V_pot` / `W_pot`. -/
noncomputable def step_slacks (C : CanonicalDrs H) (k : ℕ) : ℝ :=
  let i : ℝ := (k : ℝ) + 1
  let tk : ℝ := (k : ℝ) * C.lam
  let u : ℝ := i * C.lam
  2 * C.lam * (inner ℝ (C.ξ k) (C.y k) - C.g (C.y k))
    + 2 * u * (C.g (C.y k) - C.g (C.y (k + 1)) - inner ℝ (C.ξ (k + 1)) (C.y k - C.y (k + 1)))
    + 2 * C.lam * (inner ℝ (C.a k) (C.x k) - C.f (C.x k) - (1 / (2 * C.r)) * ‖C.a k‖ ^ 2)
    + 2 * u * (C.f (C.x k) - C.f (C.x (k + 1)) - inner ℝ (C.a (k + 1)) (C.x k - C.x (k + 1))
        - (1 / (2 * C.r)) * ‖C.a k - C.a (k + 1)‖ ^ 2)
    + 2 * i * (1 + tk) *
        ((C.g (C.y k) - C.g (C.y (k + 1)) - inner ℝ (C.ξ (k + 1)) (C.y k - C.y (k + 1)))
          + (C.g (C.y (k + 1)) - C.g (C.y k) - inner ℝ (C.ξ k) (C.y (k + 1) - C.y k)))
    + 2 * i * tk *
        ((C.f (C.x k) - C.f (C.x (k + 1)) - inner ℝ (C.a (k + 1)) (C.x k - C.x (k + 1))
            - (1 / (2 * C.r)) * ‖C.a k - C.a (k + 1)‖ ^ 2)
          + (C.f (C.x (k + 1)) - C.f (C.x k) - inner ℝ (C.a k) (C.x (k + 1) - C.x k)
            - (1 / (2 * C.r)) * ‖C.a (k + 1) - C.a k‖ ^ 2))

theorem step_slacks_nonneg (C : CanonicalDrs H) (k : ℕ) : 0 ≤ step_slacks C k := by
  unfold step_slacks
  have hs1 : 0 ≤ inner ℝ (C.ξ k) (C.y k) - C.g (C.y k) := C.I_nonneg k
  have hs2 : 0 ≤ C.g (C.y k) - C.g (C.y (k + 1)) - inner ℝ (C.ξ (k + 1)) (C.y k - C.y (k + 1)) := by
    have := (C.hy_sub (k + 1)).2 (C.y k) (C.hy_sub k).1; linarith
  have hs2' : 0 ≤ C.g (C.y (k + 1)) - C.g (C.y k) - inner ℝ (C.ξ k) (C.y (k + 1) - C.y k) := by
    have := (C.hy_sub k).2 (C.y (k + 1)) (C.hy_sub (k + 1)).1; linarith
  have hs3 : 0 ≤ inner ℝ (C.a k) (C.x k) - C.f (C.x k) - (1 / (2 * C.r)) * ‖C.a k‖ ^ 2 := by
    have := C.J_cocoercive (C.x k); rw [← C.ha_def k] at this; linarith
  have hs4 : 0 ≤ C.f (C.x k) - C.f (C.x (k + 1)) - inner ℝ (C.a (k + 1)) (C.x k - C.x (k + 1))
      - (1 / (2 * C.r)) * ‖C.a k - C.a (k + 1)‖ ^ 2 := by
    have := C.hf.2 (C.x k) (C.x (k + 1)); rw [← C.ha_def k, ← C.ha_def (k + 1)] at this; linarith
  have hs4' : 0 ≤ C.f (C.x (k + 1)) - C.f (C.x k) - inner ℝ (C.a k) (C.x (k + 1) - C.x k)
      - (1 / (2 * C.r)) * ‖C.a (k + 1) - C.a k‖ ^ 2 := by
    have := C.hf.2 (C.x (k + 1)) (C.x k); rw [← C.ha_def k, ← C.ha_def (k + 1)] at this; linarith
  have hw1 : 0 ≤ 2 * C.lam := by linarith [C.hlam]
  have hw2 : 0 ≤ 2 * (((k : ℝ) + 1) * C.lam) := by have := C.hlam; positivity
  have hw3 : 0 ≤ 2 * ((k : ℝ) + 1) * (1 + (k : ℝ) * C.lam) := by have := C.hlam; positivity
  have hw4 : 0 ≤ 2 * ((k : ℝ) + 1) * ((k : ℝ) * C.lam) := by have := C.hlam; positivity
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg hw1 hs1) (mul_nonneg hw2 hs2)) (mul_nonneg hw1 hs3))
    (mul_nonneg hw2 hs4)) (mul_nonneg hw3 (add_nonneg hs2 hs2'))) (mul_nonneg hw4 (add_nonneg hs4 hs4'))

/-- Pure Hilbert-space algebraic core of `V_pot_diff_identity`. -/
private theorem V_pot_step_alg (w a d D B : H) (fk fk1 gk gk1 : ℝ) (k : ℕ) (l r : ℝ)
    (hlne : l ≠ 0) (hrne : r ≠ 0) :
    let i : ℝ := (k : ℝ) + 1
    let tk : ℝ := (k : ℝ) * l
    let u : ℝ := i * l
    let dn := d - D
    let an := a - B
    let xk := w - a
    let xk1 := w - l • d - an
    let yk := xk - d
    let yk1 := xk1 - dn
    let xik := d - a
    let xik1 := dn - an
    (‖w‖ ^ 2 + 2 * tk * (fk + gk) + tk * (tk + 2) * ‖d‖ ^ 2 - (tk / r) * ‖a‖ ^ 2)
      - (‖w - l • d‖ ^ 2 + 2 * (((k + 1 : ℕ) : ℝ) * l) * (fk1 + gk1)
          + (((k + 1 : ℕ) : ℝ) * l) * (((k + 1 : ℕ) : ℝ) * l + 2) * ‖dn‖ ^ 2
          - ((((k + 1 : ℕ) : ℝ) * l) / r) * ‖an‖ ^ 2)
      = (2 * l * (inner ℝ xik yk - gk)
          + 2 * u * (gk - gk1 - inner ℝ xik1 (yk - yk1))
          + 2 * l * (inner ℝ a xk - fk - (1 / (2 * r)) * ‖a‖ ^ 2)
          + 2 * u * (fk - fk1 - inner ℝ an (xk - xk1) - (1 / (2 * r)) * ‖B‖ ^ 2)
          + 2 * i * (1 + tk) *
              ((gk - gk1 - inner ℝ xik1 (yk - yk1)) + (gk1 - gk - inner ℝ xik (yk1 - yk)))
          + 2 * i * tk *
              ((fk - fk1 - inner ℝ an (xk - xk1) - (1 / (2 * r)) * ‖B‖ ^ 2)
                + (fk1 - fk - inner ℝ a (xk1 - xk) - (1 / (2 * r)) * ‖B‖ ^ 2)))
        + (2 * l / r) * ‖a + (r * i / 2) • D - (i / 2) • B‖ ^ 2
        + (l * i ^ 2) * ((2 - l + 2 * (1 - l) / u - r / 2) * ‖D‖ ^ 2
            + inner ℝ D B + (2 / r - 2 / u - 1 / (2 * r)) * ‖B‖ ^ 2) := by
  intro i tk u dn an xk xk1 yk yk1 xik xik1
  have hk_eq : ((k + 1 : ℕ) : ℝ) = i := by push_cast; rfl
  have hk_sub : (k : ℝ) = i - 1 := by dsimp [i]; ring
  have hi_pos : 0 < i := by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; dsimp [i]; linarith
  have hine : i ≠ 0 := ne_of_gt hi_pos
  have hexp_main : ‖a + (r * i / 2) • D - (i / 2) • B‖ ^ 2
      = ‖a‖ ^ 2 + r * i * inner ℝ a D - i * inner ℝ a B
        + (r ^ 2 * i ^ 2 / 4) * ‖D‖ ^ 2 - (r * i ^ 2 / 2) * inner ℝ D B + (i ^ 2 / 4) * ‖B‖ ^ 2 := by
    have h1 : a + (r * i / 2) • D - (i / 2) • B = a + ((r * i / 2) • D - (i / 2) • B) := by abel
    rw [h1, norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    simp only [inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have hexp_wl : ‖w - l • d‖ ^ 2 = ‖w‖ ^ 2 - 2 * l * inner ℝ w d + l ^ 2 * ‖d‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right]
    ring
  have hexp_dD : ‖d - D‖ ^ 2 = ‖d‖ ^ 2 - 2 * inner ℝ d D + ‖D‖ ^ 2 := norm_sub_sq_real d D
  have hexp_aB : ‖a - B‖ ^ 2 = ‖a‖ ^ 2 - 2 * inner ℝ a B + ‖B‖ ^ 2 := norm_sub_sq_real a B
  rw [hexp_main]
  dsimp only [dn, an, xk, xk1, yk, yk1, xik, xik1]
  rw [hexp_wl, hexp_dD, hexp_aB]
  simp only [inner_sub_left, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm d w, real_inner_comm d a,
      real_inner_comm D d, real_inner_comm B d, real_inner_comm B a, real_inner_comm B D]
  dsimp only [tk, u]
  rw [hk_eq, hk_sub]
  field_simp [hrne, hlne, hine]
  ring

/-- Universal one-step `V_k - V_{k+1}` identity in `CanonicalDrs` (zero-based `k`, `i = k + 1`). -/
theorem V_pot_diff_identity (C : CanonicalDrs H) (k : ℕ) :
    V_pot C k - V_pot C (k + 1)
      = step_slacks C k
        + (2 * C.lam / C.r) * ‖C.a k + (C.r * ((k : ℝ) + 1) / 2) • (C.d k - C.d (k + 1)) - (((k : ℝ) + 1) / 2) • (C.a k - C.a (k + 1))‖ ^ 2
        + (C.lam * ((k : ℝ) + 1) ^ 2) * ((2 - C.lam + 2 * (1 - C.lam) / (((k : ℝ) + 1) * C.lam) - C.r / 2) * ‖C.d k - C.d (k + 1)‖ ^ 2 + inner ℝ (C.d k - C.d (k + 1)) (C.a k - C.a (k + 1)) + (2 / C.r - 2 / (((k : ℝ) + 1) * C.lam) - 1 / (2 * C.r)) * ‖C.a k - C.a (k + 1)‖ ^ 2) := by
  unfold V_pot E_pot step_slacks
  dsimp only
  set D := C.d k - C.d (k + 1)
  set B := C.a k - C.a (k + 1)
  set fk := C.f (C.x k)
  set fk1 := C.f (C.x (k + 1))
  set gk := C.g (C.y k)
  set gk1 := C.g (C.y (k + 1))
  have hx : C.x k = C.w k - C.a k := C.hx_def k
  have han : C.a (k + 1) = C.a k - B := by dsimp [B]; abel
  have hdn : C.d (k + 1) = C.d k - D := by dsimp [D]; abel
  have hxn : C.x (k + 1) = C.w k - C.lam • C.d k - (C.a k - B) := by
    rw [C.hx_def (k + 1), C.hw_upd k, han]
  have hy : C.y k = C.w k - C.a k - C.d k := by rw [C.hd_def k, hx]; abel
  have hyn : C.y (k + 1) = C.w k - C.lam • C.d k - (C.a k - B) - (C.d k - D) := by
    rw [← hdn, C.hd_def (k + 1), hxn]; abel
  have hxi : C.ξ k = C.d k - C.a k := by rw [C.d_eq_a_add_xi k]; abel
  have hxin : C.ξ (k + 1) = (C.d k - D) - (C.a k - B) := by
    rw [← hdn, ← han, C.d_eq_a_add_xi (k + 1)]; abel
  have hwn1 : C.x (k + 1) + C.a (k + 1) = C.w k - C.lam • C.d k := by rw [hxn, han]; abel
  have hxa : C.x k + C.a k = C.w k := by rw [hx]; abel
  have hnorm_symm : ‖C.a (k + 1) - C.a k‖ ^ 2 = ‖B‖ ^ 2 := by
    rw [← norm_neg (C.a (k + 1) - C.a k)]
    have : -(C.a (k + 1) - C.a k) = B := by dsimp [B]; abel
    rw [this]
  rw [hnorm_symm, hxa, hwn1, hdn, han, hx, hxn, hy, hyn, hxi, hxin]
  exact V_pot_step_alg (C.w k) (C.a k) (C.d k) D B fk fk1 gk gk1 k C.lam C.r (ne_of_gt C.hlam) (ne_of_gt C.hr)

/-- Universal one-step `W_k - W_{k+1}` identity in `CanonicalDrs` (zero-based `k`, `i = k + 1`). -/
private theorem W_pot_diff_identity (C : CanonicalDrs H) (k : ℕ) :
    W_pot C k - W_pot C (k + 1)
      = step_slacks C k
        + (2 * C.lam / C.r) * ‖C.a k + (C.r * ((k : ℝ) + 1) / 2) • (C.d k - C.d (k + 1)) - ((((k : ℝ) + 1) - 1) / 2) • (C.a k - C.a (k + 1))‖ ^ 2
        + (C.lam * ((k : ℝ) + 1) ^ 2) * ((2 - C.lam + 2 * (1 - C.lam) / (((k : ℝ) + 1) * C.lam) - C.r / 2) * ‖C.d k - C.d (k + 1)‖ ^ 2 + (1 - 1 / ((k : ℝ) + 1)) * inner ℝ (C.d k - C.d (k + 1)) (C.a k - C.a (k + 1)) + (2 / C.r - 2 / (((k : ℝ) + 1) * C.lam) - (1 / ((k : ℝ) + 1)) ^ 2 / C.r - (1 - 1 / ((k : ℝ) + 1)) ^ 2 / (2 * C.r)) * ‖C.a k - C.a (k + 1)‖ ^ 2) := by
  set i : ℝ := (k : ℝ) + 1
  set v := 1 / i
  set l := C.lam
  set r := C.r
  set u := i * l
  set D := C.d k - C.d (k + 1)
  set B := C.a k - C.a (k + 1)
  set p := 2 - l + 2 * (1 - l) / u
  set b := 2 / r - 2 / u - v ^ 2 / r
  set p' := p - r / 2
  have hrpos : 0 < r := C.hr
  have hrne : r ≠ 0 := ne_of_gt hrpos
  have hi_pos : 0 < i := by dsimp [i]; positivity
  have hine : i ≠ 0 := ne_of_gt hi_pos
  have hV := V_pot_diff_identity C k
  have hWV : W_pot C k - W_pot C (k + 1)
      = (V_pot C k - V_pot C (k + 1)) + (l / r) * (‖C.a k‖ ^ 2 - ‖C.a (k + 1)‖ ^ 2) := by
    unfold W_pot V_pot
    have hk_eq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    rw [hk_eq]
    ring
  have hV' : V_pot C k - V_pot C (k + 1)
      = step_slacks C k
        + (2 * l / r) * ‖C.a k + (r * i / 2) • D - (i / 2) • B‖ ^ 2
        + (l * i ^ 2) * (p' * ‖D‖ ^ 2 + inner ℝ D B + (2 / r - 2 / u - 1 / (2 * r)) * ‖B‖ ^ 2) := hV
  rw [hWV, hV']
  have han : C.a (k + 1) = C.a k - B := by dsimp [B]; abel
  have hexp1 : ‖C.a k + (r * i / 2) • D - (i / 2) • B‖ ^ 2
      = ‖C.a k‖ ^ 2 + r * i * inner ℝ (C.a k) D - i * inner ℝ (C.a k) B
        + (r ^ 2 * i ^ 2 / 4) * ‖D‖ ^ 2 - (r * i ^ 2 / 2) * inner ℝ D B + (i ^ 2 / 4) * ‖B‖ ^ 2 := by
    have h1 : C.a k + (r * i / 2) • D - (i / 2) • B = C.a k + ((r * i / 2) • D - (i / 2) • B) := by abel
    have hri : 0 ≤ r * i / 2 := by positivity
    have hi2 : 0 ≤ i / 2 := by positivity
    rw [h1, norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
        Real.norm_of_nonneg hri, Real.norm_of_nonneg hi2]
    simp only [inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have hexp2 : ‖C.a k + (r * i / 2) • D - ((i - 1) / 2) • B‖ ^ 2
      = ‖C.a k‖ ^ 2 + r * i * inner ℝ (C.a k) D - (i - 1) * inner ℝ (C.a k) B
        + (r ^ 2 * i ^ 2 / 4) * ‖D‖ ^ 2 - (r * i * (i - 1) / 2) * inner ℝ D B + ((i - 1) ^ 2 / 4) * ‖B‖ ^ 2 := by
    have hri : 0 ≤ r * i / 2 := by positivity
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hi1 : 0 ≤ (i - 1) / 2 := by dsimp [i]; linarith
    have h1 : C.a k + (r * i / 2) • D - ((i - 1) / 2) • B = C.a k + ((r * i / 2) • D - ((i - 1) / 2) • B) := by abel
    rw [h1, norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
        Real.norm_of_nonneg hri, Real.norm_of_nonneg hi1]
    simp only [inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have hexp_aB : ‖C.a k - B‖ ^ 2 = ‖C.a k‖ ^ 2 - 2 * inner ℝ (C.a k) B + ‖B‖ ^ 2 :=
    norm_sub_sq_real (C.a k) B
  change _ = step_slacks C k
        + (2 * l / r) * ‖C.a k + (r * i / 2) • D - ((i - 1) / 2) • B‖ ^ 2
        + (l * i ^ 2) * (p' * ‖D‖ ^ 2 + (1 - v) * inner ℝ D B + (b - (1 - v) ^ 2 / (2 * r)) * ‖B‖ ^ 2)
  rw [han, hexp1, hexp2, hexp_aB]
  dsimp only [v, p', p, b, u]
  field_simp [hrne, hine]
  ring

/-- Auxiliary `2×2` Hilbert-space quadratic form nonnegativity:
if `0 < p'` and `0 ≤ p' * b' - c^2 / 4`, then `0 ≤ p' * ‖D‖^2 + c * ⟪D, B⟫ + b' * ‖B‖^2`. -/
private theorem quad2_nonneg_of_det {p' c b' : ℝ} (hp : 0 < p') (hdet : 0 ≤ p' * b' - c ^ 2 / 4)
    (D B : H) :
    0 ≤ p' * ‖D‖ ^ 2 + c * inner ℝ D B + b' * ‖B‖ ^ 2 := by
  have hpne : p' ≠ 0 := ne_of_gt hp
  have h1 : 0 ≤ (1 / p') * ‖p' • D + (c / 2) • B‖ ^ 2 :=
    mul_nonneg (one_div_nonneg.mpr (le_of_lt hp)) (sq_nonneg _)
  have h2 : 0 ≤ ((p' * b' - c ^ 2 / 4) / p') * ‖B‖ ^ 2 :=
    mul_nonneg (div_nonneg hdet (le_of_lt hp)) (sq_nonneg _)
  have hexp : ‖p' • D + (c / 2) • B‖ ^ 2
      = p' ^ 2 * ‖D‖ ^ 2 + p' * c * inner ℝ D B + (c ^ 2 / 4) * ‖B‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
        Real.norm_of_nonneg (le_of_lt hp), Real.norm_eq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right]
    ring
  have hid : p' * ‖D‖ ^ 2 + c * inner ℝ D B + b' * ‖B‖ ^ 2
      = (1 / p') * ‖p' • D + (c / 2) • B‖ ^ 2 + ((p' * b' - c ^ 2 / 4) / p') * ‖B‖ ^ 2 := by
    rw [hexp]; field_simp [hpne]; ring
  linarith

/-- Exact concavity inequality for any cubic `f(v) = a0 + a1*v + a2*v^2 + a3*v^3` on `[0, u]`. -/
private theorem cubic_concave_nonneg {a0 a1 a2 a3 u v : ℝ} (hu : 0 < u) (hv0 : 0 ≤ v) (hvu : v ≤ u)
    (hf0 : 0 ≤ a0) (hfu : 0 ≤ a0 + a1 * u + a2 * u ^ 2 + a3 * u ^ 3)
    (hrem : 0 ≤ -a2 - a3 * (u + v)) :
    0 ≤ a0 + a1 * v + a2 * v ^ 2 + a3 * v ^ 3 := by
  have hune : u ≠ 0 := ne_of_gt hu
  have hid : a0 + a1 * v + a2 * v ^ 2 + a3 * v ^ 3
      = (1 - v / u) * a0 + (v / u) * (a0 + a1 * u + a2 * u ^ 2 + a3 * u ^ 3)
        + v * (u - v) * (-a2 - a3 * (u + v)) := by
    field_simp [hune]
    ring
  rw [hid]
  have h1 : 0 ≤ 1 - v / u := by rw [sub_nonneg, div_le_one hu]; exact hvu
  have h2 : 0 ≤ v / u := div_nonneg hv0 (le_of_lt hu)
  have h3 : 0 ≤ u - v := sub_nonneg.mpr hvu
  exact add_nonneg (add_nonneg (mul_nonneg h1 hf0) (mul_nonneg h2 hfu))
    (mul_nonneg (mul_nonneg hv0 h3) hrem)

/-- Exact algebraic descent of `V_k` for `r = 11/6`, `λ ∈ [1/3, 2/3]`, `k ≥ 9` (`i = k + 1 ≥ 10`). -/
theorem scaled_tail_descent (C : CanonicalDrs H) (hr : C.r = 11 / 6)
    (hlo : 1 / 3 ≤ C.lam) (hhi : C.lam ≤ 2 / 3) {k : ℕ} (hk : 9 ≤ k) :
    V_pot C (k + 1) ≤ V_pot C k := by
  set i : ℝ := (k : ℝ) + 1
  set l := C.lam
  set r := C.r
  set u := i * l
  set v := 1 / i
  have hi10 : (10 : ℝ) ≤ i := by
    have : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hi_pos : 0 < i := by linarith
  have hine : i ≠ 0 := ne_of_gt hi_pos
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hv10 : v ≤ 1 / 10 := by dsimp [v]; exact one_div_le_one_div_of_le (by norm_num) hi10
  have hlne : l ≠ 0 := ne_of_gt C.hlam
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hune : u ≠ 0 := ne_of_gt hu_pos
  set p := 2 - l + 2 * (1 - l) / u
  set b := 2 / r - 2 / u
  set p' := p - r / 2
  set b' := b - 1 / (2 * r)
  have hp'_pos : 0 < p' := by
    dsimp [p', p, u]; rw [hr]
    have h2 : 0 ≤ 2 * (1 - l) / (i * l) := div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)
    linarith
  have hdet_nn : 0 ≤ p' * b' - 1 ^ 2 / 4 := by
    have hcl : p' * b' - 1 ^ 2 / 4
        = (1 / (132 * l ^ 2)) *
            ((84 * l ^ 2 - 108 * l ^ 3) + (-70 * l + 48 * l ^ 2) * v + (-528 + 528 * l) * v ^ 2 + 0 * v ^ 3) := by
      dsimp [p', b', p, b, u, v]
      rw [hr]
      field_simp [hlne, hine]
      ring
    rw [hcl]
    refine mul_nonneg (by positivity) (cubic_concave_nonneg (by norm_num) hv0 hv10 ?_ ?_ ?_)
    · nlinarith
    · -- Cubic at `v = 1/10`: exact Bernstein form on `l ∈ [1/3, 2/3]` with coeffs `[1/75, 12/5, 917/225, 26/25]`
      set s := (l - 1 / 3) * 3
      have hs0 : 0 ≤ s := by dsimp [s]; linarith
      have hs1 : 0 ≤ 1 - s := by dsimp [s]; linarith
      have hbern : (84 * l ^ 2 - 108 * l ^ 3) + (-70 * l + 48 * l ^ 2) * (1 / 10)
            + (-528 + 528 * l) * (1 / 10) ^ 2 + 0 * (1 / 10) ^ 3
          = (1 / 75) * (1 - s) ^ 3 + 3 * (12 / 5) * s * (1 - s) ^ 2
            + 3 * (917 / 225) * s ^ 2 * (1 - s) + (26 / 25) * s ^ 3 := by
        dsimp [s]; ring
      rw [hbern]
      positivity
    · linarith
  have hq := quad2_nonneg_of_det hp'_pos hdet_nn (C.d k - C.d (k + 1)) (C.a k - C.a (k + 1))
  rw [one_mul] at hq
  have hsl := step_slacks_nonneg C k
  have hsq : 0 ≤ (2 * l / r) * ‖C.a k + (r * i / 2) • (C.d k - C.d (k + 1)) - (i / 2) • (C.a k - C.a (k + 1))‖ ^ 2 := by
    exact mul_nonneg (div_nonneg (by linarith [C.hlam]) (le_of_lt C.hr)) (sq_nonneg _)
  have hid := V_pot_diff_identity C k
  have hli : 0 ≤ l * i ^ 2 := by have := C.hlam; positivity
  have hq' : 0 ≤ (l * i ^ 2) * (p' * ‖C.d k - C.d (k + 1)‖ ^ 2
      + inner ℝ (C.d k - C.d (k + 1)) (C.a k - C.a (k + 1))
      + (b - 1 / (2 * r)) * ‖C.a k - C.a (k + 1)‖ ^ 2) :=
    mul_nonneg hli hq
  change V_pot C k - V_pot C (k + 1) = _ at hid
  dsimp only [p', p, b, u, i, l, r] at hsl hsq hli hq'
  linarith

/-- Exact algebraic descent of `W_k` for `r = 11/6`, `λ ∈ [2/3, 7/9]`, `k ≥ 5` (`i = k + 1 ≥ 6`). -/
theorem shifted_tail_descent_mid (C : CanonicalDrs H) (hr : C.r = 11 / 6)
    (hlo : 2 / 3 ≤ C.lam) (hhi : C.lam ≤ 7 / 9) {k : ℕ} (hk : 5 ≤ k) :
    W_pot C (k + 1) ≤ W_pot C k := by
  set i : ℝ := (k : ℝ) + 1
  set v := 1 / i
  set l := C.lam
  set r := C.r
  set u := i * l
  have hi6 : (6 : ℝ) ≤ i := by
    have : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hi_pos : 0 < i := by linarith
  have hine : i ≠ 0 := ne_of_gt hi_pos
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hv6 : v ≤ 1 / 6 := by dsimp [v]; exact one_div_le_one_div_of_le (by norm_num) hi6
  have hlne : l ≠ 0 := ne_of_gt C.hlam
  have hu_pos : 0 < u := by dsimp [u]; positivity
  set p := 2 - l + 2 * (1 - l) / u
  set b := 2 / r - 2 / u - v ^ 2 / r
  set p' := p - r / 2
  set b' := b - (1 - v) ^ 2 / (2 * r)
  have hp'_pos : 0 < p' := by
    dsimp [p', p, u]; rw [hr]
    have h2 : 0 ≤ 2 * (1 - l) / (i * l) := div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)
    linarith
  have hdet_nn : 0 ≤ p' * b' - (1 - v) ^ 2 / 4 := by
    have hcl : p' * b' - (1 - v) ^ 2 / 4
        = (1 / (132 * l ^ 2)) *
            ((84 * l ^ 2 - 108 * l ^ 3)
              + (-70 * l + 192 * l ^ 2 - 72 * l ^ 3) * v
              + (-528 + 672 * l - 294 * l ^ 2 + 108 * l ^ 3) * v ^ 2
              + (-216 * l + 216 * l ^ 2) * v ^ 3) := by
      dsimp [p', b', p, b, u, v]
      rw [hr]
      field_simp [hlne, hine]
      ring
    rw [hcl]
    refine mul_nonneg (by positivity) (cubic_concave_nonneg (by norm_num) hv0 hv6 ?_ ?_ ?_)
    · nlinarith
    · -- Cubic at `v = 1/6`: exact Bernstein form on `l ∈ [2/3, 7/9]` with coeffs `[82/27, 694/243, 3149/1458, 383/486]`
      set s := (l - 2 / 3) * 9
      have hs0 : 0 ≤ s := by dsimp [s]; linarith
      have hs1 : 0 ≤ 1 - s := by dsimp [s]; linarith
      have hbern : (84 * l ^ 2 - 108 * l ^ 3)
            + (-70 * l + 192 * l ^ 2 - 72 * l ^ 3) * (1 / 6)
            + (-528 + 672 * l - 294 * l ^ 2 + 108 * l ^ 3) * (1 / 6) ^ 2
            + (-216 * l + 216 * l ^ 2) * (1 / 6) ^ 3
          = (82 / 27) * (1 - s) ^ 3 + 3 * (694 / 243) * s * (1 - s) ^ 2
            + 3 * (3149 / 1458) * s ^ 2 * (1 - s) + (383 / 486) * s ^ 3 := by
        dsimp [s]; ring
      rw [hbern]
      positivity
    · have hlin : 0 ≤ 528 - 672 * l := by linarith
      have hquad : 0 ≤ 294 - 108 * l := by linarith
      have ha2 : 0 ≤ -(-528 + 672 * l - 294 * l ^ 2 + 108 * l ^ 3) := by
        have : -(-528 + 672 * l - 294 * l ^ 2 + 108 * l ^ 3)
            = (528 - 672 * l) + l ^ 2 * (294 - 108 * l) := by ring
        rw [this]
        nlinarith [sq_nonneg l]
      have ha3 : 0 ≤ -(-216 * l + 216 * l ^ 2) := by nlinarith
      have huv : 0 ≤ 1 / 6 + v := by positivity
      linarith [mul_nonneg ha3 huv]
  have hq := quad2_nonneg_of_det hp'_pos hdet_nn (C.d k - C.d (k + 1)) (C.a k - C.a (k + 1))
  have hsl := step_slacks_nonneg C k
  have hi_ge_1 : 0 ≤ (i - 1) / 2 := by linarith
  have hsq : 0 ≤ (2 * l / r) * ‖C.a k + (r * i / 2) • (C.d k - C.d (k + 1)) - ((i - 1) / 2) • (C.a k - C.a (k + 1))‖ ^ 2 := by
    exact mul_nonneg (div_nonneg (by linarith [C.hlam]) (le_of_lt C.hr)) (sq_nonneg _)
  have hid := W_pot_diff_identity C k
  have hli : 0 ≤ l * i ^ 2 := by have := C.hlam; positivity
  have hq' : 0 ≤ (l * i ^ 2) * (p' * ‖C.d k - C.d (k + 1)‖ ^ 2
      + (1 - v) * inner ℝ (C.d k - C.d (k + 1)) (C.a k - C.a (k + 1))
      + (b - (1 - v) ^ 2 / (2 * r)) * ‖C.a k - C.a (k + 1)‖ ^ 2) :=
    mul_nonneg hli hq
  change W_pot C k - W_pot C (k + 1) = _ at hid
  dsimp only [p', p, b, u, v, i, l, r] at hsl hsq hli hq'
  linarith

/-- Descent from the last startup horizon, including the shared cell endpoint. -/
theorem shifted_tail_descent_small_at_startup (C : CanonicalDrs H) (hr : C.r = 64 / 35)
    (hhi : C.lam ≤ 1 / 3) {k : ℕ} (hk : 3 ≤ ((k : ℝ)+1) * C.lam) :
    W_pot C (k + 1) ≤ W_pot C k := by
  set i : ℝ := (k : ℝ) + 1
  set v := 1 / i
  set l := C.lam
  set r := C.r
  set u := i * l
  have hlpos : 0 < l := C.hlam
  have hlne : l ≠ 0 := ne_of_gt hlpos
  have hik : 3 / l ≤ i := (div_le_iff₀ hlpos).mpr hk
  have hi_pos : 0 < i := by linarith [div_pos (by norm_num : (0 : ℝ) < 3) hlpos]
  have hine : i ≠ 0 := ne_of_gt hi_pos
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hv_le : v ≤ l / 3 := by
    dsimp [v]
    rw [one_div_le (by positivity) (by positivity)]
    have hinv : 1 / (l / 3) = 3 / l := by ring
    rw [hinv]
    exact hik
  have hu_pos : 0 < u := by dsimp [u]; positivity
  set p := 2 - l + 2 * (1 - l) / u
  set b := 2 / r - 2 / u - v ^ 2 / r
  set p' := p - r / 2
  set b' := b - (1 - v) ^ 2 / (2 * r)
  have hp'_pos : 0 < p' := by
    dsimp [p', p, u]; rw [hr]
    have h2 : 0 ≤ 2 * (1 - l) / (i * l) := div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)
    linarith
  have hdet_nn : 0 ≤ p' * b' - (1 - v) ^ 2 / 4 := by
    have hcl : p' * b' - (1 - v) ^ 2 / 4
        = (1 / (4480 * l ^ 2)) *
            ((2870 * l ^ 2 - 3675 * l ^ 3)
              + (-2378 * l + 6510 * l ^ 2 - 2450 * l ^ 3) * v
              + (-17920 + 22820 * l - 10010 * l ^ 2 + 3675 * l ^ 3) * v ^ 2
              + (-7350 * l + 7350 * l ^ 2) * v ^ 3) := by
      dsimp [p', b', p, b, u, v]
      rw [hr]
      field_simp [hlne, hine]
      ring
    rw [hcl]
    refine mul_nonneg (by positivity) (cubic_concave_nonneg (by positivity) hv0 hv_le ?_ ?_ ?_)
    · nlinarith
    · -- Cubic at `v = l/3`: `l^2 / 9 * (776 + 9275 * l - 19810 * l^2 + 6125 * l^3) ≥ 0` on `0 < l ≤ 1/3`
      have hsub : (2870 * l ^ 2 - 3675 * l ^ 3)
            + (-2378 * l + 6510 * l ^ 2 - 2450 * l ^ 3) * (l / 3)
            + (-17920 + 22820 * l - 10010 * l ^ 2 + 3675 * l ^ 3) * (l / 3) ^ 2
            + (-7350 * l + 7350 * l ^ 2) * (l / 3) ^ 3
          = (l ^ 2 / 9) * (776 + 9275 * l - 19810 * l ^ 2 + 6125 * l ^ 3) := by ring
      rw [hsub]
      refine mul_nonneg (by positivity) ?_
      have hpos_lin : 0 ≤ 9275 - 19810 * l := by linarith
      nlinarith [sq_nonneg l]
    · have hlin : 0 ≤ 17920 - 22820 * l := by linarith
      have hquad : 0 ≤ 10010 - 3675 * l := by linarith
      have ha2 : 0 ≤ -(-17920 + 22820 * l - 10010 * l ^ 2 + 3675 * l ^ 3) := by
        have : -(-17920 + 22820 * l - 10010 * l ^ 2 + 3675 * l ^ 3)
            = (17920 - 22820 * l) + l ^ 2 * (10010 - 3675 * l) := by ring
        rw [this]
        nlinarith [sq_nonneg l]
      have ha3 : 0 ≤ -(-7350 * l + 7350 * l ^ 2) := by nlinarith
      have huv : 0 ≤ l / 3 + v := by positivity
      linarith [mul_nonneg ha3 huv]
  have hq := quad2_nonneg_of_det hp'_pos hdet_nn (C.d k - C.d (k + 1)) (C.a k - C.a (k + 1))
  have hsl := step_slacks_nonneg C k
  have hsq : 0 ≤ (2 * l / r) * ‖C.a k + (r * i / 2) • (C.d k - C.d (k + 1)) - ((i - 1) / 2) • (C.a k - C.a (k + 1))‖ ^ 2 := by
    exact mul_nonneg (div_nonneg (by linarith [C.hlam]) (le_of_lt C.hr)) (sq_nonneg _)
  have hid := W_pot_diff_identity C k
  have hli : 0 ≤ l * i ^ 2 := by have := C.hlam; positivity
  have hq' : 0 ≤ (l * i ^ 2) * (p' * ‖C.d k - C.d (k + 1)‖ ^ 2
      + (1 - v) * inner ℝ (C.d k - C.d (k + 1)) (C.a k - C.a (k + 1))
      + (b - (1 - v) ^ 2 / (2 * r)) * ‖C.a k - C.a (k + 1)‖ ^ 2) :=
    mul_nonneg hli hq
  change W_pot C k - W_pot C (k + 1) = _ at hid
  dsimp only [p', p, b, u, v, i, l, r] at hsl hsq hli hq'
  linarith

/-- Shifted descent once the elapsed time is at least three. -/
theorem shifted_tail_descent_small (C : CanonicalDrs H) (hr : C.r = 64 / 35)
    (hhi : C.lam ≤ 1 / 3) {k : ℕ} (hk : 3 ≤ (k : ℝ) * C.lam) :
    W_pot C (k + 1) ≤ W_pot C k := by
  apply shifted_tail_descent_small_at_startup C hr hhi
  linarith [C.hlam]

/-- Induction combining a `V`-startup `V m ≤ ‖w 0‖^2`, uniform descent from `m`, and
three-point terminal bound to conclude the main rate for ALL `n ≥ m`. -/
theorem tail_induction_V (C : CanonicalDrs H) (hr : C.r = 11 / 6) {m : ℕ}
    (hstart : V_pot C m ≤ ‖C.w 0‖ ^ 2)
    (hstep : ∀ k ≥ m, V_pot C (k + 1) ≤ V_pot C k)
    (hterm : 1 ≤ (m : ℝ) * C.lam) {n : ℕ} (hmn : m ≤ n) :
    4 * (1 + (n : ℝ) * C.lam) * (C.f (C.y n) + C.g (C.y n)) ≤ ‖C.w 0‖ ^ 2 := by
  have hmono : V_pot C n ≤ V_pot C m := by
    induction hmn with
    | refl => exact le_rfl
    | step hk ih => exact le_trans (hstep _ hk) ih
  have hn_ge : 1 ≤ (n : ℝ) * C.lam := by
    have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    nlinarith [C.hlam]
  exact le_trans (three_point_terminal_scaled C (Or.inl hr) hn_ge) (le_trans hmono hstart)

/-- Induction combining a `W`-startup `W m ≤ ‖w 0‖^2`, uniform descent from `m`, and
shifted three-point terminal bound to conclude the main rate for ALL `n ≥ m`. -/
theorem tail_induction_W (C : CanonicalDrs H) (hr_eq : C.r = 11 / 6 ∨ C.r = 64 / 35) {m : ℕ}
    (hstart : W_pot C m ≤ ‖C.w 0‖ ^ 2)
    (hstep : ∀ k ≥ m, W_pot C (k + 1) ≤ W_pot C k)
    (hterm : 1 ≤ (m : ℝ) * C.lam) {n : ℕ} (hmn : m ≤ n) :
    4 * (1 + (n : ℝ) * C.lam) * (C.f (C.y n) + C.g (C.y n)) ≤ ‖C.w 0‖ ^ 2 := by
  have hmono : W_pot C n ≤ W_pot C m := by
    induction hmn with
    | refl => exact le_rfl
    | step hk ih => exact le_trans (hstep _ hk) ih
  have hn_ge : 1 ≤ (n : ℝ) * C.lam := by
    have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    nlinarith [C.hlam]
  exact le_trans (three_point_terminal_shifted C hr_eq hn_ge) (le_trans hmono hstart)

end TailAndTerminal

end DrsConjecture
