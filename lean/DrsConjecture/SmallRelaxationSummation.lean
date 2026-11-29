import DrsConjecture.SmallRelaxationEnergy
import DrsConjecture.SmallRelaxationSchur

open scoped RealInnerProductSpace

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def smallJ (C : CanonicalDrs H) (i : ℕ) :=
  inner ℝ (C.a i) (C.x i) - C.f (C.x i)

noncomputable def smallS (C : CanonicalDrs H) (i : ℕ) :=
  C.f (C.x i) - C.f (C.x (i+1)) - inner ℝ (C.a (i+1)) (C.x i-C.x (i+1))

def smallB (C : CanonicalDrs H) (i : ℕ) := C.a i-C.a (i+1)
def smallD (C : CanonicalDrs H) (i : ℕ) := C.d i-C.d (i+1)

theorem smallJ_nonneg (C : CanonicalDrs H) (i : ℕ) : 0 ≤ smallJ C i := by
  have h := C.J_cocoercive (C.x i)
  rw [← C.ha_def i] at h
  exact (mul_nonneg (by have := C.hr; positivity : (0:ℝ) ≤ 1/(2*C.r)) (sq_nonneg _)).trans h

/-- The coefficient of the preceding J is the elapsed time, which makes the
weighted J terms telescope at the initial iterate. -/
theorem smallJS_difference (C : CanonicalDrs H) (i : ℕ) :
    C.lam*smallJ C i + (((i:ℝ)+1)*C.lam)*smallS C i =
      ((i:ℝ)+1)*C.lam*inner ℝ (smallB C i) (C.x i) +
      ((i:ℝ)+1)*C.lam*smallJ C (i+1) - (i:ℝ)*C.lam*smallJ C i := by
  simp only [smallJ, smallS, smallB, inner_sub_left, inner_sub_right]
  ring

/-- Finite summation by parts for decreasing nonnegative weights. -/
theorem weighted_telescoping_nonneg (θ F : ℕ → ℝ) (K : ℕ)
    (h0 : F 0 = 0) (hF : ∀ i ≤ K, 0 ≤ F i) (hθ : 0 ≤ θ K)
    (hdec : ∀ i < K, θ (i+1) ≤ θ i) :
    0 ≤ ∑ i ∈ Finset.range K, θ i * (F (i+1)-F i) := by
  have aux (n : ℕ) (hn : n ≤ K) : θ n * F n ≤
      ∑ i ∈ Finset.range n, θ i * (F (i+1)-F i) := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hd := mul_le_mul_of_nonneg_right (hdec n (by omega)) (hF (n+1) hn)
      linarith [ih (by omega)]
  exact (mul_nonneg hθ (hF K le_rfl)).trans (aux K le_rfl)

theorem small_weighted_JS (C : CanonicalDrs H) (K : ℕ) (θ : ℕ → ℝ)
    (hθ : 0 ≤ θ K) (hdec : ∀ i < K, θ (i+1) ≤ θ i) :
    (∑ i ∈ Finset.range K, θ i * (((i:ℝ)+1)*C.lam) * inner ℝ (smallB C i) (C.x i)) ≤
      ∑ i ∈ Finset.range K, θ i * (C.lam*smallJ C i + (((i:ℝ)+1)*C.lam)*smallS C i) := by
  let F (i : ℕ) := (i:ℝ)*C.lam*smallJ C i
  have h := weighted_telescoping_nonneg θ F K (by simp [F])
    (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) C.hlam.le) (smallJ_nonneg C j)) hθ hdec
  apply sub_nonneg.mp
  rw [← Finset.sum_sub_distrib]
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [smallJS_difference]
  simp only [F, Nat.cast_add_one]
  ring

/-- One backward step from the terminal anchor x_K − (2+Kλ)d_K. -/
def smallAnchorWeight (l : ℝ) (K i : ℕ) : ℝ := 2 + 2*(K:ℝ)*l - (i:ℝ)*l

noncomputable def smallAnchor (C : CanonicalDrs H) (K i : ℕ) :=
  C.x i - (smallAnchorWeight C.lam K i) • C.d i

theorem small_displacement (C : CanonicalDrs H) (i : ℕ) :
    C.x i-C.x (i+1) = C.lam • C.d i-smallB C i := by
  rw [C.hx_def i, C.hx_def (i+1), C.hw_upd i, smallB]
  abel

theorem small_anchor_step (C : CanonicalDrs H) (K i : ℕ) :
    smallAnchor C K (i+1) - smallAnchor C K i =
      (smallAnchorWeight C.lam K (i+1)) • smallD C i + smallB C i := by
  have hw : smallAnchorWeight C.lam K i = smallAnchorWeight C.lam K (i+1) + C.lam := by
    simp only [smallAnchorWeight, Nat.cast_add_one]; ring
  have hx := small_displacement C i
  unfold smallAnchor smallD
  rw [hw, add_smul, smul_sub]
  rw [show C.x (i+1) = C.x i - (C.lam • C.d i-smallB C i) by rw [← hx]; abel]
  abel

theorem small_anchor_terminal (C : CanonicalDrs H) (K : ℕ) :
    smallAnchor C K K = C.x K - ((K:ℝ)*C.lam+2) • C.d K := by
  unfold smallAnchor smallAnchorWeight
  rw [show 2+2*(K:ℝ)*C.lam-(K:ℝ)*C.lam = (K:ℝ)*C.lam+2 by ring]

theorem small_anchor_backwards (C : CanonicalDrs H) {K i : ℕ} (hi : i ≤ K) :
    smallAnchor C K i = smallAnchor C K K -
      ∑ j ∈ Finset.Ico i K, ((smallAnchorWeight C.lam K (j+1)) • smallD C j + smallB C j) := by
  have h := Finset.sum_Ico_sub (smallAnchor C K) hi
  simp only [small_anchor_step] at h
  rw [h]
  abel

/-- Symmetrizing the two smooth interpolation inequalities pays for the
diagonal B term in the triangular budget. -/
theorem small_B_inner_d (C : CanonicalDrs H) (i : ℕ) :
    (1+1/C.r)*‖smallB C i‖^2 ≤ C.lam*inner ℝ (smallB C i) (C.d i) := by
  have h := C.hf.2 (C.x i) (C.x (i+1))
  have h' := C.hf.2 (C.x (i+1)) (C.x i)
  rw [← C.ha_def i, ← C.ha_def (i+1), small_displacement] at h
  rw [← C.ha_def (i+1), ← C.ha_def i, norm_sub_rev, ← neg_sub (C.x i), small_displacement,
    inner_neg_right] at h'
  change (1/(2*C.r))*‖smallB C i‖^2 ≤ _ at h h'
  have A : C.a (i+1) = C.a i-smallB C i := by dsimp only [smallB]; abel
  rw [A, inner_sub_left] at h
  simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h h'
  rw [show 1/(2*C.r) = (1/C.r)/2 by ring] at h h'
  linarith only [h, h']


/-- The interpolation terms retained in the exact energy identity dominate the
two smooth slacks used by the tapered budget. -/
theorem small_step_slacks_lower (C : CanonicalDrs H) (k : ℕ) :
    2*C.lam*(smallJ C k - 1/(2*C.r)*‖C.a k‖^2) +
      2*(((k:ℝ)+1)*C.lam)*(smallS C k - 1/(2*C.r)*‖smallB C k‖^2) ≤ step_slacks C k := by
  let i := (k:ℝ)+1
  let t := (k:ℝ)*C.lam
  let u := i*C.lam
  let G (j h : ℕ) := C.g (C.y j)-C.g (C.y h)-inner ℝ (C.ξ h) (C.y j-C.y h)
  let F (j h : ℕ) := C.f (C.x j)-C.f (C.x h)-inner ℝ (C.a h) (C.x j-C.x h)
    - 1/(2*C.r)*‖C.a j-C.a h‖^2
  have hg (j h : ℕ) : 0 ≤ G j h := by
    dsimp only [G]; linarith [(C.hy_sub h).2 (C.y j) (C.hy_sub j).1]
  have hf (j h : ℕ) : 0 ≤ F j h := by
    dsimp only [F]
    simpa only [C.ha_def] using sub_nonneg.mpr (C.hf.2 (C.x j) (C.x h))
  let J := smallJ C k - 1/(2*C.r)*‖C.a k‖^2
  change 2*C.lam*J + 2*u*F k (k+1) ≤
    2*C.lam*(inner ℝ (C.ξ k) (C.y k)-C.g (C.y k)) + 2*u*G k (k+1) +
    2*C.lam*J + 2*u*F k (k+1) + 2*i*(1+t)*(G k (k+1)+G (k+1) k) +
    2*i*t*(F k (k+1)+F (k+1) k)
  have hl := C.hlam
  have hi : 0 < i := by dsimp [i]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hu : 0 ≤ u := mul_nonneg hi.le hl.le
  linarith only [mul_nonneg (by positivity : 0 ≤ 2*C.lam) (C.I_nonneg k),
    mul_nonneg (by positivity : 0 ≤ 2*u) (hg k (k+1)),
    mul_nonneg (by positivity : 0 ≤ 2*i*(1+t)) (add_nonneg (hg k (k+1)) (hg (k+1) k)),
    mul_nonneg (by positivity : 0 ≤ 2*i*t) (add_nonneg (hf k (k+1)) (hf (k+1) k))]

theorem small_energy_step_lower (C : CanonicalDrs H) (k : ℕ) {θ : ℝ} (hθ : θ < 2) :
    let i := (k:ℝ)+1
    let t := (k:ℝ)*C.lam
    let u := i*C.lam
    θ*(C.lam*smallJ C k+u*smallS C k)
      + i*(2*(1+t)-(C.lam+2*C.r/(2-θ))*u)*‖smallD C k‖^2
      + i*(2*t/C.r-2+(2-θ)*C.lam/(2*C.r))*‖smallB C k‖^2 ≤ E_pot C k - E_pot C (k+1) := by
  intro i t u
  rw [small_local_energy_identity C k θ hθ]
  have j := C.J_cocoercive (C.x k)
  rw [← C.ha_def] at j
  have f := C.hf.2 (C.x k) (C.x (k+1))
  rw [← C.ha_def, ← C.ha_def] at f
  change 1/(2*C.r)*‖C.a k‖^2 ≤ smallJ C k at j
  change 1/(2*C.r)*‖smallB C k‖^2 ≤ smallS C k at f
  have hr := C.hr
  have hl := C.hlam
  have hu : 0 ≤ u := by dsimp [u,i]; positivity
  have s := small_step_slacks_lower C k
  change 2*C.lam*(smallJ C k-1/(2*C.r)*‖C.a k‖^2) +
    2*u*(smallS C k-1/(2*C.r)*‖smallB C k‖^2) ≤ _ at s
  have hθp : 0 < 2 - θ := sub_pos.mpr hθ
  have hsq := mul_nonneg (by positivity : 0 ≤ (2-θ)*C.lam/(2*C.r))
    (sq_nonneg ‖C.a k + (2*C.r*i/(2-θ)) • smallD C k‖)
  have hδ := mul_nonneg (sub_nonneg.mpr hθ.le)
    (add_nonneg (mul_nonneg hl.le (sub_nonneg.mpr j)) (mul_nonneg hu (sub_nonneg.mpr f)))
  change _ ≤ step_slacks C k + θ/(2*C.r)*(C.lam*‖C.a k‖^2+u*‖smallB C k‖^2)
    + (2-θ)*C.lam/(2*C.r)*‖C.a k + (2*C.r*i/(2-θ)) • smallD C k‖^2
    + i*(2*(1+t)-(C.lam+2*C.r/(2-θ))*u)*‖smallD C k‖^2
    + i*(2*t/C.r-2+(2-θ)*C.lam/(2*C.r))*‖smallB C k‖^2
  simp only [div_eq_mul_inv, one_mul] at s hδ hsq ⊢
  linear_combination s + hδ + hsq

end DrsConjecture
