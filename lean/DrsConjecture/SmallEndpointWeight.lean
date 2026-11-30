import DrsConjecture.SmallEndpointReplay
import DrsConjecture.SmallEndpointOrbit

namespace DrsConjecture
open SmallNumerics

theorem endpoint_theta_upper (p : EndpointInput) (l : ℝ) (K j : ℕ)
    (hparams : p.params = ⟨11/6,1/64⟩) (hl : 0 < l) (hj : j ≤ K)
    (hL : 0 ≤ (p.left:ℝ)) (hLT : (p.left:ℝ) ≤ (K:ℝ)*l) :
    (endpointOrbitWeights l K).θ j ≤ (p.theta:ℝ) ∧ (p.theta:ℝ) < 2 := by
  have hT : 0 ≤ (K:ℝ)*l := mul_nonneg (Nat.cast_nonneg _) hl.le
  have ht : 0 ≤ (j:ℝ)*l := mul_nonneg (Nat.cast_nonneg _) hl.le
  have htT : (j:ℝ)*l ≤ (K:ℝ)*l := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hl.le
  have h := (smallTaperTheta_bounds (by norm_num : (0:ℝ) ≤ 33/17)
    (by norm_num : (0:ℝ) < 11/4) ht htT).2
  change (endpointOrbitWeights l K).θ j ≤ (33/17)/(2+2*((K:ℝ)*l)) at h
  unfold EndpointInput.theta
  split_ifs
  · rw [hparams]
    norm_num [EndpointParameters.c]
    apply h.trans
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2+2*((K:ℝ)*l))).mpr
    nlinarith
  · rw [hparams]
    norm_num [EndpointParameters.c]
    constructor
    · apply h.trans
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    · apply (div_lt_iff₀ (by linarith : (0:ℝ) < 2+(p.left:ℝ))).mpr
      linarith

/-- Endpoint mesh dissipation weights are pointwise lower bounds on the
actual orbit, with the sign of the affine slope handled explicitly. -/
theorem endpoint_weight_lower (p : EndpointInput) (l : ℝ) (K j : ℕ) (cell : EndpointMeshCell)
    (hparams : p.params = ⟨11/6,1/64⟩) (hl : 0 < l) (hlδ : l ≤ 1/64) (hj : j ≤ K)
    (hL : 0 ≤ (p.left:ℝ)) (hLT : (p.left:ℝ) ≤ (K:ℝ)*l)
    (hlo : (cell.lo:ℝ) ≤ (((j+1:ℕ):ℝ)*l))
    (hhi : (((j+1:ℕ):ℝ)*l) ≤ (cell.hi:ℝ)+1/64)
    (hend : (p.slope:ℝ) < 0 → (((j+1:ℕ):ℝ)*l) ≤ (p.timeEnd:ℝ)) :
    (endpointWeight p cell:ℝ) ≤ smallP l (11/6) ((endpointOrbitWeights l K).θ j) j := by
  let θ := (endpointOrbitWeights l K).θ j
  let U := (((j+1:ℕ):ℝ)*l)
  have hu : 0 ≤ U := mul_nonneg (Nat.cast_nonneg _) hl.le
  obtain ⟨hθ, hθ2⟩ := endpoint_theta_upper p l K j hparams hl hj hL hLT
  have hslope : (p.slope:ℝ) = 2-1/64-2*(11/6)/(2-(p.theta:ℝ)) := by
    unfold EndpointInput.slope
    rw [hparams]
    push_cast
    rfl
  have hdiv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2*(11/6))
    (sub_pos.mpr hθ2) (show 2-(p.theta:ℝ) ≤ 2-θ by linarith only [hθ])
  have hsl : (p.slope:ℝ) ≤ 2-l-2*(11/6)/(2-θ) := by rw [hslope]; linarith
  have htimes := mul_le_mul_of_nonneg_right hsl hu
  have hchoose : (p.slope:ℝ)*
      (if (0:ℚ) ≤ p.slope then (cell.lo:ℝ) else min ((cell.hi:ℝ)+1/64) (p.timeEnd:ℝ)) ≤
      (p.slope:ℝ)*U := by
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left hlo (by exact_mod_cast h)
    · have hs : (p.slope:ℝ) < 0 := by exact_mod_cast lt_of_not_ge h
      exact mul_le_mul_of_nonpos_left (le_min hhi (hend hs)) hs.le
  unfold endpointWeight
  push_cast
  rw [hparams]
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  unfold smallP
  dsimp only [U, θ] at htimes hchoose
  push_cast at htimes hchoose
  split_ifs at hchoose ⊢ <;> push_cast <;> linarith only [htimes, hchoose, hlδ]

theorem endpoint_weight_lower_overlap (p : EndpointInput) (l : ℝ) (K j : ℕ) (cell : EndpointMeshCell)
    (hparams : p.params = ⟨11/6,1/64⟩) (hl : 0 < l) (hlδ : l ≤ 1/64) (hj : j < K)
    (hL : 0 ≤ (p.left:ℝ)) (hLT : (p.left:ℝ) ≤ (K:ℝ)*l)
    (ho : 0 < smallOverlap (cell.lo:ℝ) (cell.hi:ℝ) ((j:ℝ)*l) (((j+1:ℕ):ℝ)*l))
    (hend : (p.slope:ℝ) < 0 → (K:ℝ)*l ≤ (p.timeEnd:ℝ)) :
    (endpointWeight p cell:ℝ) ≤ smallP l (11/6) ((endpointOrbitWeights l K).θ j) j := by
  have ho' : max (cell.lo:ℝ) ((j:ℝ)*l) < min (cell.hi:ℝ) (((j+1:ℕ):ℝ)*l) := by
    unfold smallOverlap at ho
    have hh := (lt_max_iff.mp ho).resolve_left (by simp)
    linarith
  apply endpoint_weight_lower p l K j cell hparams hl hlδ hj.le hL hLT
  · exact (le_max_left _ _).trans (ho'.le.trans (min_le_right _ _))
  · have hh := (le_max_right _ _).trans (ho'.le.trans (min_le_left _ _))
    push_cast
    linarith
  · intro hs
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hl.le).trans (hend hs)

theorem endpoint_tail_weight_lower (p : EndpointInput) (l : ℝ) (K j : ℕ)
    (hparams : p.params = ⟨11/6,1/64⟩) (hl : 0 < l) (hlδ : l ≤ 1/64) (hj : j ≤ K)
    (hL : 0 ≤ (p.left:ℝ)) (hLT : (p.left:ℝ) ≤ (K:ℝ)*l) :
    (p.slope:ℝ)*(((j+1:ℕ):ℝ)*l) ≤ smallP l (11/6) ((endpointOrbitWeights l K).θ j) j := by
  obtain ⟨hθ, hθ2⟩ := endpoint_theta_upper p l K j hparams hl hj hL hLT
  have hdiv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2*(11/6))
    (sub_pos.mpr hθ2)
    (show 2-(p.theta:ℝ) ≤ 2-(endpointOrbitWeights l K).θ j by linarith only [hθ])
  have hslope : (p.slope:ℝ) = 2-1/64-2*(11/6)/(2-(p.theta:ℝ)) := by
    unfold EndpointInput.slope
    rw [hparams]
    push_cast
    rfl
  have hsl : (p.slope:ℝ) ≤ 2-l-2*(11/6)/(2-(endpointOrbitWeights l K).θ j) := by
    rw [hslope]
    linarith
  have hm := mul_le_mul_of_nonneg_right hsl
    (mul_nonneg (Nat.cast_nonneg (j+1)) hl.le)
  unfold smallP
  push_cast at hm ⊢
  linarith only [hm, hlδ]

end DrsConjecture
