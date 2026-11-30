import DrsConjecture.SmallBandRate
import DrsConjecture.Certs.SmallNumerics.Band1All
import DrsConjecture.Certs.SmallNumerics.Band2All

namespace DrsConjecture.SmallNumerics

open Certs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem small_rate_interval_1_64_to_1_20 (C : CanonicalDrs H) (K : ℕ)
    (hr : C.r ≤ 2*Real.sqrt 2-1) (hK : 0 < K)
    (hlo : 1/64 ≤ C.lam) (hhi : C.lam ≤ 1/20) :
    4*(1+(K : ℝ)*C.lam)*(C.f (C.y K)+C.g (C.y K)) ≤ ‖C.w 0‖^2 := by
  obtain ⟨ab,hab,tc,htc,hcell,value,hvalue,hval⟩ := triangularBandCover_sound
    (64/35) (208/99) (16/7) (1/64) (1/20) small_band1_bound
    small_band1_lambdas small_band1_times small_band1_lambda_cover small_band1_time_cover
    small_band1_all_cells C.lam ((K : ℝ)*C.lam) (by norm_num; exact hlo)
    (by norm_num; exact hhi) (mul_nonneg (Nat.cast_nonneg K) C.hlam.le)
  let p := triangularBandInput (64/35) (208/99) (16/7) ab.1 ab.2 tc
  have hgeom := checkPrefixGeometry_sound small_band1_lambdas small_band1_geometry ab hab
  have htime : 0 ≤ tc.1 := of_decide_eq_true (List.all_eq_true.mp small_band1_time_nonneg tc htc)
  have hbounds : 1/64 ≤ ab.1 ∧ ab.2 ≤ 1/20 :=
    of_decide_eq_true (List.all_eq_true.mp small_band1_lambda_bounds ab hab)
  have params : TriangularParameters p := by
    refine ⟨hgeom.1, htime, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [p, triangularBandInput]
  change triangularBudget p = some value at hvalue
  have hcheck : checkTriangularLe p small_band1_bound = true := by
    simp only [checkTriangularLe, hvalue, decide_eq_true_eq]
    exact hval
  exact band_cell_rate C K p small_band1_bound hr hK params rfl (by change ab.2 ≤ 1; linarith [hbounds.2])
    hcell hcheck (by norm_num [p, triangularBandInput, TriangularInput.lossFactor, small_band1_bound])

theorem small_rate_interval_1_20_to_1_14 (C : CanonicalDrs H) (K : ℕ)
    (hr : C.r ≤ 2*Real.sqrt 2-1) (hK : 0 < K)
    (hlo : 1/20 ≤ C.lam) (hhi : C.lam ≤ 1/14) :
    4*(1+(K : ℝ)*C.lam)*(C.f (C.y K)+C.g (C.y K)) ≤ ‖C.w 0‖^2 := by
  obtain ⟨ab,hab,tc,htc,hcell,value,hvalue,hval⟩ := triangularBandCover_sound
    (64/35) (208/99) (48/25) (1/20) (1/14) small_band2_bound
    small_band2_lambdas small_band2_times small_band2_lambda_cover small_band2_time_cover
    small_band2_all_cells C.lam ((K : ℝ)*C.lam) (by norm_num; exact hlo)
    (by norm_num; exact hhi) (mul_nonneg (Nat.cast_nonneg K) C.hlam.le)
  let p := triangularBandInput (64/35) (208/99) (48/25) ab.1 ab.2 tc
  have hgeom := checkPrefixGeometry_sound small_band2_lambdas small_band2_geometry ab hab
  have htime : 0 ≤ tc.1 := of_decide_eq_true (List.all_eq_true.mp small_band2_time_nonneg tc htc)
  have hbounds : 1/20 ≤ ab.1 ∧ ab.2 ≤ 1/14 :=
    of_decide_eq_true (List.all_eq_true.mp small_band2_lambda_bounds ab hab)
  have params : TriangularParameters p := by
    refine ⟨hgeom.1, htime, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [p, triangularBandInput]
  change triangularBudget p = some value at hvalue
  have hcheck : checkTriangularLe p small_band2_bound = true := by
    simp only [checkTriangularLe, hvalue, decide_eq_true_eq]
    exact hval
  exact band_cell_rate C K p small_band2_bound hr hK params rfl (by change ab.2 ≤ 1; linarith [hbounds.2])
    hcell hcheck (by norm_num [p, triangularBandInput, TriangularInput.lossFactor, small_band2_bound])

end DrsConjecture.SmallNumerics
