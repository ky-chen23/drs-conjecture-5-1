import DrsConjecture.SmallPrefixRate
import DrsConjecture.Certs.SmallNumerics.PrefixAll

namespace DrsConjecture

open SmallNumerics SmallNumerics.Certs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem canonical_star_prefix (C : CanonicalDrs H) (hr : C.r ≤ 2*Real.sqrt 2-1)
    (hlo : 1/14 ≤ C.lam) (hhi : C.lam ≤ 1/3) (k : ℕ)
    (htail : ¬ 3 ≤ (((k+1:ℕ):ℝ)+1)*C.lam) :
    4*(1+((k+1:ℕ):ℝ)*C.lam)*(C.f (C.y (k+1))+C.g (C.y (k+1))) ≤ ‖C.w 0‖^2 := by
  have hk : k < 42 := by
    by_contra! hn
    have hnr : (42:ℝ) ≤ k := by exact_mod_cast hn
    push_cast at htail
    nlinarith [mul_le_mul_of_nonneg_left hlo (show 0 ≤ (k:ℝ)+2 by positivity)]
  let idx : Fin 42 := ⟨k,hk⟩
  have hkh : C.lam ≤ ((small_prefix_upper (k+1):ℚ):ℝ) := by
    rw [small_prefix_upper_eq idx]
    push_cast
    refine le_min hhi ((le_div_iff₀ (by positivity)).mpr ?_)
    push_cast at htail
    nlinarith [C.hlam]
  obtain ⟨ab, hab, cell, val, hval, hb⟩ := triangularPrefixCover_sound
    (64/35) (208/99) (48/25) (1/14) (small_prefix_upper (k+1)) (99917957/100000000)
    (k+1) (small_prefix_cells (k+1)) (small_prefix_all_cover idx) (small_prefix_all_checked idx)
    C.lam (by norm_num; exact hlo) hkh
  have checked := List.all_eq_true.mp (small_prefix_all_checked idx) ab hab
  exact prefix_rate C (k+1) ab _ hr (by omega) (by omega)
    (checkPrefixGeometry_sound _ (small_prefix_all_geometry idx) ab hab) cell checked (by norm_num)

end DrsConjecture
