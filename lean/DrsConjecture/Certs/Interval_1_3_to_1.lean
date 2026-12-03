import DrsConjecture.OneStep
import DrsConjecture.TwoStep
import DrsConjecture.Certs.Interval_1_3_to_1.Startup
import DrsConjecture.Certs.Interval_1_3_to_1.Descent
import DrsConjecture.Certs.Interval_1_3_to_1.Terminal
import DrsConjecture.Certs.Interval_1_3_to_1.N3
import DrsConjecture.Certs.Interval_1_3_to_1.N4
import DrsConjecture.Certs.Interval_1_3_to_1.N5
import DrsConjecture.Certs.Interval_1_3_to_1.N6
import DrsConjecture.Certs.Interval_1_3_to_1.N7

namespace DrsConjecture
open Interval_1_3_to_1 PotentialPoly
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem canonical_bound_interval_1_3_to_1 (C : CanonicalDrs H) (hr : C.r ≤ 2*Real.sqrt 2-1)
    (hlo : (1/3:ℝ) ≤ C.lam) (hhi : C.lam ≤ 1) (N : ℕ) :
    4*(1+(N:ℝ)*C.lam)*(C.f (C.y N)+C.g (C.y N)) ≤ ‖C.w 0‖^2 := by
  let D := C.widenSmooth (hr.trans r_star_lt_373_204.le)
  have hupper : D.lam ≤ 1 := hhi
  by_cases hshort : N < 7
  · match N with
    | 0 => simpa using canonical_one_step_bound C hr
    | 1 => simpa using canonical_two_step_bound C hr (hhi.trans (by linarith [bracket_37_25_lt_phi]))
    | 2 => exact N3.bound D rfl hlo hupper
    | 3 => exact N4.bound D rfl hlo hupper
    | 4 => exact N5.bound D rfl hlo hupper
    | 5 => exact N6.bound D rfl hlo hupper
    | 6 => exact N7.bound D rfl hlo hupper
    | _+7 => omega
  let s := (D.lam-(1/3:ℝ))/(2/3:ℝ)
  have hl : D.lam = (1/3:ℝ)+s*(2/3:ℝ) := by dsimp [s]; ring
  have h0 : 0 ≤ s := by
    have h : (1/3:ℝ) ≤ D.lam := hlo
    dsimp [s]; linarith
  have h1 : s ≤ 1 := by dsimp [s]; linarith
  let U (j : ℕ) := U_general_at D (weightValue Interval_1_3_to_1.coeff) (weightValue shifts) ((j:ℝ)+1) j
  apply potential_tail_induction U (fun j => 4*(1+(j:ℝ)*D.lam)*(D.f (D.y j)+D.g (D.y j)))
    (‖D.w 0‖^2) (m := 7) _ _ _ (by omega : 7 ≤ N)
  · change U_general_at D _ _ ((7:ℝ)+1) _ ≤ _
    convert Startup.bound D rfl s h0 h1 hl using 2; norm_num
  · intro k hk
    have ht : 0 ≤ (k:ℝ)-7 := by exact sub_nonneg.mpr (by exact_mod_cast hk)
    have h := Descent.bound (D.shift k) rfl _ ht s h0 h1 hl
    rw [U_general_at_shift, U_general_at_shift] at h
    have heq : (8:ℝ)+((k:ℝ)-7) = (k:ℝ)+1 := by ring
    simpa only [U, heq, Nat.add_zero, Nat.cast_add, Nat.cast_one] using h
  · intro k hk
    have ht : 0 ≤ (k:ℝ)+1-8 := by
      have hh : (7:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
      linarith
    have h := Terminal.bound (D.shift k) rfl _ ht s h0 h1 hl
    rw [U_general_at_shift] at h
    have heq : (8:ℝ)+((k:ℝ)+1-8) = (k:ℝ)+1 := by ring
    simpa only [U, heq, add_sub_cancel_right, CanonicalDrs.shift, Nat.add_zero] using h

theorem drs_bound_interval_1_3_to_1 (O : DrsOrbit H) (hr : O.γ*O.L ≤ 2*Real.sqrt 2-1)
    (hlo : (1/3:ℝ) ≤ O.lam) (hhi : O.lam ≤ 1) (N : ℕ) :
    O.f (O.y N)+O.g (O.y N)-(O.f O.s+O.g O.s) ≤
      ‖O.w 0-O.wStar‖^2/(4*O.γ*(1+(N:ℝ)*O.lam)) :=
  O.bound_of_canonical N (canonical_bound_interval_1_3_to_1 O.toCanonical hr hlo hhi N)

end DrsConjecture
