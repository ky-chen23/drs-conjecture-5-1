import DrsConjecture.OneStep
import DrsConjecture.TwoStep
import DrsConjecture.Certs.Interval_1_to_phi.Startup
import DrsConjecture.Certs.Interval_1_to_phi.Descent
import DrsConjecture.Certs.Interval_1_to_phi.Terminal
import DrsConjecture.Certs.Interval_1_to_phi.N3
import DrsConjecture.Certs.Interval_1_to_phi.N4
import DrsConjecture.Certs.Interval_1_to_phi.N5
import DrsConjecture.Certs.Interval_1_to_phi.N6

namespace DrsConjecture
open Interval_1_to_phi PotentialPoly
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem canonical_bound_interval_1_to_phi (C : CanonicalDrs H) (hr : C.r ≤ 2*Real.sqrt 2-1)
    (hlo : (1:ℝ) ≤ C.lam) (hhi : C.lam ≤ (1+Real.sqrt 5)/2) (N : ℕ) :
    4*(1+(N:ℝ)*C.lam)*(C.f (C.y N)+C.g (C.y N)) ≤ ‖C.w 0‖^2 := by
  let D := C.widenSmooth (hr.trans r_star_lt_373_204.le)
  have hupper : D.lam ≤ 81/50 := (hhi.trans phi_lt_81_50.le)
  by_cases hshort : N < 6
  · match N with
    | 0 => simpa using canonical_one_step_bound C hr
    | 1 => simpa using canonical_two_step_bound C hr hhi
    | 2 => exact N3.bound D rfl hlo hupper
    | 3 => exact N4.bound D rfl hlo hupper
    | 4 => exact N5.bound D rfl hlo hupper
    | 5 => exact N6.bound D rfl hlo hupper
    | _+6 => omega
  let s := (D.lam-(1:ℝ))/(31/50:ℝ)
  have hl : D.lam = (1:ℝ)+s*(31/50:ℝ) := by dsimp [s]; ring
  have h0 : 0 ≤ s := by
    have h : (1:ℝ) ≤ D.lam := hlo
    dsimp [s]; linarith
  have h1 : s ≤ 1 := by dsimp [s]; linarith
  let U (j : ℕ) := U_general_at D (weightValue Interval_1_to_phi.coeff) (weightValue shifts) ((j:ℝ)+1) j
  apply potential_tail_induction U (fun j => 4*(1+(j:ℝ)*D.lam)*(D.f (D.y j)+D.g (D.y j)))
    (‖D.w 0‖^2) (m := 6) _ _ _ (by omega : 6 ≤ N)
  · change U_general_at D _ _ ((6:ℝ)+1) _ ≤ _
    convert Startup.bound D rfl s h0 h1 hl using 2; norm_num
  · intro k hk
    have ht : 0 ≤ (k:ℝ)-6 := by exact sub_nonneg.mpr (by exact_mod_cast hk)
    have h := Descent.bound (D.shift k) rfl _ ht s h0 h1 hl
    rw [U_general_at_shift, U_general_at_shift] at h
    have heq : (7:ℝ)+((k:ℝ)-6) = (k:ℝ)+1 := by ring
    simpa only [U, heq, Nat.add_zero, Nat.cast_add, Nat.cast_one] using h
  · intro k hk
    have h := Terminal.bound (D.shift k) rfl (k:ℝ) (Nat.cast_nonneg k) s h0 h1 hl
    rw [U_general_at_shift, add_comm (1:ℝ) (k:ℝ)] at h
    simpa only [U, add_sub_cancel_right, CanonicalDrs.shift, Nat.add_zero] using h

theorem drs_bound_interval_1_to_phi (O : DrsOrbit H) (hr : O.γ*O.L ≤ 2*Real.sqrt 2-1)
    (hlo : (1:ℝ) ≤ O.lam) (hhi : O.lam ≤ (1+Real.sqrt 5)/2) (N : ℕ) :
    O.f (O.y N)+O.g (O.y N)-(O.f O.s+O.g O.s) ≤
      ‖O.w 0-O.wStar‖^2/(4*O.γ*(1+(N:ℝ)*O.lam)) :=
  O.bound_of_canonical N (canonical_bound_interval_1_to_phi O.toCanonical hr hlo hhi N)

end DrsConjecture
