import DrsConjecture.Certs.Potential08.Cell0.Chain
import DrsConjecture.Certs.Potential08.Cell1.Chain
import DrsConjecture.Certs.Potential08.Cell2.Chain
import DrsConjecture.Certs.Potential08.Cell3.Chain
import DrsConjecture.Certs.Interval_7_5_to_phi_Finite

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem canonical_bound_interval_7_5_to_phi (C : CanonicalDrs H)
    (hr : C.r ≤ 2*Real.sqrt 2-1) (hlo : 7/5 ≤ C.lam)
    (hhi : C.lam ≤ (1+Real.sqrt 5)/2) (N : ℕ) :
    4*(1+(N:ℝ)*C.lam)*(C.f (C.y N)+C.g (C.y N)) ≤ ‖C.w 0‖^2 := by
  by_cases hN : N ≤ 8
  · exact canonical_bound_interval_7_5_to_phi_finite C hr hlo hhi N hN
  have hr_cap : C.r ≤ 373/204 := le_trans hr (le_of_lt r_star_lt_373_204)
  let C' := C.widenSmooth hr_cap
  have hr' : C'.r = 373/204 := rfl
  have hupper : C'.lam ≤ 81/50 := le_trans hhi (le_of_lt phi_lt_81_50)
  by_cases h1 : C'.lam ≤ 29/20
  · exact potential08_cell0_tail C' hr' hlo h1 (by omega)
  by_cases h2 : C'.lam ≤ 3/2
  · exact potential08_cell1_tail C' hr' (by linarith) h2 (by omega)
  by_cases h3 : C'.lam ≤ 39/25
  · exact potential08_cell2_tail C' hr' (by linarith) h3 (by omega)
  · exact potential08_cell3_tail C' hr' (by linarith) hupper (by omega)

theorem drs_bound_interval_7_5_to_phi (O : DrsOrbit H)
    (hr : O.γ*O.L ≤ 2*Real.sqrt 2-1) (hlo : 7/5 ≤ O.lam)
    (hhi : O.lam ≤ (1+Real.sqrt 5)/2) (N : ℕ) :
    O.f (O.y N)+O.g (O.y N)-(O.f O.s+O.g O.s) ≤
      ‖O.w 0-O.wStar‖^2/(4*O.γ*(1+(N:ℝ)*O.lam)) := by
  exact O.bound_of_canonical N (canonical_bound_interval_7_5_to_phi O.toCanonical hr hlo hhi N)

end DrsConjecture
