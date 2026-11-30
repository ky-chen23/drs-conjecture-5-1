import DrsConjecture.StarStartupTail
import DrsConjecture.Certs.StarStartup.N9
import DrsConjecture.Certs.StarStartup.N10
import DrsConjecture.Certs.StarStartup.N11
import DrsConjecture.Certs.StarStartup.N12
import DrsConjecture.Certs.StarStartup.N13
import DrsConjecture.Certs.StarStartup.N14
import DrsConjecture.Certs.StarStartup.N15
import DrsConjecture.Certs.StarStartup.N16
import DrsConjecture.Certs.StarStartup.N17
import DrsConjecture.Certs.StarStartup.N18
import DrsConjecture.Certs.StarStartup.N19
import DrsConjecture.Certs.StarStartup.N20
import DrsConjecture.Certs.StarStartup.N21
import DrsConjecture.Certs.StarStartup.N22
import DrsConjecture.Certs.StarStartup.N23
import DrsConjecture.Certs.StarStartup.N24
import DrsConjecture.Certs.StarStartup.N25
import DrsConjecture.Certs.StarStartup.N26
import DrsConjecture.Certs.StarStartup.N27
import DrsConjecture.Certs.StarStartup.N28
import DrsConjecture.Certs.StarStartup.N29
import DrsConjecture.Certs.StarStartup.N30
import DrsConjecture.Certs.StarStartup.N31
import DrsConjecture.Certs.StarStartup.N32
import DrsConjecture.Certs.StarStartup.N33
import DrsConjecture.Certs.StarStartup.N34
import DrsConjecture.Certs.StarStartup.N35
import DrsConjecture.Certs.StarStartup.N36
import DrsConjecture.Certs.StarStartup.N37
import DrsConjecture.Certs.StarStartup.N38
import DrsConjecture.Certs.StarStartup.N39
import DrsConjecture.Certs.StarStartup.N40
import DrsConjecture.Certs.StarStartup.N41
import DrsConjecture.Certs.StarStartup.N42

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The 33 interval startups and singleton cover the entire star band. -/
theorem star_startup_exists (C : CanonicalDrs H) (hr : C.r = 64 / 35)
    (hlo : 1 / 14 ≤ C.lam) (hhi : C.lam ≤ 1 / 3) :
    ∃ n : ℕ, 9 ≤ n ∧ n ≤ 42 ∧ 3 ≤ (n : ℝ) * C.lam ∧
      ((n-1 : ℕ) : ℝ) * C.lam < 3 ∧ W_pot C (n-1) ≤ ‖C.w 0‖^2 := by
  apply star_startup_exists_of_local C hlo hhi (star_N9_startup C hr)
  intro n hnlo hnhi hlo' hhi'
  have hn : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact star_N10_startup C hr hlo' hhi'
  · exact star_N11_startup C hr hlo' hhi'
  · exact star_N12_startup C hr hlo' hhi'
  · exact star_N13_startup C hr hlo' hhi'
  · exact star_N14_startup C hr hlo' hhi'
  · exact star_N15_startup C hr hlo' hhi'
  · exact star_N16_startup C hr hlo' hhi'
  · exact star_N17_startup C hr hlo' hhi'
  · exact star_N18_startup C hr hlo' hhi'
  · exact star_N19_startup C hr hlo' hhi'
  · exact star_N20_startup C hr hlo' hhi'
  · exact star_N21_startup C hr hlo' hhi'
  · exact star_N22_startup C hr hlo' hhi'
  · exact star_N23_startup C hr hlo' hhi'
  · exact star_N24_startup C hr hlo' hhi'
  · exact star_N25_startup C hr hlo' hhi'
  · exact star_N26_startup C hr hlo' hhi'
  · exact star_N27_startup C hr hlo' hhi'
  · exact star_N28_startup C hr hlo' hhi'
  · exact star_N29_startup C hr hlo' hhi'
  · exact star_N30_startup C hr hlo' hhi'
  · exact star_N31_startup C hr hlo' hhi'
  · exact star_N32_startup C hr hlo' hhi'
  · exact star_N33_startup C hr hlo' hhi'
  · exact star_N34_startup C hr hlo' hhi'
  · exact star_N35_startup C hr hlo' hhi'
  · exact star_N36_startup C hr hlo' hhi'
  · exact star_N37_startup C hr hlo' hhi'
  · exact star_N38_startup C hr hlo' hhi'
  · exact star_N39_startup C hr hlo' hhi'
  · exact star_N40_startup C hr hlo' hhi'
  · exact star_N41_startup C hr hlo' hhi'
  · exact star_N42_startup C hr hlo' hhi'

/-- The star startups and shifted analytic descent close every horizon with
`(N+1)*lambda ≥ 3`. Shorter horizons belong to the finite-prefix budget. -/
theorem canonical_star_tail_at_cap (C : CanonicalDrs H) (hr : C.r = 64 / 35)
    (hlo : 1 / 14 ≤ C.lam) (hhi : C.lam ≤ 1 / 3) (N : ℕ)
    (hN : 3 ≤ ((N : ℝ)+1)*C.lam) :
    4*(1+(N : ℝ)*C.lam)*(C.f (C.y N)+C.g (C.y N)) ≤ ‖C.w 0‖^2 := by
  obtain ⟨n, hn9, _, hnlam, hprev, hstart⟩ := star_startup_exists C hr hlo hhi
  exact canonical_star_tail_of_startup C hr hhi n hn9 hnlam hprev hstart N hN

/-- The canonical star tail for the full allowed smoothness range. -/
theorem canonical_star_tail (C : CanonicalDrs H) (hr : C.r ≤ 2*Real.sqrt 2-1)
    (hlo : 1 / 14 ≤ C.lam) (hhi : C.lam ≤ 1 / 3) (N : ℕ)
    (hN : 3 ≤ ((N : ℝ)+1)*C.lam) :
    4*(1+(N : ℝ)*C.lam)*(C.f (C.y N)+C.g (C.y N)) ≤ ‖C.w 0‖^2 := by
  have hr_cap : C.r ≤ 64/35 := le_trans hr (le_of_lt r_star_lt_64_35)
  exact canonical_star_tail_at_cap (C.widenSmooth hr_cap) rfl hlo hhi N hN

end DrsConjecture
