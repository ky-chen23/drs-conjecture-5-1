import DrsConjecture.Certs.Potential06.LocalBounds
import DrsConjecture.Certs.Interval_6_5_to_7_5_Finite

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bundle 06 with three delayed startups.  The earlier startups supply the
isolated horizons preceding the applicable infinite descent certificate. -/
theorem canonical_bound_interval_6_5_to_7_5 (C : CanonicalDrs H)
    (hr : C.r ≤ 2 * Real.sqrt 2 - 1) (hlo : 6 / 5 ≤ C.lam) (hhi : C.lam ≤ 7 / 5)
    (N : ℕ) :
    4 * (1 + (N : ℝ) * C.lam) * (C.f (C.y N) + C.g (C.y N)) ≤ ‖C.w 0‖ ^ 2 := by
  by_cases hN : N ≤ 4
  · exact canonical_bound_interval_6_5_to_7_5_finite C hr hlo hhi N hN
  have hr_cap : C.r ≤ 11 / 6 := by
    have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg 2]
  let C' := C.widenSmooth hr_cap
  have hr' : C'.r = 11 / 6 := rfl
  let s : ℝ := 5 * (C.lam - 6 / 5)
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have hlam : C'.lam = 6 / 5 + s / 5 := by
    change C.lam = 6 / 5 + s / 5
    dsimp [s]
    ring
  have hterminal : ∀ offset : ℕ, ∀ t : ℝ, 0 ≤ t →
      4 * (1 + t * (C'.shift offset).lam) *
        ((C'.shift offset).f ((C'.shift offset).y 0) +
          (C'.shift offset).g ((C'.shift offset).y 0)) ≤
            U_over_at (C'.shift offset) (1 + t) 0 := by
    intro offset t ht
    exact potential06_terminal_local (C'.shift offset) hr' ht hs0 hs1 hlam
  have hstart6 := potential06_startup6 C' hr' hs0 hs1 hlam
  by_cases hlow : C.lam ≤ 13 / 10
  · let d : ℝ := 10 * (C.lam - 6 / 5)
    have hd0 : 0 ≤ d := by dsimp [d]; linarith
    have hd1 : d ≤ 1 := by dsimp [d]; linarith
    have hdlam : C'.lam = 6 / 5 + d / 10 := by
      change C.lam = 6 / 5 + d / 10
      dsimp [d]
      ring
    apply canonical_over_tail_of_local C' 5 hstart6 _ hterminal (by omega : 5 ≤ N)
    intro offset t ht
    simpa only [Nat.cast_ofNat, show (5 : ℝ) + 2 = 7 by norm_num,
      show (5 : ℝ) + 1 = 6 by norm_num] using
      potential06_descent6_local (C'.shift offset) hr' ht hd0 hd1 hdlam
  by_cases hN5 : N = 5
  · subst N
    exact le_trans (U_over_terminal_of_local C' hterminal 5) hstart6
  let s7 : ℝ := 10 * (C.lam - 13 / 10)
  have hs70 : 0 ≤ s7 := by dsimp [s7]; linarith
  have hs71 : s7 ≤ 1 := by dsimp [s7]; linarith
  have hlam7 : C'.lam = 13 / 10 + s7 / 10 := by
    change C.lam = 13 / 10 + s7 / 10
    dsimp [s7]
    ring
  have hstart7 := potential06_startup7 C' hr' hs70 hs71 hlam7
  by_cases hmid : C.lam ≤ 27 / 20
  · let d : ℝ := 20 * (C.lam - 13 / 10)
    have hd0 : 0 ≤ d := by dsimp [d]; linarith
    have hd1 : d ≤ 1 := by dsimp [d]; linarith
    have hdlam : C'.lam = 13 / 10 + d / 20 := by
      change C.lam = 13 / 10 + d / 20
      dsimp [d]
      ring
    apply canonical_over_tail_of_local C' 6 hstart7 _ hterminal (by omega : 6 ≤ N)
    intro offset t ht
    simpa only [Nat.cast_ofNat, show (6 : ℝ) + 2 = 8 by norm_num,
      show (6 : ℝ) + 1 = 7 by norm_num] using
      potential06_descent7_local (C'.shift offset) hr' ht hd0 hd1 hdlam
  by_cases hN6 : N = 6
  · subst N
    exact le_trans (U_over_terminal_of_local C' hterminal 6) hstart7
  let s8 : ℝ := 20 * (C.lam - 27 / 20)
  have hs80 : 0 ≤ s8 := by dsimp [s8]; linarith
  have hs81 : s8 ≤ 1 := by dsimp [s8]; linarith
  have hlam8 : C'.lam = 27 / 20 + s8 / 20 := by
    change C.lam = 27 / 20 + s8 / 20
    dsimp [s8]
    ring
  have hstart8 := potential06_startup8 C' hr' hs80 hs81 hlam8
  apply canonical_over_tail_of_local C' 7 hstart8 _ hterminal (by omega : 7 ≤ N)
  intro offset t ht
  simpa only [Nat.cast_ofNat, show (7 : ℝ) + 2 = 9 by norm_num,
    show (7 : ℝ) + 1 = 8 by norm_num] using
    potential06_descent8_local (C'.shift offset) hr' ht hs0 hs1 hlam

/-- Conjecture 5.1 on `[6/5,7/5]` for every zero-based horizon. -/
theorem drs_bound_interval_6_5_to_7_5 (O : DrsOrbit H)
    (hr : O.γ * O.L ≤ 2 * Real.sqrt 2 - 1) (hlo : 6 / 5 ≤ O.lam) (hhi : O.lam ≤ 7 / 5)
    (N : ℕ) :
    O.f (O.y N) + O.g (O.y N) - (O.f O.s + O.g O.s) ≤
      ‖O.w 0 - O.wStar‖ ^ 2 / (4 * O.γ * (1 + (N : ℝ) * O.lam)) := by
  exact O.bound_of_canonical N (canonical_bound_interval_6_5_to_7_5 O.toCanonical hr hlo hhi N)

end DrsConjecture
