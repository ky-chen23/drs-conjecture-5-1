import DrsConjecture.PotentialChain

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Shift a local uniform descent certificate to every global iterate after
startup. The certificate time parameter is independent of the orbit index. -/
theorem U_over_step_of_local (C : CanonicalDrs H) (m : ℕ)
    (hlocal : ∀ offset : ℕ, ∀ t : ℝ, 0 ≤ t →
      U_over_at (C.shift offset) ((m : ℝ) + 2 + t) 1 ≤
        U_over_at (C.shift offset) ((m : ℝ) + 1 + t) 0)
    {k : ℕ} (hk : m ≤ k) : U_over C (k + 1) ≤ U_over C k := by
  have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ht : (0 : ℝ) ≤ (k : ℝ) - (m : ℝ) := sub_nonneg.mpr hmk
  have h := hlocal k ((k : ℝ) - (m : ℝ)) ht
  simp only [U_over_at_shift, Nat.add_zero] at h
  have hleft : (m : ℝ) + 2 + ((k : ℝ) - (m : ℝ)) = ((k + 1 : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  have hright : (m : ℝ) + 1 + ((k : ℝ) - (m : ℝ)) = (k : ℝ) + 1 := by ring
  simpa only [hleft, hright, U_over] using h

/-- Shift a local terminal certificate to any global iterate. -/
theorem U_over_terminal_of_local (C : CanonicalDrs H)
    (hlocal : ∀ offset : ℕ, ∀ t : ℝ, 0 ≤ t →
      4 * (1 + t * (C.shift offset).lam) *
        ((C.shift offset).f ((C.shift offset).y 0) +
          (C.shift offset).g ((C.shift offset).y 0)) ≤
            U_over_at (C.shift offset) (1 + t) 0)
    (k : ℕ) :
    4 * (1 + (k : ℝ) * C.lam) * (C.f (C.y k) + C.g (C.y k)) ≤ U_over C k := by
  have h := hlocal k (k : ℝ) (Nat.cast_nonneg k)
  rw [U_over_at_shift] at h
  simp only [CanonicalDrs.shift, Nat.add_zero] at h
  simpa only [U_over, add_comm] using h

/-- Startup, local descent, and local terminal bounds imply the infinite tail.
This proof has no concrete certificate dependency. -/
theorem canonical_over_tail_of_local (C : CanonicalDrs H) (m : ℕ)
    (hstart : U_over C m ≤ ‖C.w 0‖ ^ 2)
    (hdescent : ∀ offset : ℕ, ∀ t : ℝ, 0 ≤ t →
      U_over_at (C.shift offset) ((m : ℝ) + 2 + t) 1 ≤
        U_over_at (C.shift offset) ((m : ℝ) + 1 + t) 0)
    (hterminal : ∀ offset : ℕ, ∀ t : ℝ, 0 ≤ t →
      4 * (1 + t * (C.shift offset).lam) *
        ((C.shift offset).f ((C.shift offset).y 0) +
          (C.shift offset).g ((C.shift offset).y 0)) ≤
            U_over_at (C.shift offset) (1 + t) 0)
    {N : ℕ} (hN : m ≤ N) :
    4 * (1 + (N : ℝ) * C.lam) * (C.f (C.y N) + C.g (C.y N)) ≤ ‖C.w 0‖ ^ 2 := by
  exact potential_tail_induction (U_over C)
    (fun k => 4 * (1 + (k : ℝ) * C.lam) * (C.f (C.y k) + C.g (C.y k)))
    (‖C.w 0‖ ^ 2) hstart (fun _ hk => U_over_step_of_local C m hdescent hk)
    (fun k _ => U_over_terminal_of_local C hterminal k) hN

/-- Attach an arbitrary finite prefix to the three local potential inequalities.
The first uncovered horizon is `m`, in the repository's zero-based convention. -/
theorem canonical_over_all_of_local (C : CanonicalDrs H) (m : ℕ)
    (hfinite : ∀ N < m,
      4 * (1 + (N : ℝ) * C.lam) * (C.f (C.y N) + C.g (C.y N)) ≤ ‖C.w 0‖ ^ 2)
    (hstart : U_over C m ≤ ‖C.w 0‖ ^ 2)
    (hdescent : ∀ offset : ℕ, ∀ t : ℝ, 0 ≤ t →
      U_over_at (C.shift offset) ((m : ℝ) + 2 + t) 1 ≤
        U_over_at (C.shift offset) ((m : ℝ) + 1 + t) 0)
    (hterminal : ∀ offset : ℕ, ∀ t : ℝ, 0 ≤ t →
      4 * (1 + t * (C.shift offset).lam) *
        ((C.shift offset).f ((C.shift offset).y 0) +
          (C.shift offset).g ((C.shift offset).y 0)) ≤
            U_over_at (C.shift offset) (1 + t) 0)
    (N : ℕ) :
    4 * (1 + (N : ℝ) * C.lam) * (C.f (C.y N) + C.g (C.y N)) ≤ ‖C.w 0‖ ^ 2 := by
  by_cases hN : N < m
  · exact hfinite N hN
  · exact canonical_over_tail_of_local C m hstart hdescent hterminal (by omega)

end DrsConjecture
