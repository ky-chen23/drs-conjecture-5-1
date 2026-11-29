import DrsConjecture.PotentialChain

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Shift local redistributed-potential descent to a global step. -/
theorem U_redistributed_step_of_local (C : CanonicalDrs H) (p q : ℝ) (m : ℕ)
    (hlocal : ∀ offset : ℕ, ∀ t : ℝ, 0 ≤ t →
      U_redistributed_at (C.shift offset) p q (((m : ℝ) + 1 + t) + 1) 1 ≤
        U_redistributed_at (C.shift offset) p q ((m : ℝ) + 1 + t) 0)
    {k : ℕ} (hk : m ≤ k) :
    U_redistributed C p q (k + 1) ≤ U_redistributed C p q k := by
  have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h := hlocal k ((k : ℝ) - (m : ℝ)) (sub_nonneg.mpr hmk)
  simp only [U_redistributed_at_shift, Nat.add_zero] at h
  have hparam : (m : ℝ) + 1 + ((k : ℝ) - (m : ℝ)) = (k : ℝ) + 1 := by ring
  rw [hparam] at h
  simpa only [U_redistributed, Nat.cast_add, Nat.cast_one] using h

/-- Shift a terminal inequality valid from time `m+1` to the global orbit. -/
theorem U_redistributed_terminal_of_local (C : CanonicalDrs H) (p q : ℝ) (m : ℕ)
    (hlocal : ∀ offset : ℕ, ∀ t : ℝ, 0 ≤ t →
      4 * (1 + (((m : ℝ) + 1 + t) - 1) * (C.shift offset).lam) *
        ((C.shift offset).f ((C.shift offset).y 0) +
          (C.shift offset).g ((C.shift offset).y 0)) ≤
            U_redistributed_at (C.shift offset) p q ((m : ℝ) + 1 + t) 0)
    {k : ℕ} (hk : m ≤ k) :
    4 * (1 + (k : ℝ) * C.lam) * (C.f (C.y k) + C.g (C.y k)) ≤
      U_redistributed C p q k := by
  have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h := hlocal k ((k : ℝ) - (m : ℝ)) (sub_nonneg.mpr hmk)
  rw [U_redistributed_at_shift] at h
  simp only [CanonicalDrs.shift, Nat.add_zero] at h
  have hparam : (m : ℝ) + 1 + ((k : ℝ) - (m : ℝ)) = (k : ℝ) + 1 := by ring
  rw [hparam] at h
  simpa only [U_redistributed, add_sub_cancel_right] using h

end DrsConjecture
