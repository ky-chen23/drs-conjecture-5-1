import DrsConjecture.PotentialEngine
import DrsConjecture.PotentialPsd

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Combine checked polynomial identities and checked PSD matrices.
The two semantic obligations are deliberately explicit: the integer row tables
must represent nonnegative interpolation slacks, and the remainder atoms must
represent the checked Gram matrix, with a positive clearing denominator. -/
theorem potentialCert2_sound (c : PotentialReplayData) (p : IntegerPstellData)
    (hc : checkPotentialReplay c = true) (hp : checkPstell2 p = true)
    (z : Fin c.atoms → ℝ) (u : Fin p.n → H)
    {scale t s : ℝ} (hscale : 0 < scale)
    (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hrows : ∀ r : Fin c.rows, 0 ≤ potentialDot c.row0 (r.val * c.atoms) z +
      s * potentialDot c.row1 (r.val * c.atoms) z)
    (hgram : ∀ a b : Fin 3,
      scale * potentialDot c.remainder ((a.val * 3 + b.val) * c.atoms) z =
        gramQuad (fun i j : Fin p.n => (pstellQEntry p a.val b.val i.val j.val : ℝ)) u) :
    0 ≤ potentialEval
      (fun a b => potentialDot c.target ((a.val * 3 + b.val) * c.atoms) z) t s := by
  apply checkPotentialReplay_sound c hc z ht hs0 hs1 hrows
  have h := checkPstell2_sound p hp ht hs0 hs1 u
  have heq : scale * potentialEval
      (fun a b => potentialDot c.remainder ((a.val * 3 + b.val) * c.atoms) z) t s =
      ∑ a : Fin 3, ∑ b : Fin 3, t ^ a.val * s ^ b.val *
        gramQuad (fun i j : Fin p.n => (pstellQEntry p a.val b.val i.val j.val : ℝ)) u := by
    unfold potentialEval
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← hgram a b]
    ring
  rw [← heq] at h
  exact nonneg_of_mul_nonneg_right h hscale

theorem potentialEval_zero_time (f : Fin 3 → Fin 3 → ℝ) (s : ℝ) :
    potentialEval f 0 s = ∑ b : Fin 3, s ^ b.val * f 0 b := by
  simp [potentialEval, Fin.sum_univ_three]

/-- Constant-in-time version for startup and individual bridge certificates. -/
theorem potentialCert0_sound (c : PotentialReplayData) (p : IntegerPstellData)
    (hc : checkPotentialReplay c = true) (hp : checkPstell0 p = true)
    (z : Fin c.atoms → ℝ) (u : Fin p.n → H)
    {scale s : ℝ} (hscale : 0 < scale) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hrows : ∀ r : Fin c.rows, 0 ≤ potentialDot c.row0 (r.val * c.atoms) z +
      s * potentialDot c.row1 (r.val * c.atoms) z)
    (hgram : ∀ b : Fin 3,
      scale * potentialDot c.remainder (b.val * c.atoms) z =
        gramQuad (fun i j : Fin p.n => (pstellQEntry p 0 b.val i.val j.val : ℝ)) u) :
    0 ≤ potentialEval
      (fun a b => potentialDot c.target ((a.val * 3 + b.val) * c.atoms) z) 0 s := by
  apply checkPotentialReplay_sound c hc z le_rfl hs0 hs1 hrows
  have h := checkPstell0_sound p hp hs0 hs1 u
  have heq : scale * potentialEval
      (fun a b => potentialDot c.remainder ((a.val * 3 + b.val) * c.atoms) z) 0 s =
      ∑ b : Fin 3, s ^ b.val *
        gramQuad (fun i j : Fin p.n => (pstellQEntry p 0 b.val i.val j.val : ℝ)) u := by
    rw [potentialEval_zero_time, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Fin.val_zero, zero_mul, zero_add]
    rw [← hgram b]
    ring
  rw [← heq] at h
  exact nonneg_of_mul_nonneg_right h hscale

end DrsConjecture
