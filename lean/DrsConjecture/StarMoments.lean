import DrsConjecture.SmallStarPolynomials
import Mathlib.Tactic.LinearCombination

namespace DrsConjecture.SmallStarAnalytic

noncomputable section

def position (x : ℝ) (i : ℕ) := 1-(i:ℝ)*x
def mean₁ (w : ℝ) := (1+w)/2
def mean₂ (x w : ℝ) := (1+w+w^2)/3+x*(1-w)/6
def tailMean (x w : ℝ) := (w+x)/2-(3/4)*(w+x)*(2*w+x)/6

/-- Summation of a quadratic on the inclusive progression from 1 to w. -/
theorem prefix_quadratic (x a b c : ℝ) (i : ℕ) :
    (∑ j ∈ Finset.range (i+1), (a+b*position x j+c*(position x j)^2)) =
      ((i:ℝ)+1)*(a+b*mean₁ (position x i)+c*mean₂ x (position x i)) := by
  induction i with
  | zero => simp [position, mean₁, mean₂]; ring
  | succ i ih =>
    rw [Finset.sum_range_succ, ih]
    unfold position mean₁ mean₂
    push_cast
    ring

/-- The tail sum of the star witness has a polynomial mean, including
the last, singleton tail. -/
theorem suffix_witness {k : ℕ} {x : ℝ} (hkx : (k:ℝ)*x = 1) {i : ℕ} (hi : i ≤ k) :
    (∑ j ∈ Finset.Ico i k, witness (position x j)) =
      ((k:ℝ)-i)*tailMean x (position x i) := by
  let F := fun j : ℕ => ((k:ℝ)-j)*tailMean x (position x j)
  have step (j : ℕ) : F j - F (j+1) = witness (position x j) := by
    unfold F tailMean witness position
    push_cast
    linear_combination (x*(4*(j:ℝ) - 1)/8)*hkx
  calc
    _ = -(∑ j ∈ Finset.Ico i k, (F (j+1)-F j)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [neg_sub, step]
    _ = _ := by rw [Finset.sum_Ico_sub _ hi]; simp [F]

/-- First three moments at the full set of nodes 1, 1-x, ..., x. -/
theorem full_cubic {k : ℕ} {x : ℝ} (hkx : (k:ℝ)*x=1) (a b c : ℝ) :
    (∑ j ∈ Finset.range k, (a*position x j+b*(position x j)^2+c*(position x j)^3)) =
      (k:ℝ)*(a*(1+x)/2+b*(1+x)*(2+x)/6+c*(1+x)^2/4) := by
  let F (j : ℕ) : ℝ :=
    (j:ℝ)*(a+b+c) - x*(a+2*b+3*c)*(j:ℝ)*(j-1)/2 +
    x^2*(b+3*c)*(j:ℝ)*(j-1)*(2*j-1)/6 - x^3*c*(j:ℝ)^2*(j-1)^2/4
  have step (j : ℕ) : F (j+1)-F j = a*position x j+b*(position x j)^2+c*(position x j)^3 := by
    unfold F position; push_cast; ring
  simp_rw [← step]
  rw [Finset.sum_range_sub]
  unfold F
  push_cast
  linear_combination (-(k:ℝ)*(6*a - 4*b*(k:ℝ)*x + 6*b*x + 8*b + 3*c*(k:ℝ)^2*x^2 - 6*c*(k:ℝ)*x^2 - 9*c*(k:ℝ)*x + 3*c*x^2 + 12*c*x + 9*c)/12)*hkx

end
end DrsConjecture.SmallStarAnalytic
