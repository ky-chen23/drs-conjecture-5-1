import DrsConjecture.StarParameters
import DrsConjecture.StarMoments

namespace DrsConjecture.SmallStarAnalytic

noncomputable section
variable {k : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Incidence matrix of suffix summation. -/
def suffixEntry (i j : Fin k) : ℝ := if i ≤ j then 1 else 0

def coeffSum (c : Fin k → ℝ) (z : Fin k → H) := ∑ i, c i • z i

private theorem inner_coeffSum (c : Fin k → ℝ) (a : H) (z : Fin k → H) :
    inner ℝ a (coeffSum c z) = ∑ j, c j*inner ℝ a (z j) := by
  simp [coeffSum, inner_sum, real_inner_smul_right]

private theorem rank_one_gram (p : Fin k → ℝ) (z : Fin k → H) :
    (∑ i, ∑ j, p i*p j*inner ℝ (z i) (z j)) = ‖coeffSum p z‖^2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coeffSum]
  simp only [coeffSum, sum_inner, real_inner_smul_left, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm, mul_assoc]

/-- Both Schur eliminations subtract rank-one forms. The harmonic term is
written as a sum of suffix incidence products to expose its Gram form. -/
def schur (l C A : ℝ) (m b p : Fin k → ℝ) (i j : Fin k) :=
  (if i=j then 2-l+b i else 0) -
    (l/2)*(b i*suffixEntry i j+b j*suffixEntry j i) -
    (∑ s, (1/(2*C*m s))*(suffixEntry s i*suffixEntry s j)) -
    (1/A)*(p i*p j)

theorem schur_symm (l C A : ℝ) (m b p : Fin k → ℝ) (i j : Fin k) :
    schur l C A m b p i j = schur l C A m b p j i := by
  by_cases h : i=j
  · subst j; rfl
  · simp only [schur, if_neg h, if_neg (Ne.symm h)]
    simp only [add_comm, mul_comm]

theorem schur_gram (l C A : ℝ) (m b p : Fin k → ℝ) (z : Fin k → H) :
    gramQuadF (schur l C A m b p) z =
      (∑ i, (2-l+b i)*‖z i‖^2) -
      l*(∑ i, b i*inner ℝ (z i) (coeffSum (suffixEntry i) z)) -
      (∑ s, (1/(2*C*m s))*‖coeffSum (suffixEntry s) z‖^2) -
      (1/A)*‖coeffSum p z‖^2 := by
  have hu (w : Fin k → Fin k → ℝ) :
      (∑ i, ∑ j, w j i * inner ℝ (z i) (z j)) =
      (∑ i, ∑ j, w i j * inner ℝ (z i) (z j)) := by
    rw [Finset.sum_comm]; simp only [real_inner_comm]
  have hf : (∑ i, ∑ j, ∑ s, (1/(2*C*m s))*
      (suffixEntry s i*suffixEntry s j*inner ℝ (z i) (z j))) =
      ∑ s, (1/(2*C*m s))*‖coeffSum (suffixEntry s) z‖^2 := by
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k))) (f := fun j s =>
      (1/(2*C*m s))*(suffixEntry s _*suffixEntry s j*inner ℝ (z _) (z j)))]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, rank_one_gram]
  let G (F : Fin k → Fin k → ℝ) := gramQuadF F z
  have sub (F J : Fin k → Fin k → ℝ) :
      G (fun i j => F i j-J i j) = G F-G J := by simp [G, gramQuadF, sub_mul, Finset.sum_sub_distrib]
  have add (F J : Fin k → Fin k → ℝ) :
      G (fun i j => F i j+J i j) = G F+G J := by simp [G, gramQuadF, add_mul, Finset.sum_add_distrib]
  have scale (a : ℝ) (F : Fin k → Fin k → ℝ) :
      G (fun i j => a*F i j) = a*G F := by simp [G, gramQuadF, Finset.mul_sum, mul_assoc]
  let F := fun (i j : Fin k) => b i*suffixEntry i j
  have hF : G F = ∑ i, b i*inner ℝ (z i) (coeffSum (suffixEntry i) z) := by
    simp [G, F, gramQuadF, inner_coeffSum, Finset.mul_sum, mul_assoc]
  have hdiag : G (fun i j => if i=j then 2-l+b i else 0) = ∑ i, (2-l+b i)*‖z i‖^2 := by
    simp [G, gramQuadF, ite_mul]
  have hh : G (fun i j => ∑ s, (1/(2*C*m s))*(suffixEntry s i*suffixEntry s j)) =
      ∑ s, (1/(2*C*m s))*‖coeffSum (suffixEntry s) z‖^2 := by
    simpa only [G, gramQuadF, Finset.sum_mul, mul_assoc] using hf
  change G (fun i j => _) = _
  simp only [schur, sub, scale, add, hdiag, hh]
  change _ - (l/2)*(G F + G (fun i j => F j i)) - _ - (1/A)*G (fun i j => p i*p j) = _
  rw [show G (fun i j => F j i) = G F from hu F, hF,
      show G (fun i j => p i*p j) = _ from rank_one_gram p z]
  ring

/-- Componentwise action, keeping suffix products intact until summation. -/
theorem schur_mul (l C A : ℝ) (m b p v : Fin k → ℝ) (i : Fin k) :
    (∑ j, schur l C A m b p i j*v j) =
      (2-l+b i)*v i -
      (l/2)*(b i*(∑ j, suffixEntry i j*v j)+(∑ j, suffixEntry j i*(b j*v j))) -
      (∑ s, suffixEntry s i * ((1/(2*C*m s))*(∑ j, suffixEntry s j*v j))) -
      (p i/A)*(∑ j, p j*v j) := by
  have hf : (∑ j, ∑ s, (1/(2*C*m s))*(suffixEntry s i*suffixEntry s j)*v j) =
      ∑ s, suffixEntry s i * ((1/(2*C*m s))*(∑ j, suffixEntry s j*v j)) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [schur, sub_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.sum_sub_distrib, Finset.sum_mul, hf]
  have hsym (j : Fin k) : (b i*suffixEntry i j+b j*suffixEntry j i)*v j =
      b i*(suffixEntry i j*v j)+suffixEntry j i*(b j*v j) := by ring
  have hx : (∑ j, (l/2)*(b i*suffixEntry i j+b j*suffixEntry j i)*v j) =
      (l/2)*(b i*(∑ j, suffixEntry i j*v j)+(∑ j, suffixEntry j i*(b j*v j))) := by
    simp only [mul_assoc (l/2), hsym, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hp : (∑ j, (1/A)*(p i*p j)*v j) = (p i/A)*(∑ j, p j*v j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hx, hp]

end
end DrsConjecture.SmallStarAnalytic
