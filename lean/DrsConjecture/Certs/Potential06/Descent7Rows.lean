import DrsConjecture.PotentialLocalRows
import DrsConjecture.Potential06Projection
import DrsConjecture.Certs.Potential06.Descent7_row0
import DrsConjecture.Certs.Potential06.Descent7_row1

namespace DrsConjecture

def potential06_descent7_specs : Array PotentialLocalRowSpec := #[
  ⟨true, .origin, .x 0⟩,
  ⟨true, .origin, .y 0⟩,
  ⟨true, .origin, .x 1⟩,
  ⟨true, .origin, .y 1⟩,
  ⟨true, .origin, .x 2⟩,
  ⟨true, .x 0, .origin⟩,
  ⟨true, .x 0, .y 0⟩,
  ⟨true, .x 0, .x 1⟩,
  ⟨true, .x 0, .y 1⟩,
  ⟨true, .x 0, .x 2⟩,
  ⟨true, .y 0, .origin⟩,
  ⟨true, .y 0, .x 0⟩,
  ⟨true, .y 0, .x 1⟩,
  ⟨true, .y 0, .y 1⟩,
  ⟨true, .y 0, .x 2⟩,
  ⟨true, .x 1, .origin⟩,
  ⟨true, .x 1, .x 0⟩,
  ⟨true, .x 1, .y 0⟩,
  ⟨true, .x 1, .y 1⟩,
  ⟨true, .x 1, .x 2⟩,
  ⟨true, .y 1, .origin⟩,
  ⟨true, .y 1, .x 0⟩,
  ⟨true, .y 1, .y 0⟩,
  ⟨true, .y 1, .x 1⟩,
  ⟨true, .y 1, .x 2⟩,
  ⟨true, .x 2, .origin⟩,
  ⟨true, .x 2, .x 0⟩,
  ⟨true, .x 2, .y 0⟩,
  ⟨true, .x 2, .x 1⟩,
  ⟨true, .x 2, .y 1⟩,
  ⟨false, .origin, .y 0⟩,
  ⟨false, .origin, .y 1⟩,
  ⟨false, .y 0, .y 1⟩,
  ⟨false, .y 1, .y 0⟩
]

theorem potential06_descent7_rows_ok :
  allBelow 34 (fun r => checkLocalPotentialRow 2 (13/10) (1/20) (11/6) 35200 (Function.Embedding.refl _) (Function.Embedding.refl _)
    cert_06_descent7_row0 cert_06_descent7_row1 (r * 71)
    (potential06_descent7_specs.getD r ⟨false, .origin, .origin⟩)) = true := by native_decide

theorem potential06_descent7_rows_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r = (11/6)) (s : ℝ) (hlam : C.lam = (13/10) + s * (1/20))
    (r : Fin 34) :
    0 ≤ potentialDot cert_06_descent7_row0 (r.val * 71)
      (potentialAtoms (fun i => potentialValues C 2 ((Function.Embedding.refl _) i))
        (fun i => potentialBasis C 2 ((Function.Embedding.refl _) i)))
      + s * potentialDot cert_06_descent7_row1 (r.val * 71)
      (potentialAtoms (fun i => potentialValues C 2 ((Function.Embedding.refl _) i))
        (fun i => potentialBasis C 2 ((Function.Embedding.refl _) i))) := by
  have hc := (allBelow_iff.mp potential06_descent7_rows_ok) r.val r.isLt
  exact checkLocalPotentialRow_nonneg C 2 (13/10) (1/20) (11/6) 35200
    (by simpa using hr) (by norm_num) (Function.Embedding.refl _) (Function.Embedding.refl _)
    cert_06_descent7_row0 cert_06_descent7_row1 (r.val * 71)
    (potential06_descent7_specs.getD r.val ⟨false, .origin, .origin⟩) hc s (by simpa using hlam)

end DrsConjecture
