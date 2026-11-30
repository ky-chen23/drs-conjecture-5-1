import DrsConjecture.PotentialLocalRows
import DrsConjecture.Potential06Projection
import DrsConjecture.Certs.Potential06.Terminal_row0
import DrsConjecture.Certs.Potential06.Terminal_row1

namespace DrsConjecture

def potential06_terminal_specs : Array PotentialLocalRowSpec := #[
  ⟨true, .origin, .x 0⟩,
  ⟨true, .origin, .y 0⟩,
  ⟨true, .origin, .x 1⟩,
  ⟨true, .x 0, .origin⟩,
  ⟨true, .x 0, .y 0⟩,
  ⟨true, .x 0, .x 1⟩,
  ⟨true, .y 0, .origin⟩,
  ⟨true, .y 0, .x 0⟩,
  ⟨true, .y 0, .x 1⟩,
  ⟨true, .x 1, .origin⟩,
  ⟨true, .x 1, .x 0⟩,
  ⟨true, .x 1, .y 0⟩,
  ⟨false, .origin, .y 0⟩
]

theorem potential06_terminal_rows_ok :
  allBelow 13 (fun r => checkLocalPotentialRow 1 (6/5) (1/5) (11/6) 8800 (Function.Embedding.refl _) (Function.Embedding.refl _)
    cert_06_terminal_row0 cert_06_terminal_row1 (r * 29)
    (potential06_terminal_specs.getD r ⟨false, .origin, .origin⟩)) = true := by native_decide

theorem potential06_terminal_rows_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r = (11/6)) (s : ℝ) (hlam : C.lam = (6/5) + s * (1/5))
    (r : Fin 13) :
    0 ≤ potentialDot cert_06_terminal_row0 (r.val * 29)
      (potentialAtoms (fun i => potentialValues C 1 ((Function.Embedding.refl _) i))
        (fun i => potentialBasis C 1 ((Function.Embedding.refl _) i)))
      + s * potentialDot cert_06_terminal_row1 (r.val * 29)
      (potentialAtoms (fun i => potentialValues C 1 ((Function.Embedding.refl _) i))
        (fun i => potentialBasis C 1 ((Function.Embedding.refl _) i))) := by
  have hc := (allBelow_iff.mp potential06_terminal_rows_ok) r.val r.isLt
  exact checkLocalPotentialRow_nonneg C 1 (6/5) (1/5) (11/6) 8800
    (by simpa using hr) (by norm_num) (Function.Embedding.refl _) (Function.Embedding.refl _)
    cert_06_terminal_row0 cert_06_terminal_row1 (r.val * 29)
    (potential06_terminal_specs.getD r.val ⟨false, .origin, .origin⟩) hc s (by simpa using hlam)

end DrsConjecture
