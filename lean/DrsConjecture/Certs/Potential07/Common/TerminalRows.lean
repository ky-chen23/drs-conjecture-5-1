import DrsConjecture.PotentialLocalRows
import DrsConjecture.PotentialLaterProjection
import DrsConjecture.Certs.Potential07.Common.Terminal_row0
import DrsConjecture.Certs.Potential07.Common.Terminal_row1

namespace DrsConjecture

def potential07_common_terminal_specs : Array PotentialLocalRowSpec := #[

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

theorem potential07_common_terminal_rows_ok :
  allBelow 13 (fun r => checkLocalPotentialRow 1 (7/5) (11/50) (373/204) 14920000 (Function.Embedding.refl _) (Function.Embedding.refl _)
    cert_07_common_terminal_row0 cert_07_common_terminal_row1 (r * 29)
    (potential07_common_terminal_specs.getD r ⟨false, .origin, .origin⟩)) = true := by native_decide

theorem potential07_common_terminal_rows_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r = (373/204)) (s : ℝ) (hlam : C.lam = (7/5) + s * (11/50))
    (r : Fin 13) :
    0 ≤ potentialDot cert_07_common_terminal_row0 (r.val * 29) (potentialAtoms (potentialValues C 1) (potentialBasis C 1))
      + s * potentialDot cert_07_common_terminal_row1 (r.val * 29) (potentialAtoms (potentialValues C 1) (potentialBasis C 1)) := by
  have hc := (allBelow_iff.mp potential07_common_terminal_rows_ok) r.val r.isLt
  exact checkLocalPotentialRow_nonneg C 1 (7/5) (11/50) (373/204) 14920000
    (by simpa using hr) (by norm_num) (Function.Embedding.refl _) (Function.Embedding.refl _) cert_07_common_terminal_row0 cert_07_common_terminal_row1
    (r.val * 29) (potential07_common_terminal_specs.getD r.val ⟨false, .origin, .origin⟩) hc s (by simpa using hlam)

end DrsConjecture
