import DrsConjecture.PotentialLocalRows
import DrsConjecture.PotentialLaterProjection
import DrsConjecture.Certs.Potential04.Cell1.Bridge10_row0
import DrsConjecture.Certs.Potential04.Cell1.Bridge10_row1

namespace DrsConjecture

def potential04_cell1_bridge10_specs : Array PotentialLocalRowSpec := #[

  ⟨true, .origin, .x 0⟩,
  ⟨true, .origin, .y 0⟩,
  ⟨true, .origin, .x 1⟩,
  ⟨true, .origin, .x 2⟩,
  ⟨true, .x 0, .origin⟩,
  ⟨true, .x 0, .y 0⟩,
  ⟨true, .x 0, .x 1⟩,
  ⟨true, .x 0, .x 2⟩,
  ⟨true, .y 0, .origin⟩,
  ⟨true, .y 0, .x 0⟩,
  ⟨true, .y 0, .x 1⟩,
  ⟨true, .y 0, .x 2⟩,
  ⟨true, .x 1, .origin⟩,
  ⟨true, .x 1, .x 0⟩,
  ⟨true, .x 1, .y 0⟩,
  ⟨true, .x 1, .x 2⟩,
  ⟨true, .x 2, .origin⟩,
  ⟨true, .x 2, .x 0⟩,
  ⟨true, .x 2, .y 0⟩,
  ⟨true, .x 2, .x 1⟩,
  ⟨false, .origin, .y 0⟩,
  ⟨false, .origin, .y 1⟩,
  ⟨false, .y 0, .y 1⟩,
  ⟨false, .y 1, .y 0⟩
]

theorem potential04_cell1_bridge10_rows_ok :
  allBelow 24 (fun r => checkLocalPotentialRow 2 (8/9) (1/9) (373/204) 7734528 (Function.Embedding.refl _) (Function.Embedding.refl _)
    cert_04_cell1_bridge10_row0 cert_04_cell1_bridge10_row1 (r * 71)
    (potential04_cell1_bridge10_specs.getD r ⟨false, .origin, .origin⟩)) = true := by native_decide

theorem potential04_cell1_bridge10_rows_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r = (373/204)) (s : ℝ) (hlam : C.lam = (8/9) + s * (1/9))
    (r : Fin 24) :
    0 ≤ potentialDot cert_04_cell1_bridge10_row0 (r.val * 71) (potentialAtoms (potentialValues C 2) (potentialBasis C 2))
      + s * potentialDot cert_04_cell1_bridge10_row1 (r.val * 71) (potentialAtoms (potentialValues C 2) (potentialBasis C 2)) := by
  have hc := (allBelow_iff.mp potential04_cell1_bridge10_rows_ok) r.val r.isLt
  exact checkLocalPotentialRow_nonneg C 2 (8/9) (1/9) (373/204) 7734528
    (by simpa using hr) (by norm_num) (Function.Embedding.refl _) (Function.Embedding.refl _) cert_04_cell1_bridge10_row0 cert_04_cell1_bridge10_row1
    (r.val * 71) (potential04_cell1_bridge10_specs.getD r.val ⟨false, .origin, .origin⟩) hc s (by simpa using hlam)

end DrsConjecture
