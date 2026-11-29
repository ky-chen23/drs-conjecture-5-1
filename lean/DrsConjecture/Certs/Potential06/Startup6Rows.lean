import DrsConjecture.PotentialLocalRows
import DrsConjecture.Potential06Projection
import DrsConjecture.Certs.Potential06.Startup6_row0
import DrsConjecture.Certs.Potential06.Startup6_row1

namespace DrsConjecture

def potential06_startup6_specs : Array PotentialLocalRowSpec := #[
  ⟨true, .origin, .x 0⟩,
  ⟨true, .origin, .x 1⟩,
  ⟨true, .origin, .x 2⟩,
  ⟨true, .origin, .x 3⟩,
  ⟨true, .origin, .x 4⟩,
  ⟨true, .origin, .x 5⟩,
  ⟨true, .origin, .y 5⟩,
  ⟨true, .origin, .x 6⟩,
  ⟨true, .x 0, .origin⟩,
  ⟨true, .x 0, .x 1⟩,
  ⟨true, .x 0, .x 2⟩,
  ⟨true, .x 0, .x 3⟩,
  ⟨true, .x 0, .x 4⟩,
  ⟨true, .x 0, .x 5⟩,
  ⟨true, .x 0, .y 5⟩,
  ⟨true, .x 0, .x 6⟩,
  ⟨true, .x 1, .origin⟩,
  ⟨true, .x 1, .x 0⟩,
  ⟨true, .x 1, .x 2⟩,
  ⟨true, .x 1, .x 3⟩,
  ⟨true, .x 1, .x 4⟩,
  ⟨true, .x 1, .x 5⟩,
  ⟨true, .x 1, .y 5⟩,
  ⟨true, .x 1, .x 6⟩,
  ⟨true, .x 2, .origin⟩,
  ⟨true, .x 2, .x 0⟩,
  ⟨true, .x 2, .x 1⟩,
  ⟨true, .x 2, .x 3⟩,
  ⟨true, .x 2, .x 4⟩,
  ⟨true, .x 2, .x 5⟩,
  ⟨true, .x 2, .y 5⟩,
  ⟨true, .x 2, .x 6⟩,
  ⟨true, .x 3, .origin⟩,
  ⟨true, .x 3, .x 0⟩,
  ⟨true, .x 3, .x 1⟩,
  ⟨true, .x 3, .x 2⟩,
  ⟨true, .x 3, .x 4⟩,
  ⟨true, .x 3, .x 5⟩,
  ⟨true, .x 3, .y 5⟩,
  ⟨true, .x 3, .x 6⟩,
  ⟨true, .x 4, .origin⟩,
  ⟨true, .x 4, .x 0⟩,
  ⟨true, .x 4, .x 1⟩,
  ⟨true, .x 4, .x 2⟩,
  ⟨true, .x 4, .x 3⟩,
  ⟨true, .x 4, .x 5⟩,
  ⟨true, .x 4, .y 5⟩,
  ⟨true, .x 4, .x 6⟩,
  ⟨true, .x 5, .origin⟩,
  ⟨true, .x 5, .x 0⟩,
  ⟨true, .x 5, .x 1⟩,
  ⟨true, .x 5, .x 2⟩,
  ⟨true, .x 5, .x 3⟩,
  ⟨true, .x 5, .x 4⟩,
  ⟨true, .x 5, .y 5⟩,
  ⟨true, .x 5, .x 6⟩,
  ⟨true, .y 5, .origin⟩,
  ⟨true, .y 5, .x 0⟩,
  ⟨true, .y 5, .x 1⟩,
  ⟨true, .y 5, .x 2⟩,
  ⟨true, .y 5, .x 3⟩,
  ⟨true, .y 5, .x 4⟩,
  ⟨true, .y 5, .x 5⟩,
  ⟨true, .y 5, .x 6⟩,
  ⟨true, .x 6, .origin⟩,
  ⟨true, .x 6, .x 0⟩,
  ⟨true, .x 6, .x 1⟩,
  ⟨true, .x 6, .x 2⟩,
  ⟨true, .x 6, .x 3⟩,
  ⟨true, .x 6, .x 4⟩,
  ⟨true, .x 6, .x 5⟩,
  ⟨true, .x 6, .y 5⟩,
  ⟨false, .origin, .y 0⟩,
  ⟨false, .origin, .y 1⟩,
  ⟨false, .origin, .y 2⟩,
  ⟨false, .origin, .y 3⟩,
  ⟨false, .origin, .y 4⟩,
  ⟨false, .origin, .y 5⟩,
  ⟨false, .y 0, .y 1⟩,
  ⟨false, .y 0, .y 2⟩,
  ⟨false, .y 0, .y 3⟩,
  ⟨false, .y 0, .y 4⟩,
  ⟨false, .y 0, .y 5⟩,
  ⟨false, .y 1, .y 0⟩,
  ⟨false, .y 1, .y 2⟩,
  ⟨false, .y 1, .y 3⟩,
  ⟨false, .y 1, .y 4⟩,
  ⟨false, .y 1, .y 5⟩,
  ⟨false, .y 2, .y 0⟩,
  ⟨false, .y 2, .y 1⟩,
  ⟨false, .y 2, .y 3⟩,
  ⟨false, .y 2, .y 4⟩,
  ⟨false, .y 2, .y 5⟩,
  ⟨false, .y 3, .y 0⟩,
  ⟨false, .y 3, .y 1⟩,
  ⟨false, .y 3, .y 2⟩,
  ⟨false, .y 3, .y 4⟩,
  ⟨false, .y 3, .y 5⟩,
  ⟨false, .y 4, .y 0⟩,
  ⟨false, .y 4, .y 1⟩,
  ⟨false, .y 4, .y 2⟩,
  ⟨false, .y 4, .y 3⟩,
  ⟨false, .y 4, .y 5⟩,
  ⟨false, .y 5, .y 0⟩,
  ⟨false, .y 5, .y 1⟩,
  ⟨false, .y 5, .y 2⟩,
  ⟨false, .y 5, .y 3⟩,
  ⟨false, .y 5, .y 4⟩
]

theorem potential06_startup6_rows_ok :
  allBelow 108 (fun r => checkLocalPotentialRow 6 (6/5) (1/5) (11/6) 8800 potential06_startup6_coord potential06_startup6_value
    cert_06_startup6_row0 cert_06_startup6_row1 (r * 239)
    (potential06_startup6_specs.getD r ⟨false, .origin, .origin⟩)) = true := by native_decide

theorem potential06_startup6_rows_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r = (11/6)) (s : ℝ) (hlam : C.lam = (6/5) + s * (1/5))
    (r : Fin 108) :
    0 ≤ potentialDot cert_06_startup6_row0 (r.val * 239)
      (potentialAtoms (fun i => potentialValues C 6 (potential06_startup6_value i))
        (fun i => potentialBasis C 6 (potential06_startup6_coord i)))
      + s * potentialDot cert_06_startup6_row1 (r.val * 239)
      (potentialAtoms (fun i => potentialValues C 6 (potential06_startup6_value i))
        (fun i => potentialBasis C 6 (potential06_startup6_coord i))) := by
  have hc := (allBelow_iff.mp potential06_startup6_rows_ok) r.val r.isLt
  exact checkLocalPotentialRow_nonneg C 6 (6/5) (1/5) (11/6) 8800
    (by simpa using hr) (by norm_num) potential06_startup6_coord potential06_startup6_value
    cert_06_startup6_row0 cert_06_startup6_row1 (r.val * 239)
    (potential06_startup6_specs.getD r.val ⟨false, .origin, .origin⟩) hc s (by simpa using hlam)

end DrsConjecture
