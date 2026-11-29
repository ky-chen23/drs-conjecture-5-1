import DrsConjecture.PotentialLocalRows
import DrsConjecture.Certs.Potential05.Startup_row0
import DrsConjecture.Certs.Potential05.Startup_row1
import DrsConjecture.Certs.Potential05.Descent_row0
import DrsConjecture.Certs.Potential05.Descent_row1
import DrsConjecture.Certs.Potential05.Terminal_row0
import DrsConjecture.Certs.Potential05.Terminal_row1

namespace DrsConjecture

def potential05_startup_specs : Array PotentialLocalRowSpec := #[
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

theorem potential05_startup_rows_ok :
  allBelow 108 (fun r => checkLocalPotentialRow 6 1 (1/5) (11/6) 8800 startup05Coord startup05Value cert_05_startup_row0 cert_05_startup_row1
    (r * 239) (potential05_startup_specs.getD r ⟨false, .origin, .origin⟩)) = true := by native_decide

theorem potential05_startup_rows_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r = 11/6) (s : ℝ) (hlam : C.lam = 1 + s * (1/5))
    (r : Fin 108) :
    0 ≤ potentialDot cert_05_startup_row0 (r.val * 239)
      (potentialAtoms (fun i => potentialValues C 6 (startup05Value i))
        (fun i => potentialBasis C 6 (startup05Coord i)))
      + s * potentialDot cert_05_startup_row1 (r.val * 239)
      (potentialAtoms (fun i => potentialValues C 6 (startup05Value i))
        (fun i => potentialBasis C 6 (startup05Coord i))) := by
  have hc := (allBelow_iff.mp potential05_startup_rows_ok) r.val r.isLt
  exact checkLocalPotentialRow_nonneg C 6 1 (1/5) (11/6) 8800
    (by simpa using hr) (by norm_num) startup05Coord startup05Value
    cert_05_startup_row0 cert_05_startup_row1 (r.val * 239)
    (potential05_startup_specs.getD r.val ⟨false, .origin, .origin⟩) hc s (by simpa using hlam)

def potential05_descent_specs : Array PotentialLocalRowSpec := #[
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

theorem potential05_descent_rows_ok :
  allBelow 34 (fun r => checkLocalPotentialRow 2 1 (1/5) (11/6) 8800 (Function.Embedding.refl _) (Function.Embedding.refl _) cert_05_descent_row0 cert_05_descent_row1
    (r * 71) (potential05_descent_specs.getD r ⟨false, .origin, .origin⟩)) = true := by native_decide

theorem potential05_descent_rows_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r = 11/6) (s : ℝ) (hlam : C.lam = 1 + s * (1/5))
    (r : Fin 34) :
    0 ≤ potentialDot cert_05_descent_row0 (r.val * 71)
      (potentialAtoms (fun i => potentialValues C 2 ((Function.Embedding.refl _) i))
        (fun i => potentialBasis C 2 ((Function.Embedding.refl _) i)))
      + s * potentialDot cert_05_descent_row1 (r.val * 71)
      (potentialAtoms (fun i => potentialValues C 2 ((Function.Embedding.refl _) i))
        (fun i => potentialBasis C 2 ((Function.Embedding.refl _) i))) := by
  have hc := (allBelow_iff.mp potential05_descent_rows_ok) r.val r.isLt
  exact checkLocalPotentialRow_nonneg C 2 1 (1/5) (11/6) 8800
    (by simpa using hr) (by norm_num) (Function.Embedding.refl _) (Function.Embedding.refl _)
    cert_05_descent_row0 cert_05_descent_row1 (r.val * 71)
    (potential05_descent_specs.getD r.val ⟨false, .origin, .origin⟩) hc s (by simpa using hlam)

def potential05_terminal_specs : Array PotentialLocalRowSpec := #[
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

theorem potential05_terminal_rows_ok :
  allBelow 13 (fun r => checkLocalPotentialRow 1 1 (1/5) (11/6) 8800 (Function.Embedding.refl _) (Function.Embedding.refl _) cert_05_terminal_row0 cert_05_terminal_row1
    (r * 29) (potential05_terminal_specs.getD r ⟨false, .origin, .origin⟩)) = true := by native_decide

theorem potential05_terminal_rows_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r = 11/6) (s : ℝ) (hlam : C.lam = 1 + s * (1/5))
    (r : Fin 13) :
    0 ≤ potentialDot cert_05_terminal_row0 (r.val * 29)
      (potentialAtoms (fun i => potentialValues C 1 ((Function.Embedding.refl _) i))
        (fun i => potentialBasis C 1 ((Function.Embedding.refl _) i)))
      + s * potentialDot cert_05_terminal_row1 (r.val * 29)
      (potentialAtoms (fun i => potentialValues C 1 ((Function.Embedding.refl _) i))
        (fun i => potentialBasis C 1 ((Function.Embedding.refl _) i))) := by
  have hc := (allBelow_iff.mp potential05_terminal_rows_ok) r.val r.isLt
  exact checkLocalPotentialRow_nonneg C 1 1 (1/5) (11/6) 8800
    (by simpa using hr) (by norm_num) (Function.Embedding.refl _) (Function.Embedding.refl _)
    cert_05_terminal_row0 cert_05_terminal_row1 (r.val * 29)
    (potential05_terminal_specs.getD r.val ⟨false, .origin, .origin⟩) hc s (by simpa using hlam)

end DrsConjecture
