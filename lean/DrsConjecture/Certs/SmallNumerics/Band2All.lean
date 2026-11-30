import DrsConjecture.Certs.SmallNumerics.Band2Rows00
import DrsConjecture.Certs.SmallNumerics.Band2Rows01
import DrsConjecture.Certs.SmallNumerics.Band2Rows02
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace DrsConjecture.SmallNumerics.Certs

theorem small_band2_length : small_band2_lambdas.length = 24 := by native_decide

theorem small_band2_all_rows (i : Fin 24) :
    checkTriangularBandRow (64/35) (208/99) (48/25)
      (small_band2_lambdas[i.val]!).1 (small_band2_lambdas[i.val]!).2
      small_band2_bound small_band2_times = true := by
  fin_cases i
  · exact small_band2_row00_checked
  · exact small_band2_row01_checked
  · exact small_band2_row02_checked
  · exact small_band2_row03_checked
  · exact small_band2_row04_checked
  · exact small_band2_row05_checked
  · exact small_band2_row06_checked
  · exact small_band2_row07_checked
  · exact small_band2_row08_checked
  · exact small_band2_row09_checked
  · exact small_band2_row10_checked
  · exact small_band2_row11_checked
  · exact small_band2_row12_checked
  · exact small_band2_row13_checked
  · exact small_band2_row14_checked
  · exact small_band2_row15_checked
  · exact small_band2_row16_checked
  · exact small_band2_row17_checked
  · exact small_band2_row18_checked
  · exact small_band2_row19_checked
  · exact small_band2_row20_checked
  · exact small_band2_row21_checked
  · exact small_band2_row22_checked
  · exact small_band2_row23_checked

theorem small_band2_all_cells (cell : RationalInterval) (hc : cell ∈ small_band2_lambdas) :
    checkTriangularBandRow (64/35) (208/99) (48/25)
      cell.1 cell.2 small_band2_bound small_band2_times = true := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hc
  have h := small_band2_all_rows ⟨i, by simpa [small_band2_length] using hi⟩
  simpa only [getElem!_pos small_band2_lambdas i hi, heq] using h

end DrsConjecture.SmallNumerics.Certs
