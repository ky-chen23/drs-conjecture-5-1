import DrsConjecture.Certs.SmallNumerics.Band1Rows00
import DrsConjecture.Certs.SmallNumerics.Band1Rows01
import DrsConjecture.Certs.SmallNumerics.Band1Rows02
import DrsConjecture.Certs.SmallNumerics.Band1Rows03
import DrsConjecture.Certs.SmallNumerics.Band1Rows04
import DrsConjecture.Certs.SmallNumerics.Band1Rows05
import DrsConjecture.Certs.SmallNumerics.Band1Rows06
import DrsConjecture.Certs.SmallNumerics.Band1Rows07
import DrsConjecture.Certs.SmallNumerics.Band1Rows08
import DrsConjecture.Certs.SmallNumerics.Band1Rows09
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace DrsConjecture.SmallNumerics.Certs

theorem small_band1_length : small_band1_lambdas.length = 76 := by native_decide

theorem small_band1_all_rows (i : Fin 76) :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[i.val]!).1 (small_band1_lambdas[i.val]!).2
      small_band1_bound small_band1_times = true := by
  fin_cases i
  · exact small_band1_row00_checked
  · exact small_band1_row01_checked
  · exact small_band1_row02_checked
  · exact small_band1_row03_checked
  · exact small_band1_row04_checked
  · exact small_band1_row05_checked
  · exact small_band1_row06_checked
  · exact small_band1_row07_checked
  · exact small_band1_row08_checked
  · exact small_band1_row09_checked
  · exact small_band1_row10_checked
  · exact small_band1_row11_checked
  · exact small_band1_row12_checked
  · exact small_band1_row13_checked
  · exact small_band1_row14_checked
  · exact small_band1_row15_checked
  · exact small_band1_row16_checked
  · exact small_band1_row17_checked
  · exact small_band1_row18_checked
  · exact small_band1_row19_checked
  · exact small_band1_row20_checked
  · exact small_band1_row21_checked
  · exact small_band1_row22_checked
  · exact small_band1_row23_checked
  · exact small_band1_row24_checked
  · exact small_band1_row25_checked
  · exact small_band1_row26_checked
  · exact small_band1_row27_checked
  · exact small_band1_row28_checked
  · exact small_band1_row29_checked
  · exact small_band1_row30_checked
  · exact small_band1_row31_checked
  · exact small_band1_row32_checked
  · exact small_band1_row33_checked
  · exact small_band1_row34_checked
  · exact small_band1_row35_checked
  · exact small_band1_row36_checked
  · exact small_band1_row37_checked
  · exact small_band1_row38_checked
  · exact small_band1_row39_checked
  · exact small_band1_row40_checked
  · exact small_band1_row41_checked
  · exact small_band1_row42_checked
  · exact small_band1_row43_checked
  · exact small_band1_row44_checked
  · exact small_band1_row45_checked
  · exact small_band1_row46_checked
  · exact small_band1_row47_checked
  · exact small_band1_row48_checked
  · exact small_band1_row49_checked
  · exact small_band1_row50_checked
  · exact small_band1_row51_checked
  · exact small_band1_row52_checked
  · exact small_band1_row53_checked
  · exact small_band1_row54_checked
  · exact small_band1_row55_checked
  · exact small_band1_row56_checked
  · exact small_band1_row57_checked
  · exact small_band1_row58_checked
  · exact small_band1_row59_checked
  · exact small_band1_row60_checked
  · exact small_band1_row61_checked
  · exact small_band1_row62_checked
  · exact small_band1_row63_checked
  · exact small_band1_row64_checked
  · exact small_band1_row65_checked
  · exact small_band1_row66_checked
  · exact small_band1_row67_checked
  · exact small_band1_row68_checked
  · exact small_band1_row69_checked
  · exact small_band1_row70_checked
  · exact small_band1_row71_checked
  · exact small_band1_row72_checked
  · exact small_band1_row73_checked
  · exact small_band1_row74_checked
  · exact small_band1_row75_checked

theorem small_band1_all_cells (cell : RationalInterval) (hc : cell ∈ small_band1_lambdas) :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      cell.1 cell.2 small_band1_bound small_band1_times = true := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hc
  have h := small_band1_all_rows ⟨i, by simpa [small_band1_length] using hi⟩
  simpa only [getElem!_pos small_band1_lambdas i hi, heq] using h

end DrsConjecture.SmallNumerics.Certs
