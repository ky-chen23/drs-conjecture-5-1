import DrsConjecture.Certs.SmallNumerics.Prefix01
import DrsConjecture.Certs.SmallNumerics.Prefix02
import DrsConjecture.Certs.SmallNumerics.Prefix03
import DrsConjecture.Certs.SmallNumerics.Prefix04
import DrsConjecture.Certs.SmallNumerics.Prefix05
import DrsConjecture.Certs.SmallNumerics.Prefix06
import DrsConjecture.Certs.SmallNumerics.Prefix07
import DrsConjecture.Certs.SmallNumerics.Prefix08
import DrsConjecture.Certs.SmallNumerics.Prefix09
import DrsConjecture.Certs.SmallNumerics.Prefix10
import DrsConjecture.Certs.SmallNumerics.Prefix11
import DrsConjecture.Certs.SmallNumerics.Prefix12
import DrsConjecture.Certs.SmallNumerics.Prefix13
import DrsConjecture.Certs.SmallNumerics.Prefix14
import DrsConjecture.Certs.SmallNumerics.Prefix15
import DrsConjecture.Certs.SmallNumerics.Prefix16
import DrsConjecture.Certs.SmallNumerics.Prefix17
import DrsConjecture.Certs.SmallNumerics.Prefix18
import DrsConjecture.Certs.SmallNumerics.Prefix19
import DrsConjecture.Certs.SmallNumerics.Prefix20
import DrsConjecture.Certs.SmallNumerics.Prefix21
import DrsConjecture.Certs.SmallNumerics.Prefix22
import DrsConjecture.Certs.SmallNumerics.Prefix23
import DrsConjecture.Certs.SmallNumerics.Prefix24
import DrsConjecture.Certs.SmallNumerics.Prefix25
import DrsConjecture.Certs.SmallNumerics.Prefix26
import DrsConjecture.Certs.SmallNumerics.Prefix27
import DrsConjecture.Certs.SmallNumerics.Prefix28
import DrsConjecture.Certs.SmallNumerics.Prefix29
import DrsConjecture.Certs.SmallNumerics.Prefix30
import DrsConjecture.Certs.SmallNumerics.Prefix31
import DrsConjecture.Certs.SmallNumerics.Prefix32
import DrsConjecture.Certs.SmallNumerics.Prefix33
import DrsConjecture.Certs.SmallNumerics.Prefix34
import DrsConjecture.Certs.SmallNumerics.Prefix35
import DrsConjecture.Certs.SmallNumerics.Prefix36
import DrsConjecture.Certs.SmallNumerics.Prefix37
import DrsConjecture.Certs.SmallNumerics.Prefix38
import DrsConjecture.Certs.SmallNumerics.Prefix39
import DrsConjecture.Certs.SmallNumerics.Prefix40
import DrsConjecture.Certs.SmallNumerics.Prefix41
import DrsConjecture.Certs.SmallNumerics.Prefix42
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace DrsConjecture.SmallNumerics.Certs

def small_prefix_cells : ℕ → List RationalInterval
  | 1 => small_prefix01_cells
  | 2 => small_prefix02_cells
  | 3 => small_prefix03_cells
  | 4 => small_prefix04_cells
  | 5 => small_prefix05_cells
  | 6 => small_prefix06_cells
  | 7 => small_prefix07_cells
  | 8 => small_prefix08_cells
  | 9 => small_prefix09_cells
  | 10 => small_prefix10_cells
  | 11 => small_prefix11_cells
  | 12 => small_prefix12_cells
  | 13 => small_prefix13_cells
  | 14 => small_prefix14_cells
  | 15 => small_prefix15_cells
  | 16 => small_prefix16_cells
  | 17 => small_prefix17_cells
  | 18 => small_prefix18_cells
  | 19 => small_prefix19_cells
  | 20 => small_prefix20_cells
  | 21 => small_prefix21_cells
  | 22 => small_prefix22_cells
  | 23 => small_prefix23_cells
  | 24 => small_prefix24_cells
  | 25 => small_prefix25_cells
  | 26 => small_prefix26_cells
  | 27 => small_prefix27_cells
  | 28 => small_prefix28_cells
  | 29 => small_prefix29_cells
  | 30 => small_prefix30_cells
  | 31 => small_prefix31_cells
  | 32 => small_prefix32_cells
  | 33 => small_prefix33_cells
  | 34 => small_prefix34_cells
  | 35 => small_prefix35_cells
  | 36 => small_prefix36_cells
  | 37 => small_prefix37_cells
  | 38 => small_prefix38_cells
  | 39 => small_prefix39_cells
  | 40 => small_prefix40_cells
  | 41 => small_prefix41_cells
  | 42 => small_prefix42_cells
  | _ => []

def small_prefix_upper : ℕ → ℚ
  | 1 => (1 / 3)
  | 2 => (1 / 3)
  | 3 => (1 / 3)
  | 4 => (1 / 3)
  | 5 => (1 / 3)
  | 6 => (1 / 3)
  | 7 => (1 / 3)
  | 8 => (1 / 3)
  | 9 => (1 / 3)
  | 10 => (3 / 10)
  | 11 => (3 / 11)
  | 12 => (1 / 4)
  | 13 => (3 / 13)
  | 14 => (3 / 14)
  | 15 => (1 / 5)
  | 16 => (3 / 16)
  | 17 => (3 / 17)
  | 18 => (1 / 6)
  | 19 => (3 / 19)
  | 20 => (3 / 20)
  | 21 => (1 / 7)
  | 22 => (3 / 22)
  | 23 => (3 / 23)
  | 24 => (1 / 8)
  | 25 => (3 / 25)
  | 26 => (3 / 26)
  | 27 => (1 / 9)
  | 28 => (3 / 28)
  | 29 => (3 / 29)
  | 30 => (1 / 10)
  | 31 => (3 / 31)
  | 32 => (3 / 32)
  | 33 => (1 / 11)
  | 34 => (3 / 34)
  | 35 => (3 / 35)
  | 36 => (1 / 12)
  | 37 => (3 / 37)
  | 38 => (3 / 38)
  | 39 => (1 / 13)
  | 40 => (3 / 40)
  | 41 => (3 / 41)
  | 42 => (1 / 14)
  | _ => 0

theorem small_prefix_upper_eq (k : Fin 42) :
    small_prefix_upper (k.val+1) = min (1/3) (3/((k.val+1 : ℕ) : ℚ)) := by
  fin_cases k <;> norm_num [small_prefix_upper]

theorem small_prefix_all_checked (k : Fin 42) :
    checkTriangularPrefix (64/35) (208/99) (48/25) (99917957/100000000)
      (k.val+1) (small_prefix_cells (k.val+1)) = true := by
  fin_cases k
  · exact small_prefix01_checked
  · exact small_prefix02_checked
  · exact small_prefix03_checked
  · exact small_prefix04_checked
  · exact small_prefix05_checked
  · exact small_prefix06_checked
  · exact small_prefix07_checked
  · exact small_prefix08_checked
  · exact small_prefix09_checked
  · exact small_prefix10_checked
  · exact small_prefix11_checked
  · exact small_prefix12_checked
  · exact small_prefix13_checked
  · exact small_prefix14_checked
  · exact small_prefix15_checked
  · exact small_prefix16_checked
  · exact small_prefix17_checked
  · exact small_prefix18_checked
  · exact small_prefix19_checked
  · exact small_prefix20_checked
  · exact small_prefix21_checked
  · exact small_prefix22_checked
  · exact small_prefix23_checked
  · exact small_prefix24_checked
  · exact small_prefix25_checked
  · exact small_prefix26_checked
  · exact small_prefix27_checked
  · exact small_prefix28_checked
  · exact small_prefix29_checked
  · exact small_prefix30_checked
  · exact small_prefix31_checked
  · exact small_prefix32_checked
  · exact small_prefix33_checked
  · exact small_prefix34_checked
  · exact small_prefix35_checked
  · exact small_prefix36_checked
  · exact small_prefix37_checked
  · exact small_prefix38_checked
  · exact small_prefix39_checked
  · exact small_prefix40_checked
  · exact small_prefix41_checked
  · exact small_prefix42_checked

theorem small_prefix_all_cover (k : Fin 42) :
    checkClosedCover (1/14) (small_prefix_upper (k.val+1))
      (small_prefix_cells (k.val+1)) = true := by
  fin_cases k
  · exact small_prefix01_cover
  · exact small_prefix02_cover
  · exact small_prefix03_cover
  · exact small_prefix04_cover
  · exact small_prefix05_cover
  · exact small_prefix06_cover
  · exact small_prefix07_cover
  · exact small_prefix08_cover
  · exact small_prefix09_cover
  · exact small_prefix10_cover
  · exact small_prefix11_cover
  · exact small_prefix12_cover
  · exact small_prefix13_cover
  · exact small_prefix14_cover
  · exact small_prefix15_cover
  · exact small_prefix16_cover
  · exact small_prefix17_cover
  · exact small_prefix18_cover
  · exact small_prefix19_cover
  · exact small_prefix20_cover
  · exact small_prefix21_cover
  · exact small_prefix22_cover
  · exact small_prefix23_cover
  · exact small_prefix24_cover
  · exact small_prefix25_cover
  · exact small_prefix26_cover
  · exact small_prefix27_cover
  · exact small_prefix28_cover
  · exact small_prefix29_cover
  · exact small_prefix30_cover
  · exact small_prefix31_cover
  · exact small_prefix32_cover
  · exact small_prefix33_cover
  · exact small_prefix34_cover
  · exact small_prefix35_cover
  · exact small_prefix36_cover
  · exact small_prefix37_cover
  · exact small_prefix38_cover
  · exact small_prefix39_cover
  · exact small_prefix40_cover
  · exact small_prefix41_cover
  · exact small_prefix42_cover

theorem small_prefix_all_geometry (k : Fin 42) :
    checkPrefixGeometry (small_prefix_cells (k.val+1)) = true := by
  fin_cases k
  · exact small_prefix01_geometry
  · exact small_prefix02_geometry
  · exact small_prefix03_geometry
  · exact small_prefix04_geometry
  · exact small_prefix05_geometry
  · exact small_prefix06_geometry
  · exact small_prefix07_geometry
  · exact small_prefix08_geometry
  · exact small_prefix09_geometry
  · exact small_prefix10_geometry
  · exact small_prefix11_geometry
  · exact small_prefix12_geometry
  · exact small_prefix13_geometry
  · exact small_prefix14_geometry
  · exact small_prefix15_geometry
  · exact small_prefix16_geometry
  · exact small_prefix17_geometry
  · exact small_prefix18_geometry
  · exact small_prefix19_geometry
  · exact small_prefix20_geometry
  · exact small_prefix21_geometry
  · exact small_prefix22_geometry
  · exact small_prefix23_geometry
  · exact small_prefix24_geometry
  · exact small_prefix25_geometry
  · exact small_prefix26_geometry
  · exact small_prefix27_geometry
  · exact small_prefix28_geometry
  · exact small_prefix29_geometry
  · exact small_prefix30_geometry
  · exact small_prefix31_geometry
  · exact small_prefix32_geometry
  · exact small_prefix33_geometry
  · exact small_prefix34_geometry
  · exact small_prefix35_geometry
  · exact small_prefix36_geometry
  · exact small_prefix37_geometry
  · exact small_prefix38_geometry
  · exact small_prefix39_geometry
  · exact small_prefix40_geometry
  · exact small_prefix41_geometry
  · exact small_prefix42_geometry

end DrsConjecture.SmallNumerics.Certs
