import DrsConjecture.SmallGrid

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

def small_prefix40_cells : List RationalInterval := [
  ((1 / 14), (81 / 1120)),
  ((81 / 1120), (41 / 560)),
  ((41 / 560), (83 / 1120)),
  ((83 / 1120), (3 / 40))
]

theorem small_prefix40_cover : checkClosedCover (1 / 14) (3 / 40)
    small_prefix40_cells = true := by native_decide

theorem small_prefix40_geometry : checkPrefixGeometry small_prefix40_cells = true := by native_decide

theorem small_prefix40_checked : checkTriangularPrefix (64 / 35) (208 / 99) (48 / 25)
    (99917957 / 100000000) 40 small_prefix40_cells = true := by native_decide

end DrsConjecture.SmallNumerics.Certs
