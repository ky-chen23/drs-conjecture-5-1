import DrsConjecture.SmallGrid

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

def small_prefix41_cells : List RationalInterval := [
  ((1 / 14), (83 / 1148)),
  ((83 / 1148), (3 / 41))
]

theorem small_prefix41_cover : checkClosedCover (1 / 14) (3 / 41)
    small_prefix41_cells = true := by native_decide

theorem small_prefix41_geometry : checkPrefixGeometry small_prefix41_cells = true := by native_decide

theorem small_prefix41_checked : checkTriangularPrefix (64 / 35) (208 / 99) (48 / 25)
    (99917957 / 100000000) 41 small_prefix41_cells = true := by native_decide

end DrsConjecture.SmallNumerics.Certs
