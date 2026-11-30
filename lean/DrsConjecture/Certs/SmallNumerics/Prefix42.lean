import DrsConjecture.SmallGrid

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

def small_prefix42_cells : List RationalInterval := [
  ((1 / 14), (1 / 14))
]

theorem small_prefix42_cover : checkClosedCover (1 / 14) (1 / 14)
    small_prefix42_cells = true := by native_decide

theorem small_prefix42_geometry : checkPrefixGeometry small_prefix42_cells = true := by native_decide

theorem small_prefix42_checked : checkTriangularPrefix (64 / 35) (208 / 99) (48 / 25)
    (99917957 / 100000000) 42 small_prefix42_cells = true := by native_decide

end DrsConjecture.SmallNumerics.Certs
