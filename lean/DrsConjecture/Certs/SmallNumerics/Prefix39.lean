import DrsConjecture.SmallGrid

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

def small_prefix39_cells : List RationalInterval := [
  ((1 / 14), (15 / 208)),
  ((15 / 208), (53 / 728)),
  ((53 / 728), (107 / 1456)),
  ((107 / 1456), (27 / 364)),
  ((27 / 364), (109 / 1456)),
  ((109 / 1456), (55 / 728)),
  ((55 / 728), (111 / 1456)),
  ((111 / 1456), (1 / 13))
]

theorem small_prefix39_cover : checkClosedCover (1 / 14) (1 / 13)
    small_prefix39_cells = true := by native_decide

theorem small_prefix39_geometry : checkPrefixGeometry small_prefix39_cells = true := by native_decide

theorem small_prefix39_checked : checkTriangularPrefix (64 / 35) (208 / 99) (48 / 25)
    (99917957 / 100000000) 39 small_prefix39_cells = true := by native_decide

end DrsConjecture.SmallNumerics.Certs
