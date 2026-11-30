import DrsConjecture.SmallGrid

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

def small_prefix38_cells : List RationalInterval := [
  ((1 / 14), (11 / 152)),
  ((11 / 152), (39 / 532)),
  ((39 / 532), (79 / 1064)),
  ((79 / 1064), (10 / 133)),
  ((10 / 133), (81 / 1064)),
  ((81 / 1064), (41 / 532)),
  ((41 / 532), (83 / 1064)),
  ((83 / 1064), (3 / 38))
]

theorem small_prefix38_cover : checkClosedCover (1 / 14) (3 / 38)
    small_prefix38_cells = true := by native_decide

theorem small_prefix38_geometry : checkPrefixGeometry small_prefix38_cells = true := by native_decide

theorem small_prefix38_checked : checkTriangularPrefix (64 / 35) (208 / 99) (48 / 25)
    (99917957 / 100000000) 38 small_prefix38_cells = true := by native_decide

end DrsConjecture.SmallNumerics.Certs
