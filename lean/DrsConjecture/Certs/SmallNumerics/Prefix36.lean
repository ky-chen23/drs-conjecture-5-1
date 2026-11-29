import DrsConjecture.SmallGrid

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

def small_prefix36_cells : List RationalInterval := [
  ((1 / 14), (97 / 1344)),
  ((97 / 1344), (7 / 96)),
  ((7 / 96), (33 / 448)),
  ((33 / 448), (25 / 336)),
  ((25 / 336), (101 / 1344)),
  ((101 / 1344), (17 / 224)),
  ((17 / 224), (103 / 1344)),
  ((103 / 1344), (13 / 168)),
  ((13 / 168), (5 / 64)),
  ((5 / 64), (53 / 672)),
  ((53 / 672), (107 / 1344)),
  ((107 / 1344), (9 / 112)),
  ((9 / 112), (109 / 1344)),
  ((109 / 1344), (55 / 672)),
  ((55 / 672), (37 / 448)),
  ((37 / 448), (1 / 12))
]

theorem small_prefix36_cover : checkClosedCover (1 / 14) (1 / 12)
    small_prefix36_cells = true := by native_decide

theorem small_prefix36_geometry : checkPrefixGeometry small_prefix36_cells = true := by native_decide

theorem small_prefix36_checked : checkTriangularPrefix (64 / 35) (208 / 99) (48 / 25)
    (99917957 / 100000000) 36 small_prefix36_cells = true := by native_decide

end DrsConjecture.SmallNumerics.Certs
