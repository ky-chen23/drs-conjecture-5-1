import DrsConjecture.SmallGrid

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

def small_prefix35_cells : List RationalInterval := [
  ((1 / 14), (81 / 1120)),
  ((81 / 1120), (41 / 560)),
  ((41 / 560), (83 / 1120)),
  ((83 / 1120), (3 / 40)),
  ((3 / 40), (17 / 224)),
  ((17 / 224), (43 / 560)),
  ((43 / 560), (87 / 1120)),
  ((87 / 1120), (11 / 140)),
  ((11 / 140), (89 / 1120)),
  ((89 / 1120), (9 / 112)),
  ((9 / 112), (13 / 160)),
  ((13 / 160), (23 / 280)),
  ((23 / 280), (93 / 1120)),
  ((93 / 1120), (47 / 560)),
  ((47 / 560), (19 / 224)),
  ((19 / 224), (3 / 35))
]

theorem small_prefix35_cover : checkClosedCover (1 / 14) (3 / 35)
    small_prefix35_cells = true := by native_decide

theorem small_prefix35_geometry : checkPrefixGeometry small_prefix35_cells = true := by native_decide

theorem small_prefix35_checked : checkTriangularPrefix (64 / 35) (208 / 99) (48 / 25)
    (99917957 / 100000000) 35 small_prefix35_cells = true := by native_decide

end DrsConjecture.SmallNumerics.Certs
