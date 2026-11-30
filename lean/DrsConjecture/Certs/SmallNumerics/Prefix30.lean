import DrsConjecture.SmallGrid

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

def small_prefix30_cells : List RationalInterval := [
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
  ((19 / 224), (3 / 35)),
  ((3 / 35), (97 / 1120)),
  ((97 / 1120), (7 / 80)),
  ((7 / 80), (99 / 1120)),
  ((99 / 1120), (5 / 56)),
  ((5 / 56), (101 / 1120)),
  ((101 / 1120), (51 / 560)),
  ((51 / 560), (103 / 1120)),
  ((103 / 1120), (13 / 140)),
  ((13 / 140), (3 / 32)),
  ((3 / 32), (53 / 560)),
  ((53 / 560), (107 / 1120)),
  ((107 / 1120), (27 / 280)),
  ((27 / 280), (109 / 1120)),
  ((109 / 1120), (11 / 112)),
  ((11 / 112), (111 / 1120)),
  ((111 / 1120), (1 / 10))
]

theorem small_prefix30_cover : checkClosedCover (1 / 14) (1 / 10)
    small_prefix30_cells = true := by native_decide

theorem small_prefix30_geometry : checkPrefixGeometry small_prefix30_cells = true := by native_decide

theorem small_prefix30_checked : checkTriangularPrefix (64 / 35) (208 / 99) (48 / 25)
    (99917957 / 100000000) 30 small_prefix30_cells = true := by native_decide

end DrsConjecture.SmallNumerics.Certs
