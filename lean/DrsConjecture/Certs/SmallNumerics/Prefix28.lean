import DrsConjecture.SmallGrid

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

def small_prefix28_cells : List RationalInterval := [
  ((1 / 14), (65 / 896)),
  ((65 / 896), (33 / 448)),
  ((33 / 448), (67 / 896)),
  ((67 / 896), (17 / 224)),
  ((17 / 224), (69 / 896)),
  ((69 / 896), (5 / 64)),
  ((5 / 64), (71 / 896)),
  ((71 / 896), (9 / 112)),
  ((9 / 112), (73 / 896)),
  ((73 / 896), (37 / 448)),
  ((37 / 448), (75 / 896)),
  ((75 / 896), (19 / 224)),
  ((19 / 224), (11 / 128)),
  ((11 / 128), (39 / 448)),
  ((39 / 448), (79 / 896)),
  ((79 / 896), (5 / 56)),
  ((5 / 56), (81 / 896)),
  ((81 / 896), (41 / 448)),
  ((41 / 448), (83 / 896)),
  ((83 / 896), (3 / 32)),
  ((3 / 32), (85 / 896)),
  ((85 / 896), (43 / 448)),
  ((43 / 448), (87 / 896)),
  ((87 / 896), (11 / 112)),
  ((11 / 112), (89 / 896)),
  ((89 / 896), (45 / 448)),
  ((45 / 448), (13 / 128)),
  ((13 / 128), (23 / 224)),
  ((23 / 224), (93 / 896)),
  ((93 / 896), (47 / 448)),
  ((47 / 448), (95 / 896)),
  ((95 / 896), (3 / 28))
]

theorem small_prefix28_cover : checkClosedCover (1 / 14) (3 / 28)
    small_prefix28_cells = true := by native_decide

theorem small_prefix28_geometry : checkPrefixGeometry small_prefix28_cells = true := by native_decide

theorem small_prefix28_checked : checkTriangularPrefix (64 / 35) (208 / 99) (48 / 25)
    (99917957 / 100000000) 28 small_prefix28_cells = true := by native_decide

end DrsConjecture.SmallNumerics.Certs
