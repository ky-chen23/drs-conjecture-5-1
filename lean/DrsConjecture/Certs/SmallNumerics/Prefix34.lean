import DrsConjecture.SmallGrid

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

def small_prefix34_cells : List RationalInterval := [
  ((1 / 14), (69 / 952)),
  ((69 / 952), (5 / 68)),
  ((5 / 68), (71 / 952)),
  ((71 / 952), (9 / 119)),
  ((9 / 119), (73 / 952)),
  ((73 / 952), (37 / 476)),
  ((37 / 476), (75 / 952)),
  ((75 / 952), (19 / 238)),
  ((19 / 238), (11 / 136)),
  ((11 / 136), (39 / 476)),
  ((39 / 476), (79 / 952)),
  ((79 / 952), (10 / 119)),
  ((10 / 119), (81 / 952)),
  ((81 / 952), (41 / 476)),
  ((41 / 476), (83 / 952)),
  ((83 / 952), (3 / 34))
]

theorem small_prefix34_cover : checkClosedCover (1 / 14) (3 / 34)
    small_prefix34_cells = true := by native_decide

theorem small_prefix34_geometry : checkPrefixGeometry small_prefix34_cells = true := by native_decide

theorem small_prefix34_checked : checkTriangularPrefix (64 / 35) (208 / 99) (48 / 25)
    (99917957 / 100000000) 34 small_prefix34_cells = true := by native_decide

end DrsConjecture.SmallNumerics.Certs
