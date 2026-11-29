import DrsConjecture.SmallGrid

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

def small_prefix37_cells : List RationalInterval := [
  ((1 / 14), (597 / 8288)),
  ((597 / 8288), (43 / 592)),
  ((43 / 592), (607 / 8288)),
  ((607 / 8288), (153 / 2072)),
  ((153 / 2072), (617 / 8288)),
  ((617 / 8288), (311 / 4144)),
  ((311 / 4144), (627 / 8288)),
  ((627 / 8288), (79 / 1036)),
  ((79 / 1036), (91 / 1184)),
  ((91 / 1184), (321 / 4144)),
  ((321 / 4144), (163 / 2072)),
  ((163 / 2072), (331 / 4144)),
  ((331 / 4144), (3 / 37))
]

theorem small_prefix37_cover : checkClosedCover (1 / 14) (3 / 37)
    small_prefix37_cells = true := by native_decide

theorem small_prefix37_geometry : checkPrefixGeometry small_prefix37_cells = true := by native_decide

theorem small_prefix37_checked : checkTriangularPrefix (64 / 35) (208 / 99) (48 / 25)
    (99917957 / 100000000) 37 small_prefix37_cells = true := by native_decide

end DrsConjecture.SmallNumerics.Certs
