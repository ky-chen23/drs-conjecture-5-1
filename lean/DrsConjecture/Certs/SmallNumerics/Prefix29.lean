import DrsConjecture.SmallGrid

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

def small_prefix29_cells : List RationalInterval := [
  ((1 / 14), (941 / 12992)),
  ((941 / 12992), (477 / 6496)),
  ((477 / 6496), (967 / 12992)),
  ((967 / 12992), (35 / 464)),
  ((35 / 464), (993 / 12992)),
  ((993 / 12992), (503 / 6496)),
  ((503 / 6496), (1019 / 12992)),
  ((1019 / 12992), (129 / 1624)),
  ((129 / 1624), (1045 / 12992)),
  ((1045 / 12992), (529 / 6496)),
  ((529 / 6496), (153 / 1856)),
  ((153 / 1856), (271 / 3248)),
  ((271 / 3248), (1097 / 12992)),
  ((1097 / 12992), (555 / 6496)),
  ((555 / 6496), (1123 / 12992)),
  ((1123 / 12992), (71 / 812)),
  ((71 / 812), (1149 / 12992)),
  ((1149 / 12992), (83 / 928)),
  ((83 / 928), (1175 / 12992)),
  ((1175 / 12992), (297 / 3248)),
  ((297 / 3248), (1201 / 12992)),
  ((1201 / 12992), (607 / 6496)),
  ((607 / 6496), (1227 / 12992)),
  ((1227 / 12992), (155 / 1624)),
  ((155 / 1624), (179 / 1856)),
  ((179 / 1856), (633 / 6496)),
  ((633 / 6496), (1279 / 12992)),
  ((1279 / 12992), (323 / 3248)),
  ((323 / 3248), (45 / 448)),
  ((45 / 448), (659 / 6496)),
  ((659 / 6496), (1331 / 12992)),
  ((1331 / 12992), (3 / 29))
]

theorem small_prefix29_cover : checkClosedCover (1 / 14) (3 / 29)
    small_prefix29_cells = true := by native_decide

theorem small_prefix29_geometry : checkPrefixGeometry small_prefix29_cells = true := by native_decide

theorem small_prefix29_checked : checkTriangularPrefix (64 / 35) (208 / 99) (48 / 25)
    (99917957 / 100000000) 29 small_prefix29_cells = true := by native_decide

end DrsConjecture.SmallNumerics.Certs
