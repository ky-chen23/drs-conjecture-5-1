import DrsConjecture.SmallGrid

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

def small_prefix32_cells : List RationalInterval := [
  ((1 / 14), (517 / 7168)),
  ((517 / 7168), (261 / 3584)),
  ((261 / 3584), (527 / 7168)),
  ((527 / 7168), (19 / 256)),
  ((19 / 256), (537 / 7168)),
  ((537 / 7168), (271 / 3584)),
  ((271 / 3584), (547 / 7168)),
  ((547 / 7168), (69 / 896)),
  ((69 / 896), (557 / 7168)),
  ((557 / 7168), (281 / 3584)),
  ((281 / 3584), (81 / 1024)),
  ((81 / 1024), (143 / 1792)),
  ((143 / 1792), (577 / 7168)),
  ((577 / 7168), (291 / 3584)),
  ((291 / 3584), (587 / 7168)),
  ((587 / 7168), (37 / 448)),
  ((37 / 448), (597 / 7168)),
  ((597 / 7168), (43 / 512)),
  ((43 / 512), (607 / 7168)),
  ((607 / 7168), (153 / 1792)),
  ((153 / 1792), (617 / 7168)),
  ((617 / 7168), (311 / 3584)),
  ((311 / 3584), (627 / 7168)),
  ((627 / 7168), (79 / 896)),
  ((79 / 896), (91 / 1024)),
  ((91 / 1024), (321 / 3584)),
  ((321 / 3584), (163 / 1792)),
  ((163 / 1792), (331 / 3584)),
  ((331 / 3584), (3 / 32))
]

theorem small_prefix32_cover : checkClosedCover (1 / 14) (3 / 32)
    small_prefix32_cells = true := by native_decide

theorem small_prefix32_geometry : checkPrefixGeometry small_prefix32_cells = true := by native_decide

theorem small_prefix32_checked : checkTriangularPrefix (64 / 35) (208 / 99) (48 / 25)
    (99917957 / 100000000) 32 small_prefix32_cells = true := by native_decide

end DrsConjecture.SmallNumerics.Certs
