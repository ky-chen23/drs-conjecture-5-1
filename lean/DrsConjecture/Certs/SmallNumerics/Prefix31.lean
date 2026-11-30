import DrsConjecture.SmallGrid

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

def small_prefix31_cells : List RationalInterval := [
  ((1 / 14), (1003 / 13888)),
  ((1003 / 13888), (507 / 6944)),
  ((507 / 6944), (1025 / 13888)),
  ((1025 / 13888), (37 / 496)),
  ((37 / 496), (1047 / 13888)),
  ((1047 / 13888), (529 / 6944)),
  ((529 / 6944), (1069 / 13888)),
  ((1069 / 13888), (135 / 1736)),
  ((135 / 1736), (1091 / 13888)),
  ((1091 / 13888), (551 / 6944)),
  ((551 / 6944), (159 / 1984)),
  ((159 / 1984), (281 / 3472)),
  ((281 / 3472), (1135 / 13888)),
  ((1135 / 13888), (573 / 6944)),
  ((573 / 6944), (1157 / 13888)),
  ((1157 / 13888), (73 / 868)),
  ((73 / 868), (1179 / 13888)),
  ((1179 / 13888), (85 / 992)),
  ((85 / 992), (1201 / 13888)),
  ((1201 / 13888), (303 / 3472)),
  ((303 / 3472), (1223 / 13888)),
  ((1223 / 13888), (617 / 6944)),
  ((617 / 6944), (1245 / 13888)),
  ((1245 / 13888), (157 / 1736)),
  ((157 / 1736), (181 / 1984)),
  ((181 / 1984), (639 / 6944)),
  ((639 / 6944), (1289 / 13888)),
  ((1289 / 13888), (325 / 3472)),
  ((325 / 3472), (1311 / 13888)),
  ((1311 / 13888), (661 / 6944)),
  ((661 / 6944), (43 / 448)),
  ((43 / 448), (3 / 31))
]

theorem small_prefix31_cover : checkClosedCover (1 / 14) (3 / 31)
    small_prefix31_cells = true := by native_decide

theorem small_prefix31_geometry : checkPrefixGeometry small_prefix31_cells = true := by native_decide

theorem small_prefix31_checked : checkTriangularPrefix (64 / 35) (208 / 99) (48 / 25)
    (99917957 / 100000000) 31 small_prefix31_cells = true := by native_decide

end DrsConjecture.SmallNumerics.Certs
