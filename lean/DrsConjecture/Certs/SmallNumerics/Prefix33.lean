import DrsConjecture.SmallGrid

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

def small_prefix33_cells : List RationalInterval := [
  ((1 / 14), (355 / 4928)),
  ((355 / 4928), (179 / 2464)),
  ((179 / 2464), (361 / 4928)),
  ((361 / 4928), (13 / 176)),
  ((13 / 176), (367 / 4928)),
  ((367 / 4928), (185 / 2464)),
  ((185 / 2464), (373 / 4928)),
  ((373 / 4928), (47 / 616)),
  ((47 / 616), (379 / 4928)),
  ((379 / 4928), (191 / 2464)),
  ((191 / 2464), (5 / 64)),
  ((5 / 64), (97 / 1232)),
  ((97 / 1232), (197 / 2464)),
  ((197 / 2464), (25 / 308)),
  ((25 / 308), (29 / 352)),
  ((29 / 352), (103 / 1232)),
  ((103 / 1232), (19 / 224)),
  ((19 / 224), (53 / 616)),
  ((53 / 616), (215 / 2464)),
  ((215 / 2464), (109 / 1232)),
  ((109 / 1232), (221 / 2464)),
  ((221 / 2464), (1 / 11))
]

theorem small_prefix33_cover : checkClosedCover (1 / 14) (1 / 11)
    small_prefix33_cells = true := by native_decide

theorem small_prefix33_geometry : checkPrefixGeometry small_prefix33_cells = true := by native_decide

theorem small_prefix33_checked : checkTriangularPrefix (64 / 35) (208 / 99) (48 / 25)
    (99917957 / 100000000) 33 small_prefix33_cells = true := by native_decide

end DrsConjecture.SmallNumerics.Certs
