import DrsConjecture.Certs.SmallNumerics.Band1Data

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

theorem small_band1_row48_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[48]!).1 (small_band1_lambdas[48]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row49_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[49]!).1 (small_band1_lambdas[49]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row50_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[50]!).1 (small_band1_lambdas[50]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row51_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[51]!).1 (small_band1_lambdas[51]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row52_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[52]!).1 (small_band1_lambdas[52]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row53_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[53]!).1 (small_band1_lambdas[53]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row54_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[54]!).1 (small_band1_lambdas[54]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row55_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[55]!).1 (small_band1_lambdas[55]!).2
      small_band1_bound small_band1_times = true := by native_decide


end DrsConjecture.SmallNumerics.Certs
