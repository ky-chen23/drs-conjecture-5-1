import DrsConjecture.Certs.SmallNumerics.Band1Data

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

theorem small_band1_row08_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[8]!).1 (small_band1_lambdas[8]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row09_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[9]!).1 (small_band1_lambdas[9]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row10_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[10]!).1 (small_band1_lambdas[10]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row11_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[11]!).1 (small_band1_lambdas[11]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row12_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[12]!).1 (small_band1_lambdas[12]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row13_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[13]!).1 (small_band1_lambdas[13]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row14_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[14]!).1 (small_band1_lambdas[14]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row15_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[15]!).1 (small_band1_lambdas[15]!).2
      small_band1_bound small_band1_times = true := by native_decide


end DrsConjecture.SmallNumerics.Certs
