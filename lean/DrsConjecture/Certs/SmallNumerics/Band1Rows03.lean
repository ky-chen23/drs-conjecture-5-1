import DrsConjecture.Certs.SmallNumerics.Band1Data

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

theorem small_band1_row24_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[24]!).1 (small_band1_lambdas[24]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row25_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[25]!).1 (small_band1_lambdas[25]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row26_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[26]!).1 (small_band1_lambdas[26]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row27_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[27]!).1 (small_band1_lambdas[27]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row28_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[28]!).1 (small_band1_lambdas[28]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row29_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[29]!).1 (small_band1_lambdas[29]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row30_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[30]!).1 (small_band1_lambdas[30]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row31_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[31]!).1 (small_band1_lambdas[31]!).2
      small_band1_bound small_band1_times = true := by native_decide


end DrsConjecture.SmallNumerics.Certs
