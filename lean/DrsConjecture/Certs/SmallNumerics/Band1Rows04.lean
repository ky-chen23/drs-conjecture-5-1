import DrsConjecture.Certs.SmallNumerics.Band1Data

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

theorem small_band1_row32_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[32]!).1 (small_band1_lambdas[32]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row33_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[33]!).1 (small_band1_lambdas[33]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row34_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[34]!).1 (small_band1_lambdas[34]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row35_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[35]!).1 (small_band1_lambdas[35]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row36_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[36]!).1 (small_band1_lambdas[36]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row37_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[37]!).1 (small_band1_lambdas[37]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row38_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[38]!).1 (small_band1_lambdas[38]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row39_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[39]!).1 (small_band1_lambdas[39]!).2
      small_band1_bound small_band1_times = true := by native_decide


end DrsConjecture.SmallNumerics.Certs
