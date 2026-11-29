import DrsConjecture.Certs.SmallNumerics.Band1Data

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

theorem small_band1_row64_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[64]!).1 (small_band1_lambdas[64]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row65_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[65]!).1 (small_band1_lambdas[65]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row66_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[66]!).1 (small_band1_lambdas[66]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row67_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[67]!).1 (small_band1_lambdas[67]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row68_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[68]!).1 (small_band1_lambdas[68]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row69_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[69]!).1 (small_band1_lambdas[69]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row70_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[70]!).1 (small_band1_lambdas[70]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row71_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[71]!).1 (small_band1_lambdas[71]!).2
      small_band1_bound small_band1_times = true := by native_decide


end DrsConjecture.SmallNumerics.Certs
