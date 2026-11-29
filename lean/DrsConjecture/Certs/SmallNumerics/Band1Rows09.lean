import DrsConjecture.Certs.SmallNumerics.Band1Data

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

theorem small_band1_row72_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[72]!).1 (small_band1_lambdas[72]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row73_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[73]!).1 (small_band1_lambdas[73]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row74_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[74]!).1 (small_band1_lambdas[74]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row75_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[75]!).1 (small_band1_lambdas[75]!).2
      small_band1_bound small_band1_times = true := by native_decide


end DrsConjecture.SmallNumerics.Certs
