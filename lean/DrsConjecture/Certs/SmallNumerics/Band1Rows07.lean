import DrsConjecture.Certs.SmallNumerics.Band1Data

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

theorem small_band1_row56_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[56]!).1 (small_band1_lambdas[56]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row57_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[57]!).1 (small_band1_lambdas[57]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row58_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[58]!).1 (small_band1_lambdas[58]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row59_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[59]!).1 (small_band1_lambdas[59]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row60_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[60]!).1 (small_band1_lambdas[60]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row61_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[61]!).1 (small_band1_lambdas[61]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row62_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[62]!).1 (small_band1_lambdas[62]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row63_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[63]!).1 (small_band1_lambdas[63]!).2
      small_band1_bound small_band1_times = true := by native_decide


end DrsConjecture.SmallNumerics.Certs
