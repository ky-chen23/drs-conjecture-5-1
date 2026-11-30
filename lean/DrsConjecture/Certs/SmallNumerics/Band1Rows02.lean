import DrsConjecture.Certs.SmallNumerics.Band1Data

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

theorem small_band1_row16_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[16]!).1 (small_band1_lambdas[16]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row17_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[17]!).1 (small_band1_lambdas[17]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row18_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[18]!).1 (small_band1_lambdas[18]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row19_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[19]!).1 (small_band1_lambdas[19]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row20_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[20]!).1 (small_band1_lambdas[20]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row21_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[21]!).1 (small_band1_lambdas[21]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row22_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[22]!).1 (small_band1_lambdas[22]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row23_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[23]!).1 (small_band1_lambdas[23]!).2
      small_band1_bound small_band1_times = true := by native_decide


end DrsConjecture.SmallNumerics.Certs
