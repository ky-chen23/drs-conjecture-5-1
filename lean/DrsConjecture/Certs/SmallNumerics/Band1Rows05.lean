import DrsConjecture.Certs.SmallNumerics.Band1Data

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

theorem small_band1_row40_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[40]!).1 (small_band1_lambdas[40]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row41_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[41]!).1 (small_band1_lambdas[41]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row42_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[42]!).1 (small_band1_lambdas[42]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row43_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[43]!).1 (small_band1_lambdas[43]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row44_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[44]!).1 (small_band1_lambdas[44]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row45_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[45]!).1 (small_band1_lambdas[45]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row46_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[46]!).1 (small_band1_lambdas[46]!).2
      small_band1_bound small_band1_times = true := by native_decide

theorem small_band1_row47_checked :
    checkTriangularBandRow (64/35) (208/99) (16/7)
      (small_band1_lambdas[47]!).1 (small_band1_lambdas[47]!).2
      small_band1_bound small_band1_times = true := by native_decide


end DrsConjecture.SmallNumerics.Certs
