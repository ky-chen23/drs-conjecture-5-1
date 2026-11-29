import DrsConjecture.Certs.SmallNumerics.Band2Data

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

theorem small_band2_row00_checked :
    checkTriangularBandRow (64/35) (208/99) (48/25)
      (small_band2_lambdas[0]!).1 (small_band2_lambdas[0]!).2
      small_band2_bound small_band2_times = true := by native_decide

theorem small_band2_row01_checked :
    checkTriangularBandRow (64/35) (208/99) (48/25)
      (small_band2_lambdas[1]!).1 (small_band2_lambdas[1]!).2
      small_band2_bound small_band2_times = true := by native_decide

theorem small_band2_row02_checked :
    checkTriangularBandRow (64/35) (208/99) (48/25)
      (small_band2_lambdas[2]!).1 (small_band2_lambdas[2]!).2
      small_band2_bound small_band2_times = true := by native_decide

theorem small_band2_row03_checked :
    checkTriangularBandRow (64/35) (208/99) (48/25)
      (small_band2_lambdas[3]!).1 (small_band2_lambdas[3]!).2
      small_band2_bound small_band2_times = true := by native_decide

theorem small_band2_row04_checked :
    checkTriangularBandRow (64/35) (208/99) (48/25)
      (small_band2_lambdas[4]!).1 (small_band2_lambdas[4]!).2
      small_band2_bound small_band2_times = true := by native_decide

theorem small_band2_row05_checked :
    checkTriangularBandRow (64/35) (208/99) (48/25)
      (small_band2_lambdas[5]!).1 (small_band2_lambdas[5]!).2
      small_band2_bound small_band2_times = true := by native_decide

theorem small_band2_row06_checked :
    checkTriangularBandRow (64/35) (208/99) (48/25)
      (small_band2_lambdas[6]!).1 (small_band2_lambdas[6]!).2
      small_band2_bound small_band2_times = true := by native_decide

theorem small_band2_row07_checked :
    checkTriangularBandRow (64/35) (208/99) (48/25)
      (small_band2_lambdas[7]!).1 (small_band2_lambdas[7]!).2
      small_band2_bound small_band2_times = true := by native_decide


end DrsConjecture.SmallNumerics.Certs
