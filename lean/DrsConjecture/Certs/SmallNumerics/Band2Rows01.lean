import DrsConjecture.Certs.SmallNumerics.Band2Data

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

theorem small_band2_row08_checked :
    checkTriangularBandRow (64/35) (208/99) (48/25)
      (small_band2_lambdas[8]!).1 (small_band2_lambdas[8]!).2
      small_band2_bound small_band2_times = true := by native_decide

theorem small_band2_row09_checked :
    checkTriangularBandRow (64/35) (208/99) (48/25)
      (small_band2_lambdas[9]!).1 (small_band2_lambdas[9]!).2
      small_band2_bound small_band2_times = true := by native_decide

theorem small_band2_row10_checked :
    checkTriangularBandRow (64/35) (208/99) (48/25)
      (small_band2_lambdas[10]!).1 (small_band2_lambdas[10]!).2
      small_band2_bound small_band2_times = true := by native_decide

theorem small_band2_row11_checked :
    checkTriangularBandRow (64/35) (208/99) (48/25)
      (small_band2_lambdas[11]!).1 (small_band2_lambdas[11]!).2
      small_band2_bound small_band2_times = true := by native_decide

theorem small_band2_row12_checked :
    checkTriangularBandRow (64/35) (208/99) (48/25)
      (small_band2_lambdas[12]!).1 (small_band2_lambdas[12]!).2
      small_band2_bound small_band2_times = true := by native_decide

theorem small_band2_row13_checked :
    checkTriangularBandRow (64/35) (208/99) (48/25)
      (small_band2_lambdas[13]!).1 (small_band2_lambdas[13]!).2
      small_band2_bound small_band2_times = true := by native_decide

theorem small_band2_row14_checked :
    checkTriangularBandRow (64/35) (208/99) (48/25)
      (small_band2_lambdas[14]!).1 (small_band2_lambdas[14]!).2
      small_band2_bound small_band2_times = true := by native_decide

theorem small_band2_row15_checked :
    checkTriangularBandRow (64/35) (208/99) (48/25)
      (small_band2_lambdas[15]!).1 (small_band2_lambdas[15]!).2
      small_band2_bound small_band2_times = true := by native_decide


end DrsConjecture.SmallNumerics.Certs
