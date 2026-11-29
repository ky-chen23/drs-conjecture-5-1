import DrsConjecture.Certs.SmallNumerics.EndpointData
import DrsConjecture.SmallEndpointReplay

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

theorem small_endpoint_global_checked :
    checkEndpointGlobal ⟨11/6,1/64⟩ small_endpoint_mesh 1455 = true := by native_decide

theorem small_endpoint_time_bounds :
    small_endpoint_times.all (fun tc => decide (0 ≤ tc.1 ∧ (tc.2 = none → 128 ≤ tc.1))) = true := by native_decide

end DrsConjecture.SmallNumerics.Certs
