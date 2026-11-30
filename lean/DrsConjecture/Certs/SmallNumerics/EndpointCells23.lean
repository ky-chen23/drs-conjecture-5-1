import DrsConjecture.Certs.SmallNumerics.EndpointCounts

namespace DrsConjecture.SmallNumerics.Certs

theorem small_endpoint_chunk23 : checkEndpointChunk small_endpoint_mesh small_endpoint_times small_endpoint_bound small_endpoint_counts 23 = true := by native_decide

end DrsConjecture.SmallNumerics.Certs
