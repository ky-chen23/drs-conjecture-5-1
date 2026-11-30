import DrsConjecture.Certs.SmallNumerics.EndpointCells00
import DrsConjecture.Certs.SmallNumerics.EndpointCells01
import DrsConjecture.Certs.SmallNumerics.EndpointCells02
import DrsConjecture.Certs.SmallNumerics.EndpointCells03
import DrsConjecture.Certs.SmallNumerics.EndpointCells04
import DrsConjecture.Certs.SmallNumerics.EndpointCells05
import DrsConjecture.Certs.SmallNumerics.EndpointCells06
import DrsConjecture.Certs.SmallNumerics.EndpointCells07
import DrsConjecture.Certs.SmallNumerics.EndpointCells08
import DrsConjecture.Certs.SmallNumerics.EndpointCells09
import DrsConjecture.Certs.SmallNumerics.EndpointCells10
import DrsConjecture.Certs.SmallNumerics.EndpointCells11
import DrsConjecture.Certs.SmallNumerics.EndpointCells12
import DrsConjecture.Certs.SmallNumerics.EndpointCells13
import DrsConjecture.Certs.SmallNumerics.EndpointCells14
import DrsConjecture.Certs.SmallNumerics.EndpointCells15
import DrsConjecture.Certs.SmallNumerics.EndpointCells16
import DrsConjecture.Certs.SmallNumerics.EndpointCells17
import DrsConjecture.Certs.SmallNumerics.EndpointCells18
import DrsConjecture.Certs.SmallNumerics.EndpointCells19
import DrsConjecture.Certs.SmallNumerics.EndpointCells20
import DrsConjecture.Certs.SmallNumerics.EndpointCells21
import DrsConjecture.Certs.SmallNumerics.EndpointCells22
import DrsConjecture.Certs.SmallNumerics.EndpointCells23
import DrsConjecture.Certs.SmallNumerics.EndpointCells24
import DrsConjecture.Certs.SmallNumerics.EndpointCells25
import DrsConjecture.Certs.SmallNumerics.EndpointCells26
import DrsConjecture.Certs.SmallNumerics.EndpointCells27
import DrsConjecture.Certs.SmallNumerics.EndpointCells28
import DrsConjecture.Certs.SmallNumerics.EndpointCells29
import DrsConjecture.Certs.SmallNumerics.EndpointCells30
import DrsConjecture.Certs.SmallNumerics.EndpointCells31
import DrsConjecture.Certs.SmallNumerics.EndpointCells32
import DrsConjecture.Certs.SmallNumerics.EndpointCells33
import DrsConjecture.Certs.SmallNumerics.EndpointCells34
import DrsConjecture.Certs.SmallNumerics.EndpointCells35
import DrsConjecture.Certs.SmallNumerics.EndpointCells36
import DrsConjecture.Certs.SmallNumerics.EndpointCells37
import DrsConjecture.Certs.SmallNumerics.EndpointCells38
import DrsConjecture.Certs.SmallNumerics.EndpointCells39
import DrsConjecture.Certs.SmallNumerics.EndpointCells40
import DrsConjecture.Certs.SmallNumerics.EndpointCells41
import DrsConjecture.Certs.SmallNumerics.EndpointCells42
import DrsConjecture.Certs.SmallNumerics.EndpointCells43
import Mathlib.Tactic.FinCases

namespace DrsConjecture.SmallNumerics.Certs

theorem small_endpoint_times_length : small_endpoint_times.length = 440 := by native_decide

theorem small_endpoint_chunks (i : Fin 44) : checkEndpointChunk small_endpoint_mesh
    small_endpoint_times small_endpoint_bound small_endpoint_counts i = true := by
  fin_cases i
  · exact small_endpoint_chunk00
  · exact small_endpoint_chunk01
  · exact small_endpoint_chunk02
  · exact small_endpoint_chunk03
  · exact small_endpoint_chunk04
  · exact small_endpoint_chunk05
  · exact small_endpoint_chunk06
  · exact small_endpoint_chunk07
  · exact small_endpoint_chunk08
  · exact small_endpoint_chunk09
  · exact small_endpoint_chunk10
  · exact small_endpoint_chunk11
  · exact small_endpoint_chunk12
  · exact small_endpoint_chunk13
  · exact small_endpoint_chunk14
  · exact small_endpoint_chunk15
  · exact small_endpoint_chunk16
  · exact small_endpoint_chunk17
  · exact small_endpoint_chunk18
  · exact small_endpoint_chunk19
  · exact small_endpoint_chunk20
  · exact small_endpoint_chunk21
  · exact small_endpoint_chunk22
  · exact small_endpoint_chunk23
  · exact small_endpoint_chunk24
  · exact small_endpoint_chunk25
  · exact small_endpoint_chunk26
  · exact small_endpoint_chunk27
  · exact small_endpoint_chunk28
  · exact small_endpoint_chunk29
  · exact small_endpoint_chunk30
  · exact small_endpoint_chunk31
  · exact small_endpoint_chunk32
  · exact small_endpoint_chunk33
  · exact small_endpoint_chunk34
  · exact small_endpoint_chunk35
  · exact small_endpoint_chunk36
  · exact small_endpoint_chunk37
  · exact small_endpoint_chunk38
  · exact small_endpoint_chunk39
  · exact small_endpoint_chunk40
  · exact small_endpoint_chunk41
  · exact small_endpoint_chunk42
  · exact small_endpoint_chunk43

theorem small_endpoint_checks (tc : ℚ × Option ℚ) (ht : tc ∈ small_endpoint_times) :
    let p : EndpointInput := ⟨⟨11/6,1/64⟩,small_endpoint_mesh,tc.1,tc.2⟩
    checkEndpointLe p small_endpoint_bound = true ∧ ∃ n, checkEndpointPrefix p n = true :=
  endpointChecks_of_chunks (chunks := 44) small_endpoint_times_length small_endpoint_chunks ht

end DrsConjecture.SmallNumerics.Certs
