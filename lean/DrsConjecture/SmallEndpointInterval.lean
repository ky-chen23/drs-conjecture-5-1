import DrsConjecture.SmallEndpointCell
import DrsConjecture.SmallEndpointCover

namespace DrsConjecture

open SmallNumerics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem small_endpoint_rate (C : CanonicalDrs H) (K : ℕ) (hr : C.r ≤ 2*Real.sqrt 2-1)
    (hK : 0 < K) (hl : C.lam ≤ 1/64) :
    4*(1+(K:ℝ)*C.lam)*(C.f (C.y K)+C.g (C.y K)) ≤ ‖C.w 0‖^2 := by
  obtain ⟨p,hparams,hend,hglobal,⟨n,hprefix⟩,hL0,htail,hLT,hRT,v,hv,hbound⟩ :=
    endpoint_orbit_cell ((K:ℝ)*C.lam) (mul_nonneg (Nat.cast_nonneg _) C.hlam.le)
  exact endpoint_rate_of_checked_cell C K hr hK hl p v 1455 n hparams hend hglobal hprefix
    (by exact_mod_cast hL0) hLT hRT (fun h => by exact_mod_cast htail h) hv hbound

end DrsConjecture
