import DrsConjecture.CertEngine

namespace DrsConjecture

def cert_03_N4_cell0 : FixedCertData where
  n := 4
  loN := 7
  dlN := 1
  loD := 9
  rhoN := 373
  rhoD := 204
  degCom := 2
  degW := 3
  degM := 4
  comS := parseIntArray "12240 2664 144"
  rows := parseFixedRows "1 0 1 4 5848 2541 354 16 1 0 2 4 6562 2370 273 10 1 0 3 4 7990 1671 18 -8 1 0 4 4 48858 15540 1713 66 1 0 5 4 28254 7353 576 12 1 1 0 3 3672 891 54 1 1 2 4 2618 2688 501 26 1 1 3 4 7310 -1401 -504 -28 1 1 4 4 3162 1902 231 6 1 1 5 4 1326 1125 216 12 1 2 0 3 3060 666 36 1 2 1 3 3060 666 36 1 2 3 4 3060 3726 702 36 1 2 4 4 18360 7056 882 36 1 2 5 3 3060 666 36 1 3 0 3 3060 666 36 1 3 1 3 3060 666 36 1 3 2 3 12240 2664 144 1 3 4 4 39780 17838 2466 108 1 3 5 3 3060 666 36 1 4 0 3 3060 666 36 1 4 1 3 3060 666 36 1 4 2 4 6120 4392 738 36 1 4 3 4 39780 17838 2466 108 1 4 5 4 76500 25830 2898 108 1 5 0 3 3060 666 36 1 5 1 3 3060 666 36 1 5 2 3 3060 666 36 1 5 3 3 3060 666 36 1 5 4 4 18360 7056 882 36 0 0 1 4 8680 3228 396 16 0 0 2 4 12460 4986 654 28 0 0 3 4 12880 5508 762 34 0 0 4 4 47580 12198 924 18 0 1 2 4 5900 5130 894 44 0 1 3 4 2420 882 84 2 0 1 4 4 9540 -786 -474 -30 0 2 1 3 3060 666 36 0 2 3 4 9180 8118 1440 72 0 2 4 3 12240 2664 144 0 3 1 3 3060 666 36 0 3 2 3 3060 666 36 0 3 4 4 45900 22230 3204 144 0 4 1 3 3060 666 36 0 4 2 3 3060 666 36 0 4 3 4 27540 9054 990 36"

theorem cert_03_N4_cell0_ok : checkFixedCert cert_03_N4_cell0 = true := by native_decide

theorem canonical_cert_03_N4_cell0 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r ≤ 373 / 204)
    (hlo : (7/9) ≤ C.lam) (hhi : C.lam ≤ (8/9)) :
    4 * (1 + (3 : ℝ) * C.lam) * (C.f (C.y 3) + C.g (C.y 3)) ≤ ‖C.w 0‖ ^ 2 := by
  let C' := C.widenSmooth hr
  have hr' : C'.r = ((373 : ℤ) : ℝ) / ((204 : ℤ) : ℝ) := by
    norm_num [C', CanonicalDrs.widenSmooth]
  have hlo' : ((7 : ℤ) : ℝ) / ((9 : ℤ) : ℝ) ≤ C'.lam := by
    change (7 : ℝ) / 9 ≤ C.lam
    norm_num at hlo ⊢
    exact hlo
  have hhi' : C'.lam ≤ (((7 + 1 : ℤ) : ℝ) / ((9 : ℤ) : ℝ)) := by
    change C.lam ≤ _
    norm_num at hhi ⊢
    exact hhi
  have h := fixedCert_sound cert_03_N4_cell0 cert_03_N4_cell0_ok C' hr' hlo' hhi'
  simpa [cert_03_N4_cell0, C', CanonicalDrs.widenSmooth] using h

end DrsConjecture

