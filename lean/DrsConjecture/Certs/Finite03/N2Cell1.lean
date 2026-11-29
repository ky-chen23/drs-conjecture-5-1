import DrsConjecture.CertEngine

namespace DrsConjecture

def cert_03_N2_cell1 : FixedCertData where
  n := 2
  loN := 8
  dlN := 1
  loD := 9
  rhoN := 373
  rhoD := 204
  degCom := 1
  degW := 2
  degM := 3
  comS := parseIntArray "1224 72"
  rows := parseFixedRows "1 0 1 3 872 173 8 1 0 2 2 3366 279 1 0 3 3 1826 119 -1 1 1 0 3 522 279 9 1 1 2 2 1224 -9 1 1 3 3 44 -43 -1 1 2 0 3 918 -252 -18 1 2 1 2 918 54 1 2 3 3 3366 504 18 1 3 2 2 612 36 0 0 1 3 1088 200 8 0 0 2 3 3536 344 8 0 1 2 3 2312 272 8 0 2 1 2 1224 72"

theorem cert_03_N2_cell1_ok : checkFixedCert cert_03_N2_cell1 = true := by native_decide

theorem canonical_cert_03_N2_cell1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r ≤ 373 / 204)
    (hlo : (8/9) ≤ C.lam) (hhi : C.lam ≤ 1) :
    4 * (1 + (1 : ℝ) * C.lam) * (C.f (C.y 1) + C.g (C.y 1)) ≤ ‖C.w 0‖ ^ 2 := by
  let C' := C.widenSmooth hr
  have hr' : C'.r = ((373 : ℤ) : ℝ) / ((204 : ℤ) : ℝ) := by
    norm_num [C', CanonicalDrs.widenSmooth]
  have hlo' : ((8 : ℤ) : ℝ) / ((9 : ℤ) : ℝ) ≤ C'.lam := by
    change (8 : ℝ) / 9 ≤ C.lam
    norm_num at hlo ⊢
    exact hlo
  have hhi' : C'.lam ≤ (((8 + 1 : ℤ) : ℝ) / ((9 : ℤ) : ℝ)) := by
    change C.lam ≤ _
    norm_num at hhi ⊢
    exact hhi
  have h := fixedCert_sound cert_03_N2_cell1 cert_03_N2_cell1_ok C' hr' hlo' hhi'
  simpa [cert_03_N2_cell1, C', CanonicalDrs.widenSmooth] using h

end DrsConjecture

