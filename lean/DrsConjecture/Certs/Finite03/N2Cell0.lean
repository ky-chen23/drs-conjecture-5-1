import DrsConjecture.CertEngine

namespace DrsConjecture

def cert_03_N2_cell0 : FixedCertData where
  n := 2
  loN := 7
  dlN := 1
  loD := 9
  rhoN := 373
  rhoD := 204
  degCom := 2
  degW := 3
  degM := 4
  comS := parseIntArray "52992 7920 288"
  rows := parseFixedRows "1 0 1 4 32522 10050 996 32 1 0 2 4 145314 22365 639 -18 1 0 3 4 75164 15207 915 14 1 1 0 4 11592 13014 1458 36 1 1 2 4 60030 1701 -513 -18 1 1 3 4 644 1275 267 14 1 2 0 4 52992 -5328 -1692 -72 1 2 1 3 39744 5940 216 1 2 3 4 132480 33048 2700 72 1 3 2 4 19872 9594 1098 36 0 0 1 4 39200 13650 1500 50 0 0 2 4 149216 26286 1284 14 0 1 2 4 98816 15936 834 14 0 2 1 4 59616 2286 -666 -36"

theorem cert_03_N2_cell0_ok : checkFixedCert cert_03_N2_cell0 = true := by native_decide

theorem canonical_cert_03_N2_cell0 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r ≤ 373 / 204)
    (hlo : (7/9) ≤ C.lam) (hhi : C.lam ≤ (8/9)) :
    4 * (1 + (1 : ℝ) * C.lam) * (C.f (C.y 1) + C.g (C.y 1)) ≤ ‖C.w 0‖ ^ 2 := by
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
  have h := fixedCert_sound cert_03_N2_cell0 cert_03_N2_cell0_ok C' hr' hlo' hhi'
  simpa [cert_03_N2_cell0, C', CanonicalDrs.widenSmooth] using h

end DrsConjecture

