import DrsConjecture.CertEngine

namespace DrsConjecture

def cert_07_N3_cell0 : FixedCertData where
  n := 3
  loN := 70
  dlN := 11
  loD := 50
  rhoN := 373
  rhoD := 204
  degCom := 2
  degW := 3
  degM := 4
  comS := parseIntArray "6270000 1562000 96800"
  rows := parseFixedRows "1 0 1 4 6839250 4396700 805860 45496 1 0 2 4 7293000 5088325 935385 51546 1 0 3 4 26235000 5861625 -2475 -42350 1 0 4 4 15204750 2401025 51645 242 1 1 0 4 3217500 3889875 779075 42350 1 1 2 4 3679500 -787325 -375485 -27346 1 1 3 4 5115000 -1186625 -294525 -6050 1 1 4 4 1097250 907775 12595 -11858 1 2 0 4 1567500 -1177000 -366300 -24200 1 2 1 3 3135000 781000 48400 1 2 3 4 17242500 -407000 -905300 -72600 1 2 4 4 4702500 2739000 463100 24200 1 3 0 4 1567500 -1177000 -366300 -24200 1 3 1 4 1567500 -1177000 -366300 -24200 1 3 2 4 10972500 -401500 -611600 -48400 1 3 4 4 42322500 4273500 -908600 -96800 1 4 0 4 1567500 -1177000 -366300 -24200 1 4 1 4 1567500 -1177000 -366300 -24200 1 4 2 4 4702500 -1963500 -708400 -48400 1 4 3 4 7837500 -2750000 -1050500 -72600 0 0 1 4 9110500 4654450 757460 39446 0 0 2 4 12768000 6650200 1096260 57596 0 0 3 4 25773500 6084150 256520 -11858 0 1 2 4 7609500 -6200 -391160 -33396 0 1 3 4 4636000 2306650 416020 24442 0 2 1 4 1567500 -1177000 -366300 -24200 0 2 3 4 26647500 1936000 -760100 -72600 0 3 1 4 1567500 -1177000 -366300 -24200 0 3 2 4 7837500 -5885000 -1831500 -121000"

theorem cert_07_N3_cell0_ok : checkFixedCert cert_07_N3_cell0 = true := by native_decide

theorem canonical_cert_07_N3_cell0 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r ≤ 373 / 204)
    (hlo : (7/5) ≤ C.lam) (hhi : C.lam ≤ (81/50)) :
    4 * (1 + (2 : ℝ) * C.lam) * (C.f (C.y 2) + C.g (C.y 2)) ≤ ‖C.w 0‖ ^ 2 := by
  let C' := C.widenSmooth hr
  have hr' : C'.r = ((373 : ℤ) : ℝ) / ((204 : ℤ) : ℝ) := by
    norm_num [C', CanonicalDrs.widenSmooth]
  have hlo' : ((70 : ℤ) : ℝ) / ((50 : ℤ) : ℝ) ≤ C'.lam := by
    change (70 : ℝ) / 50 ≤ C.lam
    norm_num at hlo ⊢
    exact hlo
  have hhi' : C'.lam ≤ (((70 + 11 : ℤ) : ℝ) / ((50 : ℤ) : ℝ)) := by
    change C.lam ≤ _
    norm_num at hhi ⊢
    exact hhi
  have h := fixedCert_sound cert_07_N3_cell0 cert_07_N3_cell0_ok C' hr' hlo' hhi'
  simpa [cert_07_N3_cell0, C', CanonicalDrs.widenSmooth] using h

end DrsConjecture

