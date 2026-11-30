import DrsConjecture.CertEngine

namespace DrsConjecture

def cert_07_N2_cell0 : FixedCertData where
  n := 2
  loN := 35
  dlN := 2
  loD := 25
  rhoN := 373
  rhoD := 204
  degCom := 2
  degW := 3
  degM := 4
  comS := parseIntArray "570000 43000 800"
  rows := parseFixedRows "1 0 1 4 560500 83925 4060 64 1 0 2 3 1816875 154875 3300 1 0 3 4 928625 101800 4160 64 1 1 0 3 570000 43000 800 1 1 2 3 605625 27875 100 1 1 3 4 97375 66800 4160 64 1 2 1 3 570000 43000 800 1 2 3 3 1995000 150500 2800 1 3 1 3 142500 10750 200 1 3 2 3 142500 10750 200 0 0 1 4 850500 215550 14160 264 0 0 2 4 1885500 82050 -3440 -136 0 1 2 4 1278000 -37200 -6740 -136 0 2 1 4 427500 -252750 -20900 -400"

theorem cert_07_N2_cell0_ok : checkFixedCert cert_07_N2_cell0 = true := by native_decide

theorem canonical_cert_07_N2_cell0 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r ≤ 373 / 204)
    (hlo : (7/5) ≤ C.lam) (hhi : C.lam ≤ (37/25)) :
    4 * (1 + (1 : ℝ) * C.lam) * (C.f (C.y 1) + C.g (C.y 1)) ≤ ‖C.w 0‖ ^ 2 := by
  let C' := C.widenSmooth hr
  have hr' : C'.r = ((373 : ℤ) : ℝ) / ((204 : ℤ) : ℝ) := by
    norm_num [C', CanonicalDrs.widenSmooth]
  have hlo' : ((35 : ℤ) : ℝ) / ((25 : ℤ) : ℝ) ≤ C'.lam := by
    change (35 : ℝ) / 25 ≤ C.lam
    norm_num at hlo ⊢
    exact hlo
  have hhi' : C'.lam ≤ (((35 + 2 : ℤ) : ℝ) / ((25 : ℤ) : ℝ)) := by
    change C.lam ≤ _
    norm_num at hhi ⊢
    exact hhi
  have h := fixedCert_sound cert_07_N2_cell0 cert_07_N2_cell0_ok C' hr' hlo' hhi'
  simpa [cert_07_N2_cell0, C', CanonicalDrs.widenSmooth] using h

end DrsConjecture

