import DrsConjecture.CertEngine

namespace DrsConjecture

def cert_03_N3_cell0 : FixedCertData where
  n := 3
  loN := 7
  dlN := 1
  loD := 9
  rhoN := 373
  rhoD := 204
  degCom := 2
  degW := 3
  degM := 4
  comS := parseIntArray "122544 23904 1152"
  rows := parseFixedRows "1 0 1 4 75998 13137 51 -52 1 0 2 4 73667 24207 2940 128 1 0 3 4 384948 108549 10899 396 1 0 4 4 228919 72552 7203 220 1 1 0 4 91242 -13113 -4815 -252 1 1 2 4 18241 24357 3900 160 1 1 3 4 28638 48717 7929 324 1 1 4 4 14467 14070 2721 148 1 2 0 4 15318 18306 3132 144 1 2 1 4 45954 24282 3420 144 1 2 3 4 229770 60138 5148 144 1 2 4 4 15318 18306 3132 144 1 3 0 4 15318 18306 3132 144 1 3 1 4 15318 18306 3132 144 1 3 2 4 199134 54162 4860 144 1 3 4 4 520812 162864 16848 576 1 4 0 4 15318 18306 3132 144 1 4 1 4 15318 18306 3132 144 1 4 2 4 15318 18306 3132 144 1 4 3 4 107226 36234 3996 144 0 0 1 4 98210 35772 4254 164 0 0 2 4 104006 48696 6990 308 0 0 3 4 424120 92172 5268 40 0 1 2 4 49174 42456 6402 268 0 1 3 4 110308 5268 -1572 -104 0 2 1 4 15318 18306 3132 144 0 2 3 4 367632 102348 9432 288 0 3 1 4 45954 -6354 -2556 -144 0 3 2 4 229770 29502 -828 -144"

theorem cert_03_N3_cell0_ok : checkFixedCert cert_03_N3_cell0 = true := by native_decide

theorem canonical_cert_03_N3_cell0 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r ≤ 373 / 204)
    (hlo : (7/9) ≤ C.lam) (hhi : C.lam ≤ (8/9)) :
    4 * (1 + (2 : ℝ) * C.lam) * (C.f (C.y 2) + C.g (C.y 2)) ≤ ‖C.w 0‖ ^ 2 := by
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
  have h := fixedCert_sound cert_03_N3_cell0 cert_03_N3_cell0_ok C' hr' hlo' hhi'
  simpa [cert_03_N3_cell0, C', CanonicalDrs.widenSmooth] using h

end DrsConjecture

