import DrsConjecture.CertEngine

namespace DrsConjecture

def cert_03_N4_cell1 : FixedCertData where
  n := 4
  loN := 8
  dlN := 1
  loD := 9
  rhoN := 373
  rhoD := 204
  degCom := 2
  degW := 3
  degM := 4
  comS := parseIntArray "15048 2952 144"
  rows := parseFixedRows "1 0 1 4 8759 3297 402 16 1 0 2 4 9215 2946 303 10 1 0 3 4 9671 4419 624 28 1 0 4 4 66177 18309 1650 48 1 0 5 4 36195 6660 243 -6 1 1 0 3 4617 999 54 1 1 2 4 5833 3768 579 26 1 1 3 4 5377 2295 258 8 1 1 4 4 5301 -525 -228 -12 1 1 5 4 2679 -288 -117 -6 1 2 0 3 3762 738 36 1 2 1 3 3762 738 36 1 2 3 4 7524 5238 810 36 1 2 4 4 26334 8928 990 36 1 2 5 3 3762 738 36 1 3 0 3 3762 738 36 1 3 1 3 3762 738 36 1 3 2 3 15048 2952 144 1 3 4 4 60192 23094 2790 108 1 3 5 3 3762 738 36 1 4 0 3 3762 738 36 1 4 1 3 3762 738 36 1 4 2 4 11286 5976 846 36 1 4 3 4 60192 15570 1314 36 1 4 5 4 105336 31950 3222 108 1 5 0 3 3762 738 36 1 5 1 3 3762 738 36 1 5 2 3 3762 738 36 1 5 3 3 3762 738 36 1 5 4 3 26334 5166 252 0 0 1 4 12320 4068 444 16 0 0 2 4 18128 5850 624 22 0 0 3 4 19184 6606 750 28 0 0 4 4 60720 15156 1206 30 0 1 2 4 11968 3816 402 14 0 1 3 4 3388 1584 204 8 0 1 4 4 8250 882 -54 -6 0 2 1 3 3762 738 36 0 2 3 4 18810 7452 918 36 0 2 4 3 15048 2952 144 0 3 1 3 3762 738 36 0 3 2 3 3762 738 36 0 3 4 4 71478 25308 2898 108 0 4 1 3 3762 738 36 0 4 2 3 3762 738 36 0 4 3 4 37620 11142 1098 36"

theorem cert_03_N4_cell1_ok : checkFixedCert cert_03_N4_cell1 = true := by native_decide

theorem canonical_cert_03_N4_cell1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r ≤ 373 / 204)
    (hlo : (8/9) ≤ C.lam) (hhi : C.lam ≤ 1) :
    4 * (1 + (3 : ℝ) * C.lam) * (C.f (C.y 3) + C.g (C.y 3)) ≤ ‖C.w 0‖ ^ 2 := by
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
  have h := fixedCert_sound cert_03_N4_cell1 cert_03_N4_cell1_ok C' hr' hlo' hhi'
  simpa [cert_03_N4_cell1, C', CanonicalDrs.widenSmooth] using h

end DrsConjecture

