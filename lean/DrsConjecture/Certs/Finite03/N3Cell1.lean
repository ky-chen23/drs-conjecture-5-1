import DrsConjecture.CertEngine

namespace DrsConjecture

def cert_03_N3_cell1 : FixedCertData where
  n := 3
  loN := 8
  dlN := 1
  loD := 9
  rhoN := 373
  rhoD := 204
  degCom := 2
  degW := 3
  degM := 4
  comS := parseIntArray "73800 13104 576"
  rows := parseFixedRows "1 0 1 4 44567 18534 2409 100 1 0 2 4 50471 16896 1824 64 1 0 3 4 252396 56727 4239 108 1 0 4 4 154447 30156 1308 -16 1 1 0 3 36531 6885 324 1 1 2 4 23329 -3792 -1248 -64 1 1 3 4 42804 14139 1341 36 1 1 4 4 15703 -4044 -708 -16 1 2 0 3 18450 3276 144 1 2 1 4 36900 -11898 -2988 -144 1 2 3 4 147600 44658 4428 144 1 2 4 3 18450 3276 144 1 3 0 3 18450 3276 144 1 3 1 3 18450 3276 144 1 3 2 3 129150 22932 1008 1 3 4 4 350550 117594 12564 432 1 4 0 3 18450 3276 144 1 4 1 3 18450 3276 144 1 4 2 3 18450 3276 144 1 4 3 4 73800 31554 3852 144 0 0 1 4 69200 20586 2004 64 0 0 2 4 80000 26400 2850 100 0 0 3 4 260800 58614 4170 92 0 1 2 4 49150 14982 1434 44 0 1 3 4 56950 12156 858 20 0 2 1 3 18450 3276 144 0 2 3 4 239850 61038 5148 144 0 3 1 3 18450 3276 144 0 3 2 3 129150 22932 1008"

theorem cert_03_N3_cell1_ok : checkFixedCert cert_03_N3_cell1 = true := by native_decide

theorem canonical_cert_03_N3_cell1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r ≤ 373 / 204)
    (hlo : (8/9) ≤ C.lam) (hhi : C.lam ≤ 1) :
    4 * (1 + (2 : ℝ) * C.lam) * (C.f (C.y 2) + C.g (C.y 2)) ≤ ‖C.w 0‖ ^ 2 := by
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
  have h := fixedCert_sound cert_03_N3_cell1 cert_03_N3_cell1_ok C' hr' hlo' hhi'
  simpa [cert_03_N3_cell1, C', CanonicalDrs.widenSmooth] using h

end DrsConjecture

