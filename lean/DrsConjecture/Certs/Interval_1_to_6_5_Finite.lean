import DrsConjecture.CertEngine
import DrsConjecture.OneStep

namespace DrsConjecture

/-! Bundle 05: fixed horizons only; no infinite-tail claim. -/

def cert_05_N2 : FixedCertData where
  n := 2
  loN := 5
  dlN := 1
  loD := 5
  rhoN := 11
  rhoD := 6
  degCom := 1
  degW := 2
  degM := 3
  comS := parseIntArray "800 80"
  rows := parseFixedRows "1 0 1 3 650 110 1 1 0 2 3 2250 310 5 1 0 3 3 1200 295 16 1 1 0 3 500 235 10 1 1 2 3 750 90 5 1 1 3 3 0 145 16 1 2 0 3 400 -260 -30 1 2 1 3 600 260 20 1 2 3 3 2400 540 30 1 3 0 3 0 100 10 1 3 1 3 0 100 10 1 3 2 3 400 140 10 0 0 1 3 800 240 16 0 0 2 3 2400 400 16 0 1 2 3 1600 320 16 0 2 1 2 800 80"

theorem cert_05_N2_ok : checkFixedCert cert_05_N2 = true := by native_decide

def cert_05_N3 : FixedCertData where
  n := 3
  loN := 5
  dlN := 1
  loD := 5
  rhoN := 11
  rhoD := 6
  degCom := 2
  degW := 3
  degM := 4
  comS := parseIntArray "15000 4400 320"
  rows := parseFixedRows "1 0 1 4 11250 5550 875 44 1 0 2 4 11875 5775 895 44 1 0 3 4 53750 21100 2750 120 1 0 4 4 31875 11600 1340 48 1 1 0 3 7500 2325 180 1 1 2 4 3125 6125 1625 116 1 1 3 4 10000 1350 -290 -40 1 1 4 4 1875 2800 700 48 1 2 0 3 3750 1100 80 1 2 1 4 3750 4850 1180 80 1 2 3 4 33750 24900 5120 320 1 2 4 3 3750 1100 80 1 3 0 3 3750 1100 80 1 3 1 3 3750 1100 80 1 3 2 4 26250 18950 3860 240 1 3 4 4 82500 35450 5060 240 1 4 0 3 3750 1100 80 1 4 1 3 3750 1100 80 1 4 2 3 3750 1100 80 1 4 3 4 18750 9250 1500 80 0 0 1 4 15750 7650 1220 64 0 0 2 4 18750 9400 1550 84 0 0 3 4 55500 21350 2670 108 0 1 2 4 11250 6900 1290 76 0 1 3 4 12000 2950 90 -12 0 2 1 3 3750 1100 80 0 2 3 4 52500 26650 4420 240 0 3 1 3 3750 1100 80 0 3 2 4 26250 11450 1660 80"

theorem cert_05_N3_ok : checkFixedCert cert_05_N3 = true := by native_decide

def cert_05_N4 : FixedCertData where
  n := 4
  loN := 5
  dlN := 1
  loD := 5
  rhoN := 11
  rhoD := 6
  degCom := 2
  degW := 3
  degM := 4
  comS := parseIntArray "28000 9000 720"
  rows := parseFixedRows "1 0 1 4 19250 11525 2250 144 1 0 2 4 19250 12400 2575 174 1 0 3 4 22750 14575 3020 204 1 0 4 4 133000 53075 6765 270 1 0 5 4 66500 26100 2940 72 1 1 0 3 8750 3075 270 1 1 2 4 15750 12850 2825 186 1 1 3 4 12250 3675 130 -24 1 1 4 4 7000 -1075 -915 -90 1 1 5 4 3500 2000 660 72 1 2 0 3 7000 2250 180 1 2 1 3 7000 2250 180 1 2 3 4 21000 27750 7290 540 1 2 4 3 56000 18000 1440 1 2 5 3 7000 2250 180 1 3 0 3 7000 2250 180 1 3 1 3 7000 2250 180 1 3 2 4 28000 16000 2970 180 1 3 4 4 133000 84750 16920 1080 1 3 5 3 7000 2250 180 1 4 0 3 7000 2250 180 1 4 1 3 7000 2250 180 1 4 2 3 28000 9000 720 1 4 3 4 119000 59250 9810 540 1 4 5 4 217000 118750 21330 1260 1 5 0 3 7000 2250 180 1 5 1 3 7000 2250 180 1 5 2 3 7000 2250 180 1 5 3 3 7000 2250 180 1 5 4 4 49000 36750 8010 540 0 0 1 4 26000 13900 2460 144 0 0 2 4 38000 22100 4220 264 0 0 3 4 41000 28150 6060 414 0 0 4 4 119000 41450 3820 42 0 1 2 4 25000 26150 6400 456 0 1 3 4 8000 1600 -300 -54 0 1 4 4 14000 -7100 -3100 -258 0 2 1 3 7000 2250 180 0 2 3 4 42000 48500 12330 900 0 2 4 4 28000 2000 -1530 -180 0 3 1 3 7000 2250 180 0 3 2 3 7000 2250 180 0 3 4 4 154000 98500 19710 1260 0 4 1 3 7000 2250 180 0 4 2 3 7000 2250 180 0 4 3 3 77000 24750 1980"

theorem cert_05_N4_ok : checkFixedCert cert_05_N4 = true := by native_decide

def cert_05_N5 : FixedCertData where
  n := 5
  loN := 5
  dlN := 1
  loD := 5
  rhoN := 11
  rhoD := 6
  degCom := 2
  degW := 3
  degM := 4
  comS := parseIntArray "180000 60800 5120"
  rows := parseFixedRows "1 0 1 4 144000 83650 16080 1024 1 0 2 4 165375 79350 12165 584 1 0 3 4 135000 109500 26810 2064 1 0 4 4 171000 132100 31490 2384 1 0 5 4 984375 394600 48715 1720 1 0 6 4 414000 169900 19460 416 1 1 0 3 101250 35100 3040 1 1 2 4 48375 71600 20515 1656 1 1 3 4 67500 3900 -5850 -784 1 1 4 4 20250 11250 550 -144 1 1 5 4 16875 -150 -1235 -120 1 1 6 4 24750 7550 2900 416 1 2 0 3 22500 7600 640 1 2 1 3 45000 15200 1280 1 2 3 4 67500 157800 47520 3840 1 2 4 4 45000 82700 24080 1920 1 2 5 4 236250 23550 -12280 -1600 1 2 6 3 22500 7600 640 1 3 0 3 22500 7600 640 1 3 1 3 22500 7600 640 1 3 2 4 157500 30700 -3120 -640 1 3 4 4 247500 173600 37440 2560 1 3 5 4 348750 219050 44120 2880 1 3 6 3 22500 7600 640 1 4 0 3 22500 7600 640 1 4 1 3 22500 7600 640 1 4 2 4 22500 52600 15840 1280 1 4 3 4 202500 113400 20960 1280 1 4 5 4 1170000 620200 109280 6400 1 4 6 3 22500 7600 640 1 5 0 3 22500 7600 640 1 5 1 3 22500 7600 640 1 5 2 4 22500 52600 15840 1280 1 5 3 4 326250 53950 -9720 -1600 1 5 4 4 956250 401750 53800 2240 1 5 6 4 1743750 1027750 197800 12480 1 6 0 3 22500 7600 640 1 6 1 3 22500 7600 640 1 6 2 3 22500 7600 640 1 6 3 3 22500 7600 640 1 6 4 3 22500 7600 640 1 6 5 4 337500 294000 70400 5120 0 0 1 4 175000 95000 17120 1024 0 0 2 4 233750 124900 22150 1304 0 0 3 4 282500 173700 34960 2304 0 0 4 4 296250 192400 40350 2744 0 0 5 4 812500 310000 33900 816 0 1 2 4 205000 102050 16930 936 0 1 3 4 21250 7650 280 -64 0 1 4 4 18750 4000 -990 -184 0 1 5 4 20000 11700 3460 336 0 2 1 3 22500 7600 640 0 2 3 4 371250 271650 59960 4160 0 2 4 4 78750 -29650 -16760 -1600 0 2 5 4 33750 150 -2840 -320 0 3 1 3 22500 7600 640 0 3 2 3 22500 7600 640 0 3 4 4 495000 414700 97680 7040 0 3 5 4 281250 38750 -11000 -1600 0 4 1 3 22500 7600 640 0 4 2 3 22500 7600 640 0 4 3 4 56250 7750 -2200 -320 0 4 5 4 1518750 726750 115400 6080 0 5 1 3 22500 7600 640 0 5 2 3 22500 7600 640 0 5 3 4 90000 7900 -5040 -640 0 5 4 4 731250 168250 -5800 -2240"

theorem cert_05_N5_ok : checkFixedCert cert_05_N5 = true := by native_decide

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bundle 05 proves the canonical bound through zero-based horizon 4. -/
theorem canonical_bound_interval_1_to_6_5_finite (C : CanonicalDrs H)
    (hr : C.r ≤ 2 * Real.sqrt 2 - 1) (hlo : 1 ≤ C.lam) (hhi : C.lam ≤ 6 / 5)
    (N : ℕ) (hN : N ≤ 4) :
    4 * (1 + (N : ℝ) * C.lam) * (C.f (C.y N) + C.g (C.y N)) ≤ ‖C.w 0‖ ^ 2 := by
  have hr_cap : C.r ≤ 11 / 6 := by
    have hlt : 2 * Real.sqrt 2 - 1 < 11 / 6 := by
      have hsq : (2 * Real.sqrt 2) ^ 2 < (17 / 6 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    exact le_trans hr (le_of_lt hlt)
  let C' := C.widenSmooth hr_cap
  have hr' : C'.r = ((11 : ℤ) : ℝ) / ((6 : ℤ) : ℝ) := by
    norm_num [C', CanonicalDrs.widenSmooth]
  have hlo' : ((5 : ℤ) : ℝ) / ((5 : ℤ) : ℝ) ≤ C'.lam := by
    change (5 : ℝ) / 5 ≤ C.lam; linarith
  have hhi' : C'.lam ≤ (((5 + 1 : ℤ) : ℝ) / ((5 : ℤ) : ℝ)) := by
    change C.lam ≤ (6 : ℝ) / 5; exact hhi
  match N with
  | 0 => simpa using canonical_one_step_bound C hr
  | 1 =>
    have h := fixedCert_sound cert_05_N2 cert_05_N2_ok C' hr' hlo' hhi'
    simpa [cert_05_N2, C', CanonicalDrs.widenSmooth] using h
  | 2 =>
    have h := fixedCert_sound cert_05_N3 cert_05_N3_ok C' hr' hlo' hhi'
    simpa [cert_05_N3, C', CanonicalDrs.widenSmooth] using h
  | 3 =>
    have h := fixedCert_sound cert_05_N4 cert_05_N4_ok C' hr' hlo' hhi'
    simpa [cert_05_N4, C', CanonicalDrs.widenSmooth] using h
  | 4 =>
    have h := fixedCert_sound cert_05_N5 cert_05_N5_ok C' hr' hlo' hhi'
    simpa [cert_05_N5, C', CanonicalDrs.widenSmooth] using h
  | n + 5 => omega

/-- Conjecture 5.1 on λ ∈ [1, 6/5] for one-based horizons 1 through 5. -/
theorem drs_bound_interval_1_to_6_5_finite (O : DrsOrbit H)
    (hr : O.γ * O.L ≤ 2 * Real.sqrt 2 - 1)
    (hlo : 1 ≤ O.lam) (hhi : O.lam ≤ 6 / 5) (N : ℕ) (hN : N ≤ 4) :
    O.f (O.y N) + O.g (O.y N) - (O.f O.s + O.g O.s)
      ≤ ‖O.w 0 - O.wStar‖ ^ 2 / (4 * O.γ * (1 + (N : ℝ) * O.lam)) := by
  exact O.bound_of_canonical N
    (canonical_bound_interval_1_to_6_5_finite O.toCanonical hr hlo hhi N hN)

end DrsConjecture
