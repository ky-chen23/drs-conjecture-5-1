"""Export exact pure-integer Lean 4 certificate data for [1/3, 2/3] (01_interval_1_3_to_2_3.json).

Uses ONLY Python standard library (`fractions`, `json`, `math`, `pathlib`, `sys`).
Generates `DrsConjecture/Certs/Interval_1_3_to_2_3.lean` with all 15 certificates,
`native_decide` leaf checks, and the full zero-sorry theorem `drs_bound_interval_1_3_to_2_3`.
"""
from __future__ import annotations

from pathlib import Path
import json
import sys

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent))
from export_02 import export_corrected, export_fixed  # noqa: E402


def main() -> None:
    cert_path = REPO_ROOT / "certificates" / "01_interval_1_3_to_2_3.json"
    d1 = json.loads(cert_path.read_text(encoding="utf-8"))

    blocks = [
        "import DrsConjecture.CertEngine",
        "import DrsConjecture.OneStep",
        "",
        "namespace DrsConjecture",
        "",
        "section Interval_1_3_to_2_3",
        "",
        "/-! ### Exported Exact Pure-Integer Certificates from `01_interval_1_3_to_2_3.json` -/",
        "",
    ]

    # 1. [1/3, 1/2] = [2/6, 3/6]: direct N = 2..7
    for n in range(2, 8):
        blocks.append(
            export_fixed(
                f"cert_01_lo_N{n}",
                d1[f"direct,11/6,1/3,1/2,{n}"],
                n,
                2,
                1,
                6,
                11,
                6,
            )
        )

    # 2. [1/2, 2/3] = [3/6, 4/6]: direct N = 2..5
    for n in range(2, 6):
        blocks.append(
            export_fixed(
                f"cert_01_hi_N{n}",
                d1[f"direct,11/6,1/2,2/3,{n}"],
                n,
                3,
                1,
                6,
                11,
                6,
            )
        )

    # 3. [1/2, 2/3] = [3/6, 4/6]: scaled N = 6, 7 (ka = n - 1)
    for n in (6, 7):
        blocks.append(
            export_corrected(
                f"cert_01_hi_scaled{n}",
                d1[f"scaled,11/6,1/2,2/3,{n}"],
                n,
                n - 1,
                3,
                1,
                6,
                11,
                6,
            )
        )

    # 4. [1/3, 2/3] = [1/3, 2/3]: scaled N = 8, 9, 10 (ka = n - 1)
    for n in (8, 9, 10):
        blocks.append(
            export_corrected(
                f"cert_01_full_scaled{n}",
                d1[f"scaled,11/6,1/3,2/3,{n}"],
                n,
                n - 1,
                1,
                1,
                3,
                11,
                6,
            )
        )

    blocks.append(
        """/-! ### Decidable Integer Certificate Checks (Leaf Nodes) -/

theorem cert_01_lo_N2_ok : checkFixedCert cert_01_lo_N2 = true := by native_decide
theorem cert_01_lo_N3_ok : checkFixedCert cert_01_lo_N3 = true := by native_decide
theorem cert_01_lo_N4_ok : checkFixedCert cert_01_lo_N4 = true := by native_decide
theorem cert_01_lo_N5_ok : checkFixedCert cert_01_lo_N5 = true := by native_decide
theorem cert_01_lo_N6_ok : checkFixedCert cert_01_lo_N6 = true := by native_decide
theorem cert_01_lo_N7_ok : checkFixedCert cert_01_lo_N7 = true := by native_decide

theorem cert_01_hi_N2_ok : checkFixedCert cert_01_hi_N2 = true := by native_decide
theorem cert_01_hi_N3_ok : checkFixedCert cert_01_hi_N3 = true := by native_decide
theorem cert_01_hi_N4_ok : checkFixedCert cert_01_hi_N4 = true := by native_decide
theorem cert_01_hi_N5_ok : checkFixedCert cert_01_hi_N5 = true := by native_decide

theorem cert_01_hi_scaled6_ok : checkCorrectedCert cert_01_hi_scaled6 = true := by native_decide
theorem cert_01_hi_scaled7_ok : checkCorrectedCert cert_01_hi_scaled7 = true := by native_decide

theorem cert_01_full_scaled8_ok : checkCorrectedCert cert_01_full_scaled8 = true := by native_decide
theorem cert_01_full_scaled9_ok : checkCorrectedCert cert_01_full_scaled9 = true := by native_decide
theorem cert_01_full_scaled10_ok : checkCorrectedCert cert_01_full_scaled10 = true := by native_decide

/-! ### Complete End-to-End Theorem on `λ ∈ [1/3, 2/3]`, ALL `N ≥ 1`, ALL `0 < γL ≤ 2√2 - 1` -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact canonical bound on `λ ∈ [1/3, 2/3]` and `r ≤ 2√2 - 1` for ALL zero-based horizons `N : ℕ`. -/
theorem canonical_bound_interval_1_3_to_2_3 (C : CanonicalDrs H)
    (hr : C.r ≤ 2 * Real.sqrt 2 - 1) (hlo : 1 / 3 ≤ C.lam) (hhi : C.lam ≤ 2 / 3) (N : ℕ) :
    4 * (1 + (N : ℝ) * C.lam) * (C.f (C.y N) + C.g (C.y N)) ≤ ‖C.w 0‖ ^ 2 := by
  have hr_cap : C.r ≤ 11 / 6 := by
    have hlt : 2 * Real.sqrt 2 - 1 < 11 / 6 := by
      have hsq : (2 * Real.sqrt 2) ^ 2 < (17 / 6 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    exact le_trans hr (le_of_lt hlt)
  let C' := C.widenSmooth hr_cap
  have hr' : C'.r = ((11 : ℤ) : ℝ) / ((6 : ℤ) : ℝ) := by norm_num [C', CanonicalDrs.widenSmooth]
  have hr_eq : C'.r = 11 / 6 := rfl
  have hlo_full : ((1 : ℤ) : ℝ) / ((3 : ℤ) : ℝ) ≤ C'.lam := by
    norm_num [C', CanonicalDrs.widenSmooth]; linarith
  have hhi_full : C'.lam ≤ (((1 + 1 : ℤ) : ℝ) / ((3 : ℤ) : ℝ)) := by
    norm_num [C', CanonicalDrs.widenSmooth]; linarith
  match N with
  | 0 =>
    have h1 := canonical_one_step_bound C hr
    simpa using h1
  | 1 =>
    by_cases hmid : C.lam ≤ 1 / 2
    · have hlo' : ((2 : ℤ) : ℝ) / ((6 : ℤ) : ℝ) ≤ C'.lam := by change (2 : ℝ) / 6 ≤ C.lam; linarith
      have hhi' : C'.lam ≤ (((2 + 1 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) := by change C.lam ≤ (3 : ℝ) / 6; linarith
      have h := fixedCert_sound cert_01_lo_N2 cert_01_lo_N2_ok C' hr' hlo' hhi'
      simpa [cert_01_lo_N2, C', CanonicalDrs.widenSmooth] using h
    · have hlo' : ((3 : ℤ) : ℝ) / ((6 : ℤ) : ℝ) ≤ C'.lam := by change (3 : ℝ) / 6 ≤ C.lam; linarith
      have hhi' : C'.lam ≤ (((3 + 1 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) := by change C.lam ≤ (4 : ℝ) / 6; linarith
      have h := fixedCert_sound cert_01_hi_N2 cert_01_hi_N2_ok C' hr' hlo' hhi'
      simpa [cert_01_hi_N2, C', CanonicalDrs.widenSmooth] using h
  | 2 =>
    by_cases hmid : C.lam ≤ 1 / 2
    · have hlo' : ((2 : ℤ) : ℝ) / ((6 : ℤ) : ℝ) ≤ C'.lam := by change (2 : ℝ) / 6 ≤ C.lam; linarith
      have hhi' : C'.lam ≤ (((2 + 1 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) := by change C.lam ≤ (3 : ℝ) / 6; linarith
      have h := fixedCert_sound cert_01_lo_N3 cert_01_lo_N3_ok C' hr' hlo' hhi'
      simpa [cert_01_lo_N3, C', CanonicalDrs.widenSmooth] using h
    · have hlo' : ((3 : ℤ) : ℝ) / ((6 : ℤ) : ℝ) ≤ C'.lam := by change (3 : ℝ) / 6 ≤ C.lam; linarith
      have hhi' : C'.lam ≤ (((3 + 1 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) := by change C.lam ≤ (4 : ℝ) / 6; linarith
      have h := fixedCert_sound cert_01_hi_N3 cert_01_hi_N3_ok C' hr' hlo' hhi'
      simpa [cert_01_hi_N3, C', CanonicalDrs.widenSmooth] using h
  | 3 =>
    by_cases hmid : C.lam ≤ 1 / 2
    · have hlo' : ((2 : ℤ) : ℝ) / ((6 : ℤ) : ℝ) ≤ C'.lam := by change (2 : ℝ) / 6 ≤ C.lam; linarith
      have hhi' : C'.lam ≤ (((2 + 1 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) := by change C.lam ≤ (3 : ℝ) / 6; linarith
      have h := fixedCert_sound cert_01_lo_N4 cert_01_lo_N4_ok C' hr' hlo' hhi'
      simpa [cert_01_lo_N4, C', CanonicalDrs.widenSmooth] using h
    · have hlo' : ((3 : ℤ) : ℝ) / ((6 : ℤ) : ℝ) ≤ C'.lam := by change (3 : ℝ) / 6 ≤ C.lam; linarith
      have hhi' : C'.lam ≤ (((3 + 1 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) := by change C.lam ≤ (4 : ℝ) / 6; linarith
      have h := fixedCert_sound cert_01_hi_N4 cert_01_hi_N4_ok C' hr' hlo' hhi'
      simpa [cert_01_hi_N4, C', CanonicalDrs.widenSmooth] using h
  | 4 =>
    by_cases hmid : C.lam ≤ 1 / 2
    · have hlo' : ((2 : ℤ) : ℝ) / ((6 : ℤ) : ℝ) ≤ C'.lam := by change (2 : ℝ) / 6 ≤ C.lam; linarith
      have hhi' : C'.lam ≤ (((2 + 1 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) := by change C.lam ≤ (3 : ℝ) / 6; linarith
      have h := fixedCert_sound cert_01_lo_N5 cert_01_lo_N5_ok C' hr' hlo' hhi'
      simpa [cert_01_lo_N5, C', CanonicalDrs.widenSmooth] using h
    · have hlo' : ((3 : ℤ) : ℝ) / ((6 : ℤ) : ℝ) ≤ C'.lam := by change (3 : ℝ) / 6 ≤ C.lam; linarith
      have hhi' : C'.lam ≤ (((3 + 1 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) := by change C.lam ≤ (4 : ℝ) / 6; linarith
      have h := fixedCert_sound cert_01_hi_N5 cert_01_hi_N5_ok C' hr' hlo' hhi'
      simpa [cert_01_hi_N5, C', CanonicalDrs.widenSmooth] using h
  | 5 =>
    by_cases hmid : C.lam ≤ 1 / 2
    · have hlo' : ((2 : ℤ) : ℝ) / ((6 : ℤ) : ℝ) ≤ C'.lam := by change (2 : ℝ) / 6 ≤ C.lam; linarith
      have hhi' : C'.lam ≤ (((2 + 1 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) := by change C.lam ≤ (3 : ℝ) / 6; linarith
      have h := fixedCert_sound cert_01_lo_N6 cert_01_lo_N6_ok C' hr' hlo' hhi'
      simpa [cert_01_lo_N6, C', CanonicalDrs.widenSmooth] using h
    · have hlo' : ((3 : ℤ) : ℝ) / ((6 : ℤ) : ℝ) ≤ C'.lam := by change (3 : ℝ) / 6 ≤ C.lam; linarith
      have hhi' : C'.lam ≤ (((3 + 1 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) := by change C.lam ≤ (4 : ℝ) / 6; linarith
      have hV : V_pot C' 5 ≤ ‖C'.w 0‖ ^ 2 := by
        have h := correctedCert_sound_V cert_01_hi_scaled6 cert_01_hi_scaled6_ok rfl C' hr' hlo' hhi'
        simpa [cert_01_hi_scaled6] using h
      have ht : 1 ≤ ((5 : ℕ) : ℝ) * C'.lam := by change 1 ≤ (5 : ℝ) * C.lam; linarith
      have hterm := three_point_terminal_scaled C' (Or.inl hr_eq) ht
      exact le_trans (by simpa [C', CanonicalDrs.widenSmooth] using hterm)
        (by simpa [C', CanonicalDrs.widenSmooth] using hV)
  | 6 =>
    by_cases hmid : C.lam ≤ 1 / 2
    · have hlo' : ((2 : ℤ) : ℝ) / ((6 : ℤ) : ℝ) ≤ C'.lam := by change (2 : ℝ) / 6 ≤ C.lam; linarith
      have hhi' : C'.lam ≤ (((2 + 1 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) := by change C.lam ≤ (3 : ℝ) / 6; linarith
      have h := fixedCert_sound cert_01_lo_N7 cert_01_lo_N7_ok C' hr' hlo' hhi'
      simpa [cert_01_lo_N7, C', CanonicalDrs.widenSmooth] using h
    · have hlo' : ((3 : ℤ) : ℝ) / ((6 : ℤ) : ℝ) ≤ C'.lam := by change (3 : ℝ) / 6 ≤ C.lam; linarith
      have hhi' : C'.lam ≤ (((3 + 1 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) := by change C.lam ≤ (4 : ℝ) / 6; linarith
      have hV : V_pot C' 6 ≤ ‖C'.w 0‖ ^ 2 := by
        have h := correctedCert_sound_V cert_01_hi_scaled7 cert_01_hi_scaled7_ok rfl C' hr' hlo' hhi'
        simpa [cert_01_hi_scaled7] using h
      have ht : 1 ≤ ((6 : ℕ) : ℝ) * C'.lam := by change 1 ≤ (6 : ℝ) * C.lam; linarith
      have hterm := three_point_terminal_scaled C' (Or.inl hr_eq) ht
      exact le_trans (by simpa [C', CanonicalDrs.widenSmooth] using hterm)
        (by simpa [C', CanonicalDrs.widenSmooth] using hV)
  | 7 =>
    have hV : V_pot C' 7 ≤ ‖C'.w 0‖ ^ 2 := by
      have h := correctedCert_sound_V cert_01_full_scaled8 cert_01_full_scaled8_ok rfl C' hr' hlo_full hhi_full
      simpa [cert_01_full_scaled8] using h
    have ht : 1 ≤ ((7 : ℕ) : ℝ) * C'.lam := by change 1 ≤ (7 : ℝ) * C.lam; linarith
    have hterm := three_point_terminal_scaled C' (Or.inl hr_eq) ht
    exact le_trans (by simpa [C', CanonicalDrs.widenSmooth] using hterm)
      (by simpa [C', CanonicalDrs.widenSmooth] using hV)
  | 8 =>
    have hV : V_pot C' 8 ≤ ‖C'.w 0‖ ^ 2 := by
      have h := correctedCert_sound_V cert_01_full_scaled9 cert_01_full_scaled9_ok rfl C' hr' hlo_full hhi_full
      simpa [cert_01_full_scaled9] using h
    have ht : 1 ≤ ((8 : ℕ) : ℝ) * C'.lam := by change 1 ≤ (8 : ℝ) * C.lam; linarith
    have hterm := three_point_terminal_scaled C' (Or.inl hr_eq) ht
    exact le_trans (by simpa [C', CanonicalDrs.widenSmooth] using hterm)
      (by simpa [C', CanonicalDrs.widenSmooth] using hV)
  | n + 9 =>
    have hstart : V_pot C' 9 ≤ ‖C'.w 0‖ ^ 2 := by
      have h := correctedCert_sound_V cert_01_full_scaled10 cert_01_full_scaled10_ok rfl C' hr' hlo_full hhi_full
      simpa [cert_01_full_scaled10] using h
    have hstep : ∀ k ≥ 9, V_pot C' (k + 1) ≤ V_pot C' k := fun k hk =>
      scaled_tail_descent C' hr_eq hlo hhi hk
    have hterm : 1 ≤ ((9 : ℕ) : ℝ) * C'.lam := by
      change 1 ≤ (9 : ℝ) * C.lam; linarith
    have hind := tail_induction_V C' hr_eq hstart hstep hterm (show 9 ≤ n + 9 by omega)
    simpa [C', CanonicalDrs.widenSmooth] using hind

/-- Full Conjecture 5.1 on `λ ∈ [1/3, 2/3]`: holds for ALL real Hilbert spaces `H`,
ALL `0 < γ L ≤ 2√2 - 1`, and ALL horizons `N : ℕ` (zero-based, i.e. all one-based `N ≥ 1`). -/
theorem drs_bound_interval_1_3_to_2_3 (O : DrsOrbit H)
    (hr : O.γ * O.L ≤ 2 * Real.sqrt 2 - 1)
    (hlo : 1 / 3 ≤ O.lam) (hhi : O.lam ≤ 2 / 3) (N : ℕ) :
    O.f (O.y N) + O.g (O.y N) - (O.f O.s + O.g O.s)
      ≤ ‖O.w 0 - O.wStar‖ ^ 2 / (4 * O.γ * (1 + (N : ℝ) * O.lam)) := by
  have hcan := canonical_bound_interval_1_3_to_2_3 O.toCanonical hr hlo hhi N
  exact O.bound_of_canonical N hcan

end Interval_1_3_to_2_3

end DrsConjecture
"""
    )

    out_path = REPO_ROOT / "lean" / "DrsConjecture" / "Certs" / "Interval_1_3_to_2_3.lean"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(blocks), encoding="utf-8")
    print(f"Wrote {out_path} ({out_path.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
