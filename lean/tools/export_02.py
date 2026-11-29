"""Export exact pure-integer Lean 4 certificate data for [2/3, 7/9] (02_interval_2_3_to_7_9.json).

Uses ONLY Python standard library (`fractions`, `json`, `math`, `pathlib`, `sys`).
Generates `DrsConjecture/Certs/Interval_2_3_to_7_9.lean` with all 5 certificates,
`native_decide` leaf checks, and the full zero-sorry theorem `drs_bound_interval_2_3_to_7_9`.
"""
from __future__ import annotations

from fractions import Fraction as Q
from pathlib import Path
import json
import math
import sys

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT))
import tiny_kernel as tk  # noqa: E402


def fmt_int_array(vals: list[int]) -> str:
    return "#[" + ", ".join(str(v) for v in vals) + "]"


def fmt_int_matrix_lines(vals: list[int], cols: int, indent: str = "    ") -> str:
    s = " ".join(str(v) for v in vals)
    return f'parseIntArray "{s}"'


def export_fixed(name: str, cert: dict, n: int, loN: int, dlN: int, loD: int, rhoN: int, rhoD: int) -> str:
    lo = Q(loN, loD)
    dl = Q(dlN, loD)
    ws = [
        (tk.pt([Q(c) for c in reversed(num)]), tk.pt([Q(c) for c in reversed(den)]))
        for num, den in cert["rational_weights"]
    ]
    com = tk.plcm([d for _, d in ws])
    if sum(c * lo**i for i, c in enumerate(com)) < 0:
        com = [-c for c in com]
    com_s = tk.paff(com, lo, dl)
    w_s = [tk.paff(tk.pm(np, tk.pdm(com, dp)[0]), lo, dl) for np, dp in ws]

    Sw = 1
    for c in com_s:
        Sw = math.lcm(Sw, c.denominator)
    for wp in w_s:
        for c in wp:
            Sw = math.lcm(Sw, c.denominator)

    comI = [(c * Sw).numerator for c in com_s]
    rowsI: list[tuple[bool, int, int, list[int]]] = []
    for rn, wp in zip(cert["row_names"], w_s, strict=True):
        if not wp:
            continue
        typ, is_, js_ = rn.split(":")
        rowsI.append((typ == "f", int(is_), int(js_), [(c * Sw).numerator for c in wp]))

    degCom = max(0, len(comI) - 1)
    degW = max(0, *(len(wp) - 1 for _, _, _, wp in rowsI))
    degM = max(degCom, degW + 1)

    row_tokens = []
    for isF, ii, jj, wp in rowsI:
        b = 1 if isF else 0
        row_tokens.extend([b, ii, jj, len(wp), *wp])
    rows_str = " ".join(str(v) for v in row_tokens)
    com_str = " ".join(str(v) for v in comI)

    return (
        f"def {name} : FixedCertData where\n"
        f"  n := {n}\n"
        f"  loN := {loN}\n"
        f"  dlN := {dlN}\n"
        f"  loD := {loD}\n"
        f"  rhoN := {rhoN}\n"
        f"  rhoD := {rhoD}\n"
        f"  degCom := {degCom}\n"
        f"  degW := {degW}\n"
        f"  degM := {degM}\n"
        f'  comS := parseIntArray "{com_str}"\n'
        f'  rows := parseFixedRows "{rows_str}"\n'
    )


def export_corrected(name: str, cert: dict, n: int, ka: int, loN: int, dlN: int, loD: int, rhoN: int, rhoD: int) -> str:
    ws = [Q(w) for w in cert["weights"]]
    Sw = 1
    for w in ws:
        Sw = math.lcm(Sw, w.denominator)
    wsI = [(w * Sw).numerator for w in ws]

    M0q = [[Q(x) for x in r] for r in cert["matrices"]["M0"]]
    Msq = [[Q(x) for x in r] for r in cert["matrices"]["Ms"]]
    SM = 1
    for mat in (M0q, Msq):
        for row in mat:
            for x in row:
                SM = math.lcm(SM, x.denominator)
    M0I = [(x * SM).numerator for row in M0q for x in row]
    MsI = [(x * SM).numerator for row in Msq for x in row]

    def parse_pt(s: str) -> int:
        return 0 if s == "s" else int(s[1:]) + 1

    n_rows = len(cert["row_names"])
    row_tuples = []
    for idx_r, rn in enumerate(cert["row_names"]):
        typ, ls, rs = rn.split(":")
        mu0, mu1 = wsI[idx_r], wsI[n_rows + idx_r]
        if mu0 or mu1:
            b = 1 if typ == "f" else 0
            row_tuples.extend([b, parse_pt(ls), parse_pt(rs), mu0, mu1])
    rows_str = " ".join(str(v) for v in row_tuples)

    dim = 2 * n + 1
    return (
        f"def {name} : CorrectedCertData where\n"
        f"  n := {n}\n"
        f"  ka := {ka}\n"
        f"  loN := {loN}\n"
        f"  dlN := {dlN}\n"
        f"  loD := {loD}\n"
        f"  rhoN := {rhoN}\n"
        f"  rhoD := {rhoD}\n"
        f"  Sw := {Sw}\n"
        f"  SM := {SM}\n"
        f'  rows := parseLinkRows "{rows_str}"\n'
        f"  M0 := {fmt_int_matrix_lines(M0I, 2 * dim)}\n"
        f"  Ms := {fmt_int_matrix_lines(MsI, dim)}\n"
    )


def main() -> None:
    cert_path = REPO_ROOT / "certificates" / "02_interval_2_3_to_7_9.json"
    d2 = json.loads(cert_path.read_text(encoding="utf-8"))

    blocks = [
        "import DrsConjecture.CertEngine",
        "import DrsConjecture.OneStep",
        "",
        "namespace DrsConjecture",
        "",
        "section Interval_2_3_to_7_9",
        "",
        "/-! ### Exported Exact Pure-Integer Certificates from `02_interval_2_3_to_7_9.json` -/",
        "",
    ]

    for n in range(2, 6):
        blocks.append(export_fixed(f"cert_02_N{n}", d2[f"direct,11/6,2/3,7/9,{n}"], n, 6, 1, 9, 11, 6))
    blocks.append(export_corrected("cert_02_shifted6", d2["shifted,11/6,2/3,7/9,6"], 6, 4, 6, 1, 9, 11, 6))

    blocks.append(
        """/-! ### Decidable Integer Certificate Checks (Leaf Nodes) -/

theorem cert_02_N2_ok : checkFixedCert cert_02_N2 = true := by native_decide
theorem cert_02_N3_ok : checkFixedCert cert_02_N3 = true := by native_decide
theorem cert_02_N4_ok : checkFixedCert cert_02_N4 = true := by native_decide
theorem cert_02_N5_ok : checkFixedCert cert_02_N5 = true := by native_decide
theorem cert_02_shifted6_ok : checkCorrectedCert cert_02_shifted6 = true := by native_decide

/-! ### Complete End-to-End Theorem on `λ ∈ [2/3, 7/9]`, ALL `N ≥ 1`, ALL `0 < γL ≤ 2√2 - 1` -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact canonical bound on `λ ∈ [2/3, 7/9]` and `r ≤ 2√2 - 1` for ALL zero-based horizons `N : ℕ`. -/
theorem canonical_bound_interval_2_3_to_7_9 (C : CanonicalDrs H)
    (hr : C.r ≤ 2 * Real.sqrt 2 - 1) (hlo : 2 / 3 ≤ C.lam) (hhi : C.lam ≤ 7 / 9) (N : ℕ) :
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
  have hlo' : ((6 : ℤ) : ℝ) / ((9 : ℤ) : ℝ) ≤ C'.lam := by
    change (6 : ℝ) / 9 ≤ C.lam; linarith
  have hhi' : C'.lam ≤ (((6 + 1 : ℤ) : ℝ) / ((9 : ℤ) : ℝ)) := by
    change C.lam ≤ (7 : ℝ) / 9; linarith
  have hr_eq : C'.r = 11 / 6 := rfl
  match N with
  | 0 =>
    have h1 := canonical_one_step_bound C hr
    simpa using h1
  | 1 =>
    have h := fixedCert_sound cert_02_N2 cert_02_N2_ok C' hr' hlo' hhi'
    simpa [cert_02_N2, C', CanonicalDrs.widenSmooth] using h
  | 2 =>
    have h := fixedCert_sound cert_02_N3 cert_02_N3_ok C' hr' hlo' hhi'
    simpa [cert_02_N3, C', CanonicalDrs.widenSmooth] using h
  | 3 =>
    have h := fixedCert_sound cert_02_N4 cert_02_N4_ok C' hr' hlo' hhi'
    simpa [cert_02_N4, C', CanonicalDrs.widenSmooth] using h
  | 4 =>
    have h := fixedCert_sound cert_02_N5 cert_02_N5_ok C' hr' hlo' hhi'
    simpa [cert_02_N5, C', CanonicalDrs.widenSmooth] using h
  | n + 5 =>
    have hstart : W_pot C' 5 ≤ ‖C'.w 0‖ ^ 2 := by
      have h := correctedCert_sound_W cert_02_shifted6 cert_02_shifted6_ok rfl C' hr' hlo' hhi'
      simpa [cert_02_shifted6] using h
    have hstep : ∀ k ≥ 5, W_pot C' (k + 1) ≤ W_pot C' k := fun k hk =>
      shifted_tail_descent_mid C' hr_eq hlo hhi hk
    have hterm : 1 ≤ ((5 : ℕ) : ℝ) * C'.lam := by
      change 1 ≤ (5 : ℝ) * C.lam; linarith
    have hind := tail_induction_W C' (Or.inl hr_eq) hstart hstep hterm (show 5 ≤ n + 5 by omega)
    simpa [C', CanonicalDrs.widenSmooth] using hind

/-- Full Conjecture 5.1 on `λ ∈ [2/3, 7/9]`: holds for ALL real Hilbert spaces `H`,
ALL `0 < γ L ≤ 2√2 - 1`, and ALL horizons `N : ℕ` (zero-based, i.e. all one-based `N ≥ 1`). -/
theorem drs_bound_interval_2_3_to_7_9 (O : DrsOrbit H)
    (hr : O.γ * O.L ≤ 2 * Real.sqrt 2 - 1)
    (hlo : 2 / 3 ≤ O.lam) (hhi : O.lam ≤ 7 / 9) (N : ℕ) :
    O.f (O.y N) + O.g (O.y N) - (O.f O.s + O.g O.s)
      ≤ ‖O.w 0 - O.wStar‖ ^ 2 / (4 * O.γ * (1 + (N : ℝ) * O.lam)) := by
  have hcan := canonical_bound_interval_2_3_to_7_9 O.toCanonical hr hlo hhi N
  exact O.bound_of_canonical N hcan

end Interval_2_3_to_7_9

end DrsConjecture
"""
    )

    out_path = REPO_ROOT / "lean" / "DrsConjecture" / "Certs" / "Interval_2_3_to_7_9.lean"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(blocks), encoding="utf-8")
    print(f"Wrote {out_path} ({out_path.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
