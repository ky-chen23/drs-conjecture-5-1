"""Export finite prefixes for bundles 03 and 07/08, one certificate per module.

Runs exact Python replay before producing Lean. This script does not build Lean.
"""
from fractions import Fraction as Q
from math import lcm
import json

from export_02 import export_fixed, REPO_ROOT, tk


def rat(q):
    q = Q(q)
    return str(q.numerator) if q.denominator == 1 else f"({q.numerator}/{q.denominator})"


def emit_cell(bundle, n, cell, lo, hi, cert):
    rho = Q(373, 204)
    tk.check_fixed(f"N{n}", cert, lo, hi, rho)
    den = lcm(lo.denominator, hi.denominator)
    ln, dn = int(lo * den), int((hi - lo) * den)
    name = f"cert_{bundle}_N{n}_cell{cell}"
    stem = f"N{n}Cell{cell}"
    directory = REPO_ROOT / "lean/DrsConjecture/Certs" / f"Finite{bundle}"
    directory.mkdir(parents=True, exist_ok=True)
    source = f"""import DrsConjecture.CertEngine

namespace DrsConjecture

{export_fixed(name, cert, n, ln, dn, den, 373, 204)}
theorem {name}_ok : checkFixedCert {name} = true := by native_decide

theorem canonical_{name} {{H : Type*}} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r ≤ 373 / 204)
    (hlo : {rat(lo)} ≤ C.lam) (hhi : C.lam ≤ {rat(hi)}) :
    4 * (1 + ({n-1} : ℝ) * C.lam) * (C.f (C.y {n-1}) + C.g (C.y {n-1})) ≤ ‖C.w 0‖ ^ 2 := by
  let C' := C.widenSmooth hr
  have hr' : C'.r = ((373 : ℤ) : ℝ) / ((204 : ℤ) : ℝ) := by
    norm_num [C', CanonicalDrs.widenSmooth]
  have hlo' : (({ln} : ℤ) : ℝ) / (({den} : ℤ) : ℝ) ≤ C'.lam := by
    change ({ln} : ℝ) / {den} ≤ C.lam
    norm_num at hlo ⊢
    exact hlo
  have hhi' : C'.lam ≤ ((({ln} + {dn} : ℤ) : ℝ) / (({den} : ℤ) : ℝ)) := by
    change C.lam ≤ _
    norm_num at hhi ⊢
    exact hhi
  have h := fixedCert_sound {name} {name}_ok C' hr' hlo' hhi'
  simpa [{name}, C', CanonicalDrs.widenSmooth] using h

end DrsConjecture
"""
    path = directory / (stem + ".lean")
    path.write_text(source, encoding="utf-8")
    if path.stat().st_size > 150_000:
        raise ValueError(f"Oversized certificate shard: {path}")
    return f"DrsConjecture.Certs.Finite{bundle}.{stem}", "canonical_" + name


def choose_cells(cells, depth=0):
    """Lean proof of the current fixed-horizon goal by interval subdivision."""
    if len(cells) == 1:
        return [f"exact {cells[0][2]} C hr_cap (by linarith) (by linarith)"]
    lo, hi, theorem = cells[0]
    key = f"hcell{depth}"
    lines = [f"by_cases {key} : C.lam ≤ {rat(hi)}",
             f"· exact {theorem} C hr_cap (by linarith) {key}", "·"]
    lines += ["  " + line for line in choose_cells(cells[1:], depth+1)]
    return lines


def emit_glue(interval, lower, upper, imports, cells, golden=False):
    name = "canonical_bound_interval_" + interval + "_finite"
    lines = [*map(lambda module: "import " + module, imports), "import DrsConjecture.OneStep"]
    if golden:
        lines.append("import DrsConjecture.TwoStepGolden")
    lines += ["", "namespace DrsConjecture", "",
              f"theorem {name} {{H : Type*}} [NormedAddCommGroup H] [InnerProductSpace ℝ H]",
              "    (C : CanonicalDrs H) (hr : C.r ≤ 2 * Real.sqrt 2 - 1)",
              f"    (hlo : {lower} ≤ C.lam) (hhi : C.lam ≤ {upper}) (N : ℕ) (hN : N ≤ 8) :",
              "    4 * (1 + (N : ℝ) * C.lam) * (C.f (C.y N) + C.g (C.y N)) ≤ ‖C.w 0‖ ^ 2 := by",
              "  have hr_cap : C.r ≤ 373 / 204 := le_trans hr (le_of_lt r_star_lt_373_204)"]
    if golden:
        lines.append("  have hupper : C.lam ≤ (81 : ℝ) / 50 := le_trans hhi (le_of_lt phi_lt_81_50)")
    lines += ["  match N with", "  | 0 => simpa using canonical_one_step_bound C hr"]
    for n in range(2, 10):
        lines.append(f"  | {n-1} =>")
        lines.append("    norm_num only [Nat.cast_ofNat, Nat.cast_one]")
        if golden and n == 2:
            lines += ["    by_cases hsplit : C.lam ≤ 37 / 25",
                      f"    · exact {cells[n][0][2]} C hr_cap hlo hsplit",
                      "    · simpa using canonical_two_step_golden_bound C hr_cap (by linarith) hhi"]
        else:
            lines += ["    " + line for line in choose_cells(cells[n])]
    lines += ["  | n + 9 => omega", "",
              f"theorem drs_bound_interval_{interval}_finite {{H : Type*}} [NormedAddCommGroup H] [InnerProductSpace ℝ H]",
              "    (O : DrsOrbit H) (hr : O.γ * O.L ≤ 2 * Real.sqrt 2 - 1)",
              f"    (hlo : {lower} ≤ O.lam) (hhi : O.lam ≤ {upper}) (N : ℕ) (hN : N ≤ 8) :",
              "    O.f (O.y N) + O.g (O.y N) - (O.f O.s + O.g O.s) ≤",
              "      ‖O.w 0 - O.wStar‖ ^ 2 / (4 * O.γ * (1 + (N : ℝ) * O.lam)) := by",
              f"  exact O.bound_of_canonical N ({name} O.toCanonical hr hlo hhi N hN)",
              "", "end DrsConjecture", ""]
    path = REPO_ROOT / "lean/DrsConjecture/Certs" / ("Interval_" + interval + "_Finite.lean")
    path.write_text("\n".join(lines), encoding="utf-8")


def main():
    c03 = json.loads((REPO_ROOT / "certificates/03_interval_7_9_to_1_prefix.json").read_text())
    c07 = json.loads((REPO_ROOT / "certificates/07_interval_7_5_to_phi_base.json").read_text())
    c08 = json.loads((REPO_ROOT / "certificates/08_interval_7_5_to_phi_split.json").read_text())
    imports, cells = [], {}
    for n in range(2, 10):
        ends = [Q(7,9), Q(8,9), Q(1)] if n < 9 else [Q(7,9), Q(5,6), Q(8,9), Q(17,18), Q(1)]
        cells[n] = []
        for idx, (lo, hi, cert) in enumerate(zip(ends[:-1], ends[1:], c03[f"N{n}"], strict=True)):
            module, theorem = emit_cell("03", n, idx, lo, hi, cert)
            imports.append(module)
            cells[n].append((lo, hi, theorem))
    emit_glue("7_9_to_1", "7 / 9", "1", imports, cells)
    print("Exported bundle 03: 18 finite certificate shards and interval glue", flush=True)
    imports, cells = [], {}
    for n in range(2, 10):
        ends = ([Q(7,5), Q(37,25)] if n == 2 else [Q(7,5), Q(81,50)] if n <= 5 else
                [Q(7,5), Q(3,2), Q(81,50)] if n <= 8 else [Q(7,5), Q(3,2), Q(39,25), Q(81,50)])
        certs = ([c07[f"N{n}"]] if n <= 5 else c07[f"N{n}"] if n <= 7 else c08[f"N{n}"])
        cells[n] = []
        for idx, (lo, hi, cert) in enumerate(zip(ends[:-1], ends[1:], certs, strict=True)):
            module, theorem = emit_cell("07", n, idx, lo, hi, cert)
            imports.append(module)
            cells[n].append((lo, hi, theorem))
    emit_glue("7_5_to_phi", "7 / 5", "(1 + Real.sqrt 5) / 2", imports, cells, golden=True)
    print("Exported bundles 07/08: 13 finite certificate shards and golden interval glue", flush=True)


if __name__ == "__main__":
    main()
