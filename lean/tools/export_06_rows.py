"""Generate bundle 06's trajectory-semantic row checks in seven small modules."""
from pathlib import Path
import json
from fractions import Fraction as Q

from export_05_rows import tag

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "lean/DrsConjecture/Certs/Potential06"


def rat(q):
    q = Q(q)
    return str(q.numerator) if q.denominator == 1 else f"({q.numerator}/{q.denominator})"


def emit(kind, base, data):
    suffix = "" if kind == "terminal" else str(base)
    stem = kind.capitalize() + suffix
    prefix = "potential06_" + kind + suffix
    cn = "cert_06_" + kind + suffix
    n = base if kind == "startup" else (1 if kind == "terminal" else 2)
    dim, nv, scale = data["dim"], data["nv"], data["scale"]
    lo, dl, rho = rat(data["lo"]), rat(Q(data["hi"]) - Q(data["lo"])), rat(data["rho"])
    specs = []
    for name in data["row_names"]:
        family, left, right = name.split(":")
        assert family in ("f", "g")
        specs.append(f"  ⟨{'true' if family == 'f' else 'false'}, {tag(left)}, {tag(right)}⟩")
    lines = ["import DrsConjecture.PotentialLocalRows", "import DrsConjecture.Potential06Projection",
             f"import DrsConjecture.Certs.Potential06.{stem}_row0",
             f"import DrsConjecture.Certs.Potential06.{stem}_row1", "", "namespace DrsConjecture", ""]
    e, v = "(Function.Embedding.refl _)", "(Function.Embedding.refl _)"
    if kind == "startup":
        e, v = prefix + "_coord", prefix + "_value"
        assert data["coord_indices"] == [*range(n+2), 3*n+1, *range(n+2, 2*n+2)]
        assert data["fv_indices"] == [*range(n+1), 2*n, *range(2*n+1, 3*n+1)]
    lines.append(f"def {prefix}_specs : Array PotentialLocalRowSpec := #[\n" + ",\n".join(specs) + "\n]\n")
    atoms, nr = nv + dim * dim, len(specs)
    lines.append(f"""theorem {prefix}_rows_ok :
  allBelow {nr} (fun r => checkLocalPotentialRow {n} {lo} {dl} {rho} {scale} {e} {v}
    {cn}_row0 {cn}_row1 (r * {atoms})
    ({prefix}_specs.getD r ⟨false, .origin, .origin⟩)) = true := by native_decide

theorem {prefix}_rows_nonneg {{H : Type*}} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r = {rho}) (s : ℝ) (hlam : C.lam = {lo} + s * {dl})
    (r : Fin {nr}) :
    0 ≤ potentialDot {cn}_row0 (r.val * {atoms})
      (potentialAtoms (fun i => potentialValues C {n} ({v} i))
        (fun i => potentialBasis C {n} ({e} i)))
      + s * potentialDot {cn}_row1 (r.val * {atoms})
      (potentialAtoms (fun i => potentialValues C {n} ({v} i))
        (fun i => potentialBasis C {n} ({e} i))) := by
  have hc := (allBelow_iff.mp {prefix}_rows_ok) r.val r.isLt
  exact checkLocalPotentialRow_nonneg C {n} {lo} {dl} {rho} {scale}
    (by simpa using hr) (by norm_num) {e} {v}
    {cn}_row0 {cn}_row1 (r.val * {atoms})
    ({prefix}_specs.getD r.val ⟨false, .origin, .origin⟩) hc s (by simpa using hlam)

end DrsConjecture
""")
    path = OUT / (stem + "Rows.lean")
    path.write_text("\n".join(lines), encoding="utf-8")
    return path.stem


def main():
    data = json.loads((ROOT / "lean/.lake/potential/potential_06_integer.json").read_text(encoding="utf-8"))
    if "links" in data:
        data = data["links"]
    projections = ["import DrsConjecture.PotentialProjection", "", "namespace DrsConjecture", ""]
    for key, cert in data.items():
        kind, _, _, _, base = key.split(",")
        if kind != "startup":
            continue
        n = int(base)
        for role, reduced, full, indices in (
                ("coord", cert["dim"], 3*n+2, cert["coord_indices"]),
                ("value", cert["nv"], 3*n+1, cert["fv_indices"])):
            if role == "coord":
                expr = f"if i.val < {n+2} then i.val else if i.val = {n+2} then {3*n+1} else i.val - 1"
                expected = [i if i < n+2 else 3*n+1 if i == n+2 else i-1 for i in range(reduced)]
            else:
                expr = f"if i.val < {n+1} then i.val else i.val + {n-1}"
                expected = [i if i < n+1 else i+n-1 for i in range(reduced)]
            assert expected == indices
            projections.append(f"def potential06_startup{n}_{role} : Fin {reduced} ↪ Fin {full} where\n"
                               f"  toFun := fun i => ⟨{expr}, by split_ifs <;> omega⟩\n  inj' := by decide\n")
    projections.append("end DrsConjecture\n")
    (ROOT / "lean/DrsConjecture/Potential06Projection.lean").write_text(
        "\n".join(projections), encoding="utf-8")
    modules = []
    for key, cert in data.items():
        kind, _, _, _, base = key.split(",")
        if kind == "direct":
            continue
        modules.append(emit(kind, int(base), cert))
    (ROOT / "lean/DrsConjecture/Potential06Rows.lean").write_text(
        "\n".join("import DrsConjecture.Certs.Potential06." + m for m in modules) + "\n", encoding="utf-8")
    print("Exported", len(modules), "semantic row modules")


if __name__ == "__main__":
    main()
