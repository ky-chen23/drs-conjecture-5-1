"""Export the original row-name metadata and concrete semantic checks for bundle 05.

The mathematics and rational row generator live in PotentialLocalRows.lean;
this script only translates point names and selects the documented projections.
"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def tag(name):
    if name == "s":
        return ".origin"
    if name[:1] not in ("X", "Y") or not name[1:].isdigit():
        raise ValueError(f"Unrecognized point name: {name}")
    return (".x " if name[0] == "X" else ".y ") + name[1:]


def main():
    data = json.loads((ROOT / "certificates/05_interval_1_to_6_5.json").read_text(encoding="utf-8"))
    parts = ["import DrsConjecture.PotentialLocalRows"]
    for kind in ("Startup", "Descent", "Terminal"):
        for field in ("row0", "row1"):
            parts.append(f"import DrsConjecture.Certs.Potential05.{kind}_{field}")
    parts += ["", "namespace DrsConjecture", ""]
    for kind, base, n, dim, nv in (("startup", 6, 6, 15, 14), ("descent", 6, 2, 8, 7),
                                  ("terminal", 1, 1, 5, 4)):
        names = data[f"{kind}-{base}"]["row_names"]
        prefix = "potential05_" + kind
        specs = []
        for name in names:
            family, left, right = name.split(":")
            if family not in ("f", "g"):
                raise ValueError(f"Invalid interpolation family: {family}")
            specs.append(f"  ⟨{'true' if family == 'f' else 'false'}, {tag(left)}, {tag(right)}⟩")
        parts.append(f"def {prefix}_specs : Array PotentialLocalRowSpec := #[\n" + ",\n".join(specs) + "\n]\n")
        e = "startup05Coord" if kind == "startup" else "(Function.Embedding.refl _)"
        v = "startup05Value" if kind == "startup" else "(Function.Embedding.refl _)"
        atoms = nv + dim * dim
        row0, row1 = f"cert_05_{kind}_row0", f"cert_05_{kind}_row1"
        parts.append(f"""theorem {prefix}_rows_ok :
  allBelow {len(names)} (fun r => checkLocalPotentialRow {n} 1 (1/5) (11/6) 8800 {e} {v} {row0} {row1}
    (r * {atoms}) ({prefix}_specs.getD r ⟨false, .origin, .origin⟩)) = true := by native_decide
""")
        parts.append(f"""theorem {prefix}_rows_nonneg {{H : Type*}} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r = 11/6) (s : ℝ) (hlam : C.lam = 1 + s * (1/5))
    (r : Fin {len(names)}) :
    0 ≤ potentialDot {row0} (r.val * {atoms})
      (potentialAtoms (fun i => potentialValues C {n} ({v} i))
        (fun i => potentialBasis C {n} ({e} i)))
      + s * potentialDot {row1} (r.val * {atoms})
      (potentialAtoms (fun i => potentialValues C {n} ({v} i))
        (fun i => potentialBasis C {n} ({e} i))) := by
  have hc := (allBelow_iff.mp {prefix}_rows_ok) r.val r.isLt
  exact checkLocalPotentialRow_nonneg C {n} 1 (1/5) (11/6) 8800
    (by simpa using hr) (by norm_num) {e} {v}
    {row0} {row1} (r.val * {atoms})
    ({prefix}_specs.getD r.val ⟨false, .origin, .origin⟩) hc s (by simpa using hlam)
""")
    parts.append("end DrsConjecture\n")
    output = ROOT / "lean/DrsConjecture/Potential05Rows.lean"
    output.write_text("\n".join(parts), encoding="utf-8")
    print(f"Exported {output.name}")


if __name__ == "__main__":
    main()
