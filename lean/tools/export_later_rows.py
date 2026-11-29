"""Emit row semantics and local inequalities for potential bundles 04, 07, 08."""
import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

from export_05_rows import tag
from export_06_rows import rat

ROOT = Path(__file__).resolve().parents[2]


def emit(bundle, rec, data):
    group, stem = rec["data_module"].rsplit(".", 1)
    out = ROOT / "lean/DrsConjecture/Certs" / Path(*group.split("."))
    out.mkdir(parents=True, exist_ok=True)
    name = rec["name"]
    prefix = name.replace("cert_", "potential")
    kind, base = data["kind"], data["base"]
    n = base if kind == "startup" else 1 if kind == "terminal" else 2
    dim, nv, scale, ws = data["dim"], data["nv"], data["scale"], data["weightScale"]
    lo, dl, rho = rat(data["lo"]), rat(Q(data["hi"]) - Q(data["lo"])), rat(data["rho"])
    e = f"potential{bundle}_startup10_coord" if kind == "startup" else "(Function.Embedding.refl _)"
    v = f"potential{bundle}_startup10_value" if kind == "startup" else "(Function.Embedding.refl _)"
    fv = f"(fun i => potentialValues C {n} ({v} i))" if kind == "startup" else f"(potentialValues C {n})"
    u = f"(fun i => potentialBasis C {n} ({e} i))" if kind == "startup" else f"(potentialBasis C {n})"
    atoms, nr = nv + dim * dim, len(data["row_names"])
    specs = []
    for row in data["row_names"]:
        family, left, right = row.split(":")
        specs.append(f"  ⟨{'true' if family == 'f' else 'false'}, {tag(left)}, {tag(right)}⟩")
    rows = f"""import DrsConjecture.PotentialLocalRows
import DrsConjecture.PotentialLaterProjection
import DrsConjecture.Certs.{group}.{stem}_row0
import DrsConjecture.Certs.{group}.{stem}_row1

namespace DrsConjecture

def {prefix}_specs : Array PotentialLocalRowSpec := #[
{','.join(chr(10)+x for x in specs)}
]

theorem {prefix}_rows_ok :
  allBelow {nr} (fun r => checkLocalPotentialRow {n} {lo} {dl} {rho} {scale} {e} {v}
    {name}_row0 {name}_row1 (r * {atoms})
    ({prefix}_specs.getD r ⟨false, .origin, .origin⟩)) = true := by native_decide

theorem {prefix}_rows_nonneg {{H : Type*}} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r = {rho}) (s : ℝ) (hlam : C.lam = {lo} + s * {dl})
    (r : Fin {nr}) :
    0 ≤ potentialDot {name}_row0 (r.val * {atoms}) (potentialAtoms {fv} {u})
      + s * potentialDot {name}_row1 (r.val * {atoms}) (potentialAtoms {fv} {u}) := by
  have hc := (allBelow_iff.mp {prefix}_rows_ok) r.val r.isLt
  exact checkLocalPotentialRow_nonneg C {n} {lo} {dl} {rho} {scale}
    (by simpa using hr) (by norm_num) {e} {v} {name}_row0 {name}_row1
    (r.val * {atoms}) ({prefix}_specs.getD r.val ⟨false, .origin, .origin⟩) hc s (by simpa using hlam)

end DrsConjecture
"""
    (out / (stem + "Rows.lean")).write_text(rows, encoding="utf-8")
    k = str(base) if kind in ("startup", "bridge") else f"({rec['terminal_start'] if kind == 'terminal' else base}+t)"
    pot = f"U_redistributed_at C {rat(rec['p'])} {rat(rec['q'])}" if bundle == "04" else "U_over_at C"
    delta, ndelta = rat(rec["delta"]), rat(rec["next_delta"])
    current_index = n - 1 if kind == "startup" else 0
    energy = f"({pot} {k} {current_index} + {delta} * ‖C.a {current_index}‖^2)"
    if kind == "startup":
        conclusion = f"{energy} ≤ ‖C.w 0‖^2"
    elif kind in ("bridge", "descent"):
        conclusion = f"({pot} ({k}+1) 1 + {ndelta} * ‖C.a 1‖^2) ≤ {energy}"
    else:
        conclusion = f"4*(1+({k}-1)*C.lam)*(C.f (C.y 0)+C.g (C.y 0)) ≤ {energy}"
    time = "0" if kind in ("startup", "bridge") else "t"
    degree = 0 if time == "0" else 2
    args = "{s : ℝ}" if degree == 0 else "{t s : ℝ} (ht : 0 ≤ t)"
    checks = "hs0 hs1" if degree == 0 else "ht hs0 hs1"
    targetargs = "C s hlam" if degree == 0 else "C t s hlam"
    gram = f"(fun b => by simpa only [Fin.val_zero, zero_mul, zero_add] using {name}_remainder_gram {fv} {u} 0 b)" if degree == 0 else f"({name}_remainder_gram {fv} {u})"
    sound = f"""import DrsConjecture.PotentialCertificate
import DrsConjecture.Certs.{group}.{stem}Rows
import DrsConjecture.Certs.{group}.{stem}_Replay
import DrsConjecture.Certs.{group}.{stem}Remainder
import DrsConjecture.Certs.{group}.{stem}Target

namespace DrsConjecture

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem {prefix}_local {{H : Type*}} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r = {rho})
    {args} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlam : C.lam = {lo} + s * {dl}) :
    {conclusion} := by
  have hc := potentialCert{degree}_sound {name}_replay {name}_psd
    {name}_replay_ok {name}_psd_ok (potentialAtoms {fv} {u}) {u}
    {name}_remainder_scale_pos {checks}
  dsimp only [{name}_replay] at hc
  have h := hc (fun r => {prefix}_rows_nonneg C hr s hlam r) {gram}
  change 0 ≤ potentialEval (fun a b => potentialDot {name}_target
    ((a.val*3+b.val)*{atoms}) (potentialAtoms {fv} {u})) {time} s at h
  rw [{name}_target_realizes {targetargs}] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by norm_num : (0:ℝ) < {scale}*{ws}))

end DrsConjecture
"""
    (out / (stem + "Sound.lean")).write_text(sound, encoding="utf-8")
    return group + "." + stem + "Sound"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundles", nargs="*", default=["04", "07", "08"])
    for bundle in parser.parse_args().bundles:
        audit = json.loads((ROOT / f"lean/tools/potential_{bundle}_audit.json").read_text(encoding="utf-8"))["links"]
        models = json.loads((ROOT / f"lean/.lake/potential/{bundle}_integer.json").read_text(encoding="utf-8"))["links"]
        modules = [emit(bundle, rec, models[rec["key"]]) for rec in audit]
        if bundle == "04":
            (ROOT / "lean/DrsConjecture/Potential04Sound.lean").write_text(
                "\n".join("import DrsConjecture.Certs." + module for module in modules) + "\n", encoding="utf-8")
        print(f"Generated bundle {bundle}: {len(modules)} row modules and local soundness wrappers", flush=True)


if __name__ == "__main__":
    main()
