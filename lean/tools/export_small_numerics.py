"""Export exact small-relaxation grids; all numerical leaves recompute in Lean.

The reference verifier supplies exact rational budgets and the adaptive prefix
partition. No floating-point values enter the exported files.
"""
from __future__ import annotations

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from verifier.small_relaxation import knots, triangular_budget, verify_endpoint_envelope

OUT = ROOT / "lean/DrsConjecture/Certs/SmallNumerics"


def q(x: Q | int) -> str:
    x = Q(x)
    return str(x.numerator) if x.denominator == 1 else f"({x.numerator} / {x.denominator})"


def listq(xs: list[Q]) -> str:
    chunks = [xs[i:i+32] for i in range(0,len(xs),32)]
    return "((Array.flatten #[\n  " + ",\n  ".join(
        "#[" + ", ".join(q(x) for x in chunk) + "]" for chunk in chunks
    ) + "\n] : Array ℚ).toList)"


def dyadic_knots(xs: list[Q], denominator: int) -> str:
    numerators = [x * denominator for x in xs]
    assert all(x.denominator == 1 for x in numerators)
    chunks = [numerators[i:i+32] for i in range(0, len(xs), 32)]
    return "((Array.flatten #[\n  " + ",\n  ".join(
        "#[" + ", ".join(str(x.numerator) for x in chunk) + "]" for chunk in chunks
    ) + f"\n] : Array ℕ).toList.map (fun n => (n : ℚ) / {denominator}))"


def write(name: str, content: str) -> None:
    path = OUT / f"{name}.lean"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")
    if path.stat().st_size > 150_000:
        raise RuntimeError(f"oversized data shard: {path}")


HEADER = """import DrsConjecture.SmallGrid

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace DrsConjecture.SmallNumerics.Certs

"""
FOOTER = "\nend DrsConjecture.SmallNumerics.Certs\n"


def band(which: int, lo: Q, high: Q, tau: Q, expected: Q, verify: bool) -> dict:
    r = Q(64, 35)
    c = Q(13, 4) * r / (1 + r)
    times = [Q(0), lo]
    while times[-1] < 64:
        times.append(min(Q(64), times[-1] * Q(9, 8)))
    lambdas = [lo]
    while lambdas[-1] < high:
        lambdas.append(min(high, lambdas[-1] * Q(65, 64)))
    timecells = list(zip(times, times[1:] + [None]))
    data = f"Band{which}Data"
    prefix = f"small_band{which}"
    write(data, HEADER + f"def {prefix}_time_knots : List ℚ := {listq(times)}\n\n" +
          f"def {prefix}_lambda_knots : List ℚ := {listq(lambdas)}\n\n" +
          f"def {prefix}_times := timeIntervals {prefix}_time_knots\n" +
          f"def {prefix}_lambdas := closedIntervals {prefix}_lambda_knots\n" +
          f"def {prefix}_bound : ℚ := {q(expected)}\n\n" +
          f"theorem {prefix}_time_cover : checkTimeCover 0 {prefix}_times = true := by native_decide\n\n" +
          f"theorem {prefix}_lambda_cover : checkClosedCover {q(lo)} {q(high)} {prefix}_lambdas = true := by native_decide\n\n" +
          f"theorem {prefix}_geometry : checkPrefixGeometry {prefix}_lambdas = true := by native_decide\n\n" +
          f"theorem {prefix}_lambda_bounds :\n    {prefix}_lambdas.all (fun ab => decide ({q(lo)} ≤ ab.1 ∧ ab.2 ≤ {q(high)})) = true := by native_decide\n\n" +
          f"theorem {prefix}_time_nonneg : {prefix}_times.all (fun tc => decide (0 ≤ tc.1)) = true := by native_decide\n\n" +
          f"theorem {prefix}_margin : {prefix}_bound ≤ 24/25 := by norm_num [{prefix}_bound]\n" + FOOTER)
    maximum = Q(0)
    for row, (a, b) in enumerate(zip(lambdas, lambdas[1:])):
        if verify:
            values = [triangular_budget(r, a, b, left, right, c, tau) for left, right in timecells]
            maximum = max(maximum, *values)
            assert max(values) <= expected
        print(f"band {which} row {row+1}/{len(lambdas)-1}", flush=True)
    if verify:
        assert maximum == expected, (maximum, expected)
    return {"rows": len(lambdas)-1, "times": len(times), "cells": (len(lambdas)-1)*len(times),
            "bound": str(expected), "python_verified": verify}


def prefix() -> dict:
    r, low, high = Q(64, 35), Q(1, 14), Q(1, 3)
    c, tau = Q(13, 4)*r/(1+r), Q(21, 20)*r
    expected = Q(99917957, 100000000)
    maximum = Q(0)
    count = 0
    for k in range(1, 43):
        pending, accepted = [(low, min(high, Q(3, k)))], []
        while pending:
            lo, hi = pending.pop()
            if hi/lo <= Q(65,64):
                value = triangular_budget(r, lo, hi, k*lo, k*hi, c, tau)
                if value < 1:
                    accepted.append((lo,hi))
                    maximum = max(maximum,value)
                    assert value <= expected
                    continue
            assert hi-lo > Q(1,10**6)
            mid = (lo+hi)/2
            pending += [(lo,mid),(mid,hi)]
        accepted.sort()
        assert accepted[0][0] == low and accepted[-1][1] == min(high,Q(3,k))
        assert all(b == c for (_,b),(c,_) in zip(accepted,accepted[1:]))
        count += len(accepted)
        name = f"small_prefix{k:02d}"
        data = "[\n  " + ",\n  ".join(f"({q(a)}, {q(b)})" for a,b in accepted) + "\n]"
        content = HEADER + f"def {name}_cells : List RationalInterval := {data}\n\n"
        content += (f"theorem {name}_cover : checkClosedCover {q(low)} {q(min(high,Q(3,k)))}\n"
                    f"    {name}_cells = true := by native_decide\n\n")
        content += f"theorem {name}_geometry : checkPrefixGeometry {name}_cells = true := by native_decide\n\n"
        content += (f"theorem {name}_checked : checkTriangularPrefix {q(r)} {q(c)} {q(tau)}\n"
                    f"    {q(expected)} {k} {name}_cells = true := by native_decide\n")
        write(f"Prefix{k:02d}",content+FOOTER)
        print(f"prefix k={k}: {len(accepted)} cells",flush=True)
    assert maximum == expected
    assert count == 2978
    return {"cells":count,"bound":str(maximum),"python_verified":True}


def endpoint() -> dict:
    checked = verify_endpoint_envelope()
    assert checked["worst_upper_bound"] == "3799923/4000000"
    horizon = knots(Q(128), Q(65,64), 256)
    mesh = sorted(set(knots(Q(1024),Q(129,128),512)+horizon))
    header = HEADER.replace("import DrsConjecture.SmallGrid", "import DrsConjecture.SmallGrid\nimport DrsConjecture.SmallEndpoint")
    write("EndpointData",header + f"def small_endpoint_mesh : List ℚ := {dyadic_knots(mesh,512)}\n\n" +
          f"def small_endpoint_horizon : List ℚ := {dyadic_knots(horizon,256)}\n\n" +
          "def small_endpoint_times := timeIntervals small_endpoint_horizon\n" +
          "def small_endpoint_bound : ℚ := 3799923/4000000\n\n" +
          "theorem small_endpoint_time_cover : checkTimeCover 0 small_endpoint_times = true := by native_decide\n\n" +
          "theorem small_endpoint_mesh_last : small_endpoint_mesh.getLastD 0 = 1024 := by native_decide\n\n" +
          "theorem small_endpoint_margin : small_endpoint_bound ≤ 24/25 := by norm_num [small_endpoint_bound]\n" + FOOTER)
    write("EndpointGeometry", "import DrsConjecture.Certs.SmallNumerics.EndpointData\n"
          "import DrsConjecture.SmallEndpointReplay\n\n"
          "set_option maxRecDepth 10000\nset_option maxHeartbeats 4000000\n\n"
          "namespace DrsConjecture.SmallNumerics.Certs\n\n" +
          f"theorem small_endpoint_global_checked :\n    checkEndpointGlobal ⟨11/6,1/64⟩ small_endpoint_mesh {len(mesh)-1} = true := by native_decide\n\n"
          "theorem small_endpoint_time_bounds :\n    small_endpoint_times.all (fun tc => decide (0 ≤ tc.1 ∧ "
          "(tc.2 = none → 128 ≤ tc.1))) = true := by native_decide\n" + FOOTER)
    endpoint_leaves(horizon, mesh)
    assert len(horizon)==440
    return {"time_cells":len(horizon),"mesh_points":len(mesh),"bound":"3799923/4000000", "python_verified":True}


def endpoint_leaves(horizon, mesh):
    indices = {x: i for i, x in enumerate(mesh)}
    counts = [indices[x] for x in horizon[1:] + [mesh[-1]]]
    head = ("import DrsConjecture.Certs.SmallNumerics.EndpointGeometry\n"
            "import DrsConjecture.SmallEndpointIndex\n\n"
            "namespace DrsConjecture.SmallNumerics.Certs\n\n")
    write("EndpointCounts", head + "def small_endpoint_counts : Array ℕ := #[\n  " +
          ",\n  ".join(", ".join(map(str, counts[i:i+24])) for i in range(0,len(counts),24)) +
          "\n]\n" + FOOTER)
    for chunk in range(44):
        write(f"EndpointCells{chunk:02d}", "import DrsConjecture.Certs.SmallNumerics.EndpointCounts\n\n"
              "namespace DrsConjecture.SmallNumerics.Certs\n\n" +
              f"theorem small_endpoint_chunk{chunk:02d} : checkEndpointChunk small_endpoint_mesh "
              f"small_endpoint_times small_endpoint_bound small_endpoint_counts {chunk} = true := by native_decide\n" + FOOTER)


def endpoint_aggregate():
    imports = "".join(f"import DrsConjecture.Certs.SmallNumerics.EndpointCells{i:02d}\n" for i in range(44))
    text = imports + """import Mathlib.Tactic.FinCases

namespace DrsConjecture.SmallNumerics.Certs

theorem small_endpoint_times_length : small_endpoint_times.length = 440 := by native_decide

theorem small_endpoint_chunks (i : Fin 44) : checkEndpointChunk small_endpoint_mesh
    small_endpoint_times small_endpoint_bound small_endpoint_counts i = true := by
  fin_cases i
"""
    text += "".join(f"  · exact small_endpoint_chunk{i:02d}\n" for i in range(44))
    text += """
theorem small_endpoint_checks (tc : ℚ × Option ℚ) (ht : tc ∈ small_endpoint_times) :
    let p : EndpointInput := ⟨⟨11/6,1/64⟩,small_endpoint_mesh,tc.1,tc.2⟩
    checkEndpointLe p small_endpoint_bound = true ∧ ∃ n, checkEndpointPrefix p n = true :=
  endpointChecks_of_chunks (chunks := 44) small_endpoint_times_length small_endpoint_chunks ht
"""
    write("EndpointAll", text + FOOTER)


def aggregates() -> None:
    for which, count in [(1,76),(2,24)]:
        p=f"small_band{which}"
        tau="16/7" if which==1 else "48/25"
        for first in range(0,count,8):
            group=first//8
            content=(f"import DrsConjecture.Certs.SmallNumerics.Band{which}Data\n\n"
              "set_option maxRecDepth 10000\nset_option maxHeartbeats 4000000\n\n"
              "namespace DrsConjecture.SmallNumerics.Certs\n\n")
            for row in range(first,min(first+8,count)):
                content+=(f"theorem {p}_row{row:02d}_checked :\n"
                  f"    checkTriangularBandRow (64/35) (208/99) ({tau})\n"
                  f"      ({p}_lambdas[{row}]!).1 ({p}_lambdas[{row}]!).2\n"
                  f"      {p}_bound {p}_times = true := by native_decide\n\n")
            write(f"Band{which}Rows{group:02d}",content+FOOTER)
        imports="".join(f"import DrsConjecture.Certs.SmallNumerics.Band{which}Rows{i:02d}\n" for i in range((count+7)//8))
        text=imports+"import Mathlib.Tactic.FinCases\n\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 10000\n\nnamespace DrsConjecture.SmallNumerics.Certs\n\n"
        text += f"theorem {p}_length : {p}_lambdas.length = {count} := by native_decide\n\n"
        text += (f"theorem {p}_all_rows (i : Fin {count}) :\n"
                 f"    checkTriangularBandRow (64/35) (208/99) ({tau})\n"
                 f"      ({p}_lambdas[i.val]!).1 ({p}_lambdas[i.val]!).2\n"
                 f"      {p}_bound {p}_times = true := by\n  fin_cases i\n")
        text += "".join(f"  · exact {p}_row{i:02d}_checked\n" for i in range(count))
        text += (f"\ntheorem {p}_all_cells (cell : RationalInterval) (hc : cell ∈ {p}_lambdas) :\n"
                 f"    checkTriangularBandRow (64/35) (208/99) ({tau})\n"
                 f"      cell.1 cell.2 {p}_bound {p}_times = true := by\n"
                 f"  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hc\n"
                 f"  have h := {p}_all_rows ⟨i, by simpa [{p}_length] using hi⟩\n"
                 f"  simpa only [getElem!_pos {p}_lambdas i hi, heq] using h\n")
        write(f"Band{which}All",text+FOOTER)
    imports="".join(f"import DrsConjecture.Certs.SmallNumerics.Prefix{i:02d}\n" for i in range(1,43))
    text=imports+"import Mathlib.Tactic.FinCases\n\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 10000\n\nnamespace DrsConjecture.SmallNumerics.Certs\n\n"
    text+="def small_prefix_cells : ℕ → List RationalInterval\n"
    text+="".join(f"  | {i} => small_prefix{i:02d}_cells\n" for i in range(1,43))+"  | _ => []\n\n"
    text+="def small_prefix_upper : ℕ → ℚ\n"
    text+="".join(f"  | {i} => {q(min(Q(1,3),Q(3,i)))}\n" for i in range(1,43))+"  | _ => 0\n\n"
    text+=("theorem small_prefix_upper_eq (k : Fin 42) :\n"
           "    small_prefix_upper (k.val+1) = min (1/3) (3/((k.val+1 : ℕ) : ℚ)) := by\n"
           "  fin_cases k <;> norm_num [small_prefix_upper]\n\n")
    text+=("theorem small_prefix_all_checked (k : Fin 42) :\n"
           "    checkTriangularPrefix (64/35) (208/99) (48/25) (99917957/100000000)\n"
           "      (k.val+1) (small_prefix_cells (k.val+1)) = true := by\n  fin_cases k\n")
    text+="".join(f"  · exact small_prefix{i:02d}_checked\n" for i in range(1,43))
    text+=("\ntheorem small_prefix_all_cover (k : Fin 42) :\n"
           "    checkClosedCover (1/14) (small_prefix_upper (k.val+1))\n"
           "      (small_prefix_cells (k.val+1)) = true := by\n  fin_cases k\n")
    text+="".join(f"  · exact small_prefix{i:02d}_cover\n" for i in range(1,43))
    text+=("\ntheorem small_prefix_all_geometry (k : Fin 42) :\n"
           "    checkPrefixGeometry (small_prefix_cells (k.val+1)) = true := by\n  fin_cases k\n")
    text+="".join(f"  · exact small_prefix{i:02d}_geometry\n" for i in range(1,43))
    write("PrefixAll",text+FOOTER)
    endpoint_aggregate()


def main() -> None:
    parser=argparse.ArgumentParser()
    parser.add_argument("--part",choices=["band1","band2","prefix","endpoint","aggregates","all"],default="all")
    parser.add_argument("--skip-band-python",action="store_true",help="defer reference recomputation to final audit")
    args=parser.parse_args()
    audit={}
    if args.part in ("band1","all"):
        audit["band1"]=band(1,Q(1,64),Q(1,20),Q(16,7),Q(90760411,100000000),not args.skip_band_python)
    if args.part in ("band2","all"):
        audit["band2"]=band(2,Q(1,20),Q(1,14),Q(48,25),Q(4738913,5000000),not args.skip_band_python)
    if args.part in ("prefix","all"):
        audit["prefix"]=prefix()
    if args.part in ("endpoint","all"):
        audit["endpoint"]=endpoint()
    aggregates()
    path=ROOT/"lean/tools/small_numerics_audit.json"
    old=json.loads(path.read_text()) if path.exists() else {}
    old.update(audit)
    path.write_text(json.dumps(old,indent=2)+"\n")


if __name__=="__main__":
    main()
