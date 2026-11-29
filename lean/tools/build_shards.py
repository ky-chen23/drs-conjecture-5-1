"""Build local dependencies in small Lake batches for memory-limited runners."""
import argparse
from graphlib import TopologicalSorter
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^import (DrsConjecture(?:\.\w+)*)\s*$", re.MULTILINE)


def build(targets, jobs):
    graph = TopologicalSorter()
    pending = list(targets)
    seen = set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        source = ROOT.joinpath(*name.split(".")).with_suffix(".lean")
        imports = IMPORT.findall(source.read_text(encoding="utf-8-sig"))
        graph.add(name, *imports)
        seen.add(name)
        pending.extend(imports)

    graph.prepare()
    while graph.is_active():
        ready = sorted(graph.get_ready())
        for i in range(0, len(ready), jobs):
            batch = ready[i:i + jobs]
            # A leading + selects the module even when the library shares its name.
            subprocess.run(["lake", "--wfail", "build", *("+" + name for name in batch)],
                           cwd=ROOT, check=True)
        graph.done(*ready)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", nargs="*", default=["DrsConjecture"])
    parser.add_argument("--jobs", type=int, choices=range(1, 9), default=2)
    args = parser.parse_args()
    build(args.targets, args.jobs)
