#!/usr/bin/env python3
"""Check the axioms of the main results (standard library only; run `lake build` first).

Runs `#print axioms` on the theorems named in `Comparator/Main/comparator.json` and `Comparator/Model/comparator.json`,
imported from the two Solution files, and on all theorems in the table `doc/correspondence.md`. Every theorem must be reported, with no axiom other than `propext`,
`Classical.choice` and `Quot.sound`.

Exit status: 0 PASS, 1 FAIL.
"""
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(path: Path, names: list[str]) -> bool:
    run = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True)
    out = run.stdout + run.stderr
    found = {m[1]: {a.strip() for a in m[2].split(",") if a.strip()}
             for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)}
    found.update({m[1]: set() for m in re.finditer(r"'([^']+)' does not depend on any axioms", out)})
    good = run.returncode == 0 and bool(names)
    for name in names:
        passed = name in found and found[name] <= ALLOWED
        good &= passed
        print("ok  " if passed else "FAIL", name, sorted(found[name]) if name in found else "not reported")
    if run.returncode:
        print(out)
    return good


def main() -> int:
    good = True
    with tempfile.TemporaryDirectory() as tmp:
        for top in ("Main", "Model"):
            data = json.loads((ROOT / "Comparator" / top / "comparator.json").read_text(encoding="utf-8"))
            names = data["theorem_names"]
            file = Path(tmp) / f"{top}.lean"
            file.write_text(f"import {data['solution_module']}\n" + "".join(f"#print axioms {n}\n" for n in names), encoding="utf-8")
            good &= check(file, names)
        table = json.loads((ROOT / "scripts" / "results.json").read_text(encoding="utf-8"))
        names = [n for row in table for n in row["theorems"]]
        file = Path(tmp) / "Results.lean"
        file.write_text("".join(f"import {m}\n" for m in sorted({m for row in table for m in row["modules"]}))
                        + "".join(f"#print axioms {n}\n" for n in names), encoding="utf-8")
        good &= check(file, names)
    print("check-axioms:", "PASS" if good else "FAIL")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
