#!/usr/bin/env python3
"""Check the Lean sources (standard library only; no build is needed).

* No `sorry`, `sorryAx`, `admit`, `stop`, `axiom`, `native_decide`, `maxHeartbeats`, `debug.skipKernelTC`,
  `implemented_by`, `unsafe` or `#exit` in code. Comments and strings are ignored. The exemption is one `sorry` for each
  theorem of the three Challenge files, where the theorems are stated without proofs.
* In the folders `Main`, `Model` and `Selection` of `Comparator/`, `comparator.json` names the Challenge and the Solution, permits only
  the three standard axioms, and names theorems which the Challenge states.
* In `Main` and `Model` the library proves these theorems under the same names, and the Solution only imports the library.
* In `Selection` the Challenge imports only Mathlib. The Solution states the same theorems and deduces them from the library, and
  the definitions in `SolutionBasic.lean` are the text of Part III of the Challenge.
  No file imports a Challenge, and no file outside
  `Comparator/` imports a file of `Comparator/`.
* `SpontaneousStochasticity/` and `Comparator/` contain no symbolic links.

Exit status: 0 PASS, 1 FAIL.
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SETS = {s: json.loads((ROOT / "Comparator" / s / "comparator.json").read_text(encoding="utf-8")) for s in ("Main", "Model", "Selection")}
CHALLENGES = {f"Comparator/{s}/Challenge.lean": len(d["theorem_names"]) for s, d in SETS.items()}
FORBIDDEN = re.compile(
    r"(?<![\w.'])(sorry|sorryAx|admit|axiom|native_decide|maxHeartbeats|synthInstance\.maxHeartbeats|debug\.skipKernelTC|implemented_by|unsafe)"
    r"(?![\w'])|#exit\b|(?m:^\s*stop\s*$)")
CHAR = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")
RAW = re.compile(r'r(#*)"')


def code_only(text: str) -> str:
    """The text with comments and strings removed."""
    out, i, n = [], 0, len(text)
    while i < n:
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            out.append(" ")
        elif text[i] == "r" and not (i and (text[i - 1].isalnum() or text[i - 1] in "_'.")) and (m := RAW.match(text, i)):
            j = text.find('"' + m[1], m.end())
            i = n if j < 0 else j + 1 + len(m[1])
            out.append(" ")
        elif text[i] == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
            out.append(" ")
        elif text[i] == "'" and (m := CHAR.match(text, i)) and not (i and (text[i - 1].isalnum() or text[i - 1] in "_'")):
            i = m.end()
            out.append(" ")
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def check_selection(where: str, code: dict[str, str], names: list[str]) -> list[str]:
    """The statement which imports only Mathlib."""
    errors = []
    texts = {k: (ROOT / where / f"{k}.lean").read_text(encoding="utf-8") for k in ("Challenge", "SolutionBasic", "Solution")}
    imports = re.findall(r"(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", code[f"{where}/Challenge.lean"])
    if [m for m in imports if m.split(".")[0] != "Mathlib"]:
        errors.append(f"{where}/Challenge.lean imports {imports}")
    start, end = "namespace SpontaneousStochasticityComparator\n", "/-! ## 13. The theorems -/"
    part = texts["Challenge"].split(start)[1].split(end)[0].strip()
    if part != texts["SolutionBasic"].split(start)[1].removesuffix("end\nend SpontaneousStochasticityComparator\n").strip():
        errors.append(f"{where}/SolutionBasic.lean differs from Part III of the Challenge")
    for full in names:
        statement = re.compile(rf"(?ms)^theorem {re.escape(full.split('.')[-1])}\b.*?:= by$")
        found = [statement.search(texts[k]) for k in ("Challenge", "Solution")]
        if None in found or found[0][0] != found[1][0]:
            errors.append(f"{where}: Challenge and Solution do not state {full} in the same way")
    return errors


def main() -> int:
    errors: list[str] = []
    files = [ROOT / "SpontaneousStochasticity.lean"]
    for top in ("SpontaneousStochasticity", "Comparator"):
        for path in sorted((ROOT / top).rglob("*")):
            if path.is_symlink():
                errors.append(f"{path.relative_to(ROOT)}: symbolic link")
            elif path.suffix == ".lean":
                files.append(path)
    code = {p.relative_to(ROOT).as_posix(): code_only(p.read_text(encoding="utf-8")) for p in files}
    for name, text in code.items():
        hits = [m[0] for m in FORBIDDEN.finditer(text)]
        allowed = ["sorry"] * CHALLENGES.get(name, 0)
        if hits != allowed:
            errors.append(f"{name}: found {hits}, allowed {allowed}")
        for module in re.findall(r"(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", text):
            if re.fullmatch(r"Comparator\.\w+\.Challenge", module):
                errors.append(f"{name}: imports {module}")
            if module.startswith("Comparator") and not name.startswith("Comparator/"):
                errors.append(f"{name}: imports {module}")
    for top, data in SETS.items():
        where = f"Comparator/{top}"
        if (data["challenge_module"], data["solution_module"]) != (f"Comparator.{top}.Challenge", f"Comparator.{top}.Solution"):
            errors.append(f"{where}/comparator.json: unexpected module names")
        if set(data["permitted_axioms"]) != {"propext", "Classical.choice", "Quot.sound"}:
            errors.append(f"{where}/comparator.json: unexpected permitted axioms")
        if not data["theorem_names"]:
            errors.append(f"{where}/comparator.json: no theorem named")
        if top == "Selection":
            errors += check_selection(where, code, data["theorem_names"])
            continue
        for full in data["theorem_names"]:
            pattern = re.compile(rf"(?m)^(?:public )?theorem (?:\S+\.)?{re.escape(full.split('.')[-1])}\b")
            if not pattern.search(code[f"{where}/Challenge.lean"]):
                errors.append(f"{where}/Challenge.lean does not state {full}")
            if not any(pattern.search(text) for name, text in code.items() if name.startswith("SpontaneousStochasticity/Statements/")):
                errors.append(f"SpontaneousStochasticity/Statements does not contain {full}")
        rest = re.sub(r"(?m)^\s*(?:public\s+)?import\s+SpontaneousStochasticity\S*\s*$|^\s*module\s*$", "", code[f"{where}/Solution.lean"])
        if rest.strip():
            errors.append(f"{where}/Solution.lean contains more than imports of the library")
    for error in errors:
        print("FAIL", error)
    print(f"check-sources: {'FAIL' if errors else 'PASS'} ({len(files)} files)")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
