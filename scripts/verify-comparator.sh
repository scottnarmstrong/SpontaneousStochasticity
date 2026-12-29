#!/usr/bin/env bash
# Check the comparator: the theorems of Comparator/SET/Solution.lean must have exactly the types stated in Comparator/SET/Challenge.lean,
# every definition behind it must be the same in both files, only propext, Classical.choice and Quot.sound may occur, and the proofs are
# replayed by Lean's kernel and by two independent kernels (NanoDa and con-ron). All programs belong to the toolchain of the project;
# bubblewrap (bwrap) must be installed and allowed to create user namespaces.
# Usage, after `lake build`: scripts/verify-comparator.sh Main     (or Model, or Selection)
set -euo pipefail
cd "$(dirname "$0")/.."
set_name=${1:-Main}
[ -f "Comparator/$set_name/comparator.json" ] || { echo "usage: $0 Main|Model|Selection" >&2; exit 1; }
for command in bwrap lake lean python3; do
  command -v "$command" >/dev/null 2>&1 || { echo "error: $command is required" >&2; exit 1; }
done
prefix=$(lean --print-prefix)
for tool in leanexport nanoda_bin con-ron; do
  [ -x "$prefix/bin/$tool" ] || { echo "error: the toolchain does not contain $tool" >&2; exit 1; }
done
config=$(mktemp "${TMPDIR:-/tmp}/comparator.XXXXXX"); trap 'rm -f "$config"' EXIT
python3 - "Comparator/$set_name/comparator.json" "$config" "$prefix" <<'PY'
import json, sys
source, target, prefix = sys.argv[1:]
data = json.load(open(source, encoding="utf-8"))
data.pop("enable_nanoda", None)
data["external_kernels"] = {"nanoda": [f"{prefix}/bin/nanoda_bin"], "con-ron": [f"{prefix}/bin/con-ron"]}
json.dump(data, open(target, "w", encoding="utf-8"), indent=2)
PY
lake comparator --config "$config"
echo "COMPARATOR PASSED ($set_name)"
