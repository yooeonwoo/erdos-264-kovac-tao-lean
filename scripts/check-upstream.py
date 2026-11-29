#!/usr/bin/env python3
"""Compare the exact declaration bytes against the pinned Formal Conjectures revision."""
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = Path(sys.argv[1])
REVISION = "f606af160664c5a10952e9a957b100a1cd45bbeb"


def upstream(path):
    return subprocess.check_output(["git", "-C", UPSTREAM, "show", REVISION + ":" + path])


def extract(data, pattern):
    matches = re.findall(pattern, data, re.MULTILINE | re.DOTALL)
    if len(matches) != 1:
        raise SystemExit(f"Expected one declaration for {pattern!r}, found {len(matches)}")
    return matches[0]


def compare(name, pattern, reference, paths):
    original = extract(reference, pattern)
    for path in paths:
        if extract((ROOT / path).read_bytes(), pattern) != original:
            raise SystemExit(f"Mismatch for {name} in {path}")
        print(f"Identical ({len(original)} bytes): {name} in {path}")


reference = upstream("FormalConjectures/ErdosProblems/264.lean")
print("Formal Conjectures revision", REVISION)
compare("IsIrrationalitySequence", rb"^def IsIrrationalitySequence .*?(?=\n\n)", reference,
        ["Challenge.lean", "Erdos264KovacTao/Defs.lean"])
modules = {"i": "Negative", "example": "Double", "ko_tao_neg": "Negative", "ko_tao_pos": "Positive"}
for name in json.loads((ROOT / "comparator.json").read_text())["theorem_names"]:
    local = name.split(".", 1)[1]
    module = modules[local.rsplit(".", 1)[1]]
    compare(name, b"^theorem " + re.escape(local.encode()) + rb"\b.*? := by",
            reference, ["Challenge.lean", f"Erdos264KovacTao/{module}.lean"])
