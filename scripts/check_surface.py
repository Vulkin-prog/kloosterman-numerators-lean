#!/usr/bin/env python3
"""Check the comparison manifest, matching theorem texts and local documentation links."""

import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
CONFIG = json.loads((ROOT / "comparator.json").read_text())
NAMESPACE = "FreeNumerator.Paper"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def blocks(text):
    """The selected theorems each begin on their own line after a docstring."""
    result = {}
    for match in re.finditer(r"(?m)^theorem (\S+) .*? := by(?= |\n)", text, re.S):
        name = f"{NAMESPACE}.{match[1]}"
        require(name not in result, "Repeated theorem " + name)
        result[name] = (match[0], text[:match.start()].count("\n") + 1)
    return result


def main():
    statement = (ROOT / (CONFIG["challenge_module"] + ".lean")).read_text()
    proof = (ROOT / (CONFIG["solution_module"] + ".lean")).read_text()
    require(len(statement.encode()) <= 100 * 1024 and len(statement.splitlines()) <= 1000,
            "The specification is larger than the allowed review size")
    header = statement.split("/-!", 1)[0].splitlines()
    require(header[0] == "module" and all(not row or row.startswith("public import Mathlib.")
                                          for row in header[1:]), "Unexpected Challenge import")
    require("public import FreeNumerator\n" in proof, "Missing proof library")
    require("NumeratorsChallenge" not in proof.split("/-!", 1)[0], "Challenge import")
    require("sorry" not in proof and "admit" not in proof, "Unexpected proof placeholder")
    left, right = blocks(statement), blocks(proof)
    names = CONFIG["theorem_names"]
    require(names and names == list(left) == list(right), "Different lists of statements")
    require(len(names) == statement.count("sorry") == statement.count(":= by sorry"),
            "Unexpected placeholder count")
    require(sorted(CONFIG["permitted_axioms"]) == ["Classical.choice", "Quot.sound", "propext"],
            "Unexpected axiom policy")
    audit = (ROOT / "scripts/Audit.lean").read_text().splitlines()
    require([line.split()[-1] for line in audit if line.startswith("#print axioms ")] == names,
            "Incomplete axiom audit")
    doc = (ROOT / "docs/proof-map.md").read_text()
    for name in names:
        require(left[name][0] == right[name][0], "Statement text differs for " + name)
        n = name.rsplit(".", 1)[1]
        for tag, module, blocks_ in [(n, "NumeratorsChallenge", left), ("proof", "NumeratorsSolution", right)]:
            link = f"[{tag}](../{module}.lean#L{blocks_[name][1]})"
            require(link in doc, "Update the proof map for " + name)
    for path in [ROOT / "README.md", *sorted((ROOT / "docs").glob("*.md"))]:
        for link in re.findall(r"\]\(([^)#]+)(?:#[^)]*)?\)", path.read_text()):
            if "://" not in link:
                require((path.parent / link).exists(), "Broken local link " + link)
    print(f"{len(names)} matching statement texts, with all targets in the proof map")


if __name__ == "__main__":
    main()
