"""Assemble complete proved components without changing their declaration bodies."""

from pathlib import Path
import hashlib
import json

root = Path(__file__).resolve().parent
components = [
    "DependenciesNext.lean",
    "FiniteNext607.lean",
    "TailsNext.lean",
    "CloseNext.lean",
    "WeightsNext.lean",
]
progress = {
    "DependenciesNext.lean": ["Shared.successor16447_ge200001"],
    "FiniteNext607.lean": ["table223", "table3967", "table607", "table19423"],
    "TailsNext.lean": ["leaf_product_bound_next257"],
    "CloseNext.lean": ["close_next257"],
    "WeightsNext.lean": [
        "exclude_neither_next607", "force_7933_or_8191",
        "not_both_7933_and_8191", "exactly_one_7933_8191",
    ],
}
header = """import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
# A further support condition in the 3967-only 607 branch

This file contains the complete proofs, importing the real canonical ancestor.
It proves a conditional support restriction, not the remaining exponent bound.
The assembly record records every component and source hash. Source attribution
is retained beside the reused proofs.
-/
"""
plain = header
checked = header
records = []
for name in components:
    path = root / name
    raw = path.read_text()
    body = "\n".join(
        line for line in raw.splitlines()
        if not line.startswith("import ") and not line.startswith("#print axioms ")
    ).replace("/-!", "/-").strip() + "\n"
    marker = f"\n/- BEGIN COMPONENT: {name} -/\n"
    plain += marker + body
    checked += marker + body
    checked += "\n" + "\n".join(
        f"#print axioms OMA.Rob257Next607.{name}" for name in progress[name]
    ) + "\n"
    records.append({
        "file": name,
        "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "body_sha256": hashlib.sha256(body.encode()).hexdigest(),
    })
for name, text in [("Next607Support.lean", plain), ("Next607SupportCheck.lean", checked)]:
    (root / name).write_text(text)
(root / "assembly-provenance.json").write_text(json.dumps({
    "transformations": [
        "Move the single unchanged ancestor import to the beginning.",
        "Remove component #print commands; no declarations or proof bodies change.",
        "Convert component module docstrings to ordinary comments after concatenation.",
        "Add component boundary comments.",
        "The check variant adds only #print axioms commands after complete components.",
    ],
    "components": records,
    "source_sha256": hashlib.sha256(plain.encode()).hexdigest(),
    "check_sha256": hashlib.sha256(checked.encode()).hexdigest(),
}, indent=2) + "\n")
print(json.dumps({"source_lines": len(plain.splitlines()), "check_lines": len(checked.splitlines()), "components": len(components)}, indent=2))
