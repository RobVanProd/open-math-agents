"""Make a no-stub mathematical check while the full official import builds.

This scratch check is not the official target/import verification. Every added
ancestor helper retains its complete original proof. Fresh namespaces prevent
the harness from shadowing any canonical declaration. The submission itself
continues to import the full required official reduction chain.
"""
from pathlib import Path
import hashlib
import json
import re
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
data = runpy.run_path(str(HERE / "assemble_support.py"))
part_paths = data["PARTS"]
ancestor = "OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1"
parent = ancestor + "_H3_R2"
target = parent + "_H2_R2.H1"
source_path = ROOT / "event142_formal_env/OMAReductions" / (ancestor.removeprefix("OMA.") + ".lean")
source = source_path.read_text()
names = ["kk_le", "balance_q", "lower_kill", "table_close", "fiber_split", "zleaves_two"]
copies = []
records = []
for name in names:
    match = re.search(r"^theorem " + re.escape(name) + r"\b", source, re.M)
    after = source[match.end():]
    next_decl = re.search(r"^(?:theorem|lemma|def|abbrev|structure|instance|namespace|end)\s", after, re.M)
    body = source[match.start():match.end() + next_decl.start()].rstrip()
    if body.endswith("-/"):
        body = body[:body.rfind("/--")].rstrip()
    copies.append(body)
    records.append({"name": name, "sha256": hashlib.sha256(body.encode()).hexdigest()})

text = "import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1\n\n"
text += "/-! Independent mathematical check; exact official import check remains separate. -/\n\n"
text += "#check Erdos1052.IsUnitaryPerfect\n\n"
text += "namespace OMA.SupportDebug.Helpers\nopen OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1\n\n"
text += "\n\n".join(copies) + "\n\nend OMA.SupportDebug.Helpers\n\n"
text += "#print axioms OMA.SupportDebug.Helpers.zleaves_two\n\n"

reduction = (HERE / "ReductionR2.lean").read_text()
h1 = reduction[reduction.index("def H1 : Prop :="):reduction.index("/-- Bound the exponent")].strip()
text += "namespace OMA.SupportDebug\n" + h1 + "\nend OMA.SupportDebug\n\n"

progress = {
    "Common.lean": "OMA.Rob257H1.low_from_core",
    "LargeSuccessors.lean": "OMA.Rob257H1.successor8191_cases",
    "Tails.lean": "OMA.Rob257H1.leaf_product_bound257",
    "SupportFinish.lean": "OMA.Rob257H1.close257_tight",
    "BaseSupport.lean": "OMA.Rob257Support.Base.forced_support",
    "Force607.lean": "OMA.Rob257Support.force607",
    "Force991.lean": "OMA.Rob257Support.exclude991_without4111",
}
for path in part_paths:
    body = "\n".join(line for line in path.read_text().splitlines() if not line.startswith("import "))
    body = body.replace("/-!", "/-")
    body = body.replace("open " + parent + "\n", "")
    body = body.replace("open " + ancestor + "\n", "open OMA.SupportDebug.Helpers\n")
    body = body.replace(target, "OMA.SupportDebug.H1")
    body = body.replace("theorem OMA.solution :", "theorem OMA.SupportDebug.checkedSupport :")
    text += body.strip() + "\n\n"
    if path.name in progress:
        text += "#print axioms " + progress[path.name] + "\n\n"

text += "#print axioms OMA.SupportDebug.checkedSupport\n"
out = HERE / "IndependentSupportCheck.lean"
out.write_text(text)
manifest = {
    "status": "uncompiled independent mathematical harness; not the official import guard",
    "output": str(out),
    "sha256": hashlib.sha256(text.encode()).hexdigest(),
    "h1_definition_sha256": hashlib.sha256(h1.encode()).hexdigest(),
    "copied_helpers_source": str(source_path),
    "copied_helpers": records,
}
(HERE / "independent-check-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
print({"harness_bytes": out.stat().st_size, "helpers": names})
