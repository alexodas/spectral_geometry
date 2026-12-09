#!/usr/bin/env python3
"""Static Palomar packaging checks; not a substitute for Lean / Comparator."""
import json
import pathlib
import sys
root=pathlib.Path(__file__).resolve().parent.parent
errors=[]
for f in sorted(root.rglob("*.lean")):
    if any(p in (".lake", ".git") for p in f.relative_to(root).parts):
        continue
    content=f.read_text(encoding="utf-8")
    if not content.lstrip().startswith("module"):
        errors.append(str(f.relative_to(root))+": missing module header")
    if len(content.splitlines())>10000:
        errors.append(str(f.relative_to(root))+": exceeds 10,000 lines")
for name in (
    "palomar/compact-crossing-multiplicity/comparator.json",
    "palomar/compact-crossing-multiplicity/formalization.yaml",
    "palomar/dark-bright/comparator.json",
    "palomar/signed-bright-splitting/comparator.json",
    "palomar/exact-leakage-free-preparation/comparator.json",
    "palomar/signed-bright-splitting/formalization.yaml",
    "palomar/exact-leakage-free-preparation/formalization.yaml",
    "palomar/spectral-protection-during-coordinated-control/comparator.json",
    "palomar/spectral-protection-during-coordinated-control/formalization.yaml",
    "palomar/protected-exact-preparation/comparator.json",
    "palomar/protected-exact-preparation/formalization.yaml",
    "palomar/plateau-isolated-double-eigenvalue/comparator.json",
    "palomar/plateau-isolated-double-eigenvalue/formalization.yaml",
    "palomar/recurrent-compact-mode-pairs/comparator.json",
    "palomar/recurrent-compact-mode-pairs/formalization.yaml",
    "palomar/natural-plateau-local-completeness/comparator.json",
    "palomar/natural-plateau-local-completeness/formalization.yaml",
    "palomar/natural-finite-preparation/comparator.json",
    "palomar/natural-finite-preparation/formalization.yaml",
    "palomar/natural-optimal-leakage/comparator.json",
    "palomar/natural-optimal-leakage/formalization.yaml",
    "palomar/natural-local-defect-protection/comparator.json",
    "palomar/natural-local-defect-protection/formalization.yaml",
    "palomar/natural-quantitative-protected-cells/comparator.json",
    "palomar/natural-quantitative-protected-cells/formalization.yaml",
    "palomar/natural-exact-leakage-coupling/comparator.json",
    "palomar/natural-exact-leakage-coupling/formalization.yaml",
    "palomar/natural-two-qubit-preparation/comparator.json",
    "palomar/natural-two-qubit-preparation/formalization.yaml",
    "palomar/natural-finite-register-preparation/comparator.json",
    "palomar/natural-finite-register-preparation/formalization.yaml",
    "palomar/natural-radial-entanglement/comparator.json",
    "palomar/natural-radial-entanglement/formalization.yaml",
    "palomar/natural-parallel-entangled-pairs/comparator.json",
    "palomar/natural-parallel-entangled-pairs/formalization.yaml",
    "palomar/natural-single-qubit-unitary-control/comparator.json",
    "palomar/natural-single-qubit-unitary-control/formalization.yaml",
    "palomar/natural-selective-entangling-control/comparator.json",
    "palomar/natural-selective-entangling-control/formalization.yaml",
    "lake-manifest.json",
):
    try: json.loads((root/name).read_text(encoding="utf-8"))
    except (ValueError,OSError) as e: errors.append(name+": "+str(e))
if (root/"formalization.yaml").exists():
    errors.append("Root formalization.yaml is redundant; use per-theorem Palomar metadata")
if (root/"comparator.json").exists():
    errors.append("The root comparator.json must be removed; use per-theorem Palomar configs")
for error in errors: print("ERROR:",error,file=sys.stderr)
if errors: sys.exit(1)
print("Static module/header and JSON checks passed (NOT Lean or Comparator verification)")
