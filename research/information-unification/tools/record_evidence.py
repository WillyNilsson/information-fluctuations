#!/usr/bin/env python3
"""Package a successful local verification run with exact content hashes.

Run check-lean.sh first. Hosted CI independently stores the same raw evidence
as an artifact attached to its checked commit. This script is optional and
does not publish anything.
"""
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import shutil

ROOT = Path(__file__).resolve().parents[3]
PACKAGE = ROOT / "research/information-unification"
BUILD = ROOT / "build/information-unification"
DEST = PACKAGE / "evidence"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    audit = (BUILD / "audit.log").read_text().splitlines()
    theorems = [json.loads(line[6:]) for line in audit if line.startswith("AUDIT ")]
    total = [int(line[6:]) for line in audit if line.startswith("TOTAL ")]
    assert total == [len(theorems)] and theorems, "Invalid compiled audit"
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    assert all(set(row["axioms"]) <= allowed for row in theorems)
    assert "Build completed successfully" in (BUILD / "compile.log").read_text()
    assert (BUILD / "kernel.log").read_text().endswith("Fresh replay passed\n")
    assert json.loads((BUILD / "claims-validation.json").read_text())["status"] == "passed"
    sources = {}
    for line in (BUILD / "inputs.sha256").read_text().splitlines():
        digest, name = line.split("  ", 1)
        assert sha(ROOT / name) == digest, f"Input changed since verification: {name}"
        sources[name] = digest
    DEST.mkdir(exist_ok=True)
    files = ["audit.log", "compile.log", "inputs.sha256", "kernel.log",
             "toolchain.txt", "claims-validation.json"]
    for filename in files:
        shutil.copyfile(BUILD / filename, DEST / filename)
    theorems.sort(key=lambda row: row["name"])
    (DEST / "theorems.json").write_text(json.dumps(theorems, indent=2, ensure_ascii=False)+"\n")
    counts = dict(sorted(Counter(row["module"] for row in theorems).items()))
    claims = json.loads((PACKAGE / "claims.json").read_text())["claims"]
    receipt = {
        "schema": 2,
        "recorded_at_utc": datetime.now(timezone.utc).isoformat(),
        "base_commit": "67286c6ccd2b4d862d930031dc0391fc69f4bbc7",
        "checkout_head_at_verification": (BUILD / "toolchain.txt").read_text().splitlines()[1],
        "revision_note": "This local run checked the exact working-tree inputs identified below, including new files. The checkout head alone is not the verified research revision. Hosted CI artifacts bind the same verification process to a published commit.",
        "lean_version": (BUILD / "toolchain.txt").read_text().splitlines()[0],
        "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
        "command": "bash research/information-unification/tools/check-lean.sh",
        "exit_code": 0,
        "strict_build": "passed; autoImplicit=false, warningAsError=true",
        "compiled_axiom_audit": "passed for every local compiled declaration, including private helpers and definitions",
        "public_theorem_count": len(theorems),
        "public_theorems_by_module": counts,
        "allowed_axioms": sorted(allowed),
        "fresh_replay": "passed: lake env leanchecker --fresh -v InformationUnification",
        "input_hash_recheck": "passed",
        "claim_reference_check": "passed; this validates declaration links, not semantic equivalence",
        "formal_claim_ids": [c["id"] for c in claims if c["status"] == "lean_verified"],
        "written_proof_claim_ids": [c["id"] for c in claims if c["status"] == "written_proof"],
        "conjecture_ids": [c["id"] for c in claims if c["status"] == "conjecture"],
        "verified_inputs_sha256": sources,
        "evidence_sha256": {name: sha(DEST / name) for name in files + ["theorems.json"]},
        "packaging_script_sha256": sha(Path(__file__)),
        "review_note": "Formal correctness is relative to the exact definitions and hypotheses. It does not certify novelty, physical modeling assumptions or scientific significance."
    }
    (DEST / "lean-local-receipt.json").write_text(json.dumps(receipt, indent=2)+"\n")
    print(json.dumps({"theorems": len(theorems), "modules": counts}, indent=2))


if __name__ == "__main__":
    main()
