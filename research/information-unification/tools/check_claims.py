#!/usr/bin/env python3
"""Check that formal claim references exist in the current compiled audit.

This verifies the ledger's links and status consistency. Interpreting a Lean
statement and checking that it matches a manuscript remain review tasks.
"""
import json
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
audit_path = Path(sys.argv[1])
audit = [json.loads(line[6:]) for line in audit_path.read_text().splitlines()
         if line.startswith("AUDIT ")]
assert audit, "Empty compiled theorem audit"
names = {row["name"] for row in audit}
claims = json.loads((root / "claims.json").read_text())["claims"]
ids = [claim["id"] for claim in claims]
assert len(ids) == len(set(ids)), "Duplicate claim identifier"
for claim in claims:
    assert (root / claim["source"]).is_file(), claim["source"]
    assert claim["status"] in {"lean_verified", "written_proof", "conjecture"}
    declarations = claim["lean_declarations"]
    if claim["status"] == "lean_verified":
        assert declarations, claim["id"]
        missing = set(declarations) - names
        assert not missing, f"{claim['id']}: missing compiled statements {missing}"
    else:
        assert not declarations, "Nonformal claims must not imply a certificate"
print(json.dumps({
    "status": "passed",
    "claims_checked": len(claims),
    "formal_claims": sum(c["status"] == "lean_verified" for c in claims),
    "compiled_public_theorems": len(audit),
    "scope": "Claim references and status consistency; not semantic equivalence."
}, indent=2))
