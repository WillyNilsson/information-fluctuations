#!/usr/bin/env python3
"""Export the staged research snapshot to the dedicated publication repository.

Copies only explicitly selected paths, from Git's index rather than a mutable
working-tree walk. Build products and downloaded dependencies are excluded.
The upstream index tree and every copied byte stream are recorded. The caller
publishes the resulting directory with ordinary Git operations separately.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]
PACKAGE = "research/information-unification"
FIXED = {
    "Extensions.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
    "certxiv.json", ".github/workflows/information-unification.yml",
}

README = """# Information fluctuations under physical and alphabet constraints

**Research direction: Willy Nilsson. Mathematical development, implementation,
formalization, internal review and writing: ChatGPT.**

This repository contains two manuscripts and their Lean proofs on the relation
between average information, fluctuations, physical spectral resources and
the size of a classical or quantum information system.

Both version1 papers are published on certXiv and earned **TCB-0** through
independent venue replay: [physical resources](https://certxiv.org/abs/certxiv:2612.00085)
and [capacity moments](https://certxiv.org/abs/certxiv:2612.00086). The
[publication record](research/information-unification/CERTXIV_PUBLICATION.md)
links the exact source, edition hashes, verification reports and AI reviews.

## Read the work

- [Physical resources, quantum information fluctuations and distinguishability](research/information-unification/publication/Physical_Information_Resources.pdf)
- [Rényi Moments at Capacity: Verified Finite Envelopes and Classical–Quantum Asymptotics](research/information-unification/publication/Fixed_Capacity_Renyi_Envelopes.pdf)
- [The common information-budget argument](research/information-unification/publication/Information_Budgets.pdf)
- [Plain-language guide](research/information-unification/PLAIN_LANGUAGE.md)
- [Exact formal coverage and verification evidence](research/information-unification/VERIFICATION.md)
- [Claim registry](research/information-unification/claims.json)
- [Full research index](research/information-unification/README.md)

The claim registry distinguishes exact Lean theorems from written arguments.
In particular, a verified ingredient does not formally certify the complete
finite-resource frontier. The manuscripts record the remaining boundary.
Internal AI review and automated checking are distinct from human peer review
and do not establish priority or scientific importance.

## Reproduce the checks

The repository pins Lean 4.33.1 and Mathlib at
`0df444a360eaa60ab8c11dca51a86af692955474`. Both libraries are default build
targets. To compile, recursively audit the allowed logical axioms, validate
claim links, and replay the proof objects in a fresh kernel, run:

```bash
bash research/information-unification/tools/check-lean.sh
```

`certxiv.json` names the root Lean project and all three numerical checks.
The numerical checks are diagnostics; they do not prove the theorems.
The GitHub workflow independently runs the strict build and fresh replay.

## Source and attribution

The project began in
[OpenAIAnthropicMathExtensions](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/research/information-unification-20261213/research/information-unification).
`UPSTREAM_SNAPSHOT.json` records the exported source tree and exact file hashes.
The retained `Extensions` library supplies the original capacity ingredients.
Adapted QICLean proof patterns and their Apache-2.0 licence are identified in
[the third-party notice](research/information-unification/third_party/NOTICE.md).
Manuscript licences and publication status are recorded in the venue receipts;
preparing a submission manifest alone does not publish an article.
"""


def git(*args: str) -> bytes:
    return subprocess.check_output(["git", *args], cwd=ROOT)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    dest = args.destination.resolve()
    if dest == ROOT or ROOT in dest.parents:
        raise ValueError("Export destination must be outside the source repository")
    dest.mkdir(parents=True, exist_ok=True)
    paths = [p for p in git("ls-files", "-z").decode().split("\0") if p]
    selected = sorted(p for p in paths if p in FIXED or
                      p.startswith("Extensions/") or p.startswith(PACKAGE + "/"))
    if not FIXED.issubset(selected):
        raise ValueError("Incomplete staged root files")
    hashes = {}
    for path in selected:
        if any(part in {".lake", "build", "__pycache__"} for part in Path(path).parts):
            raise ValueError(f"Build product was staged: {path}")
        data = git("show", ":" + path)
        target = dest / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        hashes[path] = hashlib.sha256(data).hexdigest()
    (dest / "README.md").write_text(README)
    (dest / ".gitignore").write_text(".lake/\nbuild/\n**/build/\n**/__pycache__/\n*.pyc\n")
    provenance = {
        "schema": 1,
        "upstream_repository": "https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions",
        "upstream_checkout_head": git("rev-parse", "HEAD").decode().strip(),
        "upstream_staged_tree": git("write-tree").decode().strip(),
        "scope": "Exact staged source snapshot. Later evidence-only commits may update receipts while retaining all proof input hashes.",
        "exported_files_sha256": hashes,
        "export_script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    (dest / "UPSTREAM_SNAPSHOT.json").write_text(json.dumps(provenance, indent=2) + "\n")
    print(json.dumps({"destination": str(dest), "exported_files": len(hashes),
                      "upstream_staged_tree": provenance["upstream_staged_tree"]}))


if __name__ == "__main__":
    main()
