#!/usr/bin/env python3
"""Prepare reviewable, credential-free certXiv submission inputs.

Run build_publication.py first. This tool performs no network requests and
never publishes or accepts an author agreement. The generated JSON contains
the complete matching TeX source and bibliography. The PDF stays a separate
file so its exact bytes can be inspected and uploaded without base64 copies.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PUB = ROOT / "publication"
REPOSITORY = "https://github.com/WillyNilsson/information-fluctuations"

PAPERS = {
    "physical": {
        "title": "Physical resources, quantum information fluctuations and distinguishability",
        "pdf": "Physical_Information_Resources.pdf",
        "plain_summary": (
            "Two systems can carry little information about how they differ while "
            "that information fluctuates strongly. We identify the background "
            "spectral imbalance and the size of the change as separate resources, "
            "prove bounds and sharp limiting examples, and give a written reduction "
            "of the full finite-resource optimization to two scalar parameters. "
            "The manuscript identifies the exact portion checked in Lean."
        ),
        "keywords": ["quantum information", "relative entropy variance", "spectral resources", "Lean", "matrix inequalities"],
    },
    "capacity": {
        "title": "Rényi Moments at Capacity: Verified Finite Envelopes and Classical–Quantum Asymptotics",
        "pdf": "Fixed_Capacity_Renyi_Envelopes.pdf",
        "plain_summary": (
            "The same best average information rate can conceal very different "
            "rare-information events. For precisely defined likelihood moments, "
            "we prove different classical and quantum scaling laws, and show "
            "that sufficiently high moments can be unbounded even at fixed "
            "capacity and fixed size. The central envelopes, matching "
            "constructions and stated limits have Lean proofs."
        ),
        "keywords": ["information theory", "Rényi moments", "Holevo capacity", "Shannon capacity", "Lean"],
    },
}


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=PUB / "certxiv")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    manifest = {
        "schema": 1,
        "state": "prepared; publication and venue replay require separate receipts",
        "source_repository": REPOSITORY,
        "author": "Willy Nilsson",
        "author_role": "Research direction",
        "technical_work": "ChatGPT: mathematics, implementation, formalization, internal review and writing",
        "requested_license": "https://creativecommons.org/licenses/by/4.0/",
        "author_agreement": "No agreement is accepted by this script.",
        "papers": [],
    }
    for key, spec in PAPERS.items():
        source = PUB / f"{key}-submission.tex"
        bibliography = PUB / f"{key}.bib"
        pdf = PUB / spec["pdf"]
        manuscript = source.read_text()
        if re.search(r"\\input\{", manuscript):
            raise ValueError(f"Submission source is not expanded: {source}")
        abstract = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}",
                             manuscript, re.S)
        if abstract is None:
            raise ValueError(f"Missing abstract: {source}")
        payload = {
            "title": spec["title"],
            "authors": ["Willy Nilsson"],
            "author_affiliation": "Independent Researcher",
            "abstract": abstract.group(1).strip(),
            "primary_category": "quant-ph",
            "requested_tcb": "TCB-0",
            "submitter_track": "independent_or_student",
            "source_repo_url": REPOSITORY,
            "manuscript_text": manuscript,
            "bibtex_text": bibliography.read_text(),
            "plain_summary": spec["plain_summary"],
            "keywords": spec["keywords"],
            "license_url": manifest["requested_license"],
            "prior_venue_note": (
                "Research sources and earlier manuscript versions were made public "
                "on GitHub in OpenAIAnthropicMathExtensions, on the "
                "research/information-unification-20261213 branch. "
                "No independent human peer review is claimed."
            ),
            "ai_provenance": {
                "models": ["ChatGPT", "Lean 4.33.1", "Mathlib"],
                "human_role": (
                    "I set the research direction and directed the project. "
                    "ChatGPT performed the mathematical development, implementation, "
                    "formalization, internal review and writing. The repository "
                    "records the exact Lean statements, axiom audits, fresh-kernel "
                    "replays and numerical diagnostics. I do not claim independent "
                    "human mathematical review."
                ),
            },
        }
        if len(payload["plain_summary"]) > 1200:
            raise ValueError("Plain summary exceeds venue limit")
        if pdf.stat().st_size > 25 * 1024 * 1024:
            raise ValueError("PDF exceeds venue limit")
        target = args.output / f"{key}-preview.json"
        target.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n")
        manifest["papers"].append({
            "key": key, "title": spec["title"],
            "pdf": str(pdf.relative_to(ROOT)),
            "source": str(source.relative_to(ROOT)),
            "bibliography": str(bibliography.relative_to(ROOT)),
            "pdf_sha256": sha(pdf), "source_sha256": sha(source),
            "bibliography_sha256": sha(bibliography),
            "preview_file": target.name, "preview_sha256": sha(target),
        })
    (args.output / "submission-manifest.json").write_text(
        json.dumps(manifest, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({"output": str(args.output),
                      "papers": [p["title"] for p in manifest["papers"]]},
                     ensure_ascii=False))


if __name__ == "__main__":
    main()
