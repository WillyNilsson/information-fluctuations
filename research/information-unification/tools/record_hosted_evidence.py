#!/usr/bin/env python3
"""Validate and preserve downloaded GitHub Actions evidence (Python 3.11+).

Usage:
  python3 research/information-unification/tools/record_hosted_evidence.py \
    --metadata run-metadata.json --proof proof.zip --numerical numerical.zip

The caller supplies normalized GitHub metadata, not arbitrary local estimates:
  {
    "repository": "WillyNilsson/OpenAIAnthropicMathExtensions",
    "verified_commit": "<full 40-character Git commit SHA>",
    "workflow_run_id": 123,
    "workflow_run_url": "https://github.com/<repository>/actions/runs/123",
    "conclusion": "success",
    "formal_job_id": 456,
    "formal_job_conclusion": "success",
    "numerical_job_id": 789,
    "numerical_job_conclusion": "success",
    "proof_artifact": {
      "github_artifact_id": 111, "github_digest": "sha256:<64 hex digits>"
    },
    "numerical_artifact": {
      "github_artifact_id": 222, "github_digest": "sha256:<64 hex digits>"
    }
  }
An optional positive integer workflow_run_attempt is also recorded. This tool
does not query GitHub, run Lean, or rerun numerical diagnostics. Run/job status
and artifact provenance therefore depend on the supplied GitHub metadata.

All checks complete before replacing hosted evidence; the receipt is replaced
last. Downloaded ZIP bytes are preserved. Numerical comparisons prefer byte
equality, then exact typed JSON equality, then only finite floating differences
with rel_tol=1e-10 and abs_tol=1e-12. Every tolerated difference is recorded;
integers, strings, booleans, object keys and array lengths must match exactly.
"""

import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import io
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile
import tomllib
import zipfile


ROOT = Path(__file__).resolve().parents[3]
PACKAGE = "research/information-unification"
DEST = ROOT / PACKAGE / "evidence"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PROOF_FILES = {
    "audit.log", "compile.log", "inputs.sha256", "kernel.log",
    "toolchain.txt", "claims-validation.json",
}
NUMERICAL_FILES = {"physical-resources.json", "renyi-envelope.json", "finite-copy.json"}
WORKFLOW = ".github/workflows/information-unification.yml"
REL_TOL = 1e-10
ABS_TOL = 1e-12
CLAIM_SCOPE = "Claim references and status consistency; not semantic equivalence."


class EvidenceError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise EvidenceError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def parse_json(data, label):
    def unique_keys(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, f"{label}: duplicate JSON key {key!r}")
            result[key] = value
        return result

    def invalid_constant(value):
        raise EvidenceError(f"{label}: nonfinite JSON number {value}")

    def finite_values(value):
        if isinstance(value, float):
            require(math.isfinite(value), f"{label}: nonfinite JSON number")
        elif isinstance(value, dict):
            for item in value.values():
                finite_values(item)
        elif isinstance(value, list):
            for item in value:
                finite_values(item)

    try:
        result = json.loads(data, object_pairs_hook=unique_keys,
                            parse_constant=invalid_constant)
    except (UnicodeError, json.JSONDecodeError) as error:
        raise EvidenceError(f"{label}: {error}") from error
    finite_values(result)
    return result


def safe_relative(name):
    require(isinstance(name, str) and name, "Missing relative file path")
    path = PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts
            and path.as_posix() == name and "\\" not in name,
            f"Invalid relative path: {name!r}")
    return name


def git(*arguments):
    result = subprocess.run(["git", *arguments], cwd=ROOT, capture_output=True)
    require(result.returncode == 0,
            f"git {' '.join(arguments)} failed: {result.stderr.decode(errors='replace').strip()}")
    return result.stdout


def validate_metadata(metadata):
    require(isinstance(metadata, dict), "Metadata must be a JSON object")
    repository = metadata.get("repository")
    require(isinstance(repository, str)
            and re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repository),
            "metadata.repository must be an owner/repository name")
    commit = metadata.get("verified_commit")
    require(isinstance(commit, str) and re.fullmatch(r"[0-9a-f]{40}", commit),
            "metadata.verified_commit must be a full lowercase Git SHA")
    for key in ["workflow_run_id", "formal_job_id", "numerical_job_id"]:
        require(type(metadata.get(key)) is int and metadata[key] > 0,
                f"metadata.{key} must be a positive integer")
    if "workflow_run_attempt" in metadata:
        require(type(metadata["workflow_run_attempt"]) is int
                and metadata["workflow_run_attempt"] > 0,
                "metadata.workflow_run_attempt must be a positive integer")
    expected_url = f"https://github.com/{repository}/actions/runs/{metadata['workflow_run_id']}"
    require(metadata.get("workflow_run_url") == expected_url,
            f"metadata.workflow_run_url must be {expected_url}")
    for key in ["conclusion", "formal_job_conclusion", "numerical_job_conclusion"]:
        require(metadata.get(key) == "success", f"metadata.{key} must be success")
    require(metadata["formal_job_id"] != metadata["numerical_job_id"],
            "Formal and numerical job IDs must differ")
    for key in ["proof_artifact", "numerical_artifact"]:
        artifact = metadata.get(key)
        require(isinstance(artifact, dict), f"metadata.{key} must be an object")
        require(type(artifact.get("github_artifact_id")) is int
                and artifact["github_artifact_id"] > 0,
                f"metadata.{key}.github_artifact_id must be a positive integer")
        digest = artifact.get("github_digest")
        require(isinstance(digest, str)
                and re.fullmatch(r"sha256:[0-9a-f]{64}", digest),
                f"metadata.{key}.github_digest must be sha256:<64 lowercase hex digits>")
    require(metadata["proof_artifact"]["github_artifact_id"]
            != metadata["numerical_artifact"]["github_artifact_id"],
            "Proof and numerical artifact IDs must differ")


def read_archive(path, artifact, expected_files):
    raw = path.read_bytes()
    require("sha256:" + sha(raw) == artifact["github_digest"],
            f"{path}: ZIP digest differs from supplied GitHub metadata")
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        names = archive.namelist()
        require(len(names) == len(set(names)), f"{path}: duplicate ZIP member")
        files = {item.filename for item in archive.infolist() if not item.is_dir()}
        require(files == expected_files,
                f"{path}: unexpected ZIP inventory; missing={sorted(expected_files - files)}, "
                f"extra={sorted(files - expected_files)}")
        contents = {name: archive.read(name) for name in sorted(files)}
    return raw, contents


def parse_audit(raw):
    lines = raw.decode("utf-8").splitlines()
    rows = [parse_json(line[6:], "hosted audit row")
            for line in lines if line.startswith("AUDIT ")]
    totals = [line[6:] for line in lines if line.startswith("TOTAL ")]
    require(rows and totals == [str(len(rows))], "Hosted audit TOTAL is missing or inconsistent")
    names = set()
    for row in rows:
        require(isinstance(row, dict)
                and set(row) == {"module", "name", "statement", "axioms"},
                "Malformed hosted audit row")
        for key in ["module", "name", "statement"]:
            require(isinstance(row[key], str) and row[key], f"Invalid audit {key}")
        require(row["module"] == "InformationUnification"
                or row["module"].startswith("InformationUnification."),
                f"Unexpected audited module: {row['module']}")
        require(row["name"] not in names, f"Duplicate audited declaration: {row['name']}")
        names.add(row["name"])
        require(isinstance(row["axioms"], list)
                and all(isinstance(value, str) for value in row["axioms"])
                and set(row["axioms"]) <= ALLOWED_AXIOMS,
                f"Disallowed or malformed axioms: {row['name']}")
    return sorted(rows, key=lambda row: row["name"])


def compare_numerical(hosted_raw, tracked_raw, filename):
    hosted = parse_json(hosted_raw, f"hosted {filename}")
    tracked = parse_json(tracked_raw, f"tracked {filename}")
    differences = []

    def compare(actual, expected, pointer=""):
        label = f"{filename}{pointer}"
        require(type(actual) is type(expected), f"{label}: JSON types differ")
        if isinstance(actual, dict):
            require(actual.keys() == expected.keys(), f"{label}: JSON keys differ")
            for key in sorted(actual):
                escaped = key.replace("~", "~0").replace("/", "~1")
                compare(actual[key], expected[key], pointer + "/" + escaped)
        elif isinstance(actual, list):
            require(len(actual) == len(expected), f"{label}: array lengths differ")
            for index, (left, right) in enumerate(zip(actual, expected)):
                compare(left, right, f"{pointer}/{index}")
        elif actual != expected:
            require(isinstance(actual, float)
                    and math.isclose(actual, expected, rel_tol=REL_TOL, abs_tol=ABS_TOL),
                    f"{label}: hosted={actual!r}, tracked={expected!r}; exceeds comparison policy")
            differences.append({"json_pointer": pointer, "hosted": actual, "tracked": expected,
                                "absolute_difference": abs(actual - expected)})

    compare(hosted, tracked)
    mode = "byte_exact" if hosted_raw == tracked_raw else (
        "json_exact" if not differences else "within_float_tolerance")
    return {"match": mode, "hosted_sha256": sha(hosted_raw),
            "tracked_sha256": sha(tracked_raw), "floating_difference_count": len(differences),
            "floating_differences": differences}


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--metadata", type=Path, required=True)
    parser.add_argument("--proof", type=Path, required=True)
    parser.add_argument("--numerical", type=Path, required=True)
    arguments = parser.parse_args()
    metadata_raw = arguments.metadata.read_bytes()
    metadata = parse_json(metadata_raw, "metadata")
    validate_metadata(metadata)
    commit = metadata["verified_commit"]
    require(Path(git("rev-parse", "--show-toplevel").decode().strip()).resolve() == ROOT,
            "Packager is not running from its expected Git repository")
    require(git("rev-parse", "--verify", commit + "^{commit}").decode().strip() == commit,
            "The verified Git commit is not available locally")

    proof_raw, proof = read_archive(arguments.proof, metadata["proof_artifact"], PROOF_FILES)
    numerical_raw, numerical = read_archive(arguments.numerical,
                                             metadata["numerical_artifact"], NUMERICAL_FILES)
    toolchain_lines = proof["toolchain.txt"].decode().splitlines()
    require(len(toolchain_lines) == 2 and toolchain_lines[1] == commit,
            "Hosted toolchain.txt does not identify the supplied verified commit")
    compile_log = proof["compile.log"].decode()
    require("Build completed successfully" in compile_log, "Hosted build did not complete successfully")
    require(proof["kernel.log"].endswith(b"Fresh replay passed\n"),
            "Hosted fresh replay/input recheck marker is missing")
    theorems = parse_audit(proof["audit.log"])

    observed = {}

    def local_bytes(name):
        safe_relative(name)
        path = ROOT / name
        require(path.resolve().is_relative_to(ROOT) and path.is_file(),
                f"Missing or external local file: {name}")
        raw = path.read_bytes()
        digest = sha(raw)
        require(name not in observed or observed[name] == digest,
                f"File changed during packaging: {name}")
        observed[name] = digest
        return raw

    def match_git_file(name, expected_digest=None):
        raw = local_bytes(name)
        digest = sha(raw)
        require(expected_digest is None or digest == expected_digest,
                f"Publication checkout differs from hosted input: {name}")
        require(sha(git("show", f"{commit}:{safe_relative(name)}")) == digest,
                f"Publication checkout differs from verified Git commit: {name}")
        return digest

    manifest = {}
    for line in proof["inputs.sha256"].decode().splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        require(match is not None, f"Malformed hosted input manifest line: {line!r}")
        digest, name = match.groups()
        safe_relative(name)
        require(name not in manifest, f"Duplicate manifest path: {name}")
        manifest[name] = digest
    fixed_inputs = {"lean-toolchain", "lakefile.toml", "lake-manifest.json", "certxiv.json", "Extensions.lean",
                    f"{PACKAGE}/tools/Audit.lean", f"{PACKAGE}/tools/check-lean.sh",
                    f"{PACKAGE}/tools/check_claims.py", f"{PACKAGE}/claims.json"}
    source_directories = ["Extensions", f"{PACKAGE}/lean"]
    git_sources = {name for name in git("ls-tree", "-r", "--name-only", commit,
                                      "--", *source_directories).decode().splitlines()
                   if name.endswith(".lean")}
    local_sources = {path.relative_to(ROOT).as_posix() for directory in source_directories
                     for path in (ROOT / directory).rglob("*.lean") if path.is_file()}
    require(git_sources == local_sources, "Lean source inventory differs from the verified Git commit")
    require(set(manifest) == fixed_inputs | git_sources,
            "Hosted input manifest does not cover the exact expected verification inputs")
    for name, digest in manifest.items():
        match_git_file(name, digest)

    lakefile = tomllib.loads(local_bytes("lakefile.toml").decode())
    options = lakefile.get("leanOptions", {})
    require(options.get("autoImplicit") is False and options.get("warningAsError") is True,
            "Verified lakefile does not set both strict Lean options")
    lean_pin = local_bytes("lean-toolchain").decode().strip()
    lean_version = re.search(r"\(version ([^,]+),", toolchain_lines[0])
    require(lean_version is not None and lean_pin.endswith(":v" + lean_version.group(1)),
            "Hosted Lean version does not match lean-toolchain")
    lock = parse_json(local_bytes("lake-manifest.json"), "lake-manifest.json")
    mathlib = [entry for entry in lock["packages"] if entry["name"] == "mathlib"]
    require(len(mathlib) == 1, "Expected one locked Mathlib dependency")
    mathlib_commit = mathlib[0]["rev"]
    require(isinstance(mathlib_commit, str) and re.fullmatch(r"[0-9a-f]{40}", mathlib_commit),
            "Invalid locked Mathlib commit")
    required_mathlib = [entry for entry in lakefile.get("require", []) if entry.get("name") == "mathlib"]
    require(len(required_mathlib) == 1 and required_mathlib[0].get("rev") == mathlib_commit,
            "lakefile and lock disagree on the Mathlib revision")

    catalogue = parse_json(local_bytes(f"{PACKAGE}/evidence/theorems.json"), "local theorem catalogue")
    require(isinstance(catalogue, list) and all(isinstance(row, dict) and "name" in row
                                               for row in catalogue), "Malformed local theorem catalogue")
    require(sorted(catalogue, key=lambda row: row["name"]) == theorems,
            "Hosted compiled statements differ from the local theorem catalogue; refresh local evidence first")
    claims = parse_json(local_bytes(f"{PACKAGE}/claims.json"), "claims.json")["claims"]
    require(isinstance(claims, list), "Malformed claim registry")
    ids = [claim["id"] for claim in claims]
    require(len(ids) == len(set(ids)), "Duplicate claim identifier")
    names = {row["name"] for row in theorems}
    for claim in claims:
        require(claim["status"] in {"lean_verified", "written_proof", "conjecture"},
                f"Invalid claim status: {claim['id']}")
        source = f"{PACKAGE}/{safe_relative(claim['source'])}"
        require((ROOT / source).is_file(), f"Missing claim source: {source}")
        declarations = claim["lean_declarations"]
        require(isinstance(declarations, list) and all(isinstance(name, str) for name in declarations),
                f"Malformed declaration references: {claim['id']}")
        if claim["status"] == "lean_verified":
            require(declarations and set(declarations) <= names,
                    f"Missing hosted compiled declarations: {claim['id']}")
        else:
            require(not declarations, f"Nonformal claim has declaration references: {claim['id']}")
    claim_check = parse_json(proof["claims-validation.json"], "hosted claim validation")
    require(claim_check == {"status": "passed", "claims_checked": len(claims),
                           "formal_claims": sum(claim["status"] == "lean_verified" for claim in claims),
                           "compiled_public_theorems": len(theorems), "scope": CLAIM_SCOPE},
            "Hosted claim validation differs from the recomputed registry check")

    auxiliary = [WORKFLOW, f"{PACKAGE}/requirements.txt"]
    auxiliary += [f"{PACKAGE}/diagnostics/{stem}.py"
                  for stem in ["physical_resources", "renyi_envelope", "finite_copy"]]
    auxiliary += [f"{PACKAGE}/results/{name}" for name in sorted(NUMERICAL_FILES)]
    auxiliary_hashes = {name: match_git_file(name) for name in auxiliary}
    comparisons = {name: compare_numerical(numerical[name],
                                          local_bytes(f"{PACKAGE}/results/{name}"), name)
                   for name in sorted(NUMERICAL_FILES)}
    packaging_script = Path(__file__).resolve().relative_to(ROOT).as_posix()
    script_digest = sha(local_bytes(packaging_script))
    build_jobs = re.search(r"Build completed successfully \((\d+) jobs?\)", compile_log)
    strict_build = "passed; autoImplicit=false, warningAsError=true"
    if build_jobs:
        strict_build += f"; {build_jobs.group(1)} build jobs"
    receipt = {
        "schema": 2,
        "recorded_at_utc": datetime.now(timezone.utc).isoformat(),
        **{key: metadata[key] for key in ["repository", "verified_commit", "workflow_run_id",
                                        "workflow_run_url", "conclusion", "formal_job_id",
                                        "formal_job_conclusion", "numerical_job_id", "numerical_job_conclusion"]},
        "lean_version": toolchain_lines[0],
        "mathlib_commit": mathlib_commit,
        "strict_build": strict_build,
        "compiled_axiom_audit": "Passed in hosted Audit.lean for all project declarations, including private helpers and definitions; public theorem axioms also checked during packaging.",
        "public_theorem_count": len(theorems),
        "public_theorems_by_module": dict(sorted(Counter(row["module"] for row in theorems).items())),
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "fresh_kernel_replay": "passed in hosted run: lake env leanchecker --fresh -v InformationUnification",
        "input_hash_recheck": "passed; hosted manifest matches both the verified Git commit and publication checkout",
        "claim_reference_validation": claim_check,
        "compiled_statements_match_local_registry": True,
        "local_theorem_catalogue_sha256": observed[f"{PACKAGE}/evidence/theorems.json"],
        "hosted_input_hashes_file": "hosted-inputs.sha256",
        "hosted_input_hashes_sha256": sha(proof["inputs.sha256"]),
        "verification_input_count": len(manifest),
        "all_verification_inputs_match_publication_checkout_at_packaging": True,
        "diagnostic_sources_requirements_workflow_and_results_match_verified_commit": True,
        "additional_checked_inputs_sha256": auxiliary_hashes,
        "proof_artifact": {**{key: metadata["proof_artifact"][key]
                              for key in ["github_artifact_id", "github_digest"]},
                           "filename": "hosted-proof-evidence.zip",
                           "sha256": sha(proof_raw)},
        "numerical_artifact": {**{key: metadata["numerical_artifact"][key]
                                  for key in ["github_artifact_id", "github_digest"]},
                               "filename": "hosted-numerical-evidence.zip",
                               "sha256": sha(numerical_raw)},
        "numerical_comparison": {"status": "passed", "relative_tolerance": REL_TOL,
                                 "absolute_tolerance": ABS_TOL,
                                 "policy": "Byte equality preferred. Typed JSON structure and non-floating values must match exactly; only finite floats may use the stated tolerances. Every tolerated difference is listed.",
                                 "files": comparisons},
        "metadata_sha256": sha(metadata_raw),
        "packaging_script_sha256": script_digest,
        "provenance": "Run/job conclusions and artifact IDs/digests come from the supplied normalized GitHub metadata; this tool does not query GitHub. Both original ZIP digests match that metadata. Archived inputs match the named Git commit and publication checkout; compiled statements match the local catalogue. Diagnostic sources, dependencies, workflow and tracked results also match the named commit, and archived numerical outputs passed the recorded comparison policy.",
        "scope": "Formal claim references are checked, not semantic equivalence or novelty. Written proofs and conjectures have no implied formal certification. No Lean compilation, kernel replay or numerical computation is rerun by this packager. Later packaging/documentation commits may share these exact verified inputs without becoming the named checked commit.",
    }
    if "workflow_run_attempt" in metadata:
        receipt["workflow_run_attempt"] = metadata["workflow_run_attempt"]
    outputs = {
        "hosted-proof-evidence.zip": proof_raw,
        "hosted-numerical-evidence.zip": numerical_raw,
        "hosted-inputs.sha256": proof["inputs.sha256"],
        "hosted-ci-receipt.json": (json.dumps(receipt, indent=2, allow_nan=False) + "\n").encode(),
    }
    for name, digest in observed.items():
        require(sha((ROOT / name).read_bytes()) == digest, f"Input changed during packaging: {name}")
    DEST.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".hosted-evidence-", dir=DEST) as temporary:
        staging = Path(temporary)
        for name, raw in outputs.items():
            (staging / name).write_bytes(raw)
        for name in outputs:  # Receipt is last, after all validated payloads are staged.
            os.replace(staging / name, DEST / name)
    print(json.dumps({"status": "packaged", "verified_commit": commit,
                      "public_theorems": len(theorems),
                      "modules": len(receipt["public_theorems_by_module"]),
                      "numerical_comparisons": {name: result["match"]
                                                for name, result in comparisons.items()},
                      "receipt": str(DEST / "hosted-ci-receipt.json")}, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, zipfile.BadZipFile, KeyError, TypeError) as error:
        print(f"Hosted evidence packaging failed: {error}", file=sys.stderr)
        sys.exit(1)
