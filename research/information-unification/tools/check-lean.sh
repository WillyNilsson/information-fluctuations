#!/usr/bin/env bash
# Standalone proof verification with the repository's existing locked imports.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
output_dir=build/information-unification
mkdir -p "$output_dir"
if [[ ! -x "$HOME/.elan/bin/lake" ]]; then
  installer="$(mktemp -d)"
  curl -fsSL --retry 3 'https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz' -o "$installer/elan.tar.gz"
  echo "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4  $installer/elan.tar.gz" | sha256sum --check
  tar xzf "$installer/elan.tar.gz" -C "$installer"
  "$installer/elan-init" -y --default-toolchain none
fi
export PATH="$HOME/.elan/bin:$PATH"
lean --version | tee "$output_dir/toolchain.txt"
git rev-parse HEAD >> "$output_dir/toolchain.txt"
if command -v rg >/dev/null 2>&1; then
  mapfile -t proof_sources < <(rg --files Extensions research/information-unification/lean \
    -g '*.lean' | sort)
else
  mapfile -t proof_sources < <(find Extensions research/information-unification/lean \
    -type f -name '*.lean' | sort)
fi
(("${#proof_sources[@]}" > 0))
sha256sum lean-toolchain lakefile.toml lake-manifest.json certxiv.json Extensions.lean \
  "${proof_sources[@]}" research/information-unification/tools/Audit.lean \
  research/information-unification/tools/check-lean.sh \
  research/information-unification/tools/check_claims.py \
  research/information-unification/claims.json \
  > "$output_dir/inputs.sha256"
mapfile -t roots < <(awk '/^import Mathlib\./ {print $2}' \
  "${proof_sources[@]}" | sort -u)
(("${#roots[@]}" > 0))
lake exe cache get "${roots[@]}"
lake build 2>&1 | tee "$output_dir/compile.log"
lake env lean -DwarningAsError=true research/information-unification/tools/Audit.lean \
  | tee "$output_dir/audit.log"
python3 research/information-unification/tools/check_claims.py "$output_dir/audit.log" \
  | tee "$output_dir/claims-validation.json"
lake env leanchecker --fresh -v InformationUnification 2>&1 \
  | tee "$output_dir/kernel.log"
sha256sum --check "$output_dir/inputs.sha256"
echo 'Fresh replay passed' >> "$output_dir/kernel.log"
