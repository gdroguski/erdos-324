#!/usr/bin/env bash
# Build inside the pinned upstream project. Its dependency patches are root-relative.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
revision=0a7d702ba75db81ba09de7600adeefcd637588c1
checkout="$here/.lake/openai-math"
if [[ ! -d "$checkout/.git" ]]; then
  git init -q "$checkout"
  git -C "$checkout" remote add origin https://github.com/openai/math.git
fi
if ! git -C "$checkout" cat-file -e "$revision^{commit}" 2>/dev/null; then
  git -C "$checkout" fetch --depth 1 origin "$revision"
fi
if ! git -C "$checkout" rev-parse --verify HEAD >/dev/null 2>&1; then
  git -C "$checkout" checkout --detach "$revision"
fi
test "$(git -C "$checkout" rev-parse HEAD)" = "$revision"
git -C "$checkout" diff --exit-code HEAD -- lean
cd "$checkout/lean"
test "$(cat "$here/lean-toolchain")" = "$(cat lean-toolchain)"
lean --version
lake update
lake exe cache get
lake build OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc
lake env lean -DautoImplicit=false -R "$here" "$here/Erdos324Unconditional.lean" | tee "$here/.lake/axioms.txt"
python3 - "$here/.lake/axioms.txt" <<'PY'
import pathlib, re, sys
report = pathlib.Path(sys.argv[1]).read_text()
for name in ['Erdos324.erdos_324', 'all_large_deg9_powerPoly_of_sharpHigherAbc']:
    match = re.search(re.escape(repr(name)) + r' depends on axioms:\s*\[([^]]*)\]', report)
    if not match or {ax.strip() for ax in match[1].split(',')} - {'propext', 'Classical.choice', 'Quot.sound'}:
        raise SystemExit(f"Unexpected or missing axiom report for {name}")
PY
