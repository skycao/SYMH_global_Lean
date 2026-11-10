#!/usr/bin/env bash
# Landing gate for the YangMillsGlobal campaign. Run from mathlib_project/.
# Every step must exit 0 AND print its success marker; output is never discarded.
set -uo pipefail
cd "$(dirname "$0")/.."

fail=0
run() {  # run <marker> <cmd...>
  local marker=$1; shift
  echo "==> $*"
  local out; out=$("$@" 2>&1); local rc=$?
  printf '%s\n' "$out"
  if [ $rc -ne 0 ] || ! grep -q "$marker" <<<"$out"; then
    echo "!! STEP FAILED (rc=$rc, marker '$marker' required): $*"; fail=1
  fi
}

run "FORBIDDEN-LINT OK"   python3 scripts/lint_forbidden.py .
run "check_lean_modules: PASS" python3 scripts/check_lean_modules.py --root . --max-lines 1500
# Untracked (new, unstaged) .lean files too: the checker above reads the git index only.
untracked=$(git ls-files --others --exclude-standard -- '*.lean')
if [ -n "$untracked" ]; then
  # shellcheck disable=SC2086
  run "check_lean_modules: PASS" python3 scripts/check_lean_modules.py --root . --max-lines 1500 --files $untracked
fi
if [ -f frozen-anchors.json ]; then
  run "FROZEN-ANCHOR GUARD OK" python3 scripts/check_frozen_anchors.py --root . --manifest frozen-anchors.json
fi
# Build the whole campaign library (drafts compile but stay quarantined).
run "Build completed successfully" nice -n 5 lake build YangMillsGlobal
if [ -f frozen-anchors.json ]; then
  run "AXIOM-AUDIT OK" python3 scripts/axiom_audit.py .
fi
run "KERNEL-REPLAY OK" scripts/kernel_replay.sh

if [ $fail -ne 0 ]; then echo "CHECK-ALL FAILED"; exit 1; fi
echo "CHECK-ALL OK"
