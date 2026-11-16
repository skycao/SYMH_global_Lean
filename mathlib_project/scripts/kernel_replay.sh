#!/usr/bin/env bash
# Kernel replay of the project with leanchecker (an axiom report is not a kernel
# check). Policy: ruling R-019 (formalization/RULINGS.md). Run from anywhere:
#
#   scripts/kernel_replay.sh [--full]
#
# 1. The frozen-anchor guard must pass (its rule 1 puts every SEALED anchor, and so
#    every PROVED claim, in the root module's import closure).
# 2. The library build must be current (`lake build --no-build YangMillsGlobal`), so the
#    replay checks the compiled files of the current sources.
# 3. ONE `leanchecker --fresh YangMillsGlobal`: replays every constant of the root
#    module's import closure (Lean core, Mathlib, project) into an empty environment,
#    trusting no compiled file.
# 4. Every project module OUTSIDE the root closure, as Lean reports it
#    (scripts/root_closure.py) — DRAFT_SORRY anchors, their providers, helpers of
#    unproved results — gets the per-module replay: its own constants against its
#    imports. (One leanchecker process per module: several modules in one process
#    segfault, rc 139, on v4.36.0-rc2, as does prefix mode on the root.)
#
# `--full` is accepted for compatibility; since R-019 every run is the full check.
# History: until R-019, the default mode replayed every module per-module (one process,
# ~5 s, each) and `--full` added a separate `--fresh` replay of every module outside
# the root closure (one full Mathlib re-check each).
set -uo pipefail
cd "$(dirname "$0")/.."
for arg in "$@"; do
  case "$arg" in
    --full) ;;
    *) echo "kernel replay FAILED: unknown argument $arg"; exit 2 ;;
  esac
done
n=0; fail=0

replay() {  # replay <flag> <module>
  if out=$(nice -n 5 lake env leanchecker $1 "$2" 2>&1); then
    echo "replayed $2 ${1:-(per-module)}"
  else
    echo "kernel replay FAILED for $2 (flag='$1'):"; printf '%s\n' "$out"; fail=1
  fi
  n=$((n+1))
}

if ! guard=$(python3 scripts/check_frozen_anchors.py --root . --manifest frozen-anchors.json 2>&1) \
    || ! grep -q "FROZEN-ANCHOR GUARD OK" <<<"$guard"; then
  printf '%s\n' "$guard"; echo "kernel replay FAILED: the frozen-anchor guard must pass first"; exit 1
fi
echo "$guard"
if ! out=$(nice -n 5 lake build --no-build YangMillsGlobal 2>&1); then
  printf '%s\n' "$out" | tail -5
  echo "kernel replay FAILED: the build is not current; run \`nice -n 5 lake build YangMillsGlobal\` first"; exit 1
fi
echo "build current"
if ! closure=$(python3 scripts/root_closure.py 2>&1) || ! grep -q "^ROOT-CLOSURE OK" <<<"$closure"; then
  printf '%s\n' "$closure"; echo "kernel replay FAILED: cannot determine the root closure"; exit 1
fi
reach=$(awk '/^PROJECT /{print $2}' <<<"$closure")
if ! grep -qx YangMillsGlobal <<<"$reach"; then echo "kernel replay FAILED: root module not in its closure"; exit 1; fi
grep '^ROOT-CLOSURE OK' <<<"$closure"

replay --fresh YangMillsGlobal
mods=$(find YangMillsGlobal -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort -u)
for m in $(grep -vxF -f <(printf '%s\n' "$reach") <<<"$mods"); do
  replay "" "$m"
done
echo "replayed $n module runs ($(wc -l <<<"$reach" | tr -d ' ') root-closure modules in the fresh replay)"
[ $fail -eq 0 ] && echo "KERNEL-REPLAY OK" || exit 1
