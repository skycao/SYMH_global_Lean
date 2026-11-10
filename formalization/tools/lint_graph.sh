#!/usr/bin/env bash
# Lint the source dependency graph. Usage: formalization/tools/lint_graph.sh [--reviewed] [--write-dashboard|--check|--report]
# --reviewed adds --require-reviewed (publication gate).
set -uo pipefail
cd "$(dirname "$0")/../.."
extra=(); mode=(--check)
for a in "$@"; do
  case "$a" in
    --reviewed) extra+=(--require-reviewed) ;;
    --write-dashboard|--check|--report|--json) mode=("$a") ;;
  esac
done
python3 formalization/tools/proof_depgraph.py --db formalization/DEPGRAPH.md \
  --manifest formalization/DEPGRAPH_COVERAGE.md --source-root . --frozen-root mathlib_project \
  --require-complete-coverage --require-initial-lean-status --require-all-reachable \
  ${extra[@]+"${extra[@]}"} "${mode[@]}"
