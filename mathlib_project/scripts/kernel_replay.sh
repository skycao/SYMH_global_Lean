#!/usr/bin/env bash
# Kernel replay of every project module with leanchecker (an axiom report is
# not a kernel check).
#
#   scripts/kernel_replay.sh          per-module replay of each module's own
#                                     constants against its imports (landings)
#   scripts/kernel_replay.sh --full   ONE `--fresh` replay of the root module's
#                                     whole import closure (Lean core + Mathlib +
#                                     project), then a separate `--fresh` replay of
#                                     any project module NOT in the root closure.
#                                     Required before any SEALED/PROVED claim.
#
# leanchecker treats a module name as a PREFIX. The root `YangMillsGlobal` is a
# prefix of every module, and prefix mode on it segfaults (rc 139, observed
# 2026-11-10 on v4.36.0-rc2), so the root is always replayed with `--fresh`.
# History: until 2026-11-10 `--full` ran `--fresh` once per module, re-checking
# the shared Mathlib closure (~424k constants) once per module (~14 min for 5).
set -uo pipefail
cd "$(dirname "$0")/.."
full=0; [ "${1:-}" = "--full" ] && full=1
mods=$( { echo YangMillsGlobal; find YangMillsGlobal -name '*.lean' | sed 's/\.lean$//; s#/#.#g'; } | sort -u)
n=0; fail=0

replay() {  # replay <flag> <module>
  if out=$(nice -n 5 lake env leanchecker $1 "$2" 2>&1); then
    echo "replayed $2 ${1:-(per-module)}"
  else
    echo "kernel replay FAILED for $2 (flag='$1'):"; printf '%s\n' "$out"; fail=1
  fi
  n=$((n+1))
}

if [ $full -eq 1 ]; then
  # Project modules reachable from the root by (lexical) imports.
  reach=$(python3 - <<'EOF'
import re, pathlib
imp = re.compile(r"(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(YangMillsGlobal[A-Za-z0-9_.]*)\s*$")
seen, todo = set(), ["YangMillsGlobal"]
while todo:
    m = todo.pop()
    if m in seen:
        continue
    seen.add(m)
    path = pathlib.Path(m.replace(".", "/") + ".lean")
    if path.is_file():
        todo.extend(imp.findall(path.read_text(encoding="utf-8")))
print("\n".join(sorted(seen)))
EOF
)
  replay --fresh YangMillsGlobal
  echo "root closure covers: $(echo $reach | wc -w | tr -d ' ') project modules"
  for m in $mods; do
    if ! grep -qx "$m" <<<"$reach"; then replay --fresh "$m"; fi
  done
else
  # The root module must stay declaration-free (imports + docstring only); its
  # per-module replay would be vacuous and prefix mode on it segfaults, so it is
  # covered by --full only. Fail if it ever gains a declaration.
  if python3 -c "import re,sys; t=open('YangMillsGlobal.lean').read(); t=re.sub(r'/-.*?-/','',t,flags=re.S); sys.exit(1 if re.search(r'(?m)^\s*(?:@\[.*\]\s*)?(?:(?:private|protected|public|noncomputable)\s+)*(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|axiom|opaque|example)\b', t) else 0)"; then
    echo "skipped YangMillsGlobal (root: imports only; covered by --full)"
  else
    echo "kernel replay FAILED: root module YangMillsGlobal.lean contains a declaration"; fail=1
  fi
  for m in $mods; do
    [ "$m" = YangMillsGlobal ] && continue
    replay "" "$m"
  done
fi
echo "replayed $n module runs"
if [ "$n" -eq 0 ]; then echo "KERNEL-REPLAY: 0 modules (nothing replayed)"; exit 1; fi
[ $fail -eq 0 ] && echo "KERNEL-REPLAY OK" || exit 1
