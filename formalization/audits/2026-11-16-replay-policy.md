# Audit: replay-policy scripts (R-019), first implementation — 2026-11-16

Auditor: independent Opus agent (not the author of the scripts), read-only, briefed with the
intended security properties and the HARD RULES. Recorded by the orchestrator (session 7).
Scope: the first implementation of (a′)+(b) on branch `formalization/replay-policy`
(`kernel_replay.sh`, new `dep_closure.py`, `check_frozen_anchors.py` `check_root_closure`,
`test_guards.py`), including the later parallel `replay_many`.

**Verdict: FAIL** (two blocking findings, both with small fixes).

Verified by running (auditor): `dep_closure.py` closure = Lean's `header.moduleNames` for
`import YangMillsGlobal` (4966 external, 53 project); `test_guards.py` → GUARD-TESTS OK (38);
guard probes P1–P4 on throwaway copies; Lean accepts several imports on one header line;
a privately (plain) imported constant cannot appear in a public statement; `leanchecker`
is a stub linked to `libleanshared`. Verified by reading: `replay_many` fail-closed on
crash/kill.

| # | Severity | Finding | Resolution (orchestrator) |
|---|---|---|---|
| 1 | BLOCKING | Rule 1 skipped SEALED **definition** anchors: dropping `Frozen.Setting.TwoFormNorm` from the root left the guard OK, and the definition then got only a per-module replay. | Rule 1 now covers every SEALED anchor; mutation case "root: sealed definition not imported by root". |
| 2 | BLOCKING | The dependency hash was computed from **source** headers while `leanchecker` loads **olean** headers, and `--full` did not require a current build: a stale root olean could make the record certify modules the fresh replay never loaded. | (b) withdrawn (see R-019), so no hash or record remains. The root closure now comes from Lean (`root_closure.py`, `header.moduleNames`), and the replay first requires `lake build --no-build YangMillsGlobal` to succeed. |
| 3 | SHOULD-FIX | A draft could `public import` its provider, letting the statement see provider imports outside the root closure. | Guard: a DRAFT_SORRY anchor must import its provider by a plain `import`; mutation case. |
| 4 | SHOULD-FIX | The line-based `IMPORT` regex misses several imports on one line (also a pre-existing quarantine blind spot). | Guard: every `import` keyword outside comments/strings must belong to a one-import line, in every project file; two mutation cases (+1 accept case). |
| 5 | SHOULD-FIX | `--full` did not run the guard, so its OK alone did not imply rule 1. | `kernel_replay.sh` now runs the guard first and requires its marker. Seal recipe updated: add the root import before the gate. |
| 6 | NOTE | `reach` was computed lexically without masking comments. | Closure now from Lean (`root_closure.py`). |
| 7 | NOTE | `dep_closure.py` header parser fails open on unknown syntax. | Moot (script removed). |
| 8 | NOTE | Only the `leanchecker` stub was hashed, not `libleanshared`. | Moot (no hash). |
| 9 | NOTE | The per-machine record could be forged by pasting the hash. | Moot (no record). |
| 10 | NOTE | The root declaration-free regex misses some forms; in skip mode the root was never replayed. | Guard: the root module may hold only `module`, imports and comments; mutation case. The root is always in the fresh replay. |
| 11 | NOTE | Default 6 parallel leancheckers exceed the AGENTS.md concurrency limit. | Parallelism removed (it gave no speed-up: loading is bound by system time; several modules in one process segfault). |
| 12 | NOTE | No mutation cases for #1, #3, #4; no tests of the replay script. | Cases added (GUARD-TESTS OK, 44 cases). The replay script has no automated test; its behavior is shown in the gate output. |

## Re-audit of the final implementation ((a′) without (b))

Same auditor, same constraints. **Verdict: PASS WITH NOTES.** All four earlier blocking and
should-fix findings are resolved by the final design.

Verified by running (auditor): guard OK; `root_closure.py` → 53 project + 4966 external
modules (matches the auditor's independent `header.moduleNames` dump); GUARD-TESTS OK (44),
each new reject case fails with the intended rule; raw-string probe (below); a public statement
needing an instance from a plain (private) import fails to elaborate, so the plain provider
import also hides instances. Read in the toolchain source: `leanchecker` loads all three olean
parts (exported, server, private), so the fresh replay covers proof bodies.

| # | Severity | Finding | Resolution (orchestrator) |
|---|---|---|---|
| 1 | SHOULD-FIX | The guard's `code_mask` does not understand raw strings (`r#"…"#`): a crafted raw string in a root-closure helper can show the guard a fake `import <SEALED anchor>` line, so rule 1 passes for an anchor the root does not import; Lean's closure omits it and it gets only a per-module replay. Reproduced on a copy (needs deliberate input). | `root_closure.py` now fails unless every SEALED anchor of the manifest is in Lean's closure (Lean is the authority); the replay requires its OK marker. Negative test: a manifest copy marking a DRAFT anchor SEALED → `ROOT-CLOSURE FAILED: SEALED anchors outside the root closure`, exit 1. |
| 2 | NOTE | A concurrent worker `lake build` during the ~4 min replay can change oleans that later per-module replays (outside the closure only) load; the fresh replay is self-contained. | Covered by the concurrency policy (the orchestrator does not run the gate while workers build). |
| 3 | NOTE | Leftover `mathlib_project/.kernel-replay/` from option (b). | Deleted. |
| 4 | NOTE | `HANDOFF.md` still listed the replay-cost question as open. | Updated (R-019 resolves it). |
| 5 | NOTE | "`replay_many` fail-closed" was verified by reading, not running. | Corrected above. |

Properties (auditor): (1) every PROVED claim covered by the fresh replay — holds, given #1's
fix; (2) approved statements rest only on covered files — holds, given #1's fix; (3) at most
one fresh replay per run — holds; empty or broken closure fails closed.
