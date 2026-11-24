# Formalization policy: `Yang-Mills_Global.tex`

This repository formalizes `Yang-Mills_Global.tex` in Lean 4 + Mathlib using
the frozen-anchor workflow of the `lean-orchestrator` skill. These rules
override generic skill defaults. Every worker brief repeats the HARD RULES
section verbatim.

**Starting a session:** read `formalization/HANDOFF.md` first (current state,
next step, playbook), then `formalization/PROGRESS.md` and `formalization/RULINGS.md`
as needed.

**Collaborators:** the workflow for collaborators (roles, issues, branches, merging)
is in `CONTRIBUTING.md`; new collaborators read `ONBOARDING.md` once when joining.

## Pinned inputs

- Source: `Yang-Mills_Global.tex`, git blob introduced in commit `54eeb35`,
  sha256 `ab21a814b667c66785da8e514a00086d4a6007a8ae492fdd0ccb8d0892e96b7c`.
  Any change to the `.tex` is a new source revision: record it in
  `formalization/PROGRESS.md` and re-check every anchor's source range.
- Lean project: `mathlib_project/` (toolchain `leanprover/lean4:v4.36.0-rc2`,
  Mathlib `v4.36.0-rc2`, rev `9d581dff`). Campaign library: `YangMillsGlobal`.

## Roles and ownership

- The lead orchestrator (the main session, designated by Sky Cao) owns:
  everything under `mathlib_project/YangMillsGlobal/Frozen/`,
  `mathlib_project/frozen-anchors.json`, `formalization/DEPGRAPH*.md`,
  `formalization/RULINGS.md`, all ledgers in `formalization/`, `lakefile.toml`,
  `scripts/`, and integration/landing — except what a stream orchestrator owns.
- A stream orchestrator (designated by Sky Cao, or an author who claimed the stream
  on its tracking issue under `CONTRIBUTING.md` §1.2; rulings R-025, R-026) owns
  that stream's frozen directory, candidates, task briefs, audits, source notes
  and records section, and may append that stream's entries to the shared files
  (`frozen-anchors.json`, the root module's imports, the `DEPGRAPH.md` manifest
  hash, `RULINGS.md`, `PROGRESS.md`) only under the landing protocol of
  `CONTRIBUTING.md` §4.1 (reserved R-/A- numbers, landing lock, rebase on `main`,
  regenerate shared entries, `scripts/check_all.sh` on the combined state). A
  stream orchestrator never edits another stream's frozen files, `scripts/`,
  `lakefile.toml` or the guard configuration; changes there go through the lead
  orchestrator.
- Workers edit only the files named in their brief. Reviewers/auditors edit
  nothing in the repository; they write only in their own scratch directory
  and return reports, which the orchestrator records under `formalization/audits/`.
- An auditor is never the author of what it audits, and a topology reviewer is
  never an extractor of the slice it reviews.

## Statuses (never collapse them)

`FROZEN_UNPROVED` (approved, `DRAFT_SORRY`), `PROVED` (sealed + kernel replay +
axiom audit + independent audit), `CONDITIONAL`/`SHELL` (internal helpers only),
`CLAIMED`/`PARTIAL`. Source topology (`formalization/DEPGRAPH.md`) never
records Lean proof status; Lean status lives in `formalization/PROGRESS.md`.

## HARD RULES (repeat verbatim in every worker brief)

1. Never edit a frozen file (`YangMillsGlobal/Frozen/**`) or
   `frozen-anchors.json`. If a frozen declaration looks wrong or the available
   API is inadequate, STOP and report; do not work around it.
2. Never add a hypothesis that is a proof step, an estimate, a predecessor's
   conclusion, or a "bridge"/"input" bundle to any source-facing statement.
   Conditional helpers are allowed only as internal lemmas with distinct names
   and are never reported as the source result.
3. No `sorry`, `admit`, `axiom`, `constant`, `opaque`, `native_decide`,
   `implemented_by`, `extern`, `unsafe`, metaprogramming (`elab`, `macro`,
   `syntax`, `run_cmd`, …) or `set_option` overrides of `maxHeartbeats`,
   `synthInstance.*`, `maxRecDepth`, `debug.*`, `backward.*`. The only
   permitted `sorry` is the single manifest-registered body of a
   `DRAFT_SORRY` anchor.
4. Never import a `DRAFT_SORRY` anchor or its registered provider module
   (other than the provider importing nothing from the anchor). Production
   code consumes only `SEALED`/`PROVED` exports.
5. Every `.lean` file is a Lean module: `module` first, then
   `public import` for interface imports and plain `import` for proof-only
   imports, `public section`; source-facing definitions are `@[expose]`.
   Max 1500 lines per file.
6. Builds: at most one targeted `nice -n 5 lake build <Module>` at a time per
   worker; never `lake clean`, `lake update`, `lake exe cache`, toolchain or
   dependency changes; never touch `.lake/packages` or delete build artifacts.
   Research/review agents run only `nice -n 5 lake env lean <scratch file>`.
7. Sub-agents never commit, push, or stage; they report changed files to the
   session that briefed them. A top-level session commits and pushes only to its
   own work branch, with its human's go-ahead, never to `main`, and only files
   its role allows (orchestrator, worker or auditor; see `CONTRIBUTING.md` §1).
   Merging follows `CONTRIBUTING.md` §4.
8. Transient probes live only in the session scratchpad or a fresh system temp
   directory (`mktemp -d`), never in the repo; delete them when done.
9. Use the file Edit/Write tools for file changes (no `python3` heredocs or
   `sed -i`), and run Lean and project checks in exactly these forms:
   `nice -n 5 lake build <Module>`, `nice -n 5 lake env lean <file>`,
   `nice -n 5 lake env leanchecker <Module>`, `python3 scripts/<checker>.py …`,
   `scripts/check_all.sh`, `scripts/kernel_replay.sh [--full]`,
   `formalization/tools/lint_graph.sh …`; keep shell commands simple.

## Machine resources

16 cores / 64 GB (macOS). The `lean-compile-gate.sh` gate is NOT installed
(macOS has no `flock`); concurrency is enforced by the orchestrator instead:
at most 2 concurrent Lean-building workers plus one orchestrator check.

## Models for subagents

Sonnet: bounded Mathlib searches, routine proofs. Opus 5.5 (or Fable): hard
mathematical reasoning, statement audits, topology reviews. Each brief states
the model explicitly.

## Landing gate

Use the handoff document review in [CONTRIBUTING.md §4](CONTRIBUTING.md#4-merging-and-landing)
when the entire combined diff changes only `formalization/HANDOFF.md` and/or
`formalization/ORCHESTRATOR-HANDOFF.md`. The Lean landing gate is optional for that diff.

For landings requiring a Lean gate, run `scripts/check_all.sh` from `mathlib_project/`
(forbidden-construct lint,
module check, frozen-anchor guard, library build, axiom audit, kernel replay
with `leanchecker`). Every step must print its success marker. The kernel replay
(R-019) runs one `leanchecker --fresh` replay of the root module's import closure
(Lean core + Mathlib + project) and a per-module replay of every module outside it,
so `check_all.sh` already includes the check formerly required as `--full` before any
seal. Before a seal, the sealed anchor must already be imported by the root module
(guard rule 1). After any change to a guard script:
`scripts/test_guards.py` (mutation suite) must print `GUARD-TESTS OK`.
Source graph gate: `formalization/tools/lint_graph.sh --reviewed --check`. Stage explicit
paths only and inspect the full staged diff before committing.

## Records

`formalization/PLAN.md` (scope and phases), `formalization/PROGRESS.md`
(status ledger and per-integration reports), `formalization/HANDOFF.md`
(current state for the next session), `formalization/RULINGS.md` (rulings
and approvals, by any of the paper's authors; R-017), `formalization/FINDINGS.md` (errata/deviation ledger),
`formalization/source-notes/` (transcriptions; evidence only),
`formalization/audits/` (audit reports).
