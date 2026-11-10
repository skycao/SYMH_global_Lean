# Progress ledger

Lean proof status lives here, never in the dependency graph.

## Anchor status

| Anchor | Source | State | Lean status | Last audit |
|---|---|---|---|---|
| `YangMillsGlobal.gronwall` (`gronwall_v1`) | `lemma:gronwall` | SEALED (2026-11-10) | **PROVED** (two-key: seal audit PASS + full fresh kernel replay OK) | seal audit 2026-11-10 (`audits/2026-11-10-seal-gronwall.md`) |
| `YangMillsGlobal.supermartingale_Z_bound` (`supermartingale_Z_bound_v1`) | `prelim:lem-Z-supermartingale-bound` | DRAFT_SORRY (frozen 2026-11-10, A-002) | FROZEN_UNPROVED | pre-approval PASS (2026-11-10) |

## Integration log

### 2026-11-10 — session 1: infrastructure + pilot proposal (no landing)

- Repository had no policy, ledgers, or manifest; created `AGENTS.md`,
  `CLAUDE.md`, `formalization/*`, and `mathlib_project/scripts/*`
  (vendored `check_frozen_anchors.py`, `check_lean_modules.py`; new
  `lint_forbidden.py`, `axiom_audit.py`, `kernel_replay.sh`, `check_all.sh`).
- `lakefile.toml`: added `lean_lib YangMillsGlobal` (globs `YangMillsGlobal.*`).
  Ported template `MathlibProject.lean`, `MathlibProject/Basic.lean` to modules
  (semantics-neutral). `lake build YangMillsGlobal MathlibProject`: OK.
- Forbidden lint: OK on tree; mutation fixture (one-line `elab`,
  `native_decide`, `maxHeartbeats`, `implemented_by`) caught 4/4.
- Nothing frozen, nothing committed.

    DRAFT_ANCHORS: 0
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 0

### 2026-11-10 — session 1 (cont.): freeze `gronwall_v1` (not committed)

- Author chose the `EReal.exp` form (v2); fresh independent re-audit PASS
  (`audits/2026-11-10-preapproval-gronwall-v2.md`); author approved (A-001).
- Wrote `YangMillsGlobal/Frozen/Prelim/Gronwall.lean` (body `by sorry`),
  provider stub `YangMillsGlobal/Proofs/Prelim/Gronwall.lean` (no declarations),
  `frozen-anchors.json` (state `DRAFT_SORRY`).
- Byte check: frozen file minus markers/provider import/body layout has sha256
  `8be2cfa5…a723` = audited candidate.
- Hashes: ABI `ad70d845…5366` (`scripts/abi_hash.py`, deterministic over 2 runs),
  prefix `28ece6ba…78cb`, suffix `169ad007…b164`.
- `scripts/check_all.sh`: CHECK-ALL OK — forbidden lint OK (5 files); module
  check PASS (tracked 2 + untracked 3); FROZEN-ANCHOR GUARD OK; `lake build
  YangMillsGlobal` OK (warning: `sorry` at the anchor only); axiom audit OK
  (`YangMillsGlobal.gronwall`: propext, Classical.choice, Quot.sound, sorryAx →
  FROZEN_UNPROVED); kernel replay OK (3 modules).
- Gate fixes: module-check marker (`PASS`), untracked files covered, root module
  replayed with `--fresh` (prefix-mode `leanchecker YangMillsGlobal` segfaults,
  rc 139). `--full` mode (`--fresh` everywhere, ~3 min/module) required before
  any seal.
- Guard mutation test (temp copy): 4/4 caught — statement edit (prefix drift),
  draft imported elsewhere, unregistered `sorry` in provider, fake seal.
- Known cosmetic: Mathlib header-style lint wants a module docstring in the
  frozen file; not fixed (would change approved bytes). Future anchors include one.

    DRAFT_ANCHORS: 1 (YangMillsGlobal/Frozen/Prelim/Gronwall.lean)
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 0

### 2026-11-10 — session 1 (cont.): Item 1 in progress (not committed)

Lean track (helpers below the anchor; NOT source nodes, NOT the anchor):
- `YangMillsGlobal/Analysis/RunningEssSup.lean` (Sonnet worker): theorems
  `YangMillsGlobal.eLpNorm_top_restrict_Icc_mono`,
  `YangMillsGlobal.ae_enorm_le_eLpNorm_top_restrict_Icc`, auxiliary
  `YangMillsGlobal.volume_running_ess_sup_bad_null`. Orchestrator re-verified:
  build OK (no warnings), axioms [propext, Classical.choice, Quot.sound] for all
  three, FORBIDDEN-LINT OK. Status: helper proved (not an anchor).
- `YangMillsGlobal/Analysis/IntegralGronwall.lean` (Opus worker):
  `YangMillsGlobal.le_mul_exp_lintegral_of_le_add_lintegral` (fixed interface) +
  `add_intervalIntegral_le_mul_exp_of_le_add_intervalIntegral` (real integral
  Gronwall via FTC for absolutely continuous functions) +
  `intervalIntegral_toReal_eq_toReal_setLIntegral_Icc`. Orchestrator re-verified:
  build OK (no warnings), axioms [propext, Classical.choice, Quot.sound] for all
  three, FORBIDDEN-LINT OK. Status: helper proved (not an anchor).
- Assembly in provider `YangMillsGlobal/Proofs/Prelim/Gronwall.lean`: Sonnet
  worker running.
- Seal-rule defect found: a theorem with binders before the colon cannot be
  sealed by bare `by exact P` (tested: Lean type mismatch). Patched vendored
  `scripts/check_frozen_anchors.py` to also accept `by exact P x1 … xn` with
  x1…xn exactly the anchor's explicit binder names in order (nothing else).
  New `scripts/test_guards.py` (18 mutation cases, records the catching layer):
  GUARD-TESTS OK.

Graph track:
- `formalization/DEPGRAPH.md` (root `lemma:gronwall` → step
  `lemma:gronwall#omitted-proof`, SOURCE_GAP: proof omitted, no citation),
  `formalization/DEPGRAPH_COVERAGE.md` (2 items). Linter vendored to
  `formalization/tools/proof_depgraph.py` with one patch (`--frozen-root`:
  FROZEN_FILE resolved against `mathlib_project/`, matching the manifest);
  wrapper `formalization/tools/lint_graph.sh`. Lint OK (without
  `--require-reviewed`).
- Slice review (`slice-review/opus-1`): 2 nodes + 2 items PASS; optional fixes 1–4
  applied (`audits/2026-11-10-topology-slice-gronwall.md`).
- Global review (`global-review/opus-2`): GLOBAL_REVIEW PASS; SCOPE paragraph,
  interpretive-L^inf note, wording fixes applied
  (`audits/2026-11-10-topology-global-gronwall.md`).
- Publication gate `formalization/tools/lint_graph.sh --reviewed --check`: OK.
  Graph PUBLISHED for root `lemma:gronwall` (topology only; no proof status).

### 2026-11-10 — session 1 (cont.): `gronwall_v1` SEALED and PROVED (not committed)

Declarations checked:
- `YangMillsGlobal.gronwall` (frozen anchor, `YangMillsGlobal/Frozen/Prelim/Gronwall.lean`):
  body sealed to `by exact YangMillsGlobal.Proofs.gronwall T f a b hf_nonneg ha_nonneg hb_nonneg ha hf hb h`
  (1 line, 92 B); prefix/suffix/ABI hashes unchanged (`28ece6ba…`, `169ad007…`, `ad70d845…`).
- `YangMillsGlobal.Proofs.gronwall` (provider, Sonnet worker; orchestrator cosmetic
  edits: docstring, one long line split).
- Helpers: `YangMillsGlobal.eLpNorm_top_restrict_Icc_mono`,
  `…ae_enorm_le_eLpNorm_top_restrict_Icc`, `…volume_running_ess_sup_bad_null`
  (RunningEssSup.lean, Sonnet); `…le_mul_exp_lintegral_of_le_add_lintegral`,
  `…add_intervalIntegral_le_mul_exp_of_le_add_intervalIntegral`,
  `…intervalIntegral_toReal_eq_toReal_setLIntegral_Icc` (IntegralGronwall.lean, Opus).

Build/axiom/kernel:
- `scripts/check_all.sh`: CHECK-ALL OK (lint, modules, guard, build, axiom audit,
  per-module replay). Build warnings: provider unused binders (`hf_nonneg`,
  `ha_nonneg`, `hb_nonneg`, `hb` — source premises not needed by the proof);
  frozen-file module-docstring style lint (approved bytes, left as is).
- Axioms: `YangMillsGlobal.gronwall`, `YangMillsGlobal.Proofs.gronwall`, all six
  helpers: [propext, Classical.choice, Quot.sound]. No sorryAx.
- `scripts/kernel_replay.sh --full` (old per-module `--fresh` form): 5 modules,
  KERNEL-REPLAY OK, 13 min 56 s. Import closure: 4,519 modules, 423,892 constants.

Audit: independent seal audit (fresh Opus) — DECLARATION_FIDELITY, SEAL_INTEGRITY,
HYPOTHESIS_DISCHARGE, AXIOM_CLOSURE all PASS; PROOF_STATUS PROVED
(`audits/2026-11-10-seal-gronwall.md`). EXCESS binders: 0.

Integration after PROVED:
- Root `YangMillsGlobal.lean` now `public import`s the sealed anchor.
- `kernel_replay.sh`: `--full` now one `--fresh` replay of the root closure (+ any
  module outside it); per-module mode skips the declaration-free root (fails if
  the root ever gains a declaration).
- Graph header FROZEN_MANIFEST hash updated to `3efaf034…` after the state change;
  `lint_graph.sh --reviewed --check` OK.
- `scripts/test_guards.py`: draft baseline rebuilt in copies; new case "draft
  imported by root module"; GUARD-TESTS OK (19 cases + sealed tree as-is).

    DRAFT_ANCHORS: 0
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 1 (YangMillsGlobal.gronwall)

Remaining obligations: none for `gronwall_v1`. Pilot: Z-supermartingale awaiting
author decision (statement approval, R-001, optional `0 < C`); commit permission.
- New single-pass `scripts/kernel_replay.sh --full` validated: one `--fresh` replay
  of the root closure covering all 5 project modules, KERNEL-REPLAY OK, 3 min 27 s
  (was 13 min 56 s).

### 2026-11-10 — session 1 (cont.): freeze `supermartingale_Z_bound_v1` (branch `formalization/z-supermartingale`, not committed)

- PR #1 merged into `main` (`cc4079b`); work continues on branch `formalization/z-supermartingale`.
- Author approved the Z-supermartingale statement as written (A-002): literal
  `∃ C : ℝ`, binder names as shown, `condLExp` for this anchor. Campaign-wide
  R-001 still PROPOSED.
- Frozen file generated mechanically from the approved candidate bytes; reverse
  check reduces it to sha256 `ffe161aa…bb3` = approved candidate. Candidate copy deleted.
- Hashes: ABI `8ee78150…97e3` (deterministic over 2 runs), prefix `4edb60e9…0c39`,
  suffix `169ad007…b164`. Provider stub `YangMillsGlobal/Proofs/Prelim/SupermartingaleZ.lean`
  (no declarations), export `YangMillsGlobal.Proofs.supermartingale_Z_bound`.
  Seal-rule binder list: c K p hc hK hp r α hr₀ hr hα₀ hα.
- `scripts/check_all.sh`: CHECK-ALL OK (lint 9 files; modules; guard; build;
  axiom audit: `YangMillsGlobal.supermartingale_Z_bound` has sorryAx → FROZEN_UNPROVED;
  per-module replay 6 runs). GUARD-TESTS OK (19). Graph manifest hash updated;
  graph gate OK (the Z anchor is not yet a graph root).

    DRAFT_ANCHORS: 1 (YangMillsGlobal/Frozen/Prelim/SupermartingaleZ.lean)
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 0

Next: source dependency graph for root `prelim:lem-Z-supermartingale-bound`
(five proof steps; external inputs: conditional Jensen/Hölder, tower, pull-out,
optional stopping), then the `condLExp` infrastructure layer and proofs.
