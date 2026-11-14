# Progress ledger

Lean proof status lives here, never in the dependency graph.

## Anchor status

| Anchor | Source | State | Lean status | Last audit |
|---|---|---|---|---|
| `YangMillsGlobal.gronwall` (`gronwall_v1`) | `lemma:gronwall` | SEALED (2026-11-10) | **PROVED** (two-key: seal audit PASS + full fresh kernel replay OK) | seal audit 2026-11-10 (`audits/2026-11-10-seal-gronwall.md`) |
| `YangMillsGlobal.supermartingale_Z_bound` (`supermartingale_Z_bound_v1`) | `prelim:lem-Z-supermartingale-bound` | SEALED (2026-11-11) | **PROVED** (two-key: seal audit PASS + full fresh kernel replay OK) | seal audit 2026-11-11 (`audits/2026-11-11-seal-supermartingale-Z.md`) |

Frozen definitions (whole-file `SEALED` definition anchors; no proof obligation; approval A-003,
pre-approval audit `audits/2026-11-11-preapproval-layer1.md`):

| Anchor | Export | Source | Frozen |
|---|---|---|---|
| `torus2_v1` | `Torus2` (+ companion instance `fact_two_pi_pos`) | L985 | 2026-11-13 |
| `torusProj_v1` | `torusProj` | L985 | 2026-11-13 |
| `torusPartial_v1` | `torusPartial` | L1052–1056 | 2026-11-13 |
| `ymhSetting_v1` | `YMHSetting` | `intro:assumption-setup`, L965–974 | 2026-11-13 |
| `oneFormVal_v1` | `OneFormVal` | `notation:norms-forms`, L2598–2602 | 2026-11-13 |
| `covD_v1` | `covD` | `e:defDA`, L1050–1056 | 2026-11-13 |
| `curvature_v1` | `curvature` | L1057–1065 | 2026-11-13 |
| `covDivCurvature_v1` | `covDivCurvature` | `notation:covariant-divergence-two-form`, L2629–2634 | 2026-11-13 |
| `isYMFlowOn_v1` | `IsYMFlowOn` | `e:YMHF`, L1095–1099 | 2026-11-13 |

Layer 2 (approval A-004, pre-approval audit `audits/2026-11-13-preapproval-layer2.md`), all frozen
2026-11-13 under `Frozen/Analysis/` unless noted: `testFunctions`, `cNorm`, `TestDual`,
`IsDistribution`, `IsRepresentedBy`, `freqAngle`, `trigCos`, `trigSin`, `heatFlow`,
`negHolderNorm`, `negHolderSpace` (all `def:Holder-space`, L3413–3415); `IsContNegHolderOn` (L1943),
`IsRightLimitNegHolder` (L1944), `TendstoNegHolderUniformlyOn` (L1943), `IsLocBddNegHolder`
(L1941); `twoFormNorm` (`Frozen/Setting/`, L2603–2606).

Layer 3 (approval A-005, pre-approval audit `audits/2026-11-13-preapproval-layer3.md`), all frozen
2026-11-13 under `Frozen/Noise/`: `NoiseSpace` (L8214, `local:notation-Y-valued-objects`),
`IsCylindricalWiener` (L1016–1018, L1108, L9252–9259), `shiftNoise` (L13657–13662).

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

- R-001 APPROVED by the author (2026-11-10): `condLExp` is the paper-wide default
  reading of conditional expectations of nonnegative random variables.

### 2026-11-11 — session 1 (cont.): Z-lemma graph extraction + condLExp layer (branch `formalization/z-graph`, not committed)

Graph (topology only):
- Root `prelim:lem-Z-supermartingale-bound` added to DEPGRAPH.md: 13 source nodes
  (Step 1 SOURCE_GAP `#step1-asymptotics`; displays eq-Z-bound-large/small-values,
  eq-supermartingale, eq-supermartingale-simpler, eq-supermartingale-application,
  eq-single-excursion, eq-excursion-starting-below; steps H-properties,
  concavity-inequality, H-lower-bound, time-shifted application, step5) + 4 uncited
  standard externals (conditional Jensen, conditional Hölder, tower, pull-out).
  EXTERNAL_POLICY extended to `external:standard#…` for uncited standard facts.
  Coverage: 12 new items (2 EXCLUDED: nu-footnote, remarks 3656–3666).
  `lint_graph.sh --check` OK; TOPOLOGY_STATUS PROPOSED (reviews pending).

Lean infrastructure (started off-frontier; reason: tower/pull-out/Jensen are used by
several Z-lemma nodes and by both later §3.5 propositions):
- `YangMillsGlobal/Probability/CondLExp.lean` (Opus worker, stopped by the author
  after its build passed): `YangMillsGlobal.condLExp_condLExp_of_le` (tower),
  `YangMillsGlobal.condLExp_mul_of_measurable_left` (pull-out), auxiliary
  `setLIntegral_mul_condLExp_of_measurable_left`.
- `YangMillsGlobal/Probability/CondLExpJensen.lean` (Sonnet worker):
  `YangMillsGlobal.condLExp_comp_le_of_eq_iInf_affine` (conditional Jensen for
  countable infima of affine maps), auxiliary `condLExp_const_add_mul_ae_eq`.
- Orchestrator verification: both modules build with no warnings; exact-type checks
  of all three fixed interfaces OK; axioms [propext, Classical.choice, Quot.sound];
  FORBIDDEN-LINT OK (11 files). Status: helpers proved (not anchors).
- `YangMillsGlobal/Prelim/ZLemma/Step1.lean` (Opus worker): `YangMillsGlobal.zLemma_exists_R_A`
  (Step 1, the graph's SOURCE_GAP node `#step1-asymptotics`, supplied by the
  formalization) + auxiliaries `zLemma_one_sub_rpow_le`, `zLemma_rpow_le_sub`.
  Orchestrator verification: build OK (no warnings), exact-type check OK, axioms
  [propext, Classical.choice, Quot.sound], no sorry. Status: helper proved.
- `YangMillsGlobal/Probability/CondLExpRpow.lean` (Sonnet worker):
  `YangMillsGlobal.rpow_eq_iInf_affine`, `YangMillsGlobal.condLExp_rpow_le`
  (conditional power/Hölder inequality, R-001 setting) + 2 auxiliaries.
  Orchestrator verification: build OK, exact-type checks OK, axioms standard, no sorry.
- `YangMillsGlobal/Probability/CondLExpIter.lean` (Sonnet): `condLExp_le_of_condLExp_succ_le`
  (iterating one-step supermartingale inequalities). Verified: exact type, axioms standard.
- `YangMillsGlobal/Prelim/ZLemma/Defs.lean` (orchestrator, shared API): `zAbove`
  (event "Z above R at times j..j+n", replaces stopped processes) + `mem_zAbove_iff`.
- `YangMillsGlobal/Prelim/ZLemma/HFunction.lean` (Opus): `zH` (internal def, body as
  fixed) and `zH_zero`, `zH_monotone`, `zH_eq_iInf_affine`, `zH_succ_ofReal_le`,
  `zH_ofReal_rpow_ge` + 4 auxiliaries. Verified: build OK, exact types, axioms standard.
- Steps 3–5 interfaces fixed by the orchestrator (Steps 4/5 are internal conditional
  helpers whose hypotheses are literally the Step 3/4 conclusions, to be discharged in
  the provider). Running: Step 5 (Opus), Step 3 (Opus). Queued: Step 4 (Sonnet).
- Slice review of the Z graph (Opus): FAIL on 9/18 nodes + 6 coverage items
  (false concavity record at z = 0; "(stopping time)" smuggled into hypotheses;
  dropped r/alpha premises; missing externals mono/add/hitting-time; Jensen ill-formed
  at +inf; Step 3 not generic in the process; missing series-bound node; coverage gaps).
  All fragments applied (24 nodes); lint OK; re-review requested from the same reviewer.
- `YangMillsGlobal/Prelim/ZLemma/Step5.lean` (Opus): `zLemma_step5` (conditional helper;
  hypotheses = Step 3/4 conclusions) + `zLemma_step5_cover`,
  `zLemma_summable_one_div_add_one_rpow`. Its `measurableSet_zAbove` helper was moved
  by the orchestrator into the shared `Defs.lean` (avoids a name clash with Step 3;
  Defs now publicly imports the Borel structure on ℝ). Verified: Defs + Step 5 build,
  exact type, axioms standard, no sorry. (Cosmetic: one >100-char line in the fixed
  statement.)
- Slice re-review of the Z graph: PASS 22/22 nodes, 14/14 Z coverage items; marked
  REVIEWED (`audits/2026-11-11-topology-slice-Z.md`). Global review running.
- Step 4 (Sonnet) launched; Step 3 (Opus) running (told about the shared lemma).
- `YangMillsGlobal/Prelim/ZLemma/Step4.lean` (Sonnet): `zLemma_excursion_from_below`
  (conditional helper). Verified: exact type, axioms standard, no sorry.
- `YangMillsGlobal/Prelim/ZLemma/Step3.lean` (Opus): `zLemma_single_excursion`
  (conditional on the Step 1 large-value bound; generic start time j) +
  `zLemma_step3_*` auxiliaries (one private: `zLemma_step3_zH_iter`). B = max 1 ((2/β)^γ).
  Verified: exact type, axioms standard, no sorry.
- All Z-lemma pieces proved. Provider assembly (Sonnet) launched.
- Provider `YangMillsGlobal.Proofs.supermartingale_Z_bound` (Sonnet): assembles Step 1,
  Steps 3–5; private `le_ofReal_max_rpow` (E^(1/p) ≤ ofReal g ⇒ E ≤ ofReal (max g 0 ^ p)).
- Global graph review (`global-review/opus-4`): PASS both roots; tidy-ups applied;
  graph published (`lint_graph.sh --reviewed --check` OK;
  `audits/2026-11-11-topology-global-Z.md`).
- SEALED `supermartingale_Z_bound_v1`: body `by exact YangMillsGlobal.Proofs.supermartingale_Z_bound
  c K p hc hK hp r α hr₀ hr hα₀ hα` (1 line, 98 B); ABI unchanged (`8ee78150…`);
  `check_all.sh` CHECK-ALL OK; axioms of anchor + provider [propext, Classical.choice,
  Quot.sound]; GUARD-TESTS OK. Root module now imports the sealed Z anchor.
  Pending for PROVED: full fresh kernel replay (running) + independent seal audit (running).
- Full fresh kernel replay (`kernel_replay.sh --full`): one `--fresh` run of the root
  closure covering all 17 project modules, KERNEL-REPLAY OK, 4 min 20 s (root olean
  written 09:57:25, replay started 09:57:33, so the new root was replayed).
- Independent seal audit (fresh Opus): all PASS, PROOF_STATUS PROVED, EXCESS 0
  (`audits/2026-11-11-seal-supermartingale-Z.md`).
- **`YangMillsGlobal.supermartingale_Z_bound` is PROVED.**

    DRAFT_ANCHORS: 0
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 1 (YangMillsGlobal.supermartingale_Z_bound)

Open author questions (non-blocking): K real (not dyadic)?; p > 3/2 only for r ≥ 1 in the
next proposition?; Step 1 SOURCE_GAP filled by the formalization acceptable?; Gronwall:
range of T, L^∞ as essential supremum; R-002 (pilot split policy) still PROPOSED.

- Author rulings 2026-11-11: R-003 (K real), R-004 (keep p > 3/2), R-005 (Step 1 closed
  by the formalization's proof), R-006 (Gronwall: T any real; L^∞ = essential supremum).
  All reviewer questions on both pilot anchors are resolved. R-002 APPROVED 2026-11-11.

### 2026-11-11 — end of session 1: hand-off (branch `formalization/session-handoff`)

- PR #3 merged (`45aff60`); Phase 0 complete.
- Permissions: shared `.claude/settings.json` (`Bash(shasum -a 256 *)`); machine-local,
  git-ignored `.claude/settings.local.json` allowlisting the exact Lean/check command
  forms (author-approved "option 2"); tool-use rule added as AGENTS.md hard rule 9.
- `HANDOFF.md` rewritten as the entry point for a fresh session (state, next step =
  Phase 1 §3.5 propositions, playbook, housekeeping); `PLAN.md` phases updated;
  AGENTS.md points new sessions to HANDOFF.md.

### 2026-11-11 — session 2: Phase 2 design for the §2.3 global theorems (branch `formalization/section2-design`)

- Author redirected the campaign from Phase 1 (§3.5) to the §2 main results, then to the two
  global theorems `thm:global_soft` / `thm:global_hard` (R-007).
- New records: `source-notes/section2-main-results.md` (inventory of all §2 statements, with
  classes and watch items); `PHASE2-DESIGN.md` (17-layer definitional closure of the two
  theorems; decisions G1–G8 and their status).
- Author rulings R-007…R-015 (scope; meaning of item (i) incl. every ρ and a.s. convergence;
  any probability space; nested parameter reading; `∫⁻` + measurability; G ≤ O(n) closed
  connected; 𝕋² as its own type; predicates + ∃! for "the unique solution" objects; pathwise
  noise).
- Layer 1 (torus, `YMHSetting`, ∇_A, F_A, ∇_A^*F_A, `IsYMFlowOn`) drafted transiently and
  elaborated; independent Opus pre-approval audit + re-audit: PASS / PASS-WITH-NOTES
  (`audits/2026-11-11-preapproval-layer1.md`); the isonormal white-noise draft was withdrawn
  (finding 1) in favour of R-015. Candidate `candidates/Layer1.lean.txt` (git-ignored, sha256
  `3839a14d…c25b`) shown to the author; walkthrough in progress; **not yet approved**.
- Nothing frozen; no Lean files added to the library; no build of `YangMillsGlobal` needed.

### 2026-11-13 — session 3: Layer 1 approved (A-003) and frozen (branch `formalization/section2-design`, not committed)

- Walkthrough completed (ρ, `continuous_ρ`, `ρStar`/`ρ_exp`, `mass*`, `OneFormVal`/`WithLp.toLp`,
  `covD`, `curvature`, `covDivCurvature`, `IsYMFlowOn`, `WithTop`/`ℕ∞ω` smoothness orders). The
  author's collaborator asked about Mathlib's Lie group API: checked in the pinned Mathlib
  (`LieGroup`, `GroupLieAlgebra`; no exp, Ad, closed-subgroup theorem, or O(n) `LieGroup`
  instance; `LieRing` extends `AddCommGroup`, clashing with `NormedAddCommGroup` on an abstract
  𝔤). Author kept the current encoding and approved the exact candidate (A-003), with
  `fact_two_pi_pos` frozen together with `Torus2`.
- Frozen: 9 whole-file `SEALED` definition anchors under `YangMillsGlobal/Frozen/Setting/`
  (`Torus2`, `TorusProj`, `TorusPartial`, `YMHSetting`, `OneFormVal`, `CovD`, `Curvature`,
  `CovDivCurvature`, `IsYMFlowOn`). Each file: comment line, `module`, narrowed `public import`s
  (computed with `#min_imports in`, plus `FiniteDimensional.Defs` for the `variable` line in
  `CovD`), module docstring, `@[expose] public section`, namespace, then the candidate's blocks
  **verbatim** (scratch reduction check: every declaration block and `variable` block occurs
  verbatim in the candidate of sha256 `3839a14d…c25b`, and every candidate declaration block is
  frozen — REDUCTION OK). Manifest: transitive `definition_closure`, ABI hashes computed twice
  (identical), contract ids = source labels where they exist.
- Guard patch (`scripts/check_frozen_anchors.py`, YangMillsGlobal patch 2026-11-13): a definition
  anchor's single primary declaration may be `def`, `abbrev` or `structure` (was: literal `def`
  only); optional manifest field `companion_instances` (definition anchors only; nonempty, unique,
  each a named non-private `instance` declared exactly once; registered as exports). Nothing else
  may appear in the file. `scripts/axiom_audit.py` also audits companion instances.
  `scripts/test_guards.py`: 12 new definition-anchor mutation cases (byte mutations are re-hashed
  into the manifest so the kind/companion rules themselves are exercised) → `GUARD-TESTS OK (31 cases)`.
- Root module `YangMillsGlobal.lean` re-exports the 9 frozen definition modules.
- Gates: `scripts/check_all.sh` → CHECK-ALL OK (new modules build warning-free; axiom audit:
  all 10 new exports use only `propext`, `Classical.choice`, `Quot.sound`);
  `scripts/kernel_replay.sh --full` → KERNEL-REPLAY OK (root closure covers all 26 project modules).
- `DEPGRAPH.md`: `FROZEN_MANIFEST` hash updated to the new manifest (`c1ba09a4…0937`); no graph
  nodes changed (definitions are not graph roots). `lint_graph.sh --reviewed --check` rc 0.

    DRAFT_ANCHORS: 0
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 9 (definition anchors)

- Landed as commit `8eab5f1`; PR #5 opened (`formalization/section2-design` → `main`).
- Layer 2 drafted (distributions as finite-order linear functionals on smooth test functions;
  𝒞^α_x for α < 0 as the closure of C^∞ in the heat-flow form of the Besov–Hölder norm; C⁰_t,
  right limits, uniform convergence, L^∞_loc (pointwise); two-form norm). Independent Opus audit:
  draft 1 HOLD (junk-zero norm on non-distributions, α < 0 only, missing L^∞_loc); draft 2 fixes
  them (norm = ∞ unless α < 0 and u is a distribution), re-audit: no blocking findings
  (`audits/2026-11-13-preapproval-layer2.md`). Candidate draft 2 sha256 `b44b2b51…58b6`, shown to
  the author with a line-by-line walkthrough.
- Layer 2 approved (A-004) and frozen: 16 whole-file `SEALED` definition anchors
  (`Frozen/Analysis/*`, `Frozen/Setting/TwoFormNorm.lean`). Imports from `#min_imports in`
  minus incidental modules (`Batteries.Data.BinaryHeap.WF`, `ModuleCat.Topology.Basic`,
  `Order.CompletePartialOrder`, which only happened to contain lemmas used; the build confirms
  they are not needed). Scratch reduction check: every declaration block and the
  `open scoped Topology ENNReal` line verbatim from the approved candidate, each block frozen once
  — REDUCTION OK. ABI hashes computed twice (identical); manifest entries generated by a scratch
  script (transitive closure from the frozen import graph) and inserted with Edit. One accepted
  style warning: `HeatFlow.lean:31` is 101 characters (approved bytes). Root module re-exports the
  16 modules. Gates: guard OK; `check_all.sh` → CHECK-ALL OK (axiom audit: standard axioms only;
  41 module replays); `scripts/kernel_replay.sh --full` → KERNEL-REPLAY OK (root closure covers
  all 42 project modules); `DEPGRAPH.md` `FROZEN_MANIFEST` hash updated to `ec412cde…c379`,
  `lint_graph.sh --reviewed --check` rc 0.
- Layer 2 landed via PR #6 (PR #5 had been merged before the layer-2 push); merged branches deleted.

### 2026-11-13 — session 3 (cont.): collaborator onboarding (branch `docs/collaborator-onboarding`)

- New `ONBOARDING.md` (one-time: setup guide, untested on a fresh machine, then project
  orientation), `CONTRIBUTING.md` (ongoing workflow: roles, issues, branches/PRs, merging, rules
  digest, sub-agent briefs). Both are written for Claude and non-Claude agents, which all reach
  them through `AGENTS.md` (a Claude-only onboarding skill was drafted and then dropped as
  redundant).
- `AGENTS.md`: a "Collaborators" note pointing to `CONTRIBUTING.md` and (once, when joining)
  `ONBOARDING.md`, outside the per-session instructions; HARD RULE 7 amended (R-016): sub-agents
  never commit; a top-level session commits only to its own work branch, with its human's
  go-ahead, only files its role allows; anyone may merge into `main` after re-verification
  (`CONTRIBUTING.md` §4).
- R-017: any of the paper's authors (Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao) may
  approve statements and make rulings (humans only; recorded with the approver's name); Sky Cao
  designates the orchestrator. Approvers act through their GitHub accounts (`bbringmann`,
  `skycao`, `hairer`, `zhaowenhao0205`); each approval needs a trace from the approver's own
  account, and mergers check it (`CONTRIBUTING.md` §1.1, §4). `RULINGS.md` header, `AGENTS.md` records
  line, `ONBOARDING.md` and `CONTRIBUTING.md` updated accordingly.
- No Lean changes. Layer 3 design (D1–D6) waits on branch `formalization/layer3-noise`.

### 2026-11-13 — session 3 (cont.): layer 3 drafted and audited (branch `formalization/layer3-noise`)

- Design note D1–D6 shown to Sky Cao; D2 refined to D2′ (right-continuous filtration, because
  the paper's τ^{(L)} at L13453 is a supremum-type time); strong Markov confirmed to survive D2′
  and D5. Decisions recorded as R-018.
- Candidate `NoiseSpace`, `IsCylindricalWiener`, `shiftNoise` drafted; independent Opus audit:
  draft 1 no blocking findings (finding 1: make the distribution bound locally uniform in t;
  finding 3: `[FiniteDimensional ℝ Y]`; finding 5: document negative times); draft 2 re-audit
  no blocking findings (`audits/2026-11-13-preapproval-layer3.md`). Final candidate (draft 2,
  docstring rewrapped to ≤ 100 characters) sha256 `927d1ea2…ffec`; exact text in the draft PR.
  Approved later on 2026-11-13 (A-005, below); nothing frozen yet.

    DRAFT_ANCHORS: 0
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 0

### 2026-11-13 — Layer 3 exact-text approval (A-005)

- Sky Cao: "Can you read the onboarding.md document? I approve the layer 3 text".
  Candidate sha256 rechecked:
  `927d1ea2ec6ac3c343bfde35b01126be81346575d28339fd40d4adeec65dffec`.
- Verified authenticated GitHub account `skycao`. With explicit authorization ("Yes"),
  posted [the approval and exact hash on PR #8](https://github.com/skycao/SYMH_global_Lean/pull/8#issuecomment-6870665245);
  response confirms comment author `skycao`. A-005 now satisfies R-017's trace requirement.
- No Lean files or manifest entries changed; Layer 3 is approved and awaits mechanical
  freezing and the required gates. No commit or push authorized. Documentation changes
  checked with `git diff --check`.

### 2026-11-13 — session 4: new machine set up; A-005 record audited; layer 3 frozen

- New machine (macOS 13, 8 cores): elan, `lake exe cache get` (by Sky Cao), `gh`, Python 3.12
  (the gate scripts need ≥ 3.10; run with `/usr/local/opt/python@3.12/libexec/bin` first on
  `PATH`). Baseline `check_all.sh` → CHECK-ALL OK before any change.
- Audit of the A-005 record written by another agent session (Codex): trace comment
  `6870665245` is by `skycao` and unedited; the PR #8 description is unedited since creation and
  still yields sha256 `927d1ea2…ffec`; no Lean, frozen or manifest files touched. Fixes at Sky
  Cao's request: A-005 moved from a free-standing section into the approvals table (anchor ids,
  audit, R-018 added; Codex's quoted words kept); HANDOFF rewrapped; PR #8 retitled.
- Layer 3 frozen: 3 whole-file `SEALED` definition anchors under `Frozen/Noise/`
  (`noiseSpace_v1`, `isCylindricalWiener_v1`, `shiftNoise_v1`). Imports from `#min_imports in`
  minus incidental modules (`Batteries.Data.BinaryHeap.WF`, `Order.CompletePartialOrder`), plus
  two additions the build showed necessary or the docstring promises:
  `MeasureTheory.Integral.IntervalIntegral.Periodic` and `Frozen.Setting.Torus2` for
  `MeasureSpace Torus2` in `gaussian` (missed by `#min_imports`; same imports as
  `IsRepresentedBy`), and `InnerProductSpace.ProdL2` in `NoiseSpace` so that the orthogonal-sum
  inner product is in scope wherever 𝒴 is. The candidate's `open MeasureTheory ProbabilityTheory`
  line is kept only in `IsCylindricalWiener.lean` (the namespaces do not exist under the narrower
  imports of the other two; not part of any approved declaration block). Scratch reduction check:
  the three declaration blocks, rejoined into the candidate, reproduce sha256 `927d1ea2…ffec`
  — REDUCTION OK. ABI hashes computed twice (identical); manifest entries generated by a scratch
  script (transitive closure from the frozen import graph) and inserted with Edit. Root module
  re-exports the 3 modules. Gates: guard OK; `check_all.sh` → CHECK-ALL OK (axiom audit standard
  axioms only; 44 module replays); `scripts/kernel_replay.sh --full` → KERNEL-REPLAY OK (root
  closure covers all 45 project modules); `DEPGRAPH.md` `FROZEN_MANIFEST` hash updated to
  `33e7de71…7cad`, `lint_graph.sh --reviewed --check` rc 0.

    DRAFT_ANCHORS: 0
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 3
