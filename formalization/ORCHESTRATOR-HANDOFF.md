# Lead orchestrator handoffs

## 2026-12-03 · Sky Cao designates a Claude session

Sky Cao designated this Claude session lead orchestrator, starting with recording the source
revision of #697 in `FINDINGS.md`.
[Sky's designation on #96](https://github.com/skycao/SYMH_global_Lean/issues/96#issuecomment-7386305024)
- **At cutover.** `main` was `a5c2466` (PR #696), and the PR queue was empty.
- **First change.** Branch `work/697-findings-source-revision` changes only records:
  `FINDINGS.md`, `HANDOFF.md`, `PROGRESS.md` and this file. Sky Cao decided that it needs no
  `scripts/check_all.sh` run.
- **Before the first Lean landing.** The lead will run `scripts/check_all.sh` and the reviewed
  graph lint on current `main`.

## 2026-11-29 · Sky Cao designates the Codex session

Sky Cao designated this Codex session to resume lead orchestration and manage the landing queue
on his behalf. At cutover, `main` was `37cf232` and the PR queue was empty. Before the first Lean
landing, the lead will run `scripts/check_all.sh` and the reviewed graph lint on current `main`
in its own worktree.
[Sky's designation on #96](https://github.com/skycao/SYMH_global_Lean/issues/96#issuecomment-7262250498)

## 2026-11-27: Bjoern Bringmann relinquishes the lead role

Bjoern Bringmann stepped down as lead orchestrator on 27 November 2026. He had held the role since
24 November (record below). The role was vacant until 29 November.
- **Who may take it.** Under `CONTRIBUTING.md` §1, the lead is Sky Cao or a collaborator Sky Cao
  designates. No other claim rule applies.
- **Nothing in flight.** No gate is running. No worker is building. No PR is open. No author
  question is pending.

[Role policy](../CONTRIBUTING.md#1-roles) · [Campaign index](https://github.com/skycao/SYMH_global_Lean/issues/96)

### Taking up the role

1. Sky Cao takes the role, or names the designee, in a comment on
   [#96](https://github.com/skycao/SYMH_global_Lean/issues/96).
2. The new lead records it in the header of `HANDOFF.md`. A PR that changes only `HANDOFF.md`
   and/or this file lands under the handoff-document review of `CONTRIBUTING.md` §4.
3. Before the first Lean landing, the new lead runs `scripts/check_all.sh` and
   `formalization/tools/lint_graph.sh --reviewed --check` on current `main` in their own warm
   checkout. Both must pass.

### State at the handoff

| Item | State |
|---|---|
| `main` | The merge of this record, on top of `599c1c4` (PR #684). |
| Anchors | All 442 are SEALED and PROVED. That includes `global_soft` (#104, PR #683), `global_hard` (#95, PR #669) and `covariant_local_wellposedness` (A-029). Every anchor uses only `propext`, `Classical.choice` and `Quot.sound`. |
| Clean build | On 2026-11-27, `main` `599c1c4` was compiled from scratch in a fresh checkout, with only the pinned Mathlib reused. All 1457 project modules were built from source. `scripts/check_all.sh` gave CHECK-ALL OK. The `leanchecker --fresh` replay covered the 1456 root-closure modules, which hold all 442 anchors, plus a per-module replay of `Heat/ClosedSourceParametrix.lean`. The graph lint passed. |
| Findings | None is OPEN. The six implementation gaps are RESOLVED in Lean, with declarations named in `FINDINGS.md`. |
| Open issues | #104 (`global_soft` sealed; Sky and Bjoern may close it). #108 (Sky's ongoing §4 generalization). #96 (campaign index). |

### Projects in flight

| Work | State | Next useful step |
|---|---|---|
| #108 §4 generalization (Sky Cao) | The §4.4–4.5 estimates are being generalized from the adjoint action to general skew Lie actions. Landed: the skew-action Mehler comparison (#664, #665, #671), the curvature parametrices (#673) and the finite s = 0 estimates of R-060 (#682). No sealed anchor needs this work. | **Keep it and continue it** (Bjoern, 2026-11-27). Never delete, revert or prune these modules as unused. Land each PR after the §4 checks. |
| #104 | Every part is landed and the anchor is sealed. | Close the issue when Sky and Bjoern agree. |

### Landing checklist (lessons of this lead session)

- **Every Lean landing:** run both `scripts/check_all.sh` (CHECK-ALL OK) and `lint_graph.sh
  --reviewed --check` on the combined state.
- **Merging:** merge with `--match-head-commit`, then check that the landed tree equals the gated
  tree. Documentation added after the gate goes in a separate documentation-only commit.
- **Manifest changes:** any freeze or seal that changes `frozen-anchors.json` must also update the
  `FROZEN_MANIFEST` sha256 in `DEPGRAPH.md` (line 10). Two landings missed this and were repaired
  in #680.
- **Seals:**
  - run an independent pre-seal audit of the provider (exact statement, quarantine, constant
    order) and an independent audit of the seal diff;
  - then make the seal edits: the proof body `by exact …`, the root import, the manifest state and
    the DEPGRAPH hash.
- **Collaborator work:** check open PRs and collaborator issue comments, scope requests in
  particular, at every wave.

### Known leftovers (need Lean or manifest edits and a gate)

- **Stale docstrings:** two, in `Stochastic/JumpCurlSplit.lean` (L646–647) and
  `LocalTheory/HorizonRestriction.lean` (L284–285).
- **#98 freeze nits** (`audits/2026-11-26-freeze-98.md`):
  - the `label#name` contract ids;
  - one source range;
  - some blank lines;
  - a duplicated `variable` line in `Gauge/TestFunctionIntegrability.lean`. Its ABI is part of ten
    anchors' closures, so recompute them after any change.
- **Out of the R-007 scope** (widening it is an author decision):
  - the Yang–Mills–Higgs measure theorem of §2;
  - `main:thm-pointwise-kernel` as an anchor;
  - the Phase 1 items.

---

## 2026-11-24: Sky Cao designates Bjoern Bringmann (cutover record)

Cutover record for 24 November 2026. Sky asked the outgoing lead to finish the
landing of #509 before transferring the queue to Bjoern. The landing finished
at 16:12:34 UTC. The campaign index records the handoff and subsequent queue.
[Role policy](../CONTRIBUTING.md#1-roles) · [Campaign index](https://github.com/skycao/SYMH_global_Lean/issues/96)

### Skills and setup

The repository-specific [continuous orchestration skill](skills/symh-continuous-orchestration/SKILL.md)
covers the queue, worker handoffs, approvals and the landing checks. Read it together with
[AGENTS.md](../AGENTS.md) and the [landing policy](../CONTRIBUTING.md#4-merging-and-landing).
Agents can read the skill directly. For automatic discovery, install the complete skill directory
under the project's `.claude/skills` for Claude Code or `.agents/skills` for Codex.

The reusable Lean skills on Sky's node come from `LeanAutoformalizationSkills` at
`1837b95b3d5a9fd8d311367603902ad7fe261adf`. Use the upstream installer with that checkout
for Claude Code or Codex. It installs entire skill directories with their references, scripts
and tests. Its dry run reports conflicts with an existing installation.
[Pinned upstream checkout](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/tree/1837b95b3d5a9fd8d311367603902ad7fe261adf) · [Installer instructions](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/blob/1837b95b3d5a9fd8d311367603902ad7fe261adf/README.md)

From the upstream skill checkout, use one installer pair and substitute the path of your
SYMH checkout.

```sh
python3 scripts/install_skills.py --agent claude --project /path/to/SYMH_global_Lean --dry-run
python3 scripts/install_skills.py --agent claude --project /path/to/SYMH_global_Lean

python3 scripts/install_skills.py --agent codex --project /path/to/SYMH_global_Lean --dry-run
python3 scripts/install_skills.py --agent codex --project /path/to/SYMH_global_Lean
```

Start with `lean-orchestrator` and `lean-workflow`. Use `lean-statement-audit` for exact
source-facing declarations, `build-proof-dependency-graph` for source topology,
`lean-proof-patterns` and `lean-search-discovery` for implementation, and
`lean-elaboration` for measured build bottlenecks. The upstream index also describes
architecture, naming, Lean experience, elaboration benchmarking, and publication skills.
[Pinned skill index](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/blob/1837b95b3d5a9fd8d311367603902ad7fe261adf/INDEX.md)

#### Headless Claude workers

On the outgoing node, Claude Code 2.1.329 requested bypass mode but reported
`default` in the headless session's initialization record and denied a scratch write.
A separate run with `--permission-mode acceptEdits --permission-prompts none` reported
`acceptEdits` and wrote the same disposable file. Two proof workers then used that mode
to edit their assigned Lean files. Their build requests still needed approval even
with a scoped launcher, so the lead ran the locked node-local builds. Confirm the
effective permissions in your environment before assigning edits or checks.
[Claude Code permission modes](https://code.claude.com/docs/en/permission-modes)

### Projects in flight (2026-11-24)

Read the live PR heads and current `main` before running the landing gate.

| Work | State at preparation | Next useful step |
|---|---|---|
| Landing queue | #509 landed at `2bc5eb604c35a3132f4e979473ecc7b55891838a`, including #507 and #508. The landed tree matches the full gate's tested tree `96b76797a49519188df4a092d12878d105af6962`. | Review the live drafts #511 and #512. Confirm each submitted head against the new base before any additional landing. [#509 landing report](https://github.com/skycao/SYMH_global_Lean/pull/509#issuecomment-7137289800) · [#510 landing report](https://github.com/skycao/SYMH_global_Lean/pull/510#issuecomment-7136537137) |
| Local theory #105 | Bjoern approved seven Lean types for the five §7.3 results. #508 contains the checked providers. The pair bounds and fixed-cutoff velocity recovery are on `main`. The two approved Duhamel commutators have separate proof files allocated. | Freeze the seven reviewed types and use the pair bounds in §7.3 and the §8.5 self-map and contraction. The derivative commutator review still needs the precise regularity premise and constant dependence. [Product approval](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7133720144) · [Commutator approval](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7134273136) · [File allocation](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7134375100) |
| Deterministic system #103 | #469 landed at `16ebd09` with the internal weak trace on the deterministic classical slab. The terminal forcing and zero-trace estimates from #491 are on `main`. | The §5 existence result needs negative Hölder convergence and the weighted initial bound. [#103 landing handoff](https://github.com/skycao/SYMH_global_Lean/issues/103#issuecomment-7135181530) |
| Ordinary restart #100 | #505 landed the preparation of the same gauge, flow and gauged Higgs data on every shorter positive step. The abstract chain already supplies stopping times and stopped-history measurability for causal one-step maps. | Construct the actual one-step maps using the local flow and noise laws. [#100 landing handoff](https://github.com/skycao/SYMH_global_Lean/issues/100#issuecomment-7133662505) |
| Stochastic enhancement #106 | #510 landed the fixed-time single-scale and flat smoothing moments on the original Wiener space. Draft #512 proves exact spatial, ambient and Wiener differentiation for the actual flat-tested band at positive interior times. Its proof components passed focused and exact importing checks. | Derive the time-increment estimate on the original Wiener space, combine it with the fixed-time bound and close cutoff chaining and convergence. [#106 landing handoff](https://github.com/skycao/SYMH_global_Lean/issues/106#issuecomment-7136541298) · [Draft #512](https://github.com/skycao/SYMH_global_Lean/pull/512) |
| Heat comparison #108 | Draft #511 proves the actual localized time-zero equation, both endpoint limits, the backward adjoint equation and regularity, the phased Green identity, and transport errors. These components passed focused and exact importing checks. | Assemble the interior Duhamel pairing on the actual transported field, prove integrability of the forcing up to the endpoints and derive the weighted remainder bounds. [Draft #511](https://github.com/skycao/SYMH_global_Lean/pull/511) |
| Rough backgrounds #102 | Available for self-assignment at cutover. | Use the landed order-two forced kernel estimates in the rough-to-smooth comparison, coordinating the common gauge with #103. [#102](https://github.com/skycao/SYMH_global_Lean/issues/102) |

The current campaigns are on [#96](https://github.com/skycao/SYMH_global_Lean/issues/96).
The exact approval and proof records are in [RULINGS.md](RULINGS.md) and [PROGRESS.md](PROGRESS.md).
Use [DEPGRAPH.md](DEPGRAPH.md) for source dependencies.

### Cutover

1. Refresh `main`, open PR heads, contributor comments, active gate stage, and every owned
   worker's branch and last verified result. Push reviewed work to owned branches so the next
   lead can fetch it. Attach exact evidence and name any unverified part.
2. Have one landing owner at any time. Hand off the next base and candidate, and say whether a
   running gate will finish under the outgoing owner or be restarted by the incoming owner.
   Share the verified tree, gate markers and merged SHA whenever a gate finishes during the transfer.
3. Record Sky's designation in `HANDOFF.md` and link it from the campaign index. Bjoern sets
   his own agents' merge and posting permissions. Author approvals still follow §1.1.
4. Reconcile the first landing on the new lead's environment with the actual submitted head,
   pinned Lean and Mathlib, reviewed graph, full kernel replay and landed tree. Publish the
   downstream issue handoffs immediately after the verified merge.

Sky's current Penn worker slots, warm checkout, process IDs, task logs and scratch paths belong
to that node. Record or push useful results while the checkout is available. Local processes and
cache locations are regenerated on the incoming machine.
