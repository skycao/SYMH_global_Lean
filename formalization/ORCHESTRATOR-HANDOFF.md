# Lead orchestrator handoff for Bjoern Bringmann

Preparation snapshot, 24 November 2026. Sky is planning the transition around 11:02 a.m.
New York time. Sky's designation establishes the effective time under the repository's
role policy. At cutover, refresh the snapshot below, record the designation in
`formalization/HANDOFF.md`, and publish the current queue in the campaign index.
[Role policy](../CONTRIBUTING.md#1-roles) · [Campaign index](https://github.com/skycao/SYMH_global_Lean/issues/96)

## Skills and setup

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

### Headless Claude workers

On the outgoing node, Claude Code 2.1.329 requested bypass mode but reported
`default` in the headless session's initialization record and denied a scratch write.
A separate run with `--permission-mode acceptEdits --permission-prompts none` reported
`acceptEdits` and wrote the same disposable file. Two proof workers then used that mode
to edit their assigned Lean files. Their build requests still needed approval even
with a scoped launcher, so the lead ran the locked node-local builds. Confirm the
effective permissions in your environment before assigning edits or checks.
[Claude Code permission modes](https://code.claude.com/docs/en/permission-modes)

## Projects in flight

Snapshot at 14:33 UTC. Use live GitHub state and check the submitted heads before acting.

| Work | State at preparation | Next useful step |
|---|---|---|
| Landing queue | #506 landed on `263c587` after all checks. Its tree is `ddc64c165ca7c11de885e4951189328f623f85fd`. #469 is the current candidate. | Finish #469's verification and run the gate for this handoff package next. [#506 landing report](https://github.com/skycao/SYMH_global_Lean/pull/506#issuecomment-7134447928) · [#469](https://github.com/skycao/SYMH_global_Lean/pull/469) |
| Local theory #105 | Bjoern approved seven Lean types for the five §7.3 results and two Duhamel commutator types. The pair bounds and fixed-cutoff velocity recovery are on `main`. The commutator proof files are allocated. | Match the complete reviewed files to the posted types and record the derivative commutator's regularity premise and constant dependence. Then freeze and use the pair bounds in the §7.3 assembly and the §8.5 self-map and contraction. [Product approval](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7133720144) · [Commutator approval](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7134273136) · [File allocation](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7134375100) |
| Deterministic system #103 | Bjoern confirmed the weak trace is an internal PDE predicate. The queue is verifying #469 at `e09fe34` against `263c587`. The internal terminal forcing and zero-trace estimates from #491 are on `main`. | The §5 existence result needs negative Hölder convergence and the weighted initial bound. [#469 author clarification](https://github.com/skycao/SYMH_global_Lean/pull/469#issuecomment-7133892670) · [#103](https://github.com/skycao/SYMH_global_Lean/issues/103) |
| Ordinary restart #100 | #505 landed the preparation of the same gauge, flow and gauged Higgs data on every shorter positive step. The abstract chain already supplies stopping times and stopped-history measurability for causal one-step maps. | Construct the actual one-step maps using the local flow and noise laws. [#100 landing handoff](https://github.com/skycao/SYMH_global_Lean/issues/100#issuecomment-7133662505) |
| Stochastic enhancement #106 | #506 landed the L¹ and L² lag-band row bounds, flat heat tests, and fixed-time spatial continuity. The closed-slab continuous version and the scalar cutoff derivative passed focused and importing checks on follow-up branches. | Finish the fixed-time Wiener moment checks and prove tested smoothing and terminal-time increments for the uniform argument. [#106 landing handoff](https://github.com/skycao/SYMH_global_Lean/issues/106#issuecomment-7134457025) · [Closed-slab branch](https://github.com/skycao/SYMH_global_Lean/tree/work/106-continuous-full-cutoff-curvature-paths) |
| Heat comparison #108 | #506 landed the terminal-variable weak trace. The annular commutator on the actual time-zero column passed its focused and importing checks and independent source review. | Use the nested cutoff identity and the time-zero column semigroup law to derive the base-zero Duhamel representation. [#108 landing handoff](https://github.com/skycao/SYMH_global_Lean/issues/108#issuecomment-7134457546) · [Annulus branch](https://github.com/skycao/SYMH_global_Lean/tree/work/108-mehler-cutoff-annulus) |
| Rough backgrounds #102 | Available for self-assignment at this snapshot. | Use the landed order-two forced kernel estimates in the rough-to-smooth comparison, coordinating the common gauge with #103. [#102](https://github.com/skycao/SYMH_global_Lean/issues/102) |

The current campaigns are on [#96](https://github.com/skycao/SYMH_global_Lean/issues/96).
The exact approval and proof records are in [RULINGS.md](RULINGS.md) and [PROGRESS.md](PROGRESS.md).
Use [DEPGRAPH.md](DEPGRAPH.md) for source dependencies.

## Cutover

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
