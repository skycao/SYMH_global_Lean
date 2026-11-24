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

Snapshot at 13:39 UTC. Use live GitHub state and check the submitted heads before acting.

| Work | State at preparation | Next useful step |
|---|---|---|
| Landing queue | #501 landed on `f8eb7ac` after all checks. Its tree is `92fbfda2145b3235a63484131b3c49c95931d764`. #505 combines the individually verified #503 and #504 on that base. | Check the combined importing probes and full landing gate for #505. [#501 landing report](https://github.com/skycao/SYMH_global_Lean/pull/501#issuecomment-7133013416) · [#505](https://github.com/skycao/SYMH_global_Lean/pull/505) |
| Local theory #105 | The §7.3 per-pair estimates and seven sector sums from #494 landed in #497 along with the fixed-cutoff velocity recovery from #495. | Bring the five exact §7.3 candidates to the authors when reviewed, then use the pairs in the §7.3 assembly and the §8.5 self-map and contraction. [#105 handoff](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7132360418) |
| Deterministic system #103 | #469 awaits clarification on the intended use of its weak trace. The internal terminal forcing and zero-trace estimates from #491 are on `main`. | Resolve the trace interpretation with the author, then recheck the exact revision. The actual nonlinear connection correction can use the landed estimates. [#469 review](https://github.com/skycao/SYMH_global_Lean/pull/469#issuecomment-7124015373) · [#103](https://github.com/skycao/SYMH_global_Lean/issues/103) |
| Ordinary restart #100 | `admissible_timescale` landed in #492. #501 landed #498's shorter positive horizons and sharper Higgs loss. #503 passed its exact check for the same-gauge preparation. | Consume the preparation in the stopped iteration. [#100 landing handoff](https://github.com/skycao/SYMH_global_Lean/issues/100#issuecomment-7133022989) · [#503](https://github.com/skycao/SYMH_global_Lean/pull/503) |
| Stochastic enhancement #106 | #492 landed `explicit_integrals`. #497 landed the fixed-terminal rows and negative Hölder band summation. #501 landed #499's base identity. #504 contains the tested cutoff assembly. | The tested lag-band row has a focused-built and independently reviewed L² bound. It still needs the L¹ branch, the projection norm inputs, and the actual continuous cutoff paths. [#106 landing handoff](https://github.com/skycao/SYMH_global_Lean/issues/106#issuecomment-7133023420) · [#504](https://github.com/skycao/SYMH_global_Lean/pull/504) |
| Heat comparison #108 | #497 landed the time-zero Gaussian trace. #501 landed #500's inverse-transported column and stationary Mehler gradient. The annular absorption and commutator helpers have passed the focused build, exact importing checks and independent review. | Use those helpers for the actual cutoff annulus. The draft terminal-variable diagonal trace uses the canonical reversed-adjoint evolution. Its first build reported API and elaboration errors, which are being repaired. [#108 landing handoff](https://github.com/skycao/SYMH_global_Lean/issues/108#issuecomment-7133023868) |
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
