# Handoff (read this first in a new session)

Updated: 2026-11-11, end of session 1. Read together with `AGENTS.md` (policy),
`formalization/PROGRESS.md` (detailed log), `formalization/RULINGS.md`,
`formalization/DEPGRAPH.md`.

## Where we are

**Phase 0 (pilot) is complete and merged into `main`.** Both pilot anchors are
`PROVED` (two-key: independent seal audit PASS + full fresh `leanchecker` replay OK),
with 0 excess hypotheses and axioms `propext`, `Classical.choice`, `Quot.sound` only.
Both are re-exported from the root module `YangMillsGlobal`.

| Anchor (manifest id) | Source | PR | Status |
|---|---|---|---|
| `YangMillsGlobal.gronwall` (`gronwall_v1`) | `lemma:gronwall`, L3551–3561 | #1 | PROVED |
| `YangMillsGlobal.supermartingale_Z_bound` (`supermartingale_Z_bound_v1`) | `prelim:lem-Z-supermartingale-bound`, L3668–3678 | #2 (freeze), #3 (proof) | PROVED |

- Source graph (`formalization/DEPGRAPH.md`): 24 nodes, roots = both anchors,
  slice + global reviews PASS, gate `formalization/tools/lint_graph.sh --reviewed --check` OK.
- Author rulings in force: R-001 (`condLExp` default for E[X|G], X ≥ 0), R-002
  (pilot anchors not split), R-003 (K real), R-004 (keep p > 3/2), R-005 (Step 1
  closed by the formalization), R-006 (Gronwall: T any real; L^∞ = ess sup), plus
  statement approvals A-001, A-002. No open author questions.
- Reusable Lean infrastructure (`mathlib_project/YangMillsGlobal/`):
  - `Probability/CondLExp.lean`: tower `condLExp_condLExp_of_le`, pull-out
    `condLExp_mul_of_measurable_left`.
  - `Probability/CondLExpJensen.lean`: `condLExp_comp_le_of_eq_iInf_affine`.
  - `Probability/CondLExpRpow.lean`: `rpow_eq_iInf_affine`, `condLExp_rpow_le`.
  - `Probability/CondLExpIter.lean`: `condLExp_le_of_condLExp_succ_le`.
  - `Analysis/RunningEssSup.lean`, `Analysis/IntegralGronwall.lean`.
  - `Prelim/ZLemma/*`: `zAbove` (+ `mem_zAbove_iff`, `measurableSet_zAbove`), Step 1
    `zLemma_exists_R_A`, `zH` lemmas, `zLemma_single_excursion` (Step 3, generic start
    time j), `zLemma_excursion_from_below` (Step 4), `zLemma_step5`.

## Next step (ready to start)

**Phase 1: the remaining §3.5 propositions.** For each: transcribe the source,
draft the exact Lean statement (transient file), get an independent pre-approval
audit, show the author the exact text, freeze on approval, extend the graph,
prove, seal, audit.

1. `prelim:prop-X-supermartingale` (statement L3630–3654, proof L3789–3837). Its
   proof applies the Z-lemma to Z = X + 2W with W_m = E[U_{m+1}^p | G_m]^{1/p},
   U_{m+1} = (Y_{m+1} − εD_m)_+. Conditional expectations under R-001 (`condLExp`).
   The conclusion has a sup and a limsup over m; constant C = C(ε,c,p,r,K).
   Expected new infrastructure: little beyond the existing `condLExp` layer
   (tower for W_{m+1}, Minkowski-type bound for E[(X+2W)^p|G]^{1/p}).
2. `prelim:prop-stopping-time` (statement L3843–3857, proof L3864–4016). Reuses the
   Z-lemma's proof internals (R, A, B; the excursion bounds for an arbitrary start
   time — `zLemma_single_excursion` already supports this), physical times
   t_m = Σ τ_{k+1}, M_T = inf{m ≥ 1 : t_m ≥ T}. Needs: optional stopping for
   nonnegative supermartingales at unbounded (a.s. finite) stopping times, a.s.
   finiteness of M_T, conditional Markov. Expect a new `condLExp` stopping-time layer.
   Watch items: "M_T is almost surely finite" is part of the conclusion; C′ depends
   on (ε,c,p,q₁,q₂,r,K); τ_{m+1} is G_{m+1}-measurable with 0 < τ ≤ 1.

Suggested split: one anchor per proposition (ask the author; R-002 covered only
the pilot). Draft both statements in one round so the author can approve together.

## Playbook (what worked in the pilot)

- **Statements**: write the exact candidate in a transient file (scratchpad or
  `mktemp -d`), elaborate with `nice -n 5 lake env lean <file>`, get a fresh Opus
  pre-approval audit (five-bin table), keep an UNAPPROVED review copy in
  `formalization/candidates/<Name>.lean.txt` (git-ignored) with its sha256, show the
  author the exact text, then generate the frozen file mechanically from the
  candidate bytes (add the 2 comment lines, the provider `import`, the proof markers)
  and verify the reverse reduction reproduces the audited hash. Include a module
  docstring in the candidate from the start (the Gronwall frozen file lacks one; its
  style-lint warning is accepted because its bytes are approved).
- **Manifest**: `prefix/suffix` hashes via the marker split; ABI via
  `python3 scripts/abi_hash.py <Module> <Export>` (deterministic; run twice).
- **Graph**: orchestrator extracts; fresh Opus slice review (expect real catches —
  the Z slice failed 9/18 nodes on round 1); re-review by the same slice reviewer;
  then a different fresh Opus global review; set GLOBAL_REVIEWER/REF to the newest
  global review. Linter: `formalization/tools/lint_graph.sh [--write-dashboard|--check|--reviewed --check]`.
  `|` is the EDGE field separator — write E[X given G] in EDGE rationales.
- **Proofs**: the orchestrator fixes every helper's exact statement and elaborates
  it before briefing; workers own one new file each; paper-specific multi-step
  proofs are split into conditional helpers whose hypotheses are literally the
  previous steps' conclusions, discharged in the provider. Shared definitions go in
  an orchestrator-owned module (e.g. `Prelim/ZLemma/Defs.lean`) — watch for duplicate
  helper names across workers (prefix aux lemmas per file, e.g. `zLemma_step3_`).
  Verify every worker result yourself: build, exact-type `example`, `#print axioms`.
- **Seal**: a theorem with binders before the colon is sealed by
  `by exact <Provider> <all explicit binder names in order>` (the vendored guard
  accepts exactly this form or a bare `by exact <Provider>`). Then `scripts/check_all.sh`,
  ABI recheck, `scripts/kernel_replay.sh --full` (one `--fresh` replay of the root
  closure, ~4–5 min; make sure the root olean is rebuilt BEFORE starting it), fresh Opus
  seal audit; only then `PROVED`. Add the sealed anchor to `YangMillsGlobal.lean`.
- **Models**: Sonnet for searches, routine helpers, assembly; Opus for statement
  audits, graph reviews, hard analysis/probability helpers. At most 2 concurrent
  Lean-building workers.
- **Permissions / tool use** (author preference): `.claude/settings.local.json`
  allowlists the exact forms `nice -n 5 lake build|env lean|env leanchecker …`,
  `python3 scripts/<checker>.py …`, `scripts/check_all.sh`, `scripts/kernel_replay.sh …`,
  `formalization/tools/lint_graph.sh …`. Use the Edit/Write tools for all file changes
  (no `python3` heredocs, no `sed -i`), keep shell commands simple, and brief workers
  the same way.
- **Git**: never commit on `main`; one branch + PR per unit of work; commit/push/PR
  only with the author's go-ahead; stage explicit paths and inspect the staged diff.

## Housekeeping

- Lake tracks content hashes, not mtimes (touching a file does not force a rebuild).
- `leanchecker` on the root module name in prefix mode segfaults (rc 139); the
  replay script handles this.
- Prompt-cache cost: start a fresh session per phase (this hand-off is designed for
  that) or `/compact` before long pauses.
