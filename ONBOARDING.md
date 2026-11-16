# Onboarding: the `Yang-Mills_Global.tex` formalization

This repository formalizes the paper `Yang-Mills_Global.tex` (≈19.5k TeX lines, 335 pages) in
Lean 4 + Mathlib, using a **frozen-anchor workflow**. What the Lean statements mean is decided by
human **approvers**: the paper's authors, Bjoern Bringmann, Sky Cao, Martin Hairer and Wenhao
Zhao (see §8). Nothing counts as "formalized" until its exact Lean text has been approved by an
approver, frozen, proved, and independently audited.

This file is for new collaborators and their coding agents (Claude or any other), to be worked
through once: section 1 sets up a local copy, and the rest gives an overview of the project.
Routine sessions afterwards need only `AGENTS.md` and `formalization/HANDOFF.md`, and the
day-to-day workflow (roles, issues, branches, merging) is in `CONTRIBUTING.md`. Every agent
reaches this file the same way: `AGENTS.md` points new collaborators here. The **authoritative**
documents are in the repo; when they disagree with this file, they win:

| Read | For |
|---|---|
| `AGENTS.md` (loaded via `CLAUDE.md` in Claude Code) | Policy and the **HARD RULES** (binding; repeat them verbatim in every worker brief) |
| `CONTRIBUTING.md` | Day-to-day workflow: roles, issues, branches and PRs, merging |
| `formalization/HANDOFF.md` | Current state, next steps, playbook — read this first |
| `formalization/PROGRESS.md` | Status ledger (Lean status lives only here) and the per-landing log |
| `formalization/RULINGS.md` | Rulings R-xxx and statement approvals A-xxx, each with the approver's name |
| `formalization/PHASE2-DESIGN.md` | The 17-layer plan for the §2.3 global theorems |
| `formalization/PLAN.md` | Phases and scope |
| `formalization/audits/` | Independent audit reports |

## 1. Setup

These steps have not been tested on a fresh machine yet. If a step fails, please open an issue
rather than working around it, especially for anything involving versions.

### 1.1 Prerequisites

- **Access:** the GitHub repository `skycao/SYMH_global_Lean` is private. Ask Sky Cao (the
  repository owner) to add you as a collaborator.
- **macOS or Linux** with `git`, `bash` and **Python ≥ 3.10** (`python3` on the `PATH`). The check
  scripts use only the standard library.
- **elan**, the Lean toolchain manager:
  ```bash
  curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
  ```
  You do not need to install a Lean version by hand. The repository pins it
  (`mathlib_project/lean-toolchain`: `leanprover/lean4:v4.36.0-rc2`), and elan downloads it
  automatically the first time.
- **Disk space:** several GB for the Mathlib build cache.
- **Recommended editor:** VS Code with the official *Lean 4* extension. Open the
  `mathlib_project/` folder (not the repository root) so the extension finds the Lake project.

### 1.2 Download Mathlib, build, verify

```bash
git clone git@github.com:skycao/SYMH_global_Lean.git    # or the HTTPS URL
cd SYMH_global_Lean/mathlib_project
lake exe cache get              # download prebuilt Mathlib (one-time; see the note below)
lake build YangMillsGlobal      # build the campaign library
scripts/check_all.sh            # full landing gate; must end with: CHECK-ALL OK
```

`scripts/check_all.sh` runs the forbidden-construct lint, the module check, the frozen-anchor
guard, the library build, the axiom audit and the kernel replay (one fresh `leanchecker`
replay of the root module's closure, Mathlib included, plus a per-module replay of draft and
in-progress modules; about 5 minutes; ruling R-019). If it prints `CHECK-ALL OK`, your setup
is correct.

Optional deeper check:

```bash
formalization/tools/lint_graph.sh --reviewed --check   # from the repository root; exit code 0
```

> **Note on `lake exe cache get`.** Fetching the Mathlib cache is a **one-time setup step done
> by a human**. After setup, the HARD RULES forbid agents from running `lake exe cache`,
> `lake update`, `lake clean`, or anything that changes the toolchain, the dependencies or
> `.lake/packages`. If the build later complains about Mathlib, report it; do not "fix" it by
> updating.

### 1.3 Configure your agent

Every agent must follow `AGENTS.md`. How it gets there depends on the tool:

| Agent | What it reads automatically | What you need to do |
|---|---|---|
| Claude Code | `CLAUDE.md`, which includes `AGENTS.md` | Nothing beyond permissions, below |
| Tools that read `AGENTS.md` (e.g. Codex CLI and several others) | `AGENTS.md`, which tells the agent to read `HANDOFF.md` | Nothing beyond permissions |
| Any other agent | Nothing | Put "Read `AGENTS.md` and `formalization/HANDOFF.md` before doing anything" in its system prompt or project rules |

**Permissions.** The workflow is designed so that agents only need a small set of commands, in
these exact forms (HARD RULE 9): `nice -n 5 lake build <Module>`,
`nice -n 5 lake env lean <file>`, `nice -n 5 lake env leanchecker <Module>`,
`python3 scripts/<checker>.py …`, `scripts/check_all.sh`, `scripts/kernel_replay.sh [--full]`,
`formalization/tools/lint_graph.sh …`, plus read-only `git` and `gh`. If your agent has a command
allowlist, allow exactly these. Claude Code users put personal permissions in
`.claude/settings.local.json`, which is git-ignored.

## 2. Snapshot (as of 2026-11-13; check `HANDOFF.md` for anything newer)

- **Phase 0 (pilot): complete.** Two theorems are `PROVED` (sealed, kernel-replayed, axiom-audited,
  independently audited): `YangMillsGlobal.gronwall` (`lemma:gronwall`) and
  `YangMillsGlobal.supermartingale_Z_bound` (`prelim:lem-Z-supermartingale-bound`).
- **Phase 1 (§3.5 propositions): deferred** by ruling R-007.
- **Phase 2 (current): the two §2.3 global theorems** `thm:global_soft` (L1940–1954) and
  `thm:global_hard` (L2229–2249). Their definitional closure is being built and frozen layer by
  layer before the theorems themselves can be stated.
  - **Layer 1 — frozen** (A-003; `Frozen/Setting/`): `Torus2` (+ `fact_two_pi_pos`), `torusProj`,
    `torusPartial`, `YMHSetting` (Setting 1.1 with G a closed connected subgroup of O(n)),
    `OneFormVal`, `covD`, `curvature`, `covDivCurvature`, `IsYMFlowOn`.
  - **Layer 2 — frozen** (A-004; `Frozen/Analysis/`, `Frozen/Setting/TwoFormNorm.lean`): test
    functions and finite-order distributions (`testFunctions`, `cNorm`, `TestDual`,
    `IsDistribution`, `IsRepresentedBy`), Fourier modes and heat flow (`freqAngle`, `trigCos`,
    `trigSin`, `heatFlow`), 𝒞^α_x for α < 0 (`negHolderNorm`, `negHolderSpace`), time predicates
    (`IsContNegHolderOn`, `IsRightLimitNegHolder`, `TendstoNegHolderUniformlyOn`,
    `IsLocBddNegHolder`), `twoFormNorm`.
  - **Layer 3 — frozen** (A-005, design decisions R-018; `Frozen/Noise/`): the pathwise noise
    (R-015): `NoiseSpace` (𝒴 = 𝔤² ⊕ V), `IsCylindricalWiener` (a 𝒴-valued cylindrical Wiener
    process with respect to a filtration, path conditions for every ω), `shiftNoise` (the noise
    restarted at a random time).
  - **Layer 4a — frozen** (A-006, 2026-11-14; `Frozen/Analysis/`, `Frozen/Gauge/`):
    `holderNormLtOne`, `littleHolderSpaceLtOne` for 0 < α < 1; `gaugeMatrix`,
    `IsSmoothGauge`, `IsHolderGauge` for 1/2 < α < 1. Endpoint α=1 and the gauge action
    are deferred; see `HANDOFF.md` for verification and landing state.
  - **Later layers:** Ad as a map, gauge action, heat propagators and kernels 𝔭_B, 𝔮_B
    (R-014: predicate + frozen ∃! theorem),
    noise approximations ξ_{B,ε}, renormalisation constants, SYMH-ε and its solution map, initial
    class ℐ_T, ‖·‖_{cov,−κ}, 𝖤, T^{(1)}, T^{(2)}; then the two theorems.

## 3. The lifecycle of a declaration (do not skip steps)

1. **Transcribe** the source passage (exact line numbers in the pinned `.tex`).
2. **Draft** the exact Lean text in a transient file (a temporary directory from `mktemp -d`,
   never the repo), elaborate it with `nice -n 5 lake env lean <file>` from `mathlib_project/`.
3. **Independent pre-approval audit** by a fresh agent that did not write the draft (strong model;
   five-bin classification SOURCE / RULED / DEFINITIONAL / EXCESS / MISSING; junk values; Lean
   probes). Fix and re-audit until there are no blocking findings. Keep a review copy in
   `formalization/candidates/<Name>.lean.txt` (git-ignored) and record its sha256.
4. **Approval of the exact text** (sha256) by a human approver (§8). Show the approver the text
   and explain it; record the approval as A-xxx in `RULINGS.md` with the approver's name and
   words (the manifest's `approved_by` field names the approver too).
5. **Freeze mechanically** (orchestrator only): one module per declaration under
   `YangMillsGlobal/Frozen/…`; header = comment line, `module`, narrowed `public import`s,
   module docstring, `@[expose] public section`, `namespace YangMillsGlobal`; then the approved
   blocks **verbatim**. Verify byte-reduction to the approved candidate; add a manifest entry to
   `mathlib_project/frozen-anchors.json` (ABI hash via `python3 scripts/abi_hash.py`, run twice;
   `full_file_sha256`; transitive `definition_closure`). Theorems are frozen as `DRAFT_SORRY`
   with a single `by sorry` body between proof markers, importing their provider by a plain
   `import`. Definition anchors are re-exported by the root module `YangMillsGlobal.lean`; a
   draft statement's external (Mathlib) imports are added to the root too (guard rules, R-019).
6. **Prove** (theorems): proofs live in provider modules under `YangMillsGlobal/Proofs/…` and
   helpers elsewhere; no draft anchor may be imported by production code.
7. **Seal**: replace the body by `by exact <Provider> <explicit binders in order>`, add the
   anchor to the root module `YangMillsGlobal.lean`, run `scripts/check_all.sh` (its kernel
   replay is the full fresh check), then an independent seal audit; only then mark `PROVED` in
   `PROGRESS.md`.

Statuses are never collapsed: `FROZEN_UNPROVED` (approved, `DRAFT_SORRY`), `PROVED`,
`CONDITIONAL`/`SHELL` (internal helpers only), `CLAIMED`/`PARTIAL`.

## 4. Rules collaborators most often trip over

The full list is the HARD RULES in `AGENTS.md`. In short:

- **Never edit** anything under `YangMillsGlobal/Frozen/**` or `frozen-anchors.json`. If a frozen
  declaration looks wrong or unusable, stop and report it; a change is a new version that needs
  a new approval.
- **Ownership.** One orchestrator (one session at a time, designated by Sky Cao) owns the
  frozen files, the manifest, `formalization/DEPGRAPH*.md`, `RULINGS.md`, all ledgers,
  `lakefile.toml`, `scripts/`, and landing. Unless Sky Cao has made you the orchestrator, act
  as a worker or auditor: take a task from a GitHub issue, edit only the files it names, and put
  your report in the pull request (see `CONTRIBUTING.md`).
- **No hypothesis smuggling.** Never add a proof step, an estimate, a predecessor's conclusion or a
  "bridge" bundle as a hypothesis of a source-facing statement. Conditional helpers are internal,
  separately named, and never reported as the source result.
- **Forbidden constructs:** `sorry`/`admit` (except the one registered draft body), `axiom`,
  `opaque`, `native_decide`, `implemented_by`, `extern`, `unsafe`, metaprogramming (`elab`,
  `macro`, `syntax`, `run_cmd`, …), and `set_option` overrides of heartbeats, `synthInstance.*`,
  `maxRecDepth`, `debug.*`, `backward.*`.
- **Every `.lean` file is a module** (`module` first; `public import` / `import`;
  `public section`; source-facing definitions `@[expose]`); ≤ 1500 lines.
- **Builds:** at most one targeted `nice -n 5 lake build <Module>` at a time per agent; never
  `lake clean`, `lake update`, `lake exe cache`, toolchain or dependency changes; never touch
  `.lake/packages`. Review/research agents only run `nice -n 5 lake env lean <scratch file>`.
- **Git:** never commit on `main`; one branch + PR per unit of work; sub-agents never commit;
  a top-level session commits/pushes only to its own work branch, with its human's go-ahead
  (HARD RULE 7); stage explicit paths and inspect the staged diff. Anyone with write access may
  merge into `main`, but only after re-verifying the PR (scope, build, exact types, axioms,
  `scripts/check_all.sh`; see `CONTRIBUTING.md` §4).
- **Tooling style:** make file changes with your agent's file-editing tool (no `python3`
  heredocs, no `sed -i`); run checks in exactly the allowlisted forms listed in `AGENTS.md`
  rule 9.

## 5. Pinned inputs

- Source: `Yang-Mills_Global.tex` at commit `54eeb35`, sha256
  `ab21a814b667c66785da8e514a00086d4a6007a8ae492fdd0ccb8d0892e96b7c`. Any change to the `.tex` is
  a new source revision and requires re-checking every anchor's line range.
- Lean project `mathlib_project/`: toolchain `leanprover/lean4:v4.36.0-rc2`, Mathlib
  `v4.36.0-rc2`; library `YangMillsGlobal` (root module `YangMillsGlobal.lean` re-exports only
  sealed/proved exports and frozen definitions).
- The campaign was run with personal Claude Code skills (`lean-orchestrator`,
  `lean-statement-audit`, `build-proof-dependency-graph`, `lean-workflow`, …) that are not in
  this repository. Their checker scripts are vendored in `mathlib_project/scripts/` with
  YangMillsGlobal patches. Without those skills (and for non-Claude agents), `AGENTS.md`,
  `CONTRIBUTING.md` and this file are sufficient.
- Model tiers in briefs ("Sonnet" for searches and routine proofs, "Opus" for hard mathematics,
  audits and reviews) mean comparable tiers for non-Claude agents.

## 6. Gates (run from `mathlib_project/` unless noted)

| Command | Must print |
|---|---|
| `scripts/check_all.sh` (forbidden lint, module check, frozen-anchor guard, library build, axiom audit, kernel replay: one fresh replay of the root closure + per-module replay of modules outside it; ~5 min) | `CHECK-ALL OK` |
| `python3 scripts/test_guards.py` (after any change to a guard script) | `GUARD-TESTS OK` |
| `formalization/tools/lint_graph.sh --reviewed --check` (from the repo root) | exit code 0 |

## 7. Conventions and encodings already decided (do not re-litigate)

Rulings (details and quotes in `RULINGS.md`):

| Ruling | Decision |
|---|---|
| R-001 | E[X \| 𝒢] for X ≥ 0 is Mathlib's `condLExp` (no integrability) |
| R-007 | Phase 2 targets only `thm:global_soft` and `thm:global_hard` |
| R-008 | Item (i): the ε-limit exists for every ρ ∈ 𝒫, a.s.; on (t_m, t_{m+1}] start from the right limit, background = YM flow from A(t_m+), noise shifted by t_m |
| R-009 | Theorems hold on any probability space |
| R-010 | Parameters: "for all sufficiently small values, nested in the order of §3" (L2491–2526) |
| R-011 | Expectations of nonnegative quantities are `∫⁻`, with a.e.-measurability asserted in the conclusion |
| R-012 | G is a closed connected subgroup of O(n) (matrix encoding of 𝔤, ρ, ρ_*) |
| R-013 | 𝕋² is the type `Fin 2 → AddCircle (2π)`; smoothness via the covering map ℝ² → 𝕋² |
| R-014 | "The unique solution" objects enter as literal predicates, each with a frozen ∃! theorem; implicit existence is stated explicitly |
| R-015 | Noise is pathwise: a 𝒴-valued cylindrical Wiener process in periodic distributions; shifts at stopping times are pathwise |
| R-016 | Collaboration: anyone may merge into `main` after re-verification; amended HARD RULE 7 (commits only by top-level sessions, on their own branch) |
| R-017 | Approvers: any of the paper's authors (Bringmann, Cao, Hairer, Zhao) may approve statements and make rulings; agents never do; each is recorded with the approver's name |

Lean conventions that matter when reading or extending the frozen layers:

- **C^∞ is `ContDiff ℝ (⊤ : ℕ∞)`.** A bare `⊤` in this Mathlib means analytic (ω).
- **One-form values** are `OneFormVal 𝔤 = PiLp 2 (Fin 2 → 𝔤)` (Euclidean norm). Build with
  `WithLp.toLp 2 (fun i => …)`, read components as `C j`.
- **Mathlib's Lie group API is not used** (no exp, Ad, closed-subgroup theorem or O(n) instance;
  `LieRing` brings its own addition, which clashes with the inner product). The bracket lives in
  `YMHSetting` and is tied to the matrix commutator by `ι_bracket`.
- **Distributions** are `TestDual E = testFunctions →ₗ[ℝ] E` (scalar test functions, E-valued),
  with `IsDistribution` (finite order) as a separate predicate. A smooth f enters through
  `IsRepresentedBy u f` (u(φ) = ∫ φ • f, the componentwise pairing, not an inner product).
- **`negHolderNorm α u` is ∞ unless α < 0 and u is a distribution** (guard against junk values).
  Every later statement must keep `0 < κ`; for α ≥ 0 the Layer-2 predicates are degenerate.
  Unfold the norm through lemmas, not by hand.
- **Time-dependent objects are total functions `ℝ → …`;** predicates only look at the relevant
  interval (`𝓝[I] t`, `𝓝[>] t`), so values outside it are irrelevant junk.
- **Junk values to watch:** `deriv`/`iteratedFDeriv` = 0 off differentiability, `tsum` = 0 when
  not summable, integrals = 0 when not integrable, `iSup` in ℝ = 0 when unbounded. The audits
  check that no statement becomes vacuous through these.
- **Limits are `Filter.Tendsto f l (𝓝 x)`**; numerals take their type from context (annotate
  where the type could default to ℕ).

## 8. Approvals and working with the approvers

- **Who approves:** any of the paper's authors, Bjoern Bringmann, Sky Cao, Martin Hairer and
  Wenhao Zhao, through their GitHub accounts (`bbringmann`, `skycao`, `hairer`,
  `zhaowenhao0205`). Whichever author is working may approve source-facing statements and make
  rulings themselves. Agents never approve or rule. An approval counts only with a trace from the
  approver's own GitHub account; the procedure is in `CONTRIBUTING.md` §1.1.
- Approval is of the **exact text with a hash**. Show the full text; never present a paraphrase
  as the thing being approved.
- Record every decision an approver makes: rulings (R-xxx) and approvals (A-xxx) in `RULINGS.md`,
  with the approver's name and quoting their words. Existing rulings stand until an approver
  replaces them by a new, recorded ruling.
- Bring design choices as short notes with a recommendation (see `PHASE2-DESIGN.md` for the
  style), before drafting the Lean text that depends on them.
- Sky Cao prefers to answer in prose, not through multiple-choice prompts, and values
  line-by-line explanations of Lean syntax, connecting each construct to the paper's notation.
  (Earlier records say "the author" or "Author:" for Sky Cao's decisions.)

## 9. Library map (`mathlib_project/YangMillsGlobal/`)

| Path | Contents |
|---|---|
| `Frozen/Prelim/` | The two proved pilot anchors |
| `Frozen/Setting/` | Layer 1 (+ `TwoFormNorm`) |
| `Frozen/Analysis/` | Layer 2 |
| `Frozen/Noise/` | Layer 3 |
| `Frozen/Gauge/` | Layer 4a gauge maps and smooth/little Hölder membership |
| `Proofs/Prelim/` | Providers for the sealed pilot anchors |
| `Prelim/ZLemma/` | Z-lemma proof steps (generic start time, excursion bounds, step 5) |
| `Probability/` | `condLExp` layer: tower, pull-out, Jensen via affine infima, power inequality, iteration |
| `Analysis/` | Running essential supremum, integral Grönwall |
