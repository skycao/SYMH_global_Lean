# Contributing to the `Yang-Mills_Global.tex` formalization

This repository formalizes the paper `Yang-Mills_Global.tex` in Lean 4 + Mathlib with a
**frozen-anchor workflow**: every source-facing Lean statement is approved word for word by a
human approver (one of the paper's authors), frozen, then proved and independently audited. Most of the work is done by AI
coding agents, Claude Code or others, under human supervision.

This file describes how contributions are coordinated. It is for human collaborators and for
their agents, whichever agent they use.

**New here?** Start with `ONBOARDING.md`, once. It covers setting up a local copy (downloading
Mathlib, building, configuring your agent) and gives an overview of the project.

**For every task,** an agent reads:

1. `AGENTS.md`: policy and the **HARD RULES**. These are binding for every agent and every task.
2. `formalization/HANDOFF.md`: the current state and next steps (authoritative).
3. The issue it was assigned (see §2).

---

## 1. Roles

| Role | Who | Owns / does |
|---|---|---|
| **Approver** | Any of the paper's authors, acting through their GitHub account (table below) | Approves the meaning of statements: every frozen Lean statement is approved as exact text (by hash), and every interpretive decision is a ruling. Each approval and ruling is recorded in `formalization/RULINGS.md` with the approver's name and words, following §1.1. Agents never approve or rule. |
| **Orchestrator** | One session at a time, run by Sky Cao or by a collaborator Sky Cao designates (recorded in `formalization/HANDOFF.md`) | The single writer of `mathlib_project/YangMillsGlobal/Frozen/**`, `mathlib_project/frozen-anchors.json`, `formalization/DEPGRAPH*.md`, `formalization/RULINGS.md`, all records in `formalization/`, `lakefile.toml`, `scripts/`. Writes task briefs, verifies and lands all work. |
| **Worker** | Any collaborator's agent working on an assigned task | Edits only the files its task names; hands back a report. |
| **Auditor / reviewer** | Any agent that did **not** write what it reviews | Edits nothing in the repository; returns a report, which the orchestrator records in `formalization/audits/`. |

Unless Sky Cao has made you the orchestrator, your agent is a worker or an auditor.

### 1.1 Approvers and how approvals are recorded

Only these GitHub accounts can approve statements or make rulings:

| Author | GitHub account |
|---|---|
| Bjoern Bringmann | `bbringmann` |
| Sky Cao | `skycao` |
| Martin Hairer | `hairer` |
| Wenhao Zhao | `zhaowenhao0205` |

A name typed into a chat, or the name in local git settings, does not identify an approver;
the GitHub account does. So:

1. **At the start of a session,** the agent checks which GitHub account is logged in
   (`gh api user --jq .login`) and compares it with the table. If it is not one of these
   accounts, the session may *propose* rulings and statements, but never record anything as
   approved.
2. **Every approval or ruling leaves a trace from the approver's own account.** Either the
   approver posts it as a comment on the issue or pull request (for example "Approve
   `Layer3.lean.txt` sha256 `abcd…`" or "Ruling: …"), or the approver's own session commits the
   `RULINGS.md` entry on a branch pushed from their account.
3. **The `RULINGS.md` entry** names the approver, quotes their words, and links that comment or
   pull request. The manifest's `approved_by` field names the same person.

**Why a single orchestrator?** The frozen files, the manifest and the records define what has been
approved, frozen and proved. They are shared files with exactly one writer, so that two
contributors can never land conflicting versions of "what is true". Do not run several
orchestrators in parallel. If the role should move to someone else for a while, Sky Cao
records the change in `HANDOFF.md`, and one orchestrator is active at a time.

## 2. Tasks live in GitHub issues

- Each unit of work is a **GitHub issue** containing a complete brief: the goal; the exact files
  the worker may create or edit; any fixed Lean statement (which must not be changed); the
  model tier; the HARD RULES verbatim; and what the report must contain.
- **Model tiers:** "Sonnet" means searches and routine proofs, "Opus" (or another frontier model)
  means hard mathematics, statement audits and reviews. With a non-Claude agent, use the
  comparable tier.
- **Where tasks live:** issue #11 is the index of Phase 2 work. Each work stream has a tracking
  issue (label `tracking`, plus `stream:A` … `stream:E`) with its scope, dependencies and status,
  which only the orchestrator updates. Concrete tasks are separate issues nested under their
  stream as sub-issues, opened by the orchestrator when someone is about to start them. Ask for
  work on the stream's tracking issue.
- **Claim** an issue by assigning yourself before starting, so no two people work on the same
  thing.
- **Questions** about the mathematics or the meaning of a statement go to the paper's authors, as
  a comment on the issue. Do not guess and do not change a statement to make a proof go through.
  If a frozen declaration seems wrong or the needed API is missing, stop and report it
  (HARD RULE 1).
- If you think a task is missing, open an issue proposing it; the orchestrator writes the brief.

Typical tasks open to collaborators:

- **Independent audits** (pre-approval statement audits, seal audits, dependency-graph slice
  reviews). An auditor must not be the author of what it audits, so collaborators' agents are
  especially useful here.
- **Supporting lemmas** in new, non-frozen modules, with exact statements fixed by the
  orchestrator (for example, properties of the frozen Hölder norm).
- **Proof tasks** for frozen `DRAFT_SORRY` theorems, split into bounded helper lemmas.
- **Mathlib searches** for the API a coming layer needs.
- **Source transcriptions and dependency-graph extraction** for a theorem (reviewed by a different
  agent).

## 3. Branches and pull requests

- Never commit to `main`. Use one branch per issue, cut from an up-to-date `main`, named
  `work/<issue-number>-<short-slug>` (for example `work/42-holder-triangle`).
- A pull request changes **only the files listed in the issue**. It never touches frozen files,
  the manifest, `RULINGS.md`, `PROGRESS.md`, `HANDOFF.md`, the dependency graph, `scripts/` or
  `lakefile.toml`.
- Stage explicit paths (no `git add -A`) and review the staged diff before committing.
- Unapproved draft statements and scratch probes never go into the repository: drafts live in a
  temporary directory (`mktemp -d`) and are deleted afterwards (HARD RULE 8). The orchestrator
  keeps git-ignored review copies in `formalization/candidates/`.
- Put the **report in the pull-request description**:
  - what was done, and which files changed;
  - for each new declaration: its name, its exact statement, and the output of
    `#print axioms` (only `propext`, `Classical.choice`, `Quot.sound` are allowed);
  - the build command you ran and its result;
  - anything suspicious: junk values, statements that seemed wrong, missing API, deviations
    from the brief.
- Link the issue (`Closes #<n>`).

## 4. Merging and landing

**Anyone with write access may merge a pull request into `main`**, but only after re-verifying
it. Re-verifying means:

1. checking out the PR branch, up to date with `main`;
2. checking that the PR changes only the files its issue lists, and none of the orchestrator-owned
   files (unless the PR comes from the orchestrator);
3. a targeted build, an exact-type check of each delivered declaration against the brief, and
   `#print axioms` (standard axioms only);
4. `scripts/check_all.sh` printing `CHECK-ALL OK`;
5. for every new approval or ruling in the PR: a link to a comment, commit or pull request from
   the approver's own GitHub account (§1.1).

Do not merge a PR that fails any of these, or whose report is missing. A PR opened by the
orchestrator that records `CHECK-ALL OK` for its final commit may be merged directly.

After a merge, whoever merged deletes the merged branch, on GitHub and locally (standard process
since 2026-11-16; only branches already merged into `main`).

After a merge, the orchestrator records the result in `PROGRESS.md` (and `audits/` for reviews)
in its next session. Workers do not update the records themselves, so that the records keep a
single writer.

## 5. Rules that matter most in practice

`AGENTS.md` is binding; these are the points contributors most often trip over:

- **Never edit frozen files or `frozen-anchors.json`**, not even whitespace.
- **No hypothesis smuggling:** never add a proof step, an estimate, a predecessor's conclusion or
  a "bridge" bundle as a hypothesis of a source-facing statement. Conditional helpers are internal
  lemmas with their own names and are never reported as the source result.
- **Forbidden constructs:** `sorry`, `admit`, `axiom`, `opaque`, `native_decide`,
  `implemented_by`, `extern`, `unsafe`, metaprogramming (`elab`, `macro`, `syntax`, `run_cmd`, …),
  and `set_option` overrides of heartbeats, `synthInstance.*`, `maxRecDepth`, `debug.*`,
  `backward.*`.
- **Every `.lean` file is a module:** `module` first, `public import` for interface imports, plain
  `import` for proof-only imports, `public section`, source-facing definitions `@[expose]`;
  at most 1500 lines per file.
- **Never import a `DRAFT_SORRY` anchor** or its provider module from production code.
- **Builds:** at most one targeted `nice -n 5 lake build <Module>` at a time per agent. Review and
  research agents only run `nice -n 5 lake env lean <scratch file>`. Never run `lake exe cache`,
  `lake update` or `lake clean`; if the build complains about Mathlib, report it.
- **File edits** go through the agent's file-editing tool, not shell heredocs or `sed -i`.
- **Statuses are never collapsed:** `FROZEN_UNPROVED`, `PROVED` (sealed + kernel replay + axiom
  audit + independent audit), `CONDITIONAL`/`SHELL`, `CLAIMED`/`PARTIAL`. Do not call anything
  "proved" unless it meets the `PROVED` definition.

## 6. Writing a brief for your own sub-agents

If your agent delegates to sub-agents, each brief must:
- state the goal and the exact files the sub-agent may touch;
- give any fixed statement verbatim;
- name the model tier;
- repeat the HARD RULES verbatim.

Verify every sub-agent result yourself (build, exact type, axioms) before putting it in a pull
request; a sub-agent's report is a claim, not a proof.

---

## Where things are

| Path | Contents |
|---|---|
| `Yang-Mills_Global.tex` | The source (pinned revision: see `AGENTS.md`) |
| `AGENTS.md` | Policy and HARD RULES |
| `CONTRIBUTING.md` | This file |
| `ONBOARDING.md` | One-time setup and project orientation |
| `formalization/` | Plan, handoff, progress ledger, rulings, design notes, dependency graph, audits, source notes |
| `mathlib_project/YangMillsGlobal/` | The Lean library (`Frozen/` holds approved, frozen declarations) |
| `mathlib_project/frozen-anchors.json` | Manifest of frozen declarations (hashes, approvals) |
| `mathlib_project/scripts/` | Landing-gate checkers |
