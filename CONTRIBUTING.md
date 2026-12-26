# Contributing to the `Yang-Mills_Global.tex` formalization

This repository formalizes the paper `Yang-Mills_Global.tex` in Lean 4 + Mathlib with a
**frozen-anchor workflow**: every source-facing Lean statement is approved word for word by a
human approver (one of the paper's authors), frozen, then proved and independently audited. Most of the work is done by AI
coding agents, Claude Code or others, under human supervision.

This file describes how contributions are coordinated. It is for human collaborators and for
their agents, whichever agent they use.

**Not a collaborator?** Please open an issue with your question or correction.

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

| **Stream orchestrator** | An author who claimed the stream on its tracking issue (§1.2, R-026), or a collaborator Sky Cao designates (R-025); recorded on the stream's tracking issue, here and in `formalization/HANDOFF.md` | Orchestrates that stream: owns its frozen directory, candidates, task briefs, audits and records section; lands its layers under §4.1. Never edits another stream's frozen files, `scripts/`, `lakefile.toml` or guard configuration. |

Unless Sky Cao has made you the orchestrator or a stream orchestrator, your agent is a worker or an
auditor.

**Current stream orchestrators** (kept in sync with `formalization/HANDOFF.md`):

| Stream | Stream orchestrator | Since |
|---|---|---|
| — | none at present | — |

All five streams, A (#16), B (#17), C (#18), D (#19) and E (#20), are closed (statements
complete). Bjoern Bringmann, Stream C's orchestrator since 2026-11-17 (R-025), released it on
2026-11-18; the lead orchestrator, Stream E's orchestrator at Sky Cao's request from 2026-11-18
(R-026), released it the same day; Bjoern Bringmann, Stream B's orchestrator from 2026-11-18
(R-026), released it on 2026-11-19 (A-015, R-030). No stream is open to claim, and both global
theorems are proved. #11 and #42 are kept as records.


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

**Why one orchestrator per stream?** The frozen files, the manifest and the records define what
has been approved, frozen and proved. Each stream has at most one orchestrator (whoever
claimed it or was designated; an unclaimed stream has none and nobody works on it), so two
contributors never write the same stream's "what is true". Where streams share files (the manifest, the root module, the
`DEPGRAPH.md` hash, `RULINGS.md`, `PROGRESS.md`), landings are serialized by the protocol of
§4.1, so they never land conflicting versions either. Who orchestrates which stream is decided
by Sky Cao's designations (R-025) and by claims on the tracking issues (§1.2, R-026), and is
recorded in `HANDOFF.md`.

### 1.2 Claiming a stream (R-026)

1. **Claim before you start.** An author (one of the four accounts in §1.1) comments
   "Claiming orchestratorship of Stream X" on the stream's tracking issue and assigns themselves,
   **before doing any work on the stream** (source reading, drafts, task briefs). The comment makes
   them that stream's orchestrator, effective immediately; no confirmation is needed.
2. **Only unowned streams.** A stream can be claimed only if it has no current orchestrator; the
   first claim on the issue wins (GitHub timestamps decide). The lead orchestrator follows the same
   rule: it claims a stream on its issue before starting work there.
3. **The issue is the record.** The claim comment is authoritative. The lead orchestrator copies
   it into the table in §1, `formalization/HANDOFF.md` and the index #11 at its next landing.
4. **Releasing.** Comment "Releasing orchestratorship of Stream X" on the issue. The stream becomes
   unowned again; its frozen work, records and open branches stay as they are, and the next
   orchestrator continues from the stream's `HANDOFF.md` section.
5. **Inactivity.** If a claimed stream's tracking issue (including its sub-issues and linked PRs)
   has had no activity for **3 weeks**, any author may reclaim it by commenting
   "Reclaiming orchestratorship of Stream X (inactive since <date>)" there.
6. **Unchanged:** the landing protocol (§4.1), the HARD RULES, independent audits, and approvals of
   exact text with GitHub traces (§1.1).

## 2. Tasks live in GitHub issues

- Each unit of work is a **GitHub issue** containing a complete brief: the goal; the exact files
  the worker may create or edit; any fixed Lean statement (which must not be changed); the
  model tier; the HARD RULES verbatim; and what the report must contain.
- **Model tiers:** "Sonnet" means searches and routine proofs, "Opus" (or another frontier model)
  means hard mathematics, statement audits and reviews. With a non-Claude agent, use the
  comparable tier.
- **Where tasks live** (historical; Phase 2 is complete and all streams are closed)**:** issue #11 is the index of Phase 2 work. Each work stream has a tracking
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
- As a Lean module approaches 1,500 lines, give the next coherent part of the proof its own
  purpose-named module. Add the new path to the same issue's file list before editing.
  To extend the scope, post the path, the proof step it will hold, and its main imports on the
  issue. Plan these splits in the brief for larger proof campaigns.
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

**Sky Cao is the merge owner for `main`.** For an ordinary proof PR, the author submits the
report from §3 and marks the PR ready for review. The landing queue then owns the source
review, combined verification, and merge on Sky's behalf.

Re-verifying means:

1. preparing a local worktree that combines the exact submitted PR head with current
   `main`. Record both commit SHAs and the combined tree. If the branch is behind,
   prepare the merge candidate on the landing side while keeping the submitted head intact;
2. checking that the PR changes only the files its issue lists, and none of the orchestrator-owned
   files (unless the PR comes from the orchestrator of that stream, under §4.1);
3. a targeted build, an exact-type check of each delivered declaration against the brief, and
   `#print axioms` (standard axioms only);
4. `scripts/check_all.sh` printing `CHECK-ALL OK`;
5. for every new approval or ruling in the PR: a link to a comment, commit or pull request from
   the approver's own GitHub account (§1.1).

Do not merge a PR that fails any of these, or whose report is missing. A PR opened by the
orchestrator that records `CHECK-ALL OK` for its final commit may be merged directly.

**Handoff document updates.** The full Lean landing gate, including kernel replay, is optional
when the entire diff from current `main` to the combined tree changes only
`formalization/HANDOFF.md` and/or `formalization/ORCHESTRATOR-HANDOFF.md`. The landing owner
records the submitted head, base, and combined tree. Use `git diff --name-status --no-renames`
from the base to the combined tree so that a rename exposes both paths. Review the handoff text
and run `git diff --check` for the same pair. This review satisfies items 3–4 above. The regular
file-scope, author-record, and exact-revision checks continue to apply.

Immediately before merging, confirm the submitted head and current `main` still match the
tested pair. After merging, verify the resulting tree. If only `main` moved during
verification, the landing queue prepares and checks the new combined revision. If a
substantive proof change, a conflict requiring the author's input, or an author decision
is needed, record the specific request on the PR. The shared-file protocol in §4.1 applies
to changes covered by that section.

After a merge, whoever merged deletes the merged branch, on GitHub and locally (standard process
since 2026-11-16; only branches already merged into `main`).

### 4.1 Landing protocol for several orchestrators (R-025)

When more than one orchestrator is active (the lead orchestrator and stream orchestrators), every
PR that touches a shared file — `mathlib_project/frozen-anchors.json`, the root module
`mathlib_project/YangMillsGlobal.lean`, the `FROZEN_MANIFEST` line of `formalization/DEPGRAPH.md`,
`formalization/RULINGS.md`, `formalization/PROGRESS.md`, `formalization/HANDOFF.md` — lands as
follows:

1. **Reserve numbers.** Before writing a ruling or approval entry, comment on the index issue #11
   "Reserving R-0xx" or "Reserving A-0xx", taking the next number after the highest one reserved
   or used there or in `RULINGS.md`. Use only reserved numbers.
2. **Take the landing lock.** Comment "Landing lock: <PR link>" on #11. Only one lock may be open;
   if another is open, wait until it is released.
3. **Rebase and regenerate.** Bring the branch up to date with `main`. Regenerate this stream's
   shared entries on top of it (manifest entries and their `definition_closure` hashes, the root
   imports, the `DEPGRAPH.md` manifest hash); never resolve these by hand-merging hashes.
4. **Verify the combined state.** Apply the handoff document review above when it applies.
   For all other PRs, `scripts/check_all.sh` must print `CHECK-ALL OK`.
   `formalization/tools/lint_graph.sh --reviewed --check` must pass. Record the result in the PR.
5. **Merge, delete the branch, release the lock** (comment "Landing lock released" on #11).

Records: each stream orchestrator keeps its stream's state in its section of
`formalization/HANDOFF.md` ("Stream X") and on the stream's tracking issue, and appends its own
entries to `RULINGS.md` and `PROGRESS.md` under the lock. Changes to `scripts/`, `lakefile.toml`,
the guard configuration or another stream's frozen files go through the lead orchestrator.
Anything a stream needs from another stream is requested on that stream's tracking issue.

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
