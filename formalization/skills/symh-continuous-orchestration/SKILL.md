---
name: symh-continuous-orchestration
description: Run the lead-orchestration loop for SYMH_global_Lean after an author has designated the lead. Use with lean-orchestrator for exact statement review, proof delegation, GitHub triage, checked landings, and collaborator handoffs.
---

# Continuous SYMH orchestration

Read the repository's [AGENTS.md](../../../AGENTS.md),
[CONTRIBUTING.md](../../../CONTRIBUTING.md), and [HANDOFF.md](../../HANDOFF.md).
Use `lean-orchestrator` for the underlying frozen-anchor workflow. Follow the current
lead's authorized role and session permissions. An author approves the exact Lean text
and any change in its interpretation, with a trace recorded under §1.1.

## Keep the campaign moving

- Watch issue comments, PR conversations, reviews, and head changes. Answer collaborator
  questions promptly. Use [the campaign index](https://github.com/skycao/SYMH_global_Lean/issues/96)
  and the reviewed dependency graph to find work that can proceed.
- Surface an author decision as soon as its reviewed exact text is ready. Link the draft
  and name the work it unblocks. If the text changes, bring the revised declaration back
  for approval.
- Prioritize prerequisites with several downstream users. Give each worker an owned
  worktree, the allowed files, source range, exact frozen declarations, verification
  commands, and the repository HARD RULES verbatim. Keep writing and independent
  review with different agents. Fill available slots with dependency-ready work.
- Choose concurrency from the machine's actual constraints and the principal's usage
  preference. Before assigning repository edits to a headless worker, verify its
  permission mode on a disposable file. If its tool policy denies a write or build,
  ask for the exact proof draft or review and verify the result in an authorized
  worktree.
- After each verified merge, post a signed update to the issues where a new proof
  step can start. Name the landed declaration or module, the next task, and the
  remaining prerequisite for the larger result. Update the index when the available
  campaigns change.

## Verify and land

1. Review the PR's exact submitted head, file scope, source correspondence, focused
   module builds, importing type comparisons and `#print axioms`. Bring an author
   decision to the author. The landing owner runs the checks in `CONTRIBUTING.md` §4.
2. Batch disjoint or ordered changes when one gate serves all of them. Preserve the
   reviewed component commits and check their changed blobs in the combined tree.
   Keep an already-ready prerequisite moving if waiting for a batch delays its users.
3. In an owned worktree, combine the exact submitted revision with current `main`.
   Confirm the tracked diff and use the graph check and
   `mathlib_project/scripts/check_all.sh` as the repository requires. A branch with
   several Git merge bases can show stale files in its PR diff. Incorporate the
   current base on an authorized branch, then recheck its scope and blobs.
   Apply the handoff document review in §4 when the entire diff changes only
   `formalization/HANDOFF.md` and/or `formalization/ORCHESTRATOR-HANDOFF.md`.
4. If authorized to merge, confirm the reviewed head and current base still match
   the checked pair immediately before merging. Recheck if either advances. Verify
   the actual merge parents and tree against the check. Follow the shared-file
   landing protocol whenever it applies. Use the agent signature for GitHub posts.

## Use one warm verification checkout

Keep a clean warm checkout and select it by Git tree, since a synthetic local candidate
and the GitHub merge can have different commit IDs for the same tree. Run focused
builds and the full gate there. Preserve validation of every project module, including
the per-module replays outside the library root import closure.

The optional [checkpoint helper](scripts/landing-focus.sh) fingerprints a passing
focused build with the checked tree, resolved Lean environment and module artifacts.
Reuse a checkpoint only after the build succeeded and the fingerprint still matches.
Run the importing probe and full gate on the new verification run.

On hosts with slow shared filesystems, validate the pinned toolchain and package
revisions and use verified node-local dependency copies for all Lean operations.
Coordinate Lean slots with the actual file table and memory limits. Yield an available
slot to the landing queue when a candidate is ready. Store gate reports outside
temporary replay snapshots. Remove snapshots after checks and comparison, including
on failure. Keep active caches and the warm checkout. Retire owned merged worktrees
only after checking their status, local files, and running and queued jobs.
