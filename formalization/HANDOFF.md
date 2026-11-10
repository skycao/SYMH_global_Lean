# Handoff (current state for the next session)

Updated: 2026-11-10, end of session 1.

## Where we are

Phase 0 pilot. `gronwall_v1` (`YangMillsGlobal.gronwall`, v2 `EReal.exp`
form) is SEALED and PROVED (two-key: independent seal audit + full fresh kernel
replay), re-exported from the root module. Its source graph (root + SOURCE_GAP
step) is published (slice + global reviews PASS). Landing gate green. The Z-supermartingale candidate passed audit
but is NOT approved; its exact text is in
`formalization/candidates/SupermartingaleZ.lean.txt` (sha256 verified equal to
the audited `ffe161aa…bb3`; that folder is git-ignored and must never be
committed). Pilot work is committed on branch `formalization/pilot` (author
approved committing; not yet pushed or merged).

## Next steps (in order)

1. Gronwall: DONE end to end (freeze → graph → proof → seal → audit). For the Z-lemma, on approval: write `YangMillsGlobal/Frozen/Prelim/SupermartingaleZ.lean`
   exactly as approved (body `by sorry`), provider stubs
   `YangMillsGlobal/Proofs/Prelim/{Gronwall,SupermartingaleZ}.lean`, and
   `frozen-anchors.json` (state `DRAFT_SORRY`, prefix/suffix hashes, ABI hash).
   Record R-001/R-002 as APPROVED if the author approves them.
2. Push `formalization/pilot` and open a PR to `main` when the author says so.
3. Build the source dependency graph (`build-proof-dependency-graph`) for both
   roots: copy templates into `formalization/`, extraction (Gronwall: proof
   omitted in source → SOURCE_GAP root; Z-lemma: Steps 1–5 + external inputs:
   conditional Jensen, conditional Hölder, tower, pull-out, optional stopping),
   independent topology review, global review, linter.
4. Proof tasks from the frontier: Gronwall provider first (integral Gronwall,
   a.e. comparison lemma); then the `condLExp` infrastructure layer.

## Open questions for the author

See the session-1 report: approval of the two exact declarations, R-001
(generalized conditional expectation), optional `0 < C` form, commit/branch.
