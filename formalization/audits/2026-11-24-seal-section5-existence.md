# Seal audit: Section 5 existence

Independent seal audit (Claude Opus 5.5 subagent, not the author) of `work/103-section5-existence` (`a6c1385`, `ba2351b`, `71da9e8` on `main` `60e98fd`). Verdict: **PASS WITH NOTES**. The follow-up commit records this report (note 1), and tightens the F-§5 and PROGRESS wording (notes 2–3). Notes 5–6 (anchors without a PROGRESS row, and the HANDOFF update) are follow-ups. The full gate with kernel replay runs before the merge.

---

# Seal audit: §5 existence anchor `exists_deterministicSystemSol_with_estimates_v1` (#103)

Auditor: independent Claude subagent (Opus 5.5). I did not author the audited code or records, and I
edited nothing in any repository. I ran no Lean process.

Object: branch `work/103-section5-existence` in the verification worktree, commits
`a6c1385`, `ba2351b` and `71da9e8` on `main` `60e98fd`. The worktree was clean (`git status` empty)
before and after the audit.

## Verdict: PASS WITH NOTES

All fail-closed checks pass. The notes concern the records only, and none blocks the seal.

## Checks

### 1. Frozen anchor: PASS
- `git diff 60e98fd 71da9e8` on `Frozen/Section5/DeterministicSystemExistence.lean` is one hunk.
  The proof body changes from `  by sorry\n` to
  `  by exact YangMillsGlobal.Proofs.Section5.exists_deterministicSystemSol_with_estimates S\n`.
- `(S : YMHSetting n 𝔤 V)` is the only explicit `(…)` binder. Every other binder is under `∀`
  after the colon.
- I recomputed the region hashes with the checker's slicing rule (`text[:body_start]`,
  `text[body_end:]`) in a scratch script, on both the old and the new file.
  - prefix `c3add4eb…74100d7e8` (old = new = manifest);
  - suffix `169ad007…9e7bb164` (old = new = manifest).
- The provider import `import YangMillsGlobal.Proofs.Section5.DeterministicSystemExistence` was
  already in the hashed prefix before the seal.

### 2. Manifest and DEPGRAPH: PASS
- The `frozen-anchors.json` diff is one line: `"state": "DRAFT_SORRY"` becomes `"SEALED"` for
  this entry. `abi_sha256`, prefix and suffix hashes, implementation and approval fields are
  unchanged.
- The implementation module/export are `YangMillsGlobal.Proofs.Section5.DeterministicSystemExistence` /
  `…Proofs.Section5.exists_deterministicSystemSol_with_estimates`. They match the body.
- `shasum -a 256 frozen-anchors.json` = `92f0831850cc992a4de4b9dbeb58b4d37d5757a8f671c0d142577d2803c5c8e8`.
  This is the DEPGRAPH `FROZEN_MANIFEST`, the only DEPGRAPH line changed.
- Manifest states: 227 SEALED, 2 DRAFT_SORRY. The two drafts are exactly `global_soft_v1` and
  `global_hard_v1`.

### 3. Root imports: PASS
- The root adds `Frozen.Section5.DeterministicSystemExistence` (`71da9e8`) and
  `Deterministic.SystemShortTime`, `…Forcing` and `…Regularity` (`ba2351b`).
- Every `Deterministic.*` import of the provider is imported by the root: RegularLinearHiggs,
  SystemBootstrap, SystemEstimates, SystemExistence, SystemInitialTrace, SystemRestriction and
  SystemShortTimeForcing.
- Neither `Frozen.Main.GlobalSoft`/`GlobalHard` nor `Proofs.Main.GlobalSoft`/`GlobalHard` is
  imported anywhere except in their own anchor/provider pair.
- The provider module is imported only by its frozen anchor. Its export is mentioned only there
  and in its own docstring.

### 4. Snapshot equality: PASS
- `cmp` identical:
  - `snap-W29c/SystemShortTime.lean`, `SystemShortTimeRegularity.lean` and
    `SystemShortTimeForcing.lean` against the live files;
  - `snap-W29d/SystemEstimates.lean` against the live file;
  - also `snap-W29b/SystemShortTime.lean` against `snap-W29c`, which links audits W28-J9 (2) and (3).
- The `ba2351b` diff of `SystemEstimates.lean` is a pure 62-line append with no deletions.
- Provider: `diff` against `snap-W29d` shows one hunk, lines 44–46 of the module docstring. The
  QUARANTINED paragraph (2 lines) is replaced by a 3-line "Registered provider of the SEALED
  anchor" paragraph.
  - The wording matches the sealed precedents (`Proofs/Section5/DeterministicSystemUniqueness.lean`
    L19–21 and `Proofs/Section8/ParacontrolledEstimate.lean` L16–19).
  - The wording is accurate: the only importer is the frozen anchor, and the sealed export is named
    correctly.
- A mechanical comparison of the frozen and provider theorem text, from `theorem` to `:=`, is
  identical. So are the `open`, `variable` and `public import` lines.
- Sizes: ShortTime 1229, Regularity 1400, Forcing 549, Estimates 1410 and provider 237 lines,
  all ≤ 1500.

### 5. Records: PASS WITH NOTES
- **RULINGS A-026.** Only the scope sentence changed, to "Both anchors are SEALED since
  2026-11-24 through their registered providers". This is accurate. The history ("both frozen
  `DRAFT_SORRY` with empty quarantined providers") is kept, as in A-025 and A-028.
- **FINDINGS F-§5.** `AUTHOR_RULED` is in the ledger vocabulary (`OPEN` / `CONFIRMED_ERRATUM` /
  `NOT_AN_ERROR` / `AUTHOR_RULED`, L3–4), with precedent F-78b ("AUTHOR_RULED under R-037").
  - The ruling exists: R-041 makes construction, continuation and uniqueness proof obligations
    under F-§5.
  - The new bullets match the audited proof:
    - the short-time files;
    - the continuation in `SystemExistence.lean`;
    - rough data handled directly from `IsHiggsDataSplit`, with the rough propagation extracted
      from the finite `covHolderNorm` infimum (J16 §3d, `iInf_lt_top`).
  - The source-statement fidelity sentence "No hypothesis is added" is retained. See note 2.
- **PROGRESS.**
  - The anchor row is now SEALED (2026-11-24) / **PROVED**. A new dated integration entry is
    added, and the historical entries (L298–299, L340–346) are left as dated history.
  - The integration entry's audit notes match J16 §3f/§3c/N4: `IsDistribution Hrough₀` is unused
    because the propagation implies it, and the energy-lift finiteness conjunct is dropped. "#533"
    is the uniqueness seal merge (`fbf85f5`).
  - The 20 rows refreshed in `a6c1385` are 2 heat kernels (sealed 2026-11-21), 10 §10 rows and
    8 §7.2 Schauder rows. Each now says SEALED/PROVED and links an existing seal audit that covers
    those anchors.
  - Script cross-check of all 44 PROGRESS rows carrying an anchor id against the manifest: every
    state matches. Every SEALED row says PROVED and every DRAFT_SORRY row says FROZEN_UNPROVED,
    so no status is collapsed. The only missing link target is note 1.
- **Proof-audit record** (`audits/2026-11-24-proof-audits-section5-existence.md`, 771 lines).
  - The summary table lists five audits: W28-J9 (1–3), W29-J15 and W29-J16. All are
    PASS WITH NOTES.
  - Coverage of the delivered files is complete:
    - J9 (1) covers ShortTime L1–456;
    - J9 (2) covers the rest of ShortTime and Regularity L27–342;
    - J9 (3) covers the rest of Regularity and Forcing, against `snap-W29c`;
    - J15 covers the append, against `snap-W29d`;
    - J16 covers the provider, against `snap-W29d`.
  - The preamble's account of the import clash (stale oleans; a fresh root build and a probe
    succeed) agrees with J16 N2.

### 6. Script checks: PASS
From `mathlib_project/` of the verification worktree:
- `python3 scripts/check_frozen_anchors.py --root . --manifest frozen-anchors.json` →
  `FROZEN-ANCHOR GUARD OK`, rc 0.
- `python3 scripts/lint_forbidden.py .` → `FORBIDDEN-LINT OK (816 files)`, rc 0.
- `python3 scripts/check_lean_modules.py` → `PASS (816 Lean files, 0 comparator configurations)`, rc 0.
- Extra: `formalization/tools/lint_graph.sh --reviewed --check` from the repo root → rc 0, no output.

## Findings (notes, none blocking)

1. **Seal-audit link not yet present.** The PROGRESS anchor row and the integration entry link
   `audits/2026-11-24-seal-section5-existence.md`, which does not exist on the branch. This
   follows precedent (`d15d889` and `de02e5d` record the seal audit in a follow-up commit). This
   report must be recorded at that path before or with the landing.
2. **F-§5 wording.**
   - "both proof obligations discharged" is slightly ambiguous. The entry describes construction
     with continuation, the rough-data passage and uniqueness, and R-041 lists construction,
     continuation and uniqueness. Consider "all proof obligations (existence and uniqueness)
     discharged".
   - The edited first paragraph line (L100) is about 150 characters, well past the ledger's wrap
     width. This is cosmetic.
3. **PROGRESS energy note.** "The energy estimate is still not vacuous: its right side is finite"
   holds for the constructed pair (J16 §3c), not as a consequence of the frozen conclusion.
   Consider "finite for the constructed pair".
4. **Audit record vs live provider.** J16 states that the provider is byte-identical to the live
   file and cites provider L145–172. After the audit, the docstring paragraph was reworded
   (+1 line), so the live statement is at L146–173. The statement text is unchanged, as checked
   above. A one-line remark in the record would keep it exact.
5. **Pre-existing, outside this branch.** 20 manifest theorem anchors have no row in the PROGRESS
   status table:
   - the `local:` §7 statements (`solution_spaces_hoelder_v1`, …);
   - `admissible_timescale_v1`;
   - the A-024 product estimates and the A-025 commutators.

   The `a6c1385` message ("the table matches the manifest") is true for every row present, but the
   table is not exhaustive.
6. `formalization/HANDOFF.md` is not updated by this branch. That is outside the audited scope and
   at the lead's discretion.

Scratch files used (`s5eaudit/`) were deleted.
