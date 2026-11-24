# Freeze audit: Section 5 existence, uniqueness and definitions

Independent freeze audit (Claude Opus 5.5 subagent, not the author) of commit `64435e8` on `work/103-freeze-section5`. Verdict: **PASS WITH NOTES**. Notes 1, 3, 4 and 5 were addressed in the follow-up commit (module docstrings recorded in A-026, F-§5 tense, the L6726–6739 range, this record). Note 2 is reflected in the PROGRESS wording, and the full gate rebuilds every consumer.

---

# Freeze audit: §5 existence/uniqueness and 18 definitions (commit 64435e8)

Auditor: independent Claude (Opus 5.5) freeze auditor; not the author of the commit or the candidates.
Target: `64435e8` on `work/103-freeze-section5` (verification worktree)
(parent `5430eb2` = main). Working tree clean at HEAD `64435e8`. Nothing in any repository was edited.

**Verdict: PASS WITH NOTES** (no blocking finding).

## 1. Theorem anchors vs approved candidate (A-026)
- `formalization/candidates/Section5Existence.lean.txt` SHA-256 =
  `dbd779e84d64bb69fb1ddc1887a693580e0644d7e5309de6f0c420f07d964ce7`, equal to A-026.
- Both theorems (`exists_deterministicSystemSol_with_estimates`,
  `deterministicSystemSol_eqOn_of_continuityNorm_lt_top`) are byte-identical to the candidate from
  `theorem` to `:=` (checked by program). The `open` lines, `namespace YangMillsGlobal` and the
  `variable` block are byte-identical too.
- Proof region: markers occur once each, in order. The body is exactly `  by sorry\n`.
- Differences from the candidate, none of which changes elaboration of the statement:
  `@[expose] public section` instead of `public section` (no effect on a theorem type); imports are
  frozen modules plus a plain import of the provider, instead of `Deterministic.System`; the
  candidate's two theorem docstrings are dropped and replaced by module docstrings (see Note 1).
- ABI recomputed with `scripts/abi_hash.py` for both theorems: `f0398308…19814` and
  `5d9f9475…dfe41`, both equal to the manifest.

## 2. Definitions vs approved candidate (A-027) and vs the moved originals
- `Section5Definitions.lean.txt` SHA-256 =
  `524eab9a98d9000c46aa058b6ae8d9d2db186bf4fb5c30f8a7f2fdfe1a921b3d`, equal to A-027.
  Each of its 18 `===== File:` sections equals the per-file split in
  `candidates/Section5Definitions/` (up to the single separator blank line).
- Each frozen file in `Frozen/Section5/` equals its split candidate file byte for byte, except
  the added `-- Frozen definition anchor …` header line (two lines for
  `DeterministicConnectionForce`). This includes the imports, `open` lines and `variable` blocks.
- Against the originals at `5430eb2`, all 18 declaration texts (from the line after the
  docstring to the end of the body) occur verbatim exactly once in
  `System.lean`/`ConnectionCorrection.lean`/`RoughBackground.lean`. 16 docstrings are also
  verbatim. The docstrings of `deterministicHiggsCurrent` and `deterministicConnectionForce` were
  reworded, as A-027 says.
- The three source files: the only added lines are the 18 `public import
  YangMillsGlobal.Frozen.Section5.*` lines. Every removed non-blank line belongs to a moved
  block. The only removed lines not found in the frozen files are the two old docstrings. No
  duplicate `def`/`abbrev` of any of the 18 names remains outside `Frozen/Section5/`.

## 3. Imports and quarantine
- The anchors import only Mathlib and `Frozen/**` modules, plus a plain `import` of their own
  provider.
- Both providers `public import` only `Frozen.Section5.IsDeterministicSystemSol` (a SEALED
  definition). They declare nothing (empty `namespace YangMillsGlobal.Proofs.Section5`).
- The grep for `Frozen.Section5.DeterministicSystem|Proofs.Section5` finds only the two anchors'
  provider imports and the providers' own text. The theorem names appear only in the anchors and
  in the providers' docstrings.
- The root module adds exactly the 18 definition modules and neither DRAFT_SORRY anchor.

## 4. Manifest
- The diff is a pure insertion (single hunk, no `-` lines). The 196 old entries and the
  top-level keys are structurally identical to `5430eb2`. Count: 196 → 216 (18 SEALED, 2
  DRAFT_SORRY).
- New entries:
  - The `path`, `export` and `kind` fields are correct.
  - Theorem `implementation` = `YangMillsGlobal.Proofs.Section5.<File>` /
    `YangMillsGlobal.Proofs.Section5.<name>`.
  - Approvals are A-026 (theorems) and A-027 (definitions): "Bjoern Bringmann (author)",
    2026-11-24, version 1.
  - `source.revision` is the same as all other entries. The TeX sha256 matches the pin.
  - Contract ids are unique across the manifest, and ids are unique.
  - The split policy is INDEPENDENT_BY_AUTHOR for the two theorems (shared group, R-041) and
    NOT_SPLIT for each definition.
- Hashes:
  - `full_file_sha256` matches for all 18 definitions.
  - Theorem `prefix_sha256`/`suffix_sha256` match the checker's regions.
  - `definition_closure` of every new entry equals the set of manifest definition anchors in
    the transitive `public import` closure (self excluded). Each closure hash equals the current
    file hash.
- Source ranges were checked against the TeX:
  - The proposition `prop:Sdet-higgsdet-estimates` spans L6726–6739.
  - L6706–6711 is the system, `eq:Sdet-equation` is at L6708 and `eq:higgsdet-equation` at
    L6710.
  - The smallness condition is at L6728–6729, `def:sdet-higgsdet-continuity-norm` at L6828 and
    `notation:higher-derivatives` at L2540.
  - `lemma:ymgf-approximate-coulomb-gauge` is at L6155, and `e:defDA` (the ρ(A_j) action) at
    L1054.
  - All ranges are plausible.
- ABI hashes recomputed for 4 entries, all matching the manifest: the existence theorem, the
  uniqueness theorem, `higgsCube` (`a700ea5e…`) and `IsDeterministicSystemSol` (`dd276507…`).

## 5. DEPGRAPH
`FROZEN_MANIFEST` sha256 `5fcb573e…89af2` = `shasum -a 256 mathlib_project/frozen-anchors.json`.

## 6. Records
- R-041, A-026, A-027, F-§5, F-§5-vol and PROGRESS do not claim that anything is proved.
- The statuses are kept apart: two DRAFT_SORRY anchors, 18 SEALED definitions.
- Construction, continuation and uniqueness are recorded as proof obligations, never as
  hypotheses. The approval SHA-256 values are correct.
- Minor wording points follow under Notes.

## 7. Checks run (from `SYMH_verify3/mathlib_project`)
- `python3 scripts/check_frozen_anchors.py --root . --manifest frozen-anchors.json` →
  `FROZEN-ANCHOR GUARD OK`, exit 0
- `python3 scripts/check_lean_modules.py` → `PASS (777 Lean files …)`, exit 0
- `python3 scripts/lint_forbidden.py .` → `FORBIDDEN-LINT OK (777 files)`, exit 0
- `LEAN_NUM_THREADS=1 python3 scripts/abi_hash.py …` ×4, run one at a time: all four match.

No builds were run (no `lake build`, `check_all.sh` or `kernel_replay.sh`).

## Notes (non-blocking)
1. **Docstrings dropped from the theorem anchors.** The candidate carries docstrings on both
   theorems. The uniqueness docstring explains the option-(a) finite-norm class and why it
   contains the existence witness. The frozen anchors omit them and use module docstrings
   instead. This does not affect elaboration, and A-026 claims identity only "from `theorem` to
   `:=`". It is still a textual departure from the approved file. Precedent is mixed: some
   `Frozen/Section7` anchors carry declaration docstrings and some do not. Optionally mention it
   in A-026 or PROGRESS.
2. **"Moved unchanged" is slightly imprecise.**
   - The declaration texts are identical. Besides the two reworded docstrings (disclosed in
     A-027), the frozen files use narrowed `variable` blocks, so the constants' signatures can
     differ from the originals.
   - By Lean 4's variable-inclusion rule, an instance-implicit variable is included once all its
     dependencies are. The originals of `higgsCube` and `IsHiggsDataSplit` in `System.lean`
     therefore most likely carried an unused `[FiniteDimensional ℝ V]` argument, which the
     frozen versions drop.
   - Universe parameter names also shift (for example `𝔤`/`E` move from u_1/u_3 to u_1/u_2 for
     the norm definitions).
   - This is semantically harmless and matches the approved candidate, but it is not literally
     "unchanged". I did not check it by elaboration. Any downstream `@higgsCube …` or
     `@IsHiggsDataSplit …` with explicit instance arguments would break, so the landing build
     must cover all consumers. The in-progress uncommitted `Deterministic/System*.lean` work in
     the main checkout also needs rebasing onto this commit.
   - Suggest "declaration text moved unchanged (contexts narrowed)" in PROGRESS and the commit
     message.
3. **F-§5 uses present tense "proves".** "The Lean formalization proves the construction
   inside … It proves uniqueness …" can read as a proof claim while both anchors are
   `DRAFT_SORRY`. The entry is headed OPEN (proof obligation). Suggest "is to prove" or "must
   prove".
4. **Line ranges disagree slightly.** R-041 and the existence anchor's module docstring say
   L6726–6736. The manifest range (and the candidate docstring) say L6726–6739, where
   `\end{proposition}` is at L6739. Cosmetic.
5. **PROGRESS links an audit file that does not exist yet.** The link
   `audits/2026-11-24-freeze-section5.md` dangles until this report is recorded there.
6. **Candidate-vs-frozen elaborated identity rests on text identity plus prior reviews.** The
   statement text and its `open`/`variable` context are identical. The import sets differ
   (frozen modules only vs `Deterministic.System`). I found no non-frozen global instance or
   notation relevant to the statement's types, but I did not elaborate the candidate itself. The
   two prior statement reviews named in A-026 are the evidence for that.
