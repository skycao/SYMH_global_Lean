# Seal audit: Section 5 uniqueness companion

Independent seal audit (Claude Opus 5.5 subagent, not the author) of commit `3fce1fa` on `work/103-seal-section5-uniqueness`. Verdict: **PASS WITH NOTES**. The follow-up commit records this report and corrects the F-§5 wording (note 2). The full gate with kernel replay runs on the combined landing candidate before the merge (note 1). The stale PROGRESS rows of earlier seals (note 3) are left for a ledger refresh.

---

# Seal audit: `deterministicSystemSol_eqOn_of_continuityNorm_lt_top_v1` (A-026, R-041 (a), #103)

Object: commit `3fce1fa` on `work/103-seal-section5-uniqueness` (verification
worktree, HEAD = `3fce1fa`, clean), parent `main` `0714afb`.
Auditor: independent Claude Opus 5.5 agent, read-only, not the author. No Lean process was run;
the full gate with kernel replay runs separately on the combined candidate.

**Verdict: PASS WITH NOTES.**

## 1. Frozen anchor proof region

- `git diff 0714afb 3fce1fa` touches one frozen file, `Frozen/Section5/DeterministicSystemUniqueness.lean`, in one line: the body between `FROZEN_ANCHOR_PROOF_BEGIN` (line 60) and `FROZEN_ANCHOR_PROOF_END` (line 62) changes from `  by sorry` to `  by exact YangMillsGlobal.Proofs.Section5.deterministicSystemSol_eqOn_of_continuityNorm_lt_top S`.
- I recomputed the hashes with `head -n 60` and `tail -n +62` piped to `shasum -a 256`, on both the parent and the commit:
  - prefix `ffafcfec…9848b732` and suffix `169ad007…7bb164`;
  - both are identical in parent and commit, and equal the manifest's `prefix_sha256`/`suffix_sha256`.
- This matches the checker's convention: the prefix runs through the PROOF_BEGIN line's newline, and the suffix starts at the PROOF_END line.
- The proof-only `import YangMillsGlobal.Proofs.Section5.DeterministicSystemUniqueness` was already in the frozen prefix at freeze time.

## 2. Manifest and DEPGRAPH

- The full `diff` of `frozen-anchors.json` (parent against commit) is the single line 17645, `"state": "DRAFT_SORRY"` → `"SEALED"`, in this entry.
- `implementation` is unchanged and correct: module `YangMillsGlobal.Proofs.Section5.DeterministicSystemUniqueness`, export `YangMillsGlobal.Proofs.Section5.deterministicSystemSol_eqOn_of_continuityNorm_lt_top`.
- `abi_sha256`, the closure and the allowlist are untouched.
- `shasum -a 256` of the committed manifest is `02304db8039b9f53fb9db72875e07fd0cca196b61c2b9523c8e6d5b658354a8e`, which equals the new DEPGRAPH `FROZEN_MANIFEST` hash. The DEPGRAPH diff is only that line.
- Manifest states: 223 SEALED and 6 DRAFT_SORRY, down from 222 and 7 at the parent.

## 3. Root module

- `YangMillsGlobal.lean` gains exactly `public import YangMillsGlobal.Frozen.Section5.DeterministicSystemUniqueness`.
- A scripted check over all 232 root imports against the manifest finds:
  - no DRAFT_SORRY anchor module in the root;
  - no registered provider module in the root;
  - no SEALED anchor missing from the direct root imports.
- `grep` finds that only the frozen anchor imports the provider. The existence provider (`Proofs/Section5/DeterministicSystemExistence.lean`) imports neither §5 theorem anchor.

## 4. Provider and helper against the audited snapshots

- `Deterministic/SystemUniqueness.lean` is byte-identical to `snap-W29/SystemUniqueness.lean` (`diff` exit 0).
- `Proofs/Section5/DeterministicSystemUniqueness.lean` differs from `snap-W29/Provider-DeterministicSystemUniqueness.lean` only in the module-docstring paragraph. The QUARANTINED sentence is replaced by "Registered provider of the SEALED anchor: the frozen anchor's proof is this theorem. As for every provider, no module other than the frozen anchor imports this module; consumers use the sealed export `YangMillsGlobal.deterministicSystemSol_eqOn_of_continuityNorm_lt_top`."
- The wording is accurate. It is true by `grep`, it points consumers to the frozen export, and it changes no code.
- The statement, the proof and the imports are unchanged from the audited version. The file has 84 lines, and `SystemUniqueness.lean` has 1274 lines (both under 1500).

## 5. Records

- **RULINGS A-026.** The row still records that both anchors were frozen `DRAFT_SORRY` with quarantined providers, and adds "The uniqueness anchor is SEALED since 2026-11-24 through its registered provider." It is accurate, and it leaves the existence anchor's state implicit, as DRAFT_SORRY.
- **PROGRESS anchor table.** The commit adds five rows:
  - existence: DRAFT_SORRY / FROZEN_UNPROVED;
  - uniqueness: SEALED / PROVED;
  - three §8 theorems: DRAFT_SORRY / FROZEN_UNPROVED.
  - Every state matches the manifest, and every linked freeze audit exists (`2026-11-24-freeze-section5.md`, `-section8.md`). The 047f011 precedent added no table row, but adding these rows fills a real gap (the anchors had no table rows at the parent).
  - Statuses are not collapsed: FROZEN_UNPROVED stays distinct from PROVED.
- **PROGRESS integration entry.** It is accurate. The cited names exist, in namespace `YangMillsGlobal.Proofs`:
  - `exists_deterministicSystem_eqOn_short_prefix` and `exists_deterministicSystem_difference_firstJet_prefix_le` in `Deterministic/SystemUniqueness.lean`;
  - `deterministicSystem_eqOn_of_eq_left` in `Deterministic/SystemPositiveSlab.lean`.
- **FINDINGS F-§5.** It stays **OPEN**, adds that uniqueness is proved and the companion SEALED, and says the construction and continuation remain. `Deterministic/SystemExistence.lean` exists with `exists_deterministicSystemSol_of_prefix_jet_bound` (L6921).

## 6. Checker runs (from `SYMH_verify3/mathlib_project`)

- `python3 scripts/check_frozen_anchors.py --root . --manifest frozen-anchors.json` printed `FROZEN-ANCHOR GUARD OK` (exit 0).
- `python3 scripts/lint_forbidden.py .` printed `FORBIDDEN-LINT OK (810 files)` (exit 0).
- `python3 scripts/check_lean_modules.py` printed `check_lean_modules: PASS (810 Lean files, 0 comparator configurations)` (exit 0).

## Notes (non-blocking)

1. **Full gate claimed before it has run.** The new PROGRESS row reads "**PROVED** (independent proof and seal audits and full gate)" and links `audits/2026-11-24-seal-section5-uniqueness.md`, which is not in the commit. Two conditions must both hold before landing:
   - `scripts/check_all.sh` passes on the combined candidate, with the kernel replay that now includes the sealed anchor in the root closure;
   - this report is recorded at that path.
   Otherwise the row overstates the status.
2. **F-§5 wording.** "The construction and continuation remain open: the continuation is proved internally …" is self-contradictory as written. A clearer form: "remain open for the existence anchor: the continuation step is proved internally (…), and the short-time construction is in progress".
   - F-§5 also names the rough-data limiting argument (L6742) as a gap, but the new sentence does not say where it stands.
   - Wording only; no status is misstated.
3. **Pre-existing staleness, outside this commit.** In the PROGRESS anchor table, 20 rows still say DRAFT_SORRY / FROZEN_UNPROVED although the manifest has them SEALED:
   - `existsUnique_isCovHeatKernel{,Curv}_v1`;
   - the ten Section10Draft anchors;
   - the eight Section7Draft Schauder anchors.
   This commit does not cause it, but a ledger refresh should fix it.
