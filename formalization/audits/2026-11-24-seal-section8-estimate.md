# Seal audit: Section 8 paracontrolled estimate

Independent seal audit (Claude Opus 5.5 subagent, not the author) of commit `50e1556` on `work/105-seal-section8-estimate`. Verdict: **PASS WITH NOTES**. The follow-up commit records this report (note 1). The full gate with kernel replay runs before the merge. The stale PROGRESS rows of earlier seals (note 3) are left for a separate ledger refresh.

---

# Seal audit: §8 paracontrolled estimate (`paracontrolled_estimate_v1`, #105)

Auditor: independent Claude seal auditor (Opus 5.5). I did not write the audited code, and I edited nothing in any repository.

Object: commit `50e1556` on `work/105-seal-section8-estimate`, in the verification worktree. Its parent is `main` `d3e042c`. The worktree was clean at HEAD = `50e1556`.

**Verdict: PASS WITH NOTES.** No finding blocks the seal. The seal still depends on the separate full gate (`check_all.sh` on the combined state).

## 1. Frozen anchor: only the proof region changed

`git diff d3e042c 50e1556` on `Frozen/Section8/ParacontrolledEstimate.lean` changes exactly one line, between `FROZEN_ANCHOR_PROOF_BEGIN` and `FROZEN_ANCHOR_PROOF_END`:
- before: `  by sorry`
- after: `  by exact YangMillsGlobal.Proofs.Section8.paracontrolled_estimate S b`

**Binders.** The frozen statement's binders are `(S : YMHSetting n 𝔤 V) {ι : Type*} (b : Module.Basis ι ℝ (equivariantTensorProjections S))`. So `S b` passes exactly the explicit binders; `ι` is implicit, and the section variables are implicit or instance binders.

**Hashes, recomputed.**

| Region | Definition | sha256 | Manifest |
|---|---|---|---|
| prefix | text through the `PROOF_BEGIN` line | `a13bf52f…eac1` | equal to `prefix_sha256` |
| suffix | from the `PROOF_END` line to EOF, with trailing newline | `169ad007…b164` | equal to `suffix_sha256` |

**Provider statement.** It is byte-identical to the frozen statement from `theorem` to `:=` (`diff` of the extracted text, 42 lines each). The `open`, `variable` and local-notation block is also identical. The only difference is `namespace YangMillsGlobal.Proofs.Section8`.

## 2. Manifest and DEPGRAPH

**Manifest diff.** It is a single line in this entry, `"state": "DRAFT_SORRY"` → `"SEALED"`. `prefix_sha256`, `suffix_sha256`, `abi_sha256` and `definition_closure` are unchanged. `draft_allowlist` stays empty (`frozen_paths: [], audit_paths: []`), as in the precedent seal `22ddc18`.

**Implementation.** `implementation` = module `YangMillsGlobal.Proofs.Section8.ParacontrolledEstimate`, export `YangMillsGlobal.Proofs.Section8.paracontrolled_estimate`. Both match the provider.

**DEPGRAPH.** The only change is the `FROZEN_MANIFEST` line, now `sha256:feaa084a3a68f762f716ff180deeb41c02c225954058bdaeef41190971ac827e`. This equals `shasum -a 256 mathlib_project/frozen-anchors.json`.

## 3. Root module

**Added imports.** `YangMillsGlobal.lean` adds four imports:
- `Frozen.Section8.ParacontrolledEstimate` (closes guard rule 1 and finding 4 of the proof audit);
- `LocalTheory.ParacontrolledEstimate`;
- `LocalTheory.ParacontrolledReconstruction`;
- `LocalTheory.ParacontrolledTensors`.

**Nothing forbidden.**
- The root imports no `Proofs.*` module.
- It does not import `Frozen.Main.GlobalSoft`, `Frozen.Main.GlobalHard` or `Frozen.Section5.DeterministicSystemExistence`. The `Frozen.Main.*` imports it does have are the SEALED definitions `IsGlobalSYMHSol`, `IsSYMHLimitOn` and `IsSmoothRoughSplit`.
- Outside their own files, those three DRAFT_SORRY anchors are named only in provider docstrings, never in an import.

## 4. Snapshots and quarantine

**Snapshot comparison** (`cmp`) against `scratchpad/jobs/snap-W29/s8e/`:
- `LocalTheory/ParacontrolledTensors.lean` (372 lines): byte-identical.
- `LocalTheory/ParacontrolledReconstruction.lean` (424 lines): byte-identical.
- `LocalTheory/ParacontrolledEstimate.lean` (779 lines): byte-identical.
- The provider differs from `Provider-ParacontrolledEstimate.lean` only in its docstring paragraph. Two lines ("QUARANTINED while the anchor is `DRAFT_SORRY` …") become four lines (82 → 84 lines). The new paragraph is:

  > Registered provider of the SEALED anchor: the frozen anchor's proof is this theorem. As for every provider, no module other than the frozen anchor imports this module; consumers use the sealed export `YangMillsGlobal.paracontrolled_estimate` or the internal `YangMillsGlobal.Proofs.paracontrolled_estimate_internal`.

**Wording assessment.** The paragraph is accurate and matches the precedent provider `Proofs/Section8/ParacontrolledStructure.lean` word for word, up to names.
- The internal theorem exists under that name: `theorem paracontrolled_estimate_internal` at line 564 of `LocalTheory/ParacontrolledEstimate.lean`, inside `namespace YangMillsGlobal.Proofs`.
- This closes finding 5 of the proof audit.
- The provider's first paragraph ("Re-exports the internal proof …") is also accurate. Its proof is `by exact YangMillsGlobal.Proofs.paracontrolled_estimate_internal S b`.

**Provider imports.**
- Interface: `Frozen.Section8.MakeEnhancedData`, `EnhancedDataSize`, `TensorNlSeminorm`.
- Proof-only: `LocalTheory.ParacontrolledEstimate`.
- It does not import the anchor.

**Who imports a provider.** `grep "import YangMillsGlobal.Proofs."` over `YangMillsGlobal/` and the root finds matches only under `YangMillsGlobal/Frozen/`. So no non-frozen module imports any provider. The export `Proofs.Section8.paracontrolled_estimate` is referenced only in the provider and the frozen anchor.

**LocalTheory imports.** The LocalTheory files import:
- non-provider LocalTheory modules;
- frozen §8 definition modules;
- Mathlib;
- three §7 anchors (`SolDifferentRegularitiesWeights`, `WeightedCovariantSchauderOne`, `WeightedCovariantSchauderTwo`). All three are SEALED in the manifest.

**Forbidden constructs.** A grep of the four files for `sorry`, `admit`, `set_option`, `axiom` and `native_decide` finds nothing.

## 5. Records

**RULINGS A-028.** The only change is the last sentence of the description: "The two X-structure theorems are SEALED …" becomes "All three theorems are SEALED since 2026-11-24 through their registered providers." This is accurate. The historical freeze description ("three `DRAFT_SORRY` theorems … with empty quarantined providers") is kept, as in the precedent.

**PROGRESS anchor row.** The row for `paracontrolled_estimate_v1` now reads `SEALED (2026-11-24)` | **PROVED** (independent proof and seal audits and full gate), with a link to `audits/2026-11-24-seal-section8-estimate.md`. The source range L10078–10092 and R-042 agree with the manifest (`Yang-Mills_Global.tex:10078-10092`, `split_policy.ruling_ref` R-042). Frozen state and Lean status are kept in separate columns, so the statuses are not collapsed.

**PROGRESS integration entry.** Every claim agrees with the code and the proof-audit record:
- the thin provider;
- `Proofs.paracontrolled_estimate_internal` resting on `Proofs.paracontrolled_structure_internal`;
- 18 reviewed internal statements in the three named files;
- all three files imported by the root;
- the zero-data case vanishing through the renormalized tensor even when the reconstruction norm is infinite (proof audit §3, X = 0 branch);
- `ρ ∈ mollifierClass` unused because the counterterm coefficient cancels through the contraction (proof audit §3 and finding 7);
- "All three §8 theorems of A-028 are now PROVED".

**Proof-audit record** (`formalization/audits/2026-11-24-proof-audits-section8-estimate.md`). It records PASS WITH NOTES and its findings 1–7, and its header says the seal addresses findings 4–6. In this commit:
- Finding 4 (root import) is done.
- Finding 5 (provider docstring) is done.
- Finding 6 (gate on current `main`) is satisfied by the parent being `main` `d3e042c`, but the gate itself is still pending.

**Remaining DRAFT_SORRY anchors.** The manifest has 226 SEALED and 3 DRAFT_SORRY entries. The three are exactly `exists_deterministicSystemSol_with_estimates_v1` (§5 existence), `global_soft_v1` and `global_hard_v1` (`Frozen/Main`).

## 6. Checker runs

Run from `mathlib_project/` of the verification worktree at `50e1556`. No Lean process was run.

| Command | Output | Exit |
|---|---|---|
| `python3 scripts/check_frozen_anchors.py --root . --manifest frozen-anchors.json` | `FROZEN-ANCHOR GUARD OK` | 0 |
| `python3 scripts/lint_forbidden.py .` | `FORBIDDEN-LINT OK (813 files)` | 0 |
| `python3 scripts/check_lean_modules.py` | `check_lean_modules: PASS (813 Lean files, 0 comparator configurations)` | 0 |
| `python3 scripts/check_lean_modules.py --files <3 LocalTheory files + provider>` (extra run) | `PASS (4 Lean files …)` | 0 |

The proof audit reported 815 files because it ran in the main checkout, which has untracked files. 813 is the count for the clean commit.

## Findings

1. **Note (pending gate, as in the precedent).** The PROGRESS row says "independent proof and seal audits and full gate", and both PROGRESS links point to `audits/2026-11-24-seal-section8-estimate.md`. That file is not in `50e1556`. The precedent `22ddc18` followed the same pattern: its seal audit file was added before the merge. Before landing:
   - record this report at that path;
   - run `LEAN_NUM_THREADS=4 scripts/check_all.sh` on the combined state;
   - make sure every step prints its success marker.

   If the gate fails, the PROVED claim must not land.
2. **Note (trivial).** The proof-audit record's object table gives the provider as 82 lines; that was the audited snapshot. The sealed provider has 84 lines because of the docstring change the record itself requested (finding 5). No action is needed. Optionally add "(82 at audit; docstring updated at seal)".
3. **Note (pre-existing ledger staleness, not introduced by this commit).** The PROGRESS anchor-status table still lists 18 anchors as `DRAFT_SORRY` / **FROZEN_UNPROVED** that the manifest has as SEALED:
   - the eight §7 Schauder anchors (`covariant_schauder_{one..four}_v1`, `weighted_covariant_schauder_{one..four}_v1`; PROGRESS lines 45–52), whose seal is recorded in the integration log ("Section 7.2 Schauder estimates", landing #478);
   - the ten §10 `Section10Draft` anchors (rows near PROGRESS lines 29–38).

   This is a status inconsistency between the ledger and the manifest. This seal depends on two of these anchors, through the imports of `WeightedCovariantSchauderOne/Two`. The lead orchestrator should correct those rows in a separate ledger fix. It does not affect this seal.
4. **Confirmed (no action).** The single proof-region change, the `S b` binder match, the prefix and suffix hashes, the one-line manifest state change, the DEPGRAPH hash, the root imports, the snapshot identity, the provider quarantine and the remaining DRAFT_SORRY set all pass, fail-closed.
