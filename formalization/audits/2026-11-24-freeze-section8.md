# Freeze audit: Section 8 enhanced data and X-structure

Independent freeze audit (Claude Opus 5.5 subagent, not the author) of commit `5d5237b` on `work/105-freeze-section8`. Verdict: **PASS WITH NOTES**. The follow-up commit records this report (note 2) and corrects the R-042 wording on the cap threshold (note 5). The full gate covers notes 1 and the compilation of the thirteen files. Note 7 (older `definition_closure` lists smaller than the current public-import closure) is a separate clean-up item.

---

# Freeze audit: §8 enhanced data and X-structure (#105, A-028 / R-042)

- Object: commit `5d5237b` on `work/105-freeze-section8` (verification worktree, clean, HEAD = `5d5237b`), parent `efd5862`.
- Auditor: independent Claude (Opus 5.5) freeze auditor. I did not write the candidate, the generator or the commit. I edited nothing in any repository.
- No Lean process was run, as the brief required. The `abi_sha256` fields and the elaboration of the 13 files were therefore **not** checked by me. They are left to the full gate (`check_all.sh`).
- Probes (scratch only): `scratchpad/audit8/check.py` (byte identity, preamble, markers, providers) and `scratchpad/audit8/manifest.py` (manifest entries, hashes, closure). Neither reuses the generator's line table.

## Verdict: PASS WITH NOTES

Every check of the brief passes. The notes below are informational. None needs a change to a frozen file or the manifest.

## Checks

### 1. Byte identity and file shape: PASS
- Candidate `formalization/candidates/Section8EnhancedXStructure.lean.txt`: 367 lines, SHA-256 `e405f573eeba659f8bdc5704ea250e4903804e15da701b6258afaf4f047158f2`. This matches A-028 and the #105 approval comment.
- Each of the 13 declarations occurs exactly once in the candidate, line-aligned and byte-identical. For definitions the text runs from the docstring to the end of the body. For theorems it runs from `theorem` to `:=`. Candidate line ranges: 64–72, 74–82, 84–93, 95–99, 101–106, 108–165, 167–191, 193–200, 202–221, 223–243, 249–277, 282–316, 321–362.
- The only candidate lines not carried over are: `section Enhancement` / `end Enhancement` (L62, L245); the three theorem docstrings (L247–248, L280–281, L319–320), which become module docstrings as in A-026 and the earlier precedents; the three `by sorry` bodies, which are reproduced inside the markers; and the closing `end YangMillsGlobal` / `end`, which every file repeats.
- Every file contains `public section` once, followed by the candidate's L49–61 verbatim: both `open` lines, the `variable` block and the three `local notation`s. Then come one blank line, the declaration, and `end YangMillsGlobal` / `end`.
- Theorem anchors: each of the five markers occurs exactly once, in order. The proof region is exactly `  by sorry\n`. There is one `sorry` per file and none in the definition files. No file contains any other declaration.
- **Effect of dropping the section and of the split.** There is no command inside `section Enhancement … end Enhancement` (no `variable`, `open`, `include`, `omit`, `attribute` or `local` command). The section is anonymous in effect, so removing it changes no scope. The split into modules also changes nothing:
  - All seven non-structure definitions are `@[expose]` in the candidate. Their bodies therefore stay visible across module boundaries, as they were inside the single candidate module.
  - The candidate declares no local instances, attributes or simp sets.
  - Each file repeats the same variables and notations. Variable inclusion depends only on each declaration's own signature, which is unchanged. The structures rebind `𝔤 V` explicitly, so their auto-bound and universe behaviour is identical.
  - Dot notation `A.linear` / `D.ansatz.linear` resolves through the imported `EnhancedAnsatzLinear`.
  - The X-structure anchors see fewer names than in the candidate: only base imports, plus the three `EnhancedData` structures reached through the provider's non-public import. Their statements mention no §8 name, so nothing can resolve differently.
  - The unused `Y₂` notation in some files is harmless.
  - Whether all 13 files compile can only be confirmed by the gate.

### 2. Imports and quarantine: PASS
- Every file has the candidate's 39 `public import`s first, in the same order, plus only the §8 definitions it uses:
  - EnhancedData: EnhancedAnsatz, EnhancedDerivative.
  - EnhancedAnsatzLinear: EnhancedAnsatz.
  - MakeEnhancedData: EnhancedData, EnhancedAnsatzLinear, NoiseCovarianceTensor.
  - TensorNlSeminorm: EquivariantTensorProjections.
  - EnhancedDataSize: EnhancedData, EnhancedAnsatzLinear.
  - EnhancedDataDistance: EnhancedDataSize.
  - ParacontrolledEstimate: MakeEnhancedData, TensorNlSeminorm, EnhancedDataSize.
  - The two X-structure anchors, EnhancedAnsatz, EnhancedDerivative, NoiseCovarianceTensor and EquivariantTensorProjections import none.
  - Each dependency is used directly or needed for dot notation. Anything else used is reached transitively through public imports.
- Definition files have no plain imports. Each theorem anchor has exactly one plain import, its own provider.
- Each provider contains only `module`, `public import YangMillsGlobal.Frozen.Section8.EnhancedData`, a module docstring, `public section`, an empty `namespace YangMillsGlobal.Proofs.Section8 … end` and `end`. It declares nothing.
- `grep -rn "Frozen.Section8.Paracontrolled\|Proofs.Section8.Paracontrolled"` finds only the three anchor→provider imports and the providers' own docstrings. No other module mentions the theorem exports.
- The root imports exactly the ten definition modules and none of the three theorem anchors or providers. No file under `scripts/` or `lakefile.toml` changed.

### 3. Manifest: PASS
- Pure insertion: 216 old anchors and all top-level fields are byte- and value-identical, and 13 entries are appended (229 in total). The git diff has a single hunk of 4997 added lines and no removed lines.
- Per entry:
  - `export = YangMillsGlobal.<name>`, including `YangMillsGlobal.EnhancedAnsatz.linear`. The declaration exists in the file under that name, and `id = <name>_v1`.
  - Kind and state: definitions are `SEALED` with `full_file_sha256` equal to the file hash. Theorems are `DRAFT_SORRY`, with `implementation = {YangMillsGlobal.Proofs.Section8.<File>, YangMillsGlobal.Proofs.Section8.<name>}` and an empty `draft_allowlist`.
  - Approval: `Bjoern Bringmann (author)`, 2026-11-24, `RULINGS.md#A-028`, version 1. Ruling `RULINGS.md#R-042`. Revision `git:54eeb35;sha256:ab21a814…` (TeX hash re-verified).
- Source ranges, checked against the TeX:
  - 9275–9283 ans, 9284–9302 der, 9263–9274 combined, 9252–9257 notation/linear, 9258 `Cov_Y`, 9263–9322 the definition.
  - 10078–10082 for the projections and seminorm display, 9327–9341 size, 9342–9349 distance.
  - 10313–10328 localized (lemma through `\end{lemma}`), 10313–10321 summed (`local:eq-structure`), 10078–10092 for the proposition. All are correct.
- Contract ids are unique across all 229 entries, and so are the exports.
- Split policies: the two X-structure theorems are `INDEPENDENT_BY_AUTHOR` in group `local:lem-X-structure`. `paracontrolled_estimate` is `NOT_SPLIT` in `local:prop-paracontrolled`. Each definition is `NOT_SPLIT` in its own contract-id group.
- Prefix and suffix hashes, recomputed independently: the prefix runs through the `FROZEN_ANCHOR_PROOF_BEGIN` line, and the suffix runs from the `FROZEN_ANCHOR_PROOF_END` line to EOF. All match. The suffix hash `169ad007…` equals the §5 anchors', as expected for an identical suffix text.
- `definition_closure` for all 13 entries equals the manifest definition anchors in the public-import closure, with current file hashes. The counts are 86, 86, 88, 87, 86, 91, 86, 87, 90, 91, 86, 86 and 95, and no entry includes itself. For the two X-structure anchors, the provider's non-public import of `EnhancedData` is correctly excluded.

### 4. DEPGRAPH: PASS
`FROZEN_MANIFEST … sha256:fe3ea641e0da1ef3797cdc305f1e0f7b280a16141c25722949414e666f5fbb00` equals `shasum -a 256 mathlib_project/frozen-anchors.json`. This is the only DEPGRAPH change.

### 5. Records: PASS
- R-042 reproduces the eight accepted recommendations of the [decision](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7143174522) (posted 2026-11-24T20:11Z on bbringmann's account by the lead session) faithfully and in the same order. It adds the frozen-definitions-only remark and the #106 consumer-check link ([check](https://github.com/skycao/SYMH_global_Lean/issues/106#issuecomment-7143397663), skycao, on SHA `e405f573…`). Both are accurate.
- A-028 quotes the [approval](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7143781641) ("I approve the exact Section8EnhancedXStructure text") correctly, with the candidate SHA and the consumer-check version. It names the 13 anchors and their states correctly and describes the docstring and import treatment accurately.
- PROGRESS records a freeze with definitions `SEALED` and theorems `DRAFT_SORRY`. It makes no proof claim and keeps statuses separate. Neither RULINGS nor PROGRESS loses any line (insertions only).

### 6. Project checks (run from `SYMH_verify3/mathlib_project`): PASS
- `python3 scripts/check_frozen_anchors.py --root . --manifest frozen-anchors.json` → `FROZEN-ANCHOR GUARD OK`, exit 0
- `python3 scripts/check_lean_modules.py` → `check_lean_modules: PASS (795 Lean files, 0 comparator configurations)`, exit 0
- `python3 scripts/lint_forbidden.py .` → `FORBIDDEN-LINT OK (795 files)`, exit 0

## Findings (informational, no fix required)

1. **Not verified here, left to the gate.** I did not check the `abi_sha256` values or the elaboration of the 13 new modules: no Lean process was allowed. `check_all.sh`, which includes the build, axiom audit and kernel replay on the combined state, must pass before landing.
2. **Dangling audit link.** The PROGRESS entry links `audits/2026-11-24-freeze-section8.md`, which is not in the commit. The orchestrator should record this report there before landing, as with `audits/2026-11-24-freeze-section5.md` in `efd5862`.
3. **Count wording in the decision comment.** The #105 decision comment (7143174522) speaks of "eight new definitions and three theorems". The approved exact text, and the freeze, have ten definitions: the review's F1 inlining added `EnhancedAnsatz.linear` and `noiseCovarianceTensor`. The approval comment covers the exact 367-line file by SHA, so the approval is unaffected. R-042 and A-028 do not repeat the "eight".
4. **Synthetic contract id.** `EnhancedDerivative_v1` uses the contract id `local:eq-data-set-der#EnhancedDerivative`. The TeX has only `local:eq-data-set-der-1`/`-2`/`-3`, with no `local:eq-data-set-der` label. There is precedent (`e:defDA`, `L985:torus`, `prelim:roughDataWeightOf`), and the guard accepts it, so this is cosmetic.
5. **Precision of the L7861 reference.** R-042 item 1 says "By L7861 the actual blocks vanish for N ≥ 2^{m+2}". L7861 itself states only `N ≲ ε^{-1}`; the exact threshold `4/ε` comes from the Lean lemma `rhoEps_mul_chi_sq_eq_zero_of_sixteen_le_sq`, cited in the `makeEnhancedData` docstring. The record correctly calls it a proof obligation, not a hypothesis, so this is wording only.
6. **Anchor-status table not updated (pre-existing practice).** The `PROGRESS.md` "Anchor status" table gets no rows for the three new `FROZEN_UNPROVED` theorems. This matches the §5, §7 and trichotomy freezes, which are also recorded only in the integration log.
7. **Older closures differ from the current convention.** Outside this commit, 49 older manifest entries (mostly early Params/Local definitions and three Section-7 theorems) have `definition_closure` sets smaller than the current public-import closure. They were presumably frozen before those modules became manifest definitions. All 13 new entries follow the convention exactly, and the guard does not require closure completeness. This is a possible clean-up item for the lead, not a defect of this freeze.
