# Proof audits: #101 kernel estimates wave 2, and the §8.5 map definitions

Each worker job below was audited once, read-only, by an independent Claude Opus 5.5 agent that
did not write it. None needed a proof fix. The #101 statements are from scan S34-S, the #105
statements from scan S34-T and its independent review.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J52 (#101 A1) | `exists_isCovHeatKernelCurv_terminalWord_gaussian_local`, 16 helpers made public | `Heat/HigherCurvatureKernelComparison.lean` (in place, 1313 lines, sha256 `147ddd6d…ef431`) | PASS WITH NOTES |
| J53 (#101 M2) | `exists_isCovHeatKernel_sourceWord_gaussian_noGronwall` | `Heat/HigherBackwardKernelWords.lean` (in place, 1468 lines, sha256 `ece6ca30…ef023`) | PASS |
| J58 (#101 A2) | `curved_kernel_terminal_gaussian_posSource_internal` | `Heat/CurvedKernelTerminalGaussianInternal.lean` (99 lines, sha256 `a2261427…6d29`) | PASS WITH NOTES |
| J59 (#101 M3) | `exists_isCovHeatKernelCurv_sourceWord_gaussian_of_act` | `Heat/BackwardWordEnergy.lean` (in place, 1310 lines, sha256 `3d2b72e3…e34f`) | PASS WITH NOTES |
| J60 (#101 B2) | `exists_pairWordEnergy_curvatureDifference_le_flat` | `Heat/CurvatureDifferencePairEnergy.lean` (611 lines, sha256 `694d34f1…a44e`) | PASS WITH NOTES |
| J55 (#105 J1) | 45 map definitions, T1 `localMap_isLocalBlockSupported`, eight carrier lemmas | `LocalTheory/LocalMap.lean` (audited sha256 `7721eeb2…6cc680`; see note) | PASS WITH NOTES |
| J56 (#105 P9) | `nlDataRow_le` | `LocalTheory/NonlinearDataRows.lean` (199 lines, sha256 `07a7eadb…77012`) | PASS WITH NOTES |

## Checks common to all seven

- **Statements.** Each new statement is identical to its draft (S34-S `DraftS.lean`, S34-T
  `Reviewed.lean`) up to whitespace, apart from an `Internal` docstring prefix. Exact-type
  `example`s restating the draft text elaborate.
- **Landed statements.** For the three in-place edits, every public declaration of `HEAD` keeps
  its exact statement, closed again by an exact-type `example`. Nothing public was renamed or
  deleted. The consumers named in the scan elaborate.
- **Axioms.** Only `propext`, `Classical.choice` and `Quot.sound`.
- **Build and form.** The forbidden-construct lint and the module check pass. No file declares an
  instance or uses `set_option`.
- **Imports.** No import closure contains a `DRAFT_SORRY` anchor or provider, including the #101
  drafts.
- **HARD RULE 2.** The hypotheses are data only: the Lie and skew properties of `act`, the flow,
  the kernel predicates, time ranges, word lengths, Assumption B as printed, and A-021's own
  integrability premise.

## Per job

### J52 (A1)
- `act`, `hLie` and `hSkew` are threaded genuinely; `S.bracket` stays only in the curvature energy.
- The local curvature norm on `[s, t]` is genuine. The old theorem follows from the new one at
  `S.bracket` with `curvNorm_mono_interval`.
- Exactly the 16 helpers listed in the scan became public, each with an `Internal` docstring.

### J53 (M2)
- The Gronwall factor is genuinely removed: the constants are fixed before the data, as at
  L4818–4826. The old theorem is re-derived with `one_le_gronwallFactor`.
- The `j = 0` and `N = ⊤` branches are genuine.

### J58 (A2)
- The type agrees with the frozen anchor's in both directions, up to instance paths that are
  definitionally equal.
- The constants pass through A1 in the order of R-045 D6 (`C` becomes `C·2^k`). The carrier is
  `Ioc 0 T` (D1), and the literal `1 + 𝓕^k` comes from `ennreal_one_add_pow_le` (D7).

### J59 (M3)
- The constants come before the data: `c₀ = 2‖act‖`, `c = 1/32`, and `C` depends only on `j` and
  `act`.
- The order-0 and `curvNorm = ⊤` branches are genuine, and `toReal` is applied only after `≠ ⊤`.
- The bracket theorem is definitionally the new one at `act = S.bracket`.

### J60 (B2)
- The hypotheses are the Lie and skew properties of `act`, the time order, the flow, classical
  solutions `p` and `q` on `[a, t]`, and a free parameter `0 < scl ≤ 1`. All are data or
  regularity; the later step B3 discharges them.
- Every order `k` is covered, the rate `2/scl` is genuine, and `C` depends only on `k`.
- The integrals are of functions continuous on `Icc`. No `toReal`, `tsum` or `rpow` arises.

### J55 (J1)
- The 45 definitions are token-identical to `Reviewed.lean` sections (a)–(f), without
  `enhancedDataDistance'`. All are `@[expose]`, and cross-module `rfl` checks pass. For
  `localYBlocks` and `localMap` they need `delta` plus rewriting, because of elaboration cost only.
- The carrier lemmas assume only `χ ∈ dyadicCutoffClass`, an admissible scale, completeness, and
  the joint integrability that is the guard of `nlBlockNorm`. Their conclusions are claimed on
  `Ioc 0 T` only. `VanishesEarly` uses the strict `t < c/N²`.

### J56 (P9)
- A-021 is applied at `(−1+ϱ₂, −2θ, 0, −λ, rOf ϰ)`, with both kernel branches.
- The exponent comparison `ϰ² ≥ ϰ³² + 2ϰ¹⁶ + 2ϰ¹²⁸ + 2ϰ²⁵⁶` on `(0, 1/2)` is proved.
- The constant is chosen before `T`.

## Notes

- **J55 visibility change.** On the auditor's recommendation, the orchestrator made the guard
  lemma `localBlockGuard_eq_on_Ioc_of_early` public with an `Internal` docstring. This changes
  only visibility and adds a docstring (landed sha256 `9de8ca46…3ceb4d`).
- **Duplication.**
  - J58's public word bridge duplicates a private lemma in the scalar provider.
  - J56's two private helpers duplicate P8's (about 37 lines).
  - J60 re-proves three private helpers of landed files (word scaling, word count, bilinear norm).
- **Owed.** Integrability of the actual `makeEnhancedData` entries is owed at the §8.5 consumer
  (scan S34-T, J5 G1).
- **M3 horizon.** M3 keeps the coarse horizon `curvNorm 0 T j`, as drafted. Step M5 narrows it.
