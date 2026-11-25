# Proof audits: #101 kernel estimates wave 3, §8.5 rows and X rows, #103 S4

Each worker job below was audited once, read-only, by an independent Claude Opus 5.5 agent that
did not write it. None needed a proof fix.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J62 (#101 B3) | `exists_eventually_norm_curvatureKernelDifference_word_le_gaussian_of_le_one` | `Heat/CurvatureDifferenceAllOrders.lean` (347 lines, sha256 `781585e5…0277`) | PASS WITH NOTES |
| J64 (#101 B4) | `curved_kernel_difference_gaussian_posSource_internal` | `Heat/CurvedKernelDifferenceGaussianInternal.lean` (265 lines, sha256 `9b3daf70…47d4`) | PASS WITH NOTES |
| J61 (#101 M4) | `mixed_spatial_kernel_gaussian_scalar_posSource_internal` | `Heat/MixedSpatialKernelScalarInternal.lean` (227 lines, sha256 `093ef3c0…22fd`) | PASS |
| J65 (#101 M5) | `mixed_spatial_kernel_gaussian_curved_posSource_internal`, `mixed_spatial_kernel_gaussians_posSource_internal` | `Heat/MixedSpatialKernelGaussiansInternal.lean` (247 lines, sha256 `cbb9aa12…c8d`) | PASS WITH NOTES |
| J63 (#105 J2) | split lemma, five row identities, `totalDerivativeMap` and equivariance lemmas | `LocalTheory/LocalMapRows.lean` (329 lines, sha256 `2e71d265…9e77`) | PASS WITH NOTES |
| J66 (#105 J3) | `localMap_xRows_le` | `LocalTheory/LocalSelfMapX.lean` (316 lines, sha256 `13104165…189d`) | PASS WITH NOTES |
| J67 (#103 S4) | `largeHiggs_apriori_bounds_internal` | `Deterministic/LargeHiggsAprioriBounds.lean` (172 lines, sha256 `13a5e5e0…2b08`) | PASS WITH NOTES |

## Checks common to all seven

- **Statements.**
  - The #101 statements equal scan S34-S `DraftS.lean`.
  - B4 and M5 also equal their frozen anchors. Probes restated the frozen text and closed it with
    the internal theorem, in both directions, without importing the frozen file.
  - J67 equals the #103 packet text (`FinalH.lean` S4) up to the name.
  - The §8.5 statements were set by the brief: J66 copies T2's premises verbatim. Their fitness for
    the consumers was checked with scratch `example`s that apply the P-lemmas and assemble the
    bound.
- **Axioms.** Only `propext`, `Classical.choice` and `Quot.sound`.
- **Build and form.** The forbidden-construct lint and the module check pass. No file uses
  `set_option` or declares an instance.
- **Imports.** No import closure contains a `DRAFT_SORRY` anchor or provider.
- **HARD RULE 2.**
  - B3's extra premise `curvNorm s t k ≤ 1` is the source's case split (L4643–4645), and B4
    discharges it.
  - J63's G4 identity assumes C¹ slices, a genuine regularity premise.
  - Every other hypothesis is data.

## Per job

- **B3.**
  - The inputs to B2 are the actual kernel columns at the midpoint.
  - The case `M = 0` is a genuine limit along `𝓝[>] 0`.
  - `M ≠ ⊤` is established before any `toReal`.
  - `c = 1/16` is fixed first.
- **B4.**
  - Both cases are genuine: `M ≤ 1` through B3, and `M > 1`, including `⊤`, through a genuine split
    of the word over `q − p`.
  - `1 + M^k ≤ M(1 + M^(k−1))` holds in `ℝ≥0∞`, also at `k = 0`.
- **M4.** The proof goes through the midpoint `r = (s+t)/2` with M1 and kernel composition. M2 is
  applied at horizon r, and the constants are chosen before the data.
- **M5.**
  - Φ₁ comes from A2 on `[r, t]`, and Φ₂ from M3 at horizon r, through `mono_horizon` and the proved
    horizon equality.
  - The Gronwall split is genuine, and the constants follow the order of R-045 D6.
- **J63.**
  - Each identity's right-hand side is, by definition, the forcing of its P-lemma. G7 stays one
    summand (review F3).
  - Every swapped `tsum` has its summability proved.
- **J66.**
  - The guard is removed only on `Ioc 0 T` and at admissible scales.
  - The step to `nlBlockNorm` follows the definition, with `le_top` in the `⊤` case.
  - The T-power weakening uses `λ₁ ≥ 0`.
- **J67.**
  - Dropping `MemLp h₀ p` is honest: without it, `eLpNorm h₀ p = ⊤` and the bound is `≤ ⊤`.
  - The word-0 mixed norm is bounded through continuity.
  - The L² form uses genuine integrability.

## Notes

- **Duplicated private helpers.** Several remain: Gaussian-rate monotonicity, word smoothness, and
  an integral-of-supremum bound.
- **The §8.5 consumers.**
  - J8 must rewrite `sub_zero` to match `localUnknownsDist … LocalUnknowns.zero`.
  - G4 consumers must handle the case of an infinite norm.
  - G7 waits for the author's answer to AQ1.
- **Route.** B3 and B4 bound the higher orders through the scaled pair energy and a word split,
  instead of the source's weighted-energy route (L4628–4646). This is internal, as scan S34-S
  plans.
