# Proof audits: §8.5 self-map rows, #103 S3 and S7

Each worker job below was audited once, read-only, by an independent Claude Opus 5.5 agent that
did not write it. None needed a proof fix.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J68 (#105 J5) | `localMap_selfMapY_data_le` (G1), `…_paracontrolled_le` (G2), `…_resonant_le` (G3) | `LocalTheory/LocalSelfMapY.lean` (885 lines, sha256 `7a3bfe0f…d541`) | PASS WITH NOTES |
| J69 (#105 J6) | `localMap_totalDerivativeRows_le` (G4), `localMap_stochasticLowRows_le` (G5), `localMap_nonresonantRows_le` (G6) | `LocalTheory/LocalSelfMapYTwo.lean` (462 lines, sha256 `78f80f3e…b87f`) | PASS WITH NOTES |
| J72 (#105 J7) | `localMap_selfMapY_power_le` (G8), `localMap_selfMapY_counterterm_le` (G9), `localPowerRow_eq_wickCubic`, `localPowerTensorMap` | `LocalTheory/LocalSelfMapPower.lean` (540 lines, sha256 `e9fc4ef0…c4f4`) | PASS WITH NOTES |
| J75 (#105 J8) | `localMapRemainderRowBound`, `localMap_selfMap_le_of_remainderRow` (T2 conditional on G7) | `LocalTheory/LocalSelfMap.lean` (322 lines, sha256 `681590e7…4657`) | PASS WITH NOTES |
| J70 (#103 S3) | `higgsFourDissipation`, `deterministicDecrease`, `largeHiggs_drops_and_deterministicDecrease_le_internal`, `…_uniform_internal` | `Deterministic/HiggsDecrease.lean` (378 lines, sha256 `bd4135d8…9919`) | PASS WITH NOTES |
| J71 (#103 S7) | `deterministicHiggs_retains_norm_drop_internal` | `Deterministic/HiggsNormRetention.lean` (621 lines, sha256 `1e46af0e…c076`) | PASS WITH NOTES |

## Checks common to all six

- **Statements.**
  - **§8.5 rows.** Each row theorem's premises are byte-identical to the reviewed T2 (scan S34-T
    `Reviewed.lean` L623–648). Probes checked by `rfl` that each bounded summand is the one in
    `localYBlocks`, with negative controls. The norm is `solNorm (yAct S) B T (1 + reg2Of ϰ)
    (-lambdaOf ϰ)`, at the y-indices of `localUnknownsDist`. Each bound is its printed term of
    `mainSelfMapBound`.
  - **#103.** The statements equal the packet's exact text (`FinalH.lean`, sha256 `acd304dc…bf28`)
    up to the names, and the definitions equal it by `rfl`. Each was checked by an exact-type
    `example`.
- **Axioms.** Only `propext`, `Classical.choice` and `Quot.sound`.
- **Build and form.** The forbidden-construct lint and the module check pass. No file uses
  `set_option` or declares an instance.
- **Imports.** No import closure contains a `DRAFT_SORRY` anchor or provider.
- **HARD RULE 2.** No premise goes beyond T2's or the packet's.

## Per job

- **J68.**
  - G1 derives the joint integrability that P9 requires, on the branch `ξ < ⊤`: finite norms give
    parabolic continuity, which gives integrability on a compact set. The resonant `tsum` reduces
    to a finite sum. The case `ξ = ⊤` gives a genuine `⊤`.
  - G2 applies B1–B4 with `W := localW`; the exponent check is `λ₁ ≥ λ + ϱ₁ − κ`.
  - G3 applies the J2 split, then P2.
- **J69.**
  - The routes go through the J2 identities and P3–P5. Each step `solBlockNorm ≤ modSolBlockNorm`
    is genuine.
  - In G4, the finite, zero and `⊤` cases are each handled genuinely; no `covD` of a
    non-differentiable function is faked.
- **J72.**
  - The Wick identity is a theorem proved from the definitions. Its contraction gives the
    counterterms `−σ casimirGG`, `−σ casimirGV`, `−2σ casimirVG` and `+(dim V + 2)σ φ`, matching
    L8155–8160 and L8186–8188.
  - G8 applies `nlPower_trilinear_le` and derives the support conditions. G9 applies P8 with the
    exact counterterm map.
- **J75.**
  - The statement is T2 verbatim plus the hypothesis `hG7`. It has a distinct name, and its
    docstring says it is conditional (HARD RULE 2).
  - `hG7` bounds exactly the G7 summand, checked by `rfl` with a negative control, by printed
    term 3. P6b makes it plausibly provable.
  - The assembly uses all ten rows. The constants are chosen before the data. The 12-summand split
    drops no summand.
  - The guard is removed only on `Ioc 0 T`, at admissible scales.
- **J70.**
  - `c(γ, p)` is chosen before `∀ᶠ C₀`.
  - The budget is Λ = (2π)², which is genuine because the torus has volume (2π)².
  - The integrability of clause 2 is genuine, and `toReal` is applied only to values proved finite.
- **J71.**
  - The quantifier order is genuine, and K is chosen before T and the data.
  - Every `N` value is the norm of a finite function. The `cross` integrand is continuous, and the
    proof uses its integrability.

## Notes

- **The §8.5 assembly.** It must regroup G2 (`add_assoc`, `abel`) and rewrite `sub_zero`. Several
  T2 premises go unused in individual rows.
- **#103 packet text.**
  - In J70, clause 1's threshold `1 ≤ N r 0` and the premise `IsHiggsDataSplit` are kept as
    printed, although the proof does not need them.
  - J70 and J71 contain small private duplicates of trace and drop passages.
