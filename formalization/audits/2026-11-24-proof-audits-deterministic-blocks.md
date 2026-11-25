# Proof audits: §8.2 deterministic blocks, the four inputs (#105)

These four worker jobs carry the statements of scan S32-N, which an independent review found
READY with no text change. Each job was audited once, read-only, by an independent Claude Opus 5.5
agent that had not written it. All four are PASS WITH NOTES, and none needed a proof fix.

| Job | Lemma | File | Verdict |
|---|---|---|---|
| J35 | N-L1 `solNorm_cutoff_covHeatPropagation_le`, N-L1★ `exists_isCovHeatPropagation_roughDataWeight` | `LocalTheory/DeterministicLinearBlock.lean` (178 lines, sha256 `14480b60…941f`) | PASS WITH NOTES |
| J32 | N-L2 `solNorm_dyadicDuhamel_higgsForce_le` | `LocalTheory/DeterministicHiggsBlocks.lean` (362 lines, sha256 `cdc9d4c6…459a`) | PASS WITH NOTES |
| J33 | N-L3 `solNorm_dyadicDuhamel_connectionForce_le` | `LocalTheory/DeterministicConnectionBlocks.lean` (365 lines, sha256 `e374c03b…3310`) | PASS WITH NOTES |
| J34 | N-L4 `exists_deterministicSystemSol_norms_le_of_assumptions` | `LocalTheory/DeterministicWitness.lean` (148 lines, sha256 `a690e798…9d2063`) | PASS WITH NOTES |

## Checks common to all four

- **Statements.** Each statement is verbatim the S32-N draft, apart from the `Internal` docstring
  prefix.
- **Exact types.** An exact-type `example` elaborates in a fresh namespace.
- **Axioms.** Only `propext`, `Classical.choice` and `Quot.sound`.
- **Build and form.** The forbidden-construct lint and the module check pass. No file declares an
  instance. No import closure contains a draft anchor or provider. The only frozen anchors
  consumed are SEALED: A-019, A-020 one and two, and A-021 one.
- **HARD RULE 2.** The hypotheses are frozen data predicates, simple weakenings of them, or
  `IsDeterministicSystemSol`. None is an estimate.

## Per job

### J35 (N-L1, N-L1★)

- N-L1 holds for every class-2κ propagation v, with v universally bound.
- The rough witness v⁻ is extracted from the frozen `covHolderNorm` infimum, not taken from a
  junk value.
- The split `v − v⁻` uses `.sub` from #545. The smooth background it requires is discharged from
  `IsYMFlowOn`.
- A-020 one applies because `α + η ≤ −2/r` follows from `1/r < κ/2`.
- N-L1★ combines N1, U2 at σ = 2κ, `isCovHeatPropagation_mono_class` and `.add`.

### J32 (N-L2)

- The bound reproduces the source's three weights (T^{1/2}, T, T^{1−κ}). The proof uses the single
  weight ν = −1−κ, together with pointwise weights.
- The side conditions of A-019 and A-021 are genuine. The support comes from
  `dyadicDuhamel_eq_zero_of_le`, and κ ≤ 1/2 comes from the ϰ filter.
- The `nlBlockNorm` ⊤ guard is respected.
- The ⊤·0 case (N_S = ⊤, N_h = 0) holds genuinely: N_h = 0 forces H = 0, so the force vanishes.
- The hypothesis `η ≤ 0` is redundant.

### J33 (N-L3)

- The four weighted terms match L9459–9502.
- The case split at α = 1−2κ goes through `η' = min 0 (1−2κ−α)`, and the A-019 side conditions are
  genuine.
- A-021 is applied at (0, −1−2κ) through `yInl`.
- The hypothesis `0 ≤ α` is unused.

### J34 (N-L4)

- **Quantifiers.** C₀, γ₀ and ϰ come first, then T₀ and K, before T, the data and B.
- **N_S, N_h bounds.** These are correct coarsenings of the §5 proposition at σ = 2κ:
  - M_T ≤ Λ ≤ T^{−δ};
  - T^{1/2−2/r} ≤ T^{1/2−κ};
  - (1+𝓕_{T,1})² ≤ Λ, which unfolds the frozen `lossFactor` genuinely.

## Notes

- Several private helpers are duplicated: the `solBlockNorm`-to-`nlBlockNorm` step, the ess-sup
  bound, the `covHolderNorm` extraction and the curvature bound. A later cleanup could hoist public
  versions into `LocalTheory/SolutionNorms.lean` and `Global/AdmissibleRestartSmallness.lean`.
