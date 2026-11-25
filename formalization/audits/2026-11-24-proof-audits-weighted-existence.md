# Proof audits: F-78a §5 existence on a 2κ background, and §8 smallness (#105, #103)

Two worker jobs were each audited once by an independent Claude Opus 5.5 agent that did not write
them. The audits were read-only. Both verdicts are PASS WITH NOTES, and neither needed a proof fix.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J26 | `exists_deterministicSystemSol_with_estimates_of_weightedBackground` | `Deterministic/WeightedBackgroundExistence.lean` (1004 lines, sha256 `ecc369ec…19052`) | PASS WITH NOTES |
| J27 | `deterministicSmallness_le_of_assumptions`, `eventually_deterministicSmallness_le_of_assumptions` (scan S31-L, Job A) | `LocalTheory/NonlinearEstimates.lean` (90 appended lines, sha256 `245137e1…f0fa`) | PASS WITH NOTES |

## J26: `WeightedBackgroundExistence.lean`

- **Statement.** The statement is verbatim the briefed text, which is the sealed §5 statement with
  background weight σ ∈ [κ, 1/2); the bound `σ < 1/2` was kept as written. An exact-type `example`
  elaborates, including from a separate consumer that imports only this module. Two `example`s
  derive the sealed `exists_deterministicSystemSol_with_estimates` at σ = κ. Only the standard
  axioms appear.
- **Form.** The forbidden-construct lint and the module check pass. The file declares no instances.
  The import closure has 419 modules and contains no draft anchor or provider.
- **Quantifier order.** The C₀ filter does not depend on κ or σ, and the ϰ filter is only the
  parameter range. `c₁` and `K` are fixed after σ and before T, B and the data.
- **Meaning.**
  - The Higgs trace is genuinely class κ.
  - The estimates are κ-weighted.
  - The upgrade step (G4 at τ = σ) is not circular. It assumes the σ-norm of H, M, and the κ-norm
    of the rough propagation L, which G1 proves. From these it concludes the κ-norm of H.
  - The audit found no junk routes.
- **Notes.** About 600 lines are private copies of private helpers, from `SystemBootstrap.lean`,
  the §5 provider and `SystemEstimates.lean`. One hypothesis, `hKen`, is unused.

## J27: `NonlinearEstimates.lean`

- **Statement and diff.** Both statements are verbatim the S31-L draft, with `Internal`
  docstrings. Exact-type `example`s elaborate, and only the standard axioms appear. The diff only
  appends. It adds two sealed frozen imports and the plain import
  `Global/AdmissibleRestartSmallness`, which creates no cycle. Nothing in the import closure is a
  draft anchor, a provider or a §11 provider.
- **Fidelity.** A1 is the display L9206–9209, with `M_T(B,10) ≤ Λ_T` proved rather than assumed.
  Its hypotheses are Assumption B (L9188) and Assumption higgs-initial (L9197). A2 is L9211:
  - γ₀ is chosen before ϰ;
  - c₁ is arbitrary;
  - T₀ ∈ (0, 1/128] does not depend on C₀, B or the data.

  The statements contain no junk values, and A2 is not vacuous.
- **Notes.**
  - The private parameter lemma duplicates `Proofs/Section11/AdmissibleTimescale.lean`
    L39–83, which this module may not import.
  - A1's `hT` is unused; it is part of the fixed statement.
