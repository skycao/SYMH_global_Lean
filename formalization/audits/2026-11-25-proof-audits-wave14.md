# Proof audits: #102 curved same-gauge comparison; S6 reduced to its short clause

An independent Claude Opus 5.5 agent audited each worker job once, read-only. No auditor wrote
the job it audited.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J97 (#102 Job 6, curved clause) | `eventually_exists_roughCurvedSameGaugeComparison` | `YMFlow/RoughBackgroundSameGaugeComparison.lean` (738 lines, sha256 `50863249…5a3e`) | PASS WITH NOTES |
| J100 (#103 S6) | `restartShortComparison`, `covHolderNorm_add_deterministicConnection_le_of_short`, `exists_deterministicSystemSol_of_restartPremises` | `Deterministic/RestartComparisonAssembly.lean` (194 lines, sha256 `b57223c0…e317`) | PASS WITH NOTES |

## J97

- **Statement.** The conclusion is the draft third clause exactly; the worker's `pull` is
  definitionally the draft's.
  - The quantifiers are stronger than the draft's: one `C₀` serves every κ.
  - `C'` does not depend on the data.
  - A probe composes the theorem with `admissible_timescale_general_internal_thm` to recover the
    draft shape. It needs a 15-line monotonicity of the witness in its constant.
- **Horizon.** The witness is restricted honestly and is used only for J91's qualitative Duhamel
  identity. The quantitative `U` bound comes from the horizon-`T` witness, and the loss is lifted
  to horizon `T`.
- **Truth.**
  - The seed for every `α` comes from the κ-weighted bound.
  - Absorption works with `R ≤ 1/2`, which gives `C' = 2D`.
  - The `⊤` branch is handled first, with every factor nonzero. The case `N v = 0` is genuine.

## J100

- **S6 statement.** It is byte-identical to the packet text after whitespace normalisation, and
  the pasted `example` elaborates.
- **The predicate.** It is S6 without the long conjunct; this holds by `rfl`. The audit also
  proved that S6 implies the predicate, so the reduction is lossless.
- **Derivation.**
  - The filters are combined correctly.
  - `K = max K (K₁K) > 0`.
  - `T ≤ T₀ ≤ 1`.
  - It uses `…_without_additional_loss`.
  - It uses no `toReal`.
- **Existence lemma.** Its premises are exactly S6's. It applies A-026, then R2, then
  `deterministicSystem_estimate_rhs_lt_top`.

## Checks common to both

Both use standard axioms only, and both pass the forbidden-construct lint and the module check.
No import closure contains a `DRAFT_SORRY` anchor or provider.

## Notes

- J97 covers the Ad case only. The general orthogonal representation printed at L6357 is an open
  #102 author question.
- The final assembly, #102 Job 9, needs the witness-monotonicity lemma.
- S6's remaining short clause must keep its constant uniform in `T`, even though R3's `K` grows.
  The smallness `T^{−δ}T^{(1−κ)/2}K ≤ c` keeps the comparison factor bounded.
