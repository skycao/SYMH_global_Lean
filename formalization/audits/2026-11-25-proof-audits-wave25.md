# Proof audits: #102, the curved clause and the #102 proposition for every representation

Each worker job below was audited once, read-only, by an independent Claude Opus 5.5 agent that
did not write it. These are Jobs 6–9 of the scoping plan J116.

| Job | Main declaration | File | Verdict |
|---|---|---|---|
| J122 (plan Job 6) | `roughCurvedDifferenceGeneral_zeroTrace`, `…_eq_duhamel` | `YMFlow/RoughBackgroundCurvedDuhamelGeneral.lean` (462 lines, sha256 `90c1409f…44e1`) | PASS WITH NOTES |
| J123 (plan Job 7) | `sameGauge_curvedDuhamelLp_general_of_duhamel` and two others | `YMFlow/RoughBackgroundCurvedRowsGeneral.lean` (350 lines, `f2b9ac3e…295d`) | PASS WITH NOTES |
| J124 (plan Job 8) | `eventually_exists_roughRepresentationCurvedSameGaugeComparison` | `YMFlow/RoughBackgroundRepresentationCurvedComparison.lean` (485 lines, `37e757a3…3f34`) | PASS WITH NOTES |
| J125 (plan Job 9) | `RoughSameGaugeHeatBoundsRepresentation`, `roughBackground_heat_comparison_representation_thm` | `YMFlow/RoughBackgroundHeatComparisonRepresentation.lean` (154 lines, `ff3b2917…5ad4`) | PASS WITH NOTES |

## J122

- **Statements.** These are the landed `Ad` statements with the intended substitutions:
  - the witness stays at `S`;
  - the propagations are at `withRepresentation`;
  - the pullback is at `componentSetting`;
  - the action relation is `IsGaugeActionHiggs (componentSetting R)`.
- **Hölder `g₀`.** It enters through J117's witness lemma; no smoothness is assumed.
- **Raw forcing.** The bound `O(t^{−1/2−κ})` and the forcing's integrability are proved before
  Duhamel is applied.
- **Derivative.** It is obtained from the fundamental theorem of calculus, not from `deriv`.

## J123

- **Statements.** They are the landed `Ad` helpers with the action and fiber changed. The two
  norms are bounded by their maximum.
- **Duhamel hypothesis.** A probe discharges it with J122's conclusion and J120's regularity.
- **Row integrability.** It is proved before the integral is split.

## J124

- **Statement.** It is the plan's target verbatim (`rfl`), and it is the faithful curved clause:
  - `W²`-valued fields;
  - the generator `covLapCurv` acting by `dρ_W`;
  - the componentwise initial relation;
  - the factor `M_T(B_s,1) t₀^{(1−κ)/2} K`.
- **`Ad` specialization.** The auditor built the orthogonal `Ad` representation, and the theorem
  gave the exact landed `Ad` type. The action predicates agree by `Iff.rfl`.
- **Proof honesty.**
  - The restricted witness is used for Duhamel and the original witness for the perturbation.
  - The `⊤` case is handled first.
  - The seed uses the isometry, and absorption has `R ≤ 1/2`.
  - The constants are chosen before the data.

## J125

- **Definition.** It is equal, in both directions, to the conclusions of the two representation
  clauses.
- **Theorem.** It is the landed internal #102 statement plus the representation conjunct. The
  representation is fixed before `κ` and `C₀`, which is consistent with the source.
- **Proof.** It calls the producer once and uses one witness for all five clauses, with the
  minimum threshold and the maximum constant. A recovery probe at `W := V` succeeds.

## Common checks

- Axioms: standard axioms only.
- Lint and module checks pass.
- No closure contains a `DRAFT_SORRY` anchor or provider.

## Notes

- **One representation per witness.** J125 pairs the shared witness with one extra
  representation. Several representations under one gauge would need the same assembly once more.
- **Unused bounds.** In J122 the two `κ` bounds are unused, which is harmless.
- **`Ad` package in scratch.** The orthogonal `Ad` package from the J124 audit lives in scratch.
  A worker is landing it now.
