# Proof audits: #103 S6 restart inputs; #102 adjoint one-form covariance

Each worker job below was audited once, read-only, by an independent Claude Opus 5.5 agent that
did not write it.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J90 (#103 S6) | R1–R3 (four public theorems) | `Deterministic/RestartComparisonInputs.lean` (594 lines, sha256 `f366ec2e…3700`) | PASS WITH NOTES |
| J88 (#102 Job 2) | `IsRoughAdjointOneFormAction` and 14 lemmas | `YMFlow/RoughBackgroundAdjointCovariance.lean` (699 lines, sha256 `4186f4de…9429`) | PASS WITH NOTES |

## J90

- **R1.** Its conclusion is the landed
  `eventually_exists_covariantHeatJetOrderTwoNormCurv_le_of_continuous_datum`, with `∀ᶠ C₀` moved
  before `∀ κ`.
  - The filter sets are chosen before κ is introduced.
  - Probes: a single `C₀` serves κ = 1/4 and κ = 1/100. R1 implies the landed lemma.
- **R2.**
  - **Premises.** S6's premises under S6's binders, plus `∀ c₁ ∈ Ioc 0 1`, where A-026's
    `∃ c₁` goes.
  - **Conclusion.** Exactly the hypothesis shape of the frozen A-026.
  - **Check.** The auditor re-derived the seven parameter inequalities by hand.
- **R3.**
  - **Bounds.** The amplitude matches L7210, and the exponent β matches L7216.
  - **Pointwise.** The bound comes from the landed ess-sup ≥ pointwise comparison of the
    continuity norm.
  - **Shifted flow.** It stays inside the supplied slab.
- **Combination probe.** A theorem with S6's binders and premises combines A-026, R2 and R3 and
  compiles, with standard axioms.
- **Junk values.** Every `⊤` is the smoothness index. Every rpow base is positive. The `t = 0`
  slice is never used.

## J88

- **Definition.**
  - `IsRoughAdjointOneFormAction` is the scan draft exactly (checked by an `rfl` probe).
  - It follows the frozen `IsGaugeActionHiggs` pattern, with the componentwise Ad action.
  - It is not vacuous, and W is unique within its class.
- **Statements.** Genuine data and regularity only. A consumer probe closes the pulled-back curved
  equation under the construction's gauge ODE.
- **Covariance.**
  - The temporal derivative `Ad(g⁻¹)ẇ − [Z, Ad(g⁻¹)w]` agrees in sign with the landed V-valued
    lemmas and the gauge ODE.
  - Curvature is transported by Ad through `curvature_matrixGaugeActionConn`.
- **Smooth initial action.** Existence, uniqueness, the transport lemma and inversion are all
  genuine.
- **Private instances.** The file has two named private local topology instances. They do not
  occur in any public type.

## Checks common to both

- **Axioms.** Standard, in the clean verification checkout.
- **Lint and modules.** The forbidden-construct lint and the module check pass.
- **Imports.** No closure contains a `DRAFT_SORRY` anchor or provider.

## Notes

- **R3.** It does not export the shifted Grönwall bound. The S6 assembly gets it in one line from
  `gronwallPertLoss_restart_le`.
- **R2.** It keeps an unused `IsHiggsDataSplit` premise, to match S6.
- **J88, smooth `g₀` only.** The trace results cover a smooth `g₀`. A Hölder `g₀`, as in the draft
  `RoughSameGaugeHeatBounds`, would need an extension.
- **J88, `hC`.** It is redundant in `hasDerivAt_adjointOneForm_gaugeInv_covLapCurv`.
