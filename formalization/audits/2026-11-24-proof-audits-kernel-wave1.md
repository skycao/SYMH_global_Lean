# Proof audits: #101 kernel estimates, wave 1

Each of the three worker jobs below was audited once, read-only, by an independent Claude Opus 5.5
agent that did not write it. All three are PASS WITH NOTES, and none needed a proof fix. The
statements are from scan S34-S.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J51 (E1) | `exists_isCovHeatKernelCurv_and_unique_on_of_smooth_skewAction` | `Heat/KernelCurvGeneralExistence.lean` (109 lines, sha256 `7eeec1b1…863f`) | PASS WITH NOTES |
| J49 (B1) | `isCovHeatKernel_oneFormHeatKernel`, `eq_oneFormHeatKernel_of_isCovHeatKernel_oneFormAct` | `Heat/OneFormComponentKernel.lean` (108 lines, sha256 `64b003af…2456365`) | PASS WITH NOTES |
| J50 (M1) | `norm_mixedKernelRow_le_of_midpoint_factors` and three public helpers | `Heat/MixedKernelExactFactors.lean` (214 lines, sha256 `57a64333…2f47`) | PASS WITH NOTES |

## Checks common to all three

- **Statements.** Each statement is identical to the draft, except for unused section variables
  that were dropped. The exact-type `example`s elaborate.
- **Axioms.** Only `propext`, `Classical.choice` and `Quot.sound`.
- **Build and form.** The forbidden-construct lint and the module check pass. No file declares an
  instance.
- **Imports.** No import closure contains a draft anchor or provider, including the three #101
  drafts.

## Per job

### J51 (E1)

- The only hypotheses are skewness (L4024) and a smooth B (L4026).
- Existence produces a genuine `IsCovHeatKernelCurv S act T B q` for a general skew action:
  - it is built from the landed general divergence-form fundamental solution;
  - the derivative clause is re-proved through `covLapCurv_eq_sum_torusPartial_add`, with genuine
    regularity.
- Uniqueness uses `eqOn_isClassicalSolOn_covLapCurv`, which holds for a general `act`.

### J49 (B1)

- The componentwise lift satisfies every clause of `IsFundamentalSolOn` genuinely: the time
  derivative as `HasDerivAt`, the operator identity with real smoothness, and integrability before
  the integral swap.
- The identification uses the uniqueness half of the landed general-act existence theorem, together
  with `oneFormAct_skew`.

### J50 (M1)

- The midpoint composition is applied at r = (s+t)/2.
- The integral bound is the unconditional enorm bound, and the Gaussian convolution goes through
  `integral_gaussian_mul_gaussian_half_le`.
- Every `rpow` base is positive.
- The constant is chosen before all data.
- The conditional one-sided bounds are hypotheses only of this distinctly named internal helper.

## Notes

- J51 is the third copy of a private helper for closed slabs.
- One J49 docstring cites L4335 where L4355 is likely meant.
- In J50 the length hypotheses of the fixed statement are unused.
