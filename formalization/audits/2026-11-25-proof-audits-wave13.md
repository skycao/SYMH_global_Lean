# Proof audits: G7 for the blockwise map; T2–T7 without G7 hypotheses; #102 curved difference and Hölder adjoint action

An independent Claude Opus 5.5 agent audited each worker job below once, read-only. No auditor
wrote the job it audited.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J94 (#105, G7) | the three `localMapRemainderRow*_holds` theorems | `LocalTheory/LocalRemainderRows.lean` (872 lines, sha256 `2528e814…41ea`) | PASS WITH NOTES |
| J98 (#105) | five `…_blockwise` corollaries | `LocalTheory/LocalMainBlockwise.lean` (271 lines, sha256 `ef576f54…fa53`) | PASS WITH NOTES |
| J91 (#102 Job 5) | 3 definitions, 5 theorems | `YMFlow/RoughBackgroundCurvedDifference.lean` (1198 lines, sha256 `b682da4a…60d6`) | PASS WITH NOTES |
| J96 (#102) | 4 lemmas | `YMFlow/RoughBackgroundAdjointActionHolder.lean` (366 lines, sha256 `5145a532…a292`) | PASS WITH NOTES |

## J94

- **Statements.** They are exactly the landed predicates, and the defining files are unchanged.
- **Self-map row.**
  - P6b is applied once per component.
  - The tsum split is justified by P6b's guard of finite norms and absolute summability, so the
    left side is the genuine sum.
  - It is the estimate at L9830–9842.
- **Contraction row.**
  - It uses the two-term expansion with P6a. No symmetry of `Q` is needed.
  - It uses A-019 (SEALED) for the shifted remainder norm.
- **Data-difference row.** It uses whole-entry differences. The explicit difference packet is
  definitionally equal to `enhancedDataDistance` (R-046 (4)).
- **Edge cases.** These are honest:
  - At zero distance, the outputs agree on `(0, T]`.
  - An infinite factor makes the right side genuinely `⊤`.
- **Constants.** They are chosen before the data.
- **Probe.** T2, T4, T5, T6 and T7 with G7 discharged elaborate, with standard axioms.

## J98

Each corollary's elaborated type is `Expr`-equal to the landed theorem's type with the G7
binders removed. Binder information and universes also match. The source text agrees byte for
byte after whitespace normalisation. Both directions elaborate.

The corollaries add no hypotheses, have fresh names, and contain no `sorryAx`. The module
docstring names AQ1 and says the results are not the source result. The per-declaration
docstrings do not repeat that sentence, which is a cosmetic point.

## J91

- **Forcing.** A hand derivation matches the forcing (TeX L6688–6692). Mutants that flip the sign
  of the `−2(∇·U)` term or drop the factor 2 of the curvature term fail to compile.
- **Direction.** `w₀ = Ad(g₀)v₀` (L6357).
- **Hölder `g₀`.** The zero trace covers a Hölder `g₀`. It uses smooth approximants `g(σⱼ)` and
  the Hölder multiplier estimate, with no smoothness assumed.
- **Duhamel formula.** Integrability of the raw forcing is proved from the bound `s^{−1/2−κ}`,
  with `κ < 1/2`.
- **Fit for Job 6.** Probes instantiate the curved Lᵖ divergence and terminal bounds with the flux
  and the lower-order terms. The forcing split holds by `rfl`.

## J96

- **Hypotheses.** They are those of the smooth versions, with `IsSmoothGauge` replaced by
  `IsHolderGauge S (1 − κ)`.
- **Transport.** For Hölder approximating gauges the proof is genuine:
  - a candidate limit with uniform-in-`j` Hölder bounds;
  - the landed multiplier-approximation lemma;
  - identification by uniqueness.
- **Smooth versions.** The three landed smooth statements follow with their exact binders.

## Checks common to all four

- **Axioms.** Standard axioms only.
- **Lint and module checks.** The forbidden-construct lint and the module check pass.
- **Private instances.** Named private local instances do not occur in public types.
- **Imports.** No closure contains a `DRAFT_SORRY` anchor or provider.

## Notes

- **AQ1 is open.** If the author chooses the function form, J94 and J98 need rework.
- **For Job 6.** J91's propagations are on the witness horizon `T`, while the draft clause uses a
  prefix `t₀`. The explicit `U` bound (L6667) is private in J91.
- **Unused hypotheses.** Several hypotheses of the G7 predicates are unused, and J96 keeps a
  redundant `hk`. Both are harmless.
