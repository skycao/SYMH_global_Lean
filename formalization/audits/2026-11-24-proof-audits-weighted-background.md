# Proof audits: F-78a, §5 estimates on a 2κ background (#105, #103)

Two worker jobs were audited, each once, by an independent Claude Opus 5.5 agent that did not
write it. Both audits were read-only. Both verdicts are PASS WITH NOTES, and neither audit needed a
proof fix. The plan is R-043 option (a): keep Assumption B, and extend §5 internally to backgrounds
with curvature weight 2κ. A feasibility check found that §5 uses the background curvature bounds
only qualitatively.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J24 | `isDeterministicBackground_roughDataWeight_of_lossFactor_lt_top`, `deterministicContinuityNorm_mono_weight`, `exists_regularLinearHiggs_with_covHeatPropagation_of_weight` | `Deterministic/WeightedBackground.lean` (310 lines, sha256 `233a33e5…f43c`) | PASS WITH NOTES |
| J25 | `exists_deterministicLinearHiggsNorm_rough_le_of_weight`, `exists_deterministicLinearHiggsNorm_regular_le_of_weight`, `exists_regularHiggsContinuityNorm_le_of_weight` | `Deterministic/WeightedBackgroundEstimates.lean` (752 lines, sha256 `72b8f3be…22d0`) | PASS WITH NOTES |

## Checks common to both audits

- **Statements.** Each statement matches the briefed text. For the J25 statements, the expected
  text was built from the landed statement plus the briefed edits. Exact-type `example`s outside the
  file's sections elaborate. Only the axioms `propext`, `Classical.choice` and `Quot.sound` appear.
- **Build and form.** The forbidden-construct lint and the module check pass. Neither file declares
  an instance. The import closures contain no draft anchor or provider.
- **Internal status.** Every public declaration has an `Internal` docstring, and every helper is
  `private`.

## J24: `WeightedBackground.lean`

- **N1.** `roughDataWeightOf ϰ = 2 * kappaOf ϰ` holds by `rfl`. The weighted divergence bound
  splits into the components of ∇*F, which are the frozen M₁ summands in two dimensions. The
  𝒞^{−κ} trace of the flow is lowered to 𝒞^{−2κ}.
- **N2.** The direction is right for `T ≤ 1`. The proof works almost everywhere on `Ioc 0 T`, so
  `0 ^ a` never occurs. The non-measurable case is ⊤ on both sides.
- **U2.** The class-κ propagation is genuine:
  - the classical solution comes from the class-σ evolution;
  - the 𝒞^{−κ} trace comes from the flat heat trace and the rough-propagation rate
    `t^{1−3σ/2} + t^{1/2−σ}`, whose exponents are positive because `σ < 1/2`;
  - the supremum bound comes from domination.

  An `example` specializes U2 to the landed `exists_regularLinearHiggs_with_covHeatPropagation` at
  `σ = κ`.
- **Notes.**
  - N1's conclusion carries the trace class 2κ, which the frozen predicate forces.
  - U2's `hT` is redundant.
  - Four private lemmas of landed files are reproved.

## J25: `WeightedBackgroundEstimates.lean`

- **Specialization.** Each theorem reduces to its landed counterpart: at `σ = κ`, and at `τ = κ`
  for G4, where the exponents agree by `ring`.
- **Uniformity.** The constants of G1 and G2 come before κ, σ, T and B. The constant K of G4 does
  not depend on σ.
- **Junk values.** `toReal` is applied only after finiteness is proved, and `rpow` only at
  positive bases.
- **Exponents.** The G4 exponents `(1+κ−τ)/2` and `1 − 3τ/2 + κ/2` both exceed 1/4 on the
  range `κ ≤ τ ≤ σ < 1/2`. They agree with scaling.
- **Notes.**
  - G4 keeps the unused finiteness hypothesis on `N(L)` of the landed theorem.
  - About 400 lines reprove private helpers of `RestartEstimates.lean` and `SystemEstimates.lean`.
    A later cleanup could generalize the landed theorems in place.
