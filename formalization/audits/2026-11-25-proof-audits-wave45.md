# Proof audits, wave 45 (#106): Jobs 8 and 12, and the weighted quadratic mean

Three independent Claude Opus 5.5 audits, read-only; no auditor wrote what it audited. The lead
also checked each job (targeted build, statement against the plan, `#print axioms`, plain
`lake env lean`). At landing the lead added the missing "Internal (#106)" docstrings to the main
theorems of Jobs 8 and 12. In `cutoffQuadraticWeightedMean_bound` the lead renamed the unused
equivariance hypothesis `_hQ` and removed the linter `set_option`.

## J176 (Job 8)

J176 (#106 Job 8; Stochastic/CutoffPowerThree.lean 1490, CutoffPowerThreeTwo.lean 782 lines): PASS WITH NOTES (Opus, static).
- `cutoffPowerThree_control` equals plan §8 and matches the frozen powerThree size term (timeRegLrENorm at −3κ/2, root 1/3), which is the form Job 15 consumes.
- Decomposition:
  - `cutoffPowerThree_eq_polynomial` closes by `rfl` against the frozen body, with literal σ = sigmaSq ρ ε.
  - The Wick-plus-defect split is pure algebra plus the landed `varianceDefect_eq_integral_linearSum`.
- Third chaos:
  - `integral_mem_thirdChaos` is applied with integrability from continuity.
  - Band coordinates equal `wickCubicLp` a.e., and MemLp is proved before every pairing.
  - The countable a.s. events come from the joint realization.
- Variance-defect term:
  - It telescopes the deterministic adjacent defects and applies Job 5 to each fixed difference.
  - The weights are min(2A, Bζ^j), and the split at ⌈−log T/d⌉ costs (1+|log T|).
  - Exponents: δ = ϰ^256 ≤ ϰ²/4, so 3δ + λ₁/2 ≤ 3λ₁/2. The log is absorbed by T^{−λ₁/2}.
  - The a.s. tail comes from fixed-j Cauchy plus a summable supremum.
- Hypotheses are data only. Bridge-style hypotheses appear only on private helpers, which are discharged. The UniformBound witnesses are honest.
- Notes:
  - The main theorem had no docstring; one was added at landing.
  - The local NormedSpace/ContinuousSMul instances on A⊗B should be defeq to the global path; confirm with an `example` when Job 15 builds.
  - The imports differ from the plan list (harmless).
- Hygiene is clean.

## J173 (Job 12)

J173 (#106 Job 12; Stochastic/CutoffDerivativeCrossContractionRows.lean, CutoffDerivativeFirstContractions{,Two,Three,Four,Five,Six}.lean, plus the Job 9 file CutoffQuadraticMean.lean; 939/684/571/1335/1487/1463/634/446 lines): PASS WITH NOTES (Opus, static).
- `cutoffDerivativeContractions12and13_control` equals plan §12 with F3. Its hypotheses are data only, and all three `Control` clauses are proved.
- The contractions are genuine:
  - copy integrability is proved: for every ω for (12), and on one a.s. event built from joint versions for (13);
  - the (12) Duhamel/Fubini realization and the (13) Duhamel-first finite tuple expansion with its outer Wiener identification are proved;
  - only countable intersections are used;
  - the negative-exponent time norm is ⊤ on non-measurable input, so the bounds are not vacuous.
- The analytics match TeX L12100–12133:
  - tuple interval moments;
  - Wiener band and tuple plateaus;
  - the low-band gain with the T^θ factor and the resonant sum;
  - the bandwise Cauchy limit;
  - the weighted mean, via `cutoffQuadraticWeightedMean_bound` and the sealed weighted covariant Schauder estimates;
  - the summable weights for (13).
- In CutoffQuadraticMean, the forcing mean is a genuine Bochner expectation and the trace-zero split is basis-independent.
- The UniformBound instances are non-vacuous.
- Notes: the main theorem had no docstring (added at landing). Plan §14 should name `…FirstContractionsSix` as the import.
- Hygiene is clean.

## J173e (weighted mean)

J173e (#106 Jobs 9/12 shared; Stochastic/CutoffQuadraticWeightedMean.lean, 1499 lines): PASS WITH NOTES (Opus, static).
- `cutoffQuadraticWeightedMean_bound` matches TeX L11248–11256 (Lemma covd-philinear-times-philinear-resonance, used at L12108–12111): weight t^κ, Λ³ T^{−(1−2κ)/2}|log t|, and weighted L^q_t L^∞_x convergence. The objects are genuine: `cutoffQuadraticForcingMean` is an actual expectation, and the raw trace Σ Q(q e_i, ∇q e_i) is regulator-free.
- The proof is genuine:
  - trace cancellation by isometric ray transport (equivariance unused);
  - parametrix errors from the landed comparisons with the admissibility budget;
  - the diagonal handled by min(X, short-lag gain), with τ^{−1} integrated honestly;
  - integrability proved before every split;
  - G measurable as an a.e. limit over ℕ;
  - L^q convergence by dominated convergence with majorant V|log t|.
- Hypotheses are data only, and the UniformBound instances are non-vacuous.
- Note: `set_option linter.unusedVariables false in` on the main theorem, because `hQ` is unused. Fix at landing: rename it `_hQ` and drop the set_option.
- Its untracked imports must land with it: CutoffDerivativeFirstContractions{,Two,Three,Four}, CutoffDerivativeCrossContractionRows, CutoffQuadraticMean.
