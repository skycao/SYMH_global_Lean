# Proof audits, wave 44 (#106): Jobs 7 and 11, and the Job 9 helper module

Three independent Claude Opus 5.5 audits, all read-only. No auditor wrote what it audited. The lead
also checked each job: targeted build, statement against the plan, `#print axioms` and plain
`lake env lean`. At landing the lead added the missing "Internal (#106)" docstrings to the two main
theorems.

## J172 (Job 11)

J172 (#106 Job 11; Stochastic/CutoffDerivativeWickRows.lean 1481, CutoffDerivativeWick.lean 1489, …Two 703, …Three 1494 lines): PASS WITH NOTES (Opus).
- `cutoffDerivativeWick_control` equals plan §11, with F3's trace hypothesis added; it fits Job 14. `_hQ` and `_hTrace` are unused, so the theorem holds for every bilinear Q.
- Third-chaos membership is proved, not assumed. It goes through the pairing identity, the orthonormal-basis trilinear expansion and `wickCubicLp_mem_thirdChaos`, with Fubini for the parameter integral. The 192 p^{3/2} bound comes from the landed `integral_mem_thirdChaos`.
- The analytic steps are genuine:
  - the six-pairing covariance;
  - the kernel L² bound, with decay 2^j / max of the three bands;
  - lag orthogonality;
  - the four-index expansion on one countable-intersection event, with copy integrability proved everywhere on it;
  - the cutoff supremum (plateau factor 5), the resonance decay and the geometric sum;
  - the two-cutoff limit, from the tail of a finite tsum.
- Hypotheses: data only. Helpers are distinctly named.
- Notes:
  - Job 14 needs a trivial `sub_sub`/funext rewrite to match `derivativeWickCubic`.
  - Four files instead of two.
  - An olean is older than its dependency; the gate rebuild covers that.
  - It imports CutoffQuadraticWickJets (Job 9).
- Hygiene is clean and the axioms are standard.

## J169, partial (Job 9 helper module)

J169 partial (#106 Job 9; Stochastic/CutoffQuadraticWickJets.lean, 1466 lines, internal helpers only; landed with Job 11, which imports it): PASS WITH NOTES (Opus, static).
- No junk values:
  - integrability is proved wherever integrals are split (tested and bilinear pairings, band forcing, terminal rows, Wick-lemma terms);
  - the tsums are in ℝ≥0∞;
  - every scale has a positivity hypothesis.
- Hypotheses are data or genuine analytic side conditions. The conditional helpers are generic internal lemmas with distinct names, and `hD`/`hzero` are discharged in the file. The UniformBound instances are non-vacuous.
- The a.s. events are countable intersections (ℕ, Fin, Fintype); uncountable quantifiers are pathwise inside one event.
- Hygiene is clean: module form, `@[expose]` on both definitions, 1466 lines, ≤100 characters per line, no Main or DRAFT_SORRY imports.
- Notes, all cosmetic:
  - the docstring of `cutoffQuadratic_threeKernel_scale_sq_le` overstates an elementary inequality;
  - `Ω` and `V` are shadowed in the WickIntegral section;
  - `hC` is redundant;
  - the order-10 band-words lemma partly overlaps the order-13 one;
  - `cutoffQuadraticLagGaussian_mass_le` is more general than its docstring says.

## J175 (Job 7)

J175 (#106 Job 7; Stochastic/CutoffPowerTwo.lean, 1121 lines): PASS WITH NOTES (Opus, static).
- `cutoffPowerTwo_control` equals plan §7 under the landed three-clause `Control`. It matches the frozen size term `(timeRegLrENorm T (−κ) r powerTwo)^{1/2}` at degree 2. The consumer is Job 15.
- It works with the actual frozen `powerTwo = g⊗g − σ•cov`. Through Job 6's `varianceDefect_eq_integral_linearSum`, σ•cov cancels exactly, so `powerTwo − defect = L⊗L − E[L⊗L]`. The defect is added back, bounded by Job 6's `cutoffVarianceDefect_control`, and converted to the negative time norm with its guard proved. Each centered pair equals `centeredPairLp` of the actual Wiener rows.
- Integrability is proved before every split, and every a.s. event is a countable intersection.
- The proof is genuine:
  - the second-chaos 24p bound with lag-support orthogonality;
  - the band gain ζ^{2max}, summed over pairs;
  - the five-cutoff plateau for the supremum;
  - the two-cutoff limit by dominated convergence on the counting measure;
  - T^{−2δ} ≤ T^{−λ₁}, which gives `rawScale`.
- Hypotheses are data only. The private helpers are discharged, and the UniformBound instances are non-vacuous.
- Hygiene is clean. The main theorem lacked a docstring; one was added at landing. The proof imports differ from the plan list, which is harmless.
