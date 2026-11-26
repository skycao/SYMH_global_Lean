# Proof audits, wave 46 (#106): Jobs 9 and 10b, and the conditional assemblies of Jobs 14 and 15

Four independent Claude Opus 5.5 audits, read-only. No auditor wrote what it audited. The lead
also checked each job: targeted build, statement against the plan, `#print axioms` and plain
`lake env lean`. At landing the lead added the missing "Internal (#106)" docstrings to the main
theorems of Jobs 9 and 10b, and made the Job 14 conditional docstring name its hypothesis.

## J169 (Job 9)

J169 (#106 Job 9; Stochastic/CutoffQuadraticSolNorm.lean 909, …Two 1323, …Three 1482, CutoffQuadraticFieldsAssembly.lean 1082 lines): PASS WITH NOTES (Opus, static).
- Statement and consumers:
  - `cutoffQuadraticSolNorms_control` is plan §9 verbatim. It matches the frozen size term (solNorm at 1−2κ, root ½) and the distance, and is exactly Job 15's `hQuadratic`.
  - `RemainingWeightedMean` is token-identical to the weighted-mean conclusion, discharged for all six derivative Q.
- Proof on the actual frozen fields:
  - the forcings and Duhamel kernels reproduce the frozen ones;
  - full Duhamel = Σ centered bands + Duhamel of the mean, via Fubini with integrability before every split;
  - countable a.s. events;
  - the mean is propagated through the sealed weighted Schauder estimates.
- Analytics are genuine:
  - centered outer jets at the paper's scaling (no trace of the refuted target);
  - box chaining with loss N^κ;
  - commutation through order 13 with the C10 guard;
  - the exact frozen solBlockNorm;
  - plateau and summable tails;
  - exponents 3δ, 4δ ≤ λ₁.
- Hypotheses: data only; the conditional helpers are discharged, and the UniformBound instances are non-vacuous.
- Notes: the main theorem had no docstring (added at landing); a leftover `loss` parameter is only used at 0. Hygiene is clean.

## J177 (Job 10b)

J177 (#106 Job 10b; Stochastic/CutoffParacontrolledTensor.lean 761, …Two 1165, …Three 731 lines): PASS WITH NOTES (Opus, static).
- `cutoffParacontrolled_control` equals plan §10b and fits the frozen size term (timeRegLrENorm at −θ under a ½ root), the frozen distance, and the Job 15 abstract helpers.
- Decomposition:
  - `centered := paracontrolled − paraMeanDefect`, with the mean bounded by the landed 10a.
  - The frozen tensor is rewritten via `paraCutoffTensor_eq_finset`, with the actual kernel, the m+1 cap and the (σ+cRho)/4 term cancelling exactly.
  - Off-diagonal residuals are kept in the mean.
  - Integrability is proved before every split.
  - All four blocks are identified with `centeredPairLp` of the actual rows on one event.
  - The representatives are genuine (Function.extend along a measurable embedding).
- Analytics are genuine:
  - interval bound with the T^{−3δ} loss;
  - interpolation, Hölder transfer with q = p + r + 8/θ, linear in p;
  - resonant weight 2^{−θ(j+k+r)/8};
  - five-cutoff plateau;
  - a.s. limit by dominated convergence;
  - 3δ ≤ λ₁.
- Hypotheses are data only. The conditional `_of_centered` helper is discharged, and the UniformBound instances are non-vacuous.
- Notes:
  - Job 15 must import …Three.
  - Four unused public helpers and one duplicated parameter lemma (cosmetic).
  - The main theorem had no docstring; one is added at landing.
- Hygiene is clean.

## J178 (Job 14, conditional)

J178 (#106 Job 14; Stochastic/CutoffDerivativeEntries.lean, 758 lines; internal conditional `cutoffDerivativeEntries_control_of_contraction23`): PASS WITH NOTES (Opus, static).
- `h23` is word for word the Job 13 conclusion, quantified over equivariant trace-zero Q, with no strengthening. The conclusion matches plan §14 token for token.
- The six frozen entries are expanded through 14a's exact decomposition. The counterterms cancel exactly and were checked against frozen makeEnhancedData L87–115. The divConnMixed swap holds, the cross-sector counterterms vanish, and each entryQ is shown equivariant and trace-zero.
- How the Controls combine:
  - triangle inequality in the frozen norm, and projection by continuous linear maps through the guard;
  - degree lift 1 → 3, valid for p ≥ 2;
  - constants uniform over finitely many cases;
  - measurability via a sound joint-version argument, since per-piece clauses do not suffice;
  - a.s. limit over finitely many events.
- Hypotheses are data, plus the single allowed conditional on a distinctly named internal helper.
- Hygiene is clean.
- Notes:
  - CutoffQuadraticMean is also in the closure, and lands with Job 12.
  - Two imports may be unused.

## J179 (Job 15, conditional)

J179 (#106 Job 15; Stochastic/CutoffEnhancedDataTail.lean, 255 lines; internal conditional `cutoffEnhancedData_size_tail_and_cauchy_of_components`): PASS WITH NOTES (Opus, static).
- `hQuadratic` and `hDerivative` are verbatim the Job 9 and Job 14 conclusions, and the conclusion is verbatim plan §15. Nothing is strengthened.
- The eight frozen size terms (roots 1, ½, ½, ½, ⅓, ½, ½, ⅓) are covered term by term with the same norms and exponents. The derivative and paracontrolled norms are summed inside their roots, the distance is matched by a structural defeq, and the limit is the exact atTop limit on ℕ×ℕ. Job 8's tensor instance is the globally synthesized one.
- Analysis:
  - root moment bound;
  - genuine integer-root Markov / Gaussian tail;
  - eventual sets intersected over the six packages, with a min horizon;
  - constants chosen before Ω and I, so uniform in the mollifier;
  - U AEMeasurable from the per-cutoff clause.
- HARD RULE 2: only the two allowed conditionals, on a distinctly named internal helper. Hygiene is clean.
