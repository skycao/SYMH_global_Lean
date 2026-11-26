# Proof audits, wave 41 (#106): Jobs 4 and 5

Each job had one independent Claude Opus 5.5 audit, read-only. No auditor wrote what it audited.
The lead also checked each job: a targeted build, the statement against the plan, `#print axioms`,
and a plain `lake env lean` of a copy of each file.

## J167

J167 (Stochastic/CutoffLinearJetMoments.lean 1451, CutoffLinearModSolNorm.lean 726, CutoffLinearModSolNormTwo.lean 942 lines; #106 Job 4): PASS WITH NOTES (Opus).
- cutoffLinearModSolNorm_control equals plan §4 (exact-type example) and the frozen linear component of enhancedDataSize (modSolNorm, exponent −κ, degree 1); α = −κ ∈ (−1,0) uses only the primitive branch (F-001).
- Hypotheses: only χ ∈ dyadicCutoffClass; internal conditional helpers named distinctly. No background bound beyond Admissible: the covariant-word kernel bound goes through mixedRowLoss ≤ A·lossFactor ≤ A·T^{-δ}; constants uniform over T, ρ, m, j, Ω.
- Proof genuine: Gaussian row moments, lag-overlap interval moments, box chaining for the spatial supremum (p ≥ 8/κ for the N^{-κ/2} gain), IsParabolicC10On guard proved a.s., temporal endpoints, per-band plateau with a summable majorant (genuine moment of the sup over m), a.s. Cauchy from E Z < ∞, measurability via lower semicontinuity and a countable dense set.
- Notes: a third file and ~3100 lines (plan 750–1200); imports differ from the plan (all tracked).
- Hygiene clean; axioms standard.

## J170

J170 (Stochastic/CutoffLinearMultiplier.lean, 1471 lines; #106 Job 5): PASS WITH NOTES (Opus).
- cutoffLinearMultiplier_bounds equals the plan text (diff -w empty); exponents −θ and −3κ/2 (Jobs 13 and 8); multiplier in L^{8/κ}_t L^∞_x (F1); rate b = κ/4.
- Hypotheses: measurability and finiteness only; the varying theorem's reference multiplier is data (one redundant finiteness premise).
- Proof genuine: lag-orthogonal covariance rows and Hölder in time; common full-measure spatial set via a genuine a.e.-equal modification; negative temporal norm via the tracked WickTimeHolder (countable dyadic supremum); band summation by cap, plateau and geometric tail; varying case by the triangle identity. The frozen timeRegLrENorm defaults to ⊤, so the bounds are genuine.
- Note: method differs from TeX L11986–12007 (row orthogonality instead of L¹/L∞ kernels), with a uniform rate κ/4, sufficient for the consumers.
- Hygiene clean; axioms standard.

