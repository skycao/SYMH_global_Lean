# Proof audits, wave 40 (#106 and #105): linear realizations, entry algebra, assembly glue

Each job had one independent Claude Opus 5.5 audit, read-only. No auditor wrote what it audited.
The lead also checked each job: a targeted build, the statement against the brief or plan,
`#print axioms`, and a plain `lake env lean` of a copy of each file.

The derivative-entry algebra (J165) found **no sign or factor discrepancy** between the six
frozen derivative entries of `makeEnhancedData` and TeX L11687–11695 and L12359–12405. Its
audit confirmed this by recomputing the diagonal contractions by hand.

## J162

J162 (Stochastic/CutoffEnhancementRealizations.lean, 1259 lines; #106 Job 1): PASS WITH NOTES (Opus).
- Main statement equals the plan text; exports the jet rows (a.e. equal to closed Wiener rows, right face covered), jointly measurable jet versions on the positive slab, the F4 integrability/measurability lemmas, the raw band identities and the full response identification.
- Hypotheses data only (κ bounds hold for ϰ ∈ (0,1)); proof genuine: countable intersections; Carathéodory joint measurability; endpoints via early support; limUnder only after Tendsto; jet rows via an L² dominated limit and a subsequence.
- Notes: the main theorem lacks an "Internal" docstring (added at landing); `_hκ` unused; underscore-named hypotheses that are used (style); jets only on Ioc 0 T.
- Hygiene clean; no Main modules in the closure; axioms standard (16 theorems).

## J165

J165 (Stochastic/CutoffDerivativeEntryAlgebra.lean, 987 lines; #106 Job 14a): PASS WITH NOTES (Opus).
- No sign or factor discrepancy and no frozen-definition finding: the six decomposition conjuncts state the frozen makeEnhancedData fields literally; recomputed diagonal contractions −4 casimirGG, −2 casimirVG, −2 casimirGV (skewness of ρ* and 𝐁, TeX L3312), the other three vanish; times −b/4 they give the frozen counterterms and TeX L12363–12373 (and L12398–12403); divConnMixed index swap and TensorProduct.comm slot swap match frozen L114–115.
- Premises: hθ (ϰ^16 ≤ 1/2) for finite resonance sums; hd from Job 1's LiftSmooth; hi an integrability (regularity) premise, needing kernel regularity from Admissible as well.
- Trace holds for any orthonormal basis (covers F3); equivariance genuine; Wick pairings correct; derivativeWickCubic is defined as the residual, so the decomposition is tautological at the pointwise level — the third-chaos identification is for Jobs 11–14.
- Hygiene clean; axioms standard (6 theorems).

## J164

J164 (LocalTheory/LocalAssemblyRemainders.lean 281, Stochastic/CutoffLinearLimit.lean 367, LocalTheory/LocalCutoffRecovery.lean 158 lines): PASS WITH NOTES (Opus).
- Statements equal the plan text. J3's premises have the shapes of localPropMain's conclusions; its quadratic support premise is discharged by J2 (rfl); its HasSum output gives J5's localRemY premises after a simpa step. J5 calls 3a and 3b directly and builds R itself (projIcc), proving 3b's three R premises. J4's outputs are exactly J6's premises; B, q, p, χ, ρ fixed before ∀ᵐ ω fits the provider via isSYMHLimitOn_of_canonicalFamily.
- Hypotheses: data, frozen predicates, or exactly the conclusions of landed theorems (J5's linear premises = ae_cutoffLinearSum_classical_internal; the quadratic identity is derived inside J5).
- Proofs genuine; J4's a.s. intersections countable (ℕ, a countable dense set); limUnder only after Tendsto. Hygiene clean; no Main imports; axioms standard.
- Notes: J3 uses the core tactic `as_aux_lemma` (accepted by the lint, used in tracked files); the provider needs a one-line simpa normalization J3 → J5 and the dyadic ε-convention lemma.

## J168

J168 (Stochastic/CutoffEnhancementClassical.lean 464, CutoffEnhancementSoftLimit.lean 45 lines; #106 Jobs 2–3): PASS WITH NOTES (Opus).
- Statements equal plan §2–3; LinearFacts and SoftLimit contain exactly what step 3b and the final event need (both IsClassicalSolOn equations, early support on Icc 0 ε², both IsNoiseApprox facts against the original projected paths, the quadratic identity, represented tests including time zero, closed 𝒞^{−κ} limits).
- Hypotheses data only; one event covers every m (countable intersections).
- Proofs genuine: reuse of the landed linear equations and quadratic identity, smoothness of the quadratic blocks proved (compact-source parameter integral), limUnder only after Tendsto; time zero via the frozen convention and the zero values of the limit.
- Notes: lands with Job 1 and CutoffLinearLimit (both in this wave); the consumer converts ε = (2^m)⁻¹ to 2^(−k) and transfers ξ, ζ to every IsNoiseApprox witness by uniqueness of limits; underscore names used (cosmetic); Control's per-cutoff measurability (added after the J160 audit) recorded in wave 39.
- Hygiene clean; no Main modules; axioms standard.

