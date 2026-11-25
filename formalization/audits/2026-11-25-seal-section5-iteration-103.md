# #103 §5.3 seal (A-035) and wave 38: proof and seal audits

Each job had an independent Claude Opus 5.5 audit, read-only. No auditor wrote what it audited.
The lead also checked each job: a targeted build, the statement against the brief, `#print
axioms`, and a plain `lake env lean` of a copy of each file.

## J158: the shared provider and the two anchor proofs (seal audit, PASS WITH NOTES)

The job adds `Deterministic/IterationStep.lean` (260 lines) and proves the two providers
`Proofs/Section5/DeterministicIteration{Energy,CurvatureDerivative}.lean`.

**Statements.** Each provider's statement, from `theorem` to `:=`, is byte-identical to its frozen
anchor. A scratch file imported the providers but not the frozen theorem modules. It stated each
frozen statement verbatim inside the anchors' context, closed it by the provider, and elaborated.

**Quarantine.** Only the anchors import the providers, and only the providers import
`IterationStep`. Neither closure contains its anchor, any `DRAFT_SORRY` path, or any
`Frozen/Main`/`Proofs/Main` module.

**Proof.**
- **Witness.** It is chosen once by the sealed `roughBackground_heat_comparison`, with the adjoint
  representation and K = T^{−2a}. The smallness premise follows from the printed budget by
  monotonicity in the order and the parameter cutoff. `IsYMFlowOn (Icc 0 T)` follows from
  `IsSmoothYMFlowFrom`.
- **F1 and F2.** The comparison's own witness pair is returned, and the background trace comes
  from Job 1b on the same witness.
- **P₀ and P.** They come from the inverse gauge action and the sealed propagation ∃!.
- **Same path.** Jobs 6 and 7 run on the one path of Job 2.
- **Constants.** T₀, K and Krough are chosen after ϰ, as frozen. `c` is Job 6's.
- No added premises and no junk values. Standard axioms only.

**Notes.**
- N1 (landing): mid1 and mid5 are already on `main` (wave 37).
- N2 (fixed by the lead): "This module will prove" in the provider docstrings is now "proves".

## J154

J154 (Deterministic/IterationEnergy.lean, 574 lines, Proofs.iterationEnergyBounds_of_path_internal): PASS WITH NOTES (Opus).
- Conclusion folds exactly into the frozen deterministicIterationEnergyBounds (scratch restatement proved by the theorem; Iff.rfl).
- Quantifiers: ∃ c (S3's coefficient) first; filters C₀ γ₀ γ₁ a ϰ; ∀ Krough K₂; ∃ T₀ K; the provider can supply Krough from the sealed comparison and K₂ from Job 2; c is reused by the provider (the derivative predicate does not use c).
- Premises: data, A-033 witness predicates, Job 2's conclusion verbatim (K→K₂).
- Proof: constants in the right order (ε after mid1/S7); energy identity; S3 turns the assembled drops into −½D; both crude bounds (strengthened, and the printed one from 0 ≤ D); finiteness proved before toReal; no junk values.
- Defect fixed by the lead: two `norm_nonneg _` relied on the lakefile option; replaced by `norm_nonneg S.bracket.toContinuousBilinearMap`; a plain `lake env lean` of a copy now succeeds.
- Axioms standard.

## J155

J155 (Deterministic/IterationCurvatureDerivative.lean, 519 lines, Proofs.iterationCurvatureDerivativeBound_of_path_internal): PASS WITH NOTES (Opus).
- Conclusion equals the frozen predicate body of deterministicIterationCurvatureDerivativeBound at A := B + C (scratch Iff.rfl against a verbatim copy).
- K uniform (from KB, the landed curvature-sum constant and K₂); premises are Job 1b's data/witness premises and Job 2's whole conclusion (scripted comparison True).
- Route bypasses mid1/mid4: curvature expansion + A-033 order-zero comparison give ‖F_{B+C}‖₂ ≤ ‖F_Bs‖₂ + q t^{-1}; the smooth part from sqrt_time_mul_curvatureGradient_energy_le; finiteness genuinely proved; no junk values. The √drop term is added as a nonnegative slack (unused on this route).
- Hygiene clean; axioms standard.

## J156

J156 (Stochastic/CutoffLinearEquations.lean, 920 lines, Proofs.ae_cutoffLinearSum_classical_internal): PASS WITH NOTES (Opus).
- Conclusion feeds 3b's two IsClassicalSolOn and early-vanishing premises and the quadratic identity's hL premise verbatim (scratch examples); IsNoiseApprox matches the frozen main theorem's form (same kernels and noise components; ε = (2^m)⁻¹ = 2^(−m) by zpow rewriting).
- Hypotheses data only: IsInitialClassFlow with 0 < κ < 1 (3b's predicate), frozen kernel predicates, cutoff classes, 0 < T ≤ 1/128; `0 < κ` unused.
- Proof: landed dyadic reconstruction; below-N_lo scales vanish; curved hBound from the uniform curvature-kernel envelope (κ < 1 gives a finite Gaussian factor); heat equation at positive cutoffs a.s. by linearity, through the cutoff limit by uniform jet convergence, extended by continuity from a countable dense set; ξ, ζ are genuine limits; every a.s. intersection countable.
- Hygiene clean; no DRAFT_SORRY in the closure; axioms standard.

