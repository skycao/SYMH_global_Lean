# Proof audits, wave 39 (#106 and #105): enhancement interface, third chaos, assembly glue

Each job had one independent Claude Opus 5.5 audit, read-only. No auditor wrote what it audited.
The lead also checked each job: a targeted build, the statement against the brief or plan,
`#print axioms`, and a plain `lake env lean` of a copy of each file.

The #106 plan (17 jobs) came from a research scan and had an independent review: READY WITH
FIXES. F1 is an exponent mismatch between Jobs 10a, 5 and 13, applied when those jobs are briefed.
The other fixes (F2–F7) are applied in the briefs too. F7, the existence of the heat kernels for
the canonical background, is settled by the sealed ∃! anchors, as the #105 assembly plan shows.

## J160

J160 (Stochastic/CutoffEnhancementDefs.lean 221 lines, CutoffEnhancedDataTailAbstract.lean 233 lines): PASS WITH NOTES (Opus).
- Defs: exact implementation of the plan's common interface (diff modulo docstrings/@[expose]); Inputs.Admissible = source data only (projections give every data premise of localPropMain); UniformBound quantifier order correct (constants before Ω, background, kernels, ρ); Inputs.D ϰ ω m is definitionally the D m of the sealed localPropMain with w := I.W ω (rfl); Moment encodes finiteness.
- Finding 1 (fixed by the lead before any consumer): Control lacked per-cutoff a.e. measurability, needed for Job 15's AEMeasurable of the assembled size; added `(∀ m, AEMeasurable (fun ω => N (X ω m)) P)` as the middle conjunct.
- Junk values: varianceDefect, paraMeanDefect, contraction12/13/23 are Bochner integrals; Jobs 1, 6, 10a, 11–13 must export integrability (plan review F4). The ∑' in derivativeTriple has finite support.
- Tail lemma: correct and genuine (root moments, Minkowski, integer-k Markov, c = min(e^{-2}, b^{-2}) chosen before Ω; Cauchy by summable majorant + Tonelli); matches Job 15's target.
- Hygiene clean; axioms standard (6 theorems).

## J161

J161 (Stochastic/CylindricalThirdChaosBounds.lean, 829 lines): PASS WITH NOTES (Opus).
- Definitions genuine: wickCubicLp is the toLp of the actual Wick cubic of three cylindrical integrals (ae_wickCubicLp); thirdChaos is the closure of the span of diagonal cubics, non-trivial (⟨H3 f, H3 g⟩ = 6⟨f,g⟩³), off-diagonal membership by polarization.
- Proof genuine: averaging identity, two-copy Gaussian rotation (measure-preserving isometry), landed first-chaos √(p+2) and second-chaos 24p bounds, constant 2√2·√(p+2)·24p ≤ 192 p^{3/2}; closure via a.e. subsequence and Fatou.
- Statements: data hypotheses only; no moment assumption in disguise; no junk values (MemLp p in the conclusion).
- Notes: integral_thirdChaos_moment_bound needs Measurable X (consumers pass to a measurable representative); p < 2 by monotonicity; style: two erw.
- Hygiene clean; axioms standard (7 declarations).

## J163

J163 (LocalTheory/LocalAssemblyDetBlockFinite.lean 78, LocalCutoffAnsatzSupport.lean 111, LocalAssemblyNegHolder.lean 145 lines): PASS WITH NOTES (Opus).
- Statements equal the plan text. J1 matches 3a's detBlockSize premise with the same Sd, hd; prefix intersects with localPropMain's. J2's linear facts match 3a's VanishesEarly premises; quadratic facts feed J3 (projections reduce by rfl); capped sum identifies 3a's L with cutoffLinearSum. J6 has the shape isSYMHLimitOn_of_canonicalFamily needs.
- Hypotheses data only; the all-rough split in J1 holds for every H₀. Proofs genuine (uniqueness transfer; kernel zero for N²t < 1/16; IccExtend only inside the proof). Hygiene clean; no Main modules in the closures; axioms standard.
- Notes: localPropMain has no VanishesEarly premise (the support facts feed 3a and J3); J6 gives convergence on Icc 0 T, the provider restricts to Ioc 0 T; add "Internal (…)" docstrings at landing (done by the lead).

