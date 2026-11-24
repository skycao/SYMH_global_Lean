# Proof audits: wave 26 internal steps for #103 (§5) and #105 (§8 X-structure)

Nine worker jobs, each with one independent Claude Opus 5.5 audit by an agent that did not write it (read-only; probes or snapshots only). All verdicts are PASS or PASS WITH NOTES; no proof fix was needed. The statements were drafted by scans (S25-A, S25-B, a reviewed consumer probe) or, for W26-B7, by the worker, and each audit also reviewed the statement.

| Job | Declaration(s) | File | Verdict |
|---|---|---|---|
| W26-A1 | `xStructure_sector_sums` (+ near-scale absorption) | `LocalTheory/ParacontrolledMap.lean` | PASS WITH NOTES |
| W26-A3 | `xStructure_comparable_pieces`, `xStructure_noncomparable_comparator` | `LocalTheory/ParacontrolledStructure.lean` | PASS WITH NOTES |
| W26-B1 | `deterministicContinuityNorm_compare_pointwise_jets` | `Deterministic/SystemNormTransfer.lean` | PASS WITH NOTES |
| W26-B2 | `eventually_exists_deterministicConnectionContinuityNorm_le` | `Deterministic/SystemEstimates.lean` | PASS WITH NOTES |
| W26-B3 | `exists_deterministicForcedHiggs_uniformDecay_of_weakZero` | `Deterministic/SystemInitialTrace.lean` | PASS WITH NOTES |
| W26-B4 | `exists_scalar_zeroTrace_terminal_words_le` | `Deterministic/RestartEstimates.lean` | PASS WITH NOTES |
| W26-B5 | `exists_regularHiggsContinuityNorm_le` | `Deterministic/SystemEstimates.lean` | PASS WITH NOTES |
| W26-B6 | six horizon-restriction lemmas | `Deterministic/SystemRestriction.lean` | PASS WITH NOTES |
| W26-B7 | `exists_deterministicHiggs_contNegHolderOn_of_linearTraces` | `Deterministic/SystemInitialTrace.lean` | PASS WITH NOTES |

Lead changes after the audits: the stray `set_option linter.style.header false in` that W26-B4 added was removed; `xStructure_near_exponent_absorption` was made public (docstring "Internal (L10338–10371)"), as both #105 audits asked.

## Audit W26-A1: xStructure_sector_sums in LocalTheory/ParacontrolledMap.lean (#105)

Auditor: independent Claude Opus 5.5 subagent (read-only). 2026-11-24.

**Verdict: PASS WITH NOTES.** (1) +440/−0, identical to the snapshot diff; statement identical to DraftA L428–447. (2) Statement review: sectors and majorants match TeX L10389–10425 (r1 = T^τ K^{−1−2θ} N^{−κ}, r2 per-summand Schauder bound L10404–10406, r3 r0-type; weakening T^{(1−a)/2} to T^τ valid since a ≤ λ₁, T ≤ 1); quantifiers ∀ᶠ ϰ, ∃ C, ∀ T j suit the consumer; no junk values (ofReal of positive products, positive rpow bases, ℝ≥0∞ tsum only). (3) Proof sound, incl. private helpers and xStructure_near_exponent_absorption (w = 2κ = roughDataWeightOf). (4) Closure 216 modules, no DRAFT_SORRY anchor/provider, no uncommitted files. (5) Lints OK, 864 lines, ≤100 codepoints. (6) Compiles clean; in-file and cross-module exact-type probes; axioms [propext, Classical.choice, Quot.sound]. Note: xStructure_near_exponent_absorption is private and unused (dead code); make it a public internal lemma when ParacontrolledStructure.lean consumes it.

## Audit W26-A3: xStructure_comparable_pieces and xStructure_noncomparable_comparator in LocalTheory/ParacontrolledStructure.lean (#105)

Auditor: independent Claude Opus 5.5 subagent (read-only). 2026-11-24.

**Verdict: PASS WITH NOTES.** (1) Both theorems and weightedPointwiseENorm byte-identical to DraftA; module form; only frozen modules of SEALED anchors imported. (2) Statement review: the comparable pieces are exactly the q4/p4/p5 split (L10338–10345), with bounds matching the TeX (slightly sharper T exponents), prefactors equal to the left sides of xStructure_near_exponent_absorption (roughDataWeightOf ϰ = 2κ by rfl); the comparator bound is the r0/r3 summand and equals the third branch of xStructure_sector_sums; unused hypotheses are source or consumer-held conditions — keep them; weightedPointwiseENorm has no junk branch; no junk-value exploitation. (3) Proof sound: genuine zero-norm vanishing (eq_zero_on_Ioc_of_solBlockNorm_eq_zero, dyadicDuhamel_congr_Ioo); q4 via duhamel_approximation_no_F, p4 via the sealed bilinear commutator, p5 via the sealed covD commutator; comparator via trichotomy e3 with L = id. (4) Closure 326 modules, no DRAFT_SORRY anchor/provider; ParacontrolledMap (uncommitted) reached only through a sealed provider's plain import, no declaration from its new part used. (5) Lints OK, 488 lines, ≤98 codepoints. (6) Compiles clean; exact-type examples; axioms [propext, Classical.choice, Quot.sound]. Notes: make xStructure_near_exponent_absorption non-private before the assembly; land with ParacontrolledMap's changes; one docstring says 'after sealing' (already sealed).

## Audit W26-B1: deterministicContinuityNorm_compare_pointwise_jets (#103)

Auditor: independent Claude Opus 5.5 subagent (read-only). 2026-11-24.

**Verdict: PASS WITH NOTES.** (1) Statement identical to DraftB; module form; only new file. (2) Statement review: true (lower bound: pointwise ≤ essential sup = pointwise sup for continuous slices; upper bound: ≤ (#words) · sup of pointwise sum = 2^j P ≤ 4P); endpoint t = T correct; hypotheses match what IsYMFlowOn and IsClassicalSolOn supply; usable by B2. (3) Private mixedTopNorm_eq_iSup_enorm sound (IsOpenPosMeasure on Torus2, Measure.eqOn_of_ae_eq with Ioc ⊆ closure interior). (4) Closure 288 modules, no DRAFT_SORRY anchor/provider, no uncommitted #105 files. (5) Lints OK, 178 lines, ≤93 codepoints. (6) Compiles clean; exact-type example; axioms [propext, Classical.choice, Quot.sound]. Notes: a is implicit and needs (a := κ) when used forward; a = 0 needs add_zero to match b^(k/2).

## Audit W26-B2: eventually_exists_deterministicConnectionContinuityNorm_le in Deterministic/SystemEstimates.lean (#103)

Auditor: independent Claude Opus 5.5 subagent (read-only). 2026-11-24.

**Verdict: PASS WITH NOTES.** (1) Statement identical to DraftB; no set_option; only this file. (2) Statement review: matches lemma:Sdet-perturbative-estimates (L6849–6874) term by term (M_T(B,2), T^{1/2}M², T M³, T^{1/2−κ}P²(1+T^{1/2}M)); K depends only on S, C₀, κ; IsYMFlowOn weaker than the source background (stronger theorem); junk values handled by explicit case splits; usable at L6925, L6936–6955. (3) Private force smoothness and jet extraction sound; main proof via #491 zero-trace terminal words and terminal forces, reassembled with B1. (4) Closure 294 modules; only uncommitted dependency SystemNormTransfer (B1). (5) Lints OK, 207 lines, ≤97 codepoints. (6) Compiles clean; exact-type example; axioms [propext, Classical.choice, Quot.sound]. Notes: (a) gronwallPertLoss < ⊤ hypothesis redundant (harmless); (b) a restriction lemma for IsDeterministicSystemSol to shorter horizons is still needed downstream.

## Audit W26-B3: exists_deterministicForcedHiggs_uniformDecay_of_weakZero in Deterministic/SystemInitialTrace.lean (#103)

Auditor: independent Claude Opus 5.5 subagent (read-only). 2026-11-24.

**Verdict: PASS WITH NOTES.** (1) Statement identical to DraftB; no set_option. (2) Statement review: true (divergence form of Δ_B from exists_weighted_covLapDivergenceCoefficients; Duhamel restarted at r; homogeneous term → 0 by testing the weak trace against the heat kernel row; Volterra terms give exponent min(1/2−κ, 1−β) > 0); non-vacuous; no junk values; fits B5 (β = (1+κ)/2). (3) Proof sound (flatHeatEvolution_duhamel, flatHeatEvolution_torusPartial_eq, continuousOn_norm_roughHeatVolterraIntegral, tendsto_flatHeat_restart_of_weakZero). (4) Closure 272 modules, no uncommitted dependency, no DRAFT_SORRY anchor/provider. (5) Lints OK, 588 lines, ≤100 characters. (6) Compiles clean; exact-type example; axioms [propext, Classical.choice, Quot.sound]. Notes: no prior statement review (this audit judged it true and useful); route uses flatHeatEvolution_torusPartial_eq instead of integral_torusPartial_smul_eq_neg; module not yet imported by a consumer.

## Audit W26-B4: exists_scalar_zeroTrace_terminal_words_le in Deterministic/RestartEstimates.lean (#103)

Auditor: independent Claude Opus 5.5 subagent (read-only). 2026-11-24.

**Verdict: PASS WITH NOTES.** (1) +197/−0; statement identical to DraftB L108. Note: the worker added 'set_option linter.style.header false in' before the module docstring (not forbidden; outside the brief) — removed by the lead, restoring the pre-existing header-lint warning that every project file has. (2) Statement review: K taken from the landed closed-slab estimate D03 before T, B, u, G (uniform); m = 2 matches L6904–6908, m = 1 matches L7059–7063 (Lean form at least as strong); hypotheses consistent (u = G = 0), curvNorm < ⊤ is a regularity condition; no junk values; fits B5 (L6880) through B3. (3) Proof: homogeneous restart from u(a), forced part by D03 with monotonicity, homogeneous part by the scalar Gaussian word bound with lag in [b/2, 1], triangle inequality, limit a ↓ 0 with K unchanged: sound. (4) Closure 308 modules, no DRAFT_SORRY anchor/provider, no uncommitted files. (5) Lints and guard OK; 1421 lines (79 lines headroom). (6) Compiles clean; exact-type example; axioms [propext, Classical.choice, Quot.sound].

## Audit W26-B5: exists_regularHiggsContinuityNorm_le in Deterministic/SystemEstimates.lean (#103)

Auditor: independent Claude Opus 5.5 subagent (read-only). 2026-11-24.

**Verdict: PASS WITH NOTES.** (1) B5 statement identical to DraftB L126–147; B2 statement identical; B2's original 207-line file reconstructed from the worker log (blob 61650ebb…) differs from the current file only by added imports and the new RegularHiggs section; no set_option. (2) Statement review: terms match L6880 exactly ((1+‖F_B‖_{T,1})², T^{κ/2−1/r}‖h₀‖_{L^r}, P T^{1/2} M (1+T^{1/2}M), T^{1−κ}P³); K before T, depends on S, κ, r; route B3 (β = (1+κ)/2), B4 (m = 2), terminal forces; usable at L6926–6928, L6956–6965, L6734 with the restriction lemmas. (3) Proof and 11 private helpers sound. (4) Closure 315 modules; uncommitted deps B1, B3, B4 as expected; no DRAFT_SORRY anchor/provider. (5) Lints OK, 703 lines, ≤99 codepoints. (6) Compiles clean; exact-type examples for B2 and B5; axioms [propext, Classical.choice, Quot.sound]. Notes: A the hypothesis deterministicContinuityNorm … L < ⊤ is unused (optional drop); B P < ⊤ is formally removable, M < ⊤ is not; C the consumer still needs an L^r → 𝒞^{−κ} embedding for H₀ − Hrough₀ to build Lreg.

## Audit W26-B6: horizon-restriction lemmas in Deterministic/SystemRestriction.lean (#103)

Auditor: independent Claude Opus 5.5 subagent (read-only). 2026-11-24.

**Verdict: PASS WITH NOTES.** (1) All six statements alpha-equivalent to the ConsumerProbe statements (same binder order and infos; the omit … in device leaves the signature unchanged); renames as briefed; Internal docstrings; no set_option. (2) Statement review: background restricts via isYMFlowFrom_mono_horizon and sup monotonicity; the solution predicate via ContDiffOn.mono, interior_mono and nhdsWithin monotonicity; continuity norm monotone in the restricted measure and congruent under agreement on Ioc 0 t; smallness monotone (needs 0 < 1/2 − 1/r, κ < 1, both necessary and true for small ϰ); right-side finiteness handles the zero-data ⊤·0 case explicitly. (3) Proofs sound; no private declarations. (4) Closure 364 modules, all committed; no DRAFT_SORRY anchor/provider. (5) 149 lines, ≤96 codepoints, no forbidden tokens. (6) Compiles clean; axioms [propext, Classical.choice, Quot.sound]. Notes: consumers must discharge the exponent side conditions; file untracked until landing.

## Audit W26-B7: exists_deterministicHiggs_contNegHolderOn_of_linearTraces in Deterministic/SystemInitialTrace.lean (#103)

Auditor: independent Claude Opus 5.5 subagent (read-only). 2026-11-24.

**Verdict: PASS WITH NOTES.** (1) B3's 588-line file reconstructed from the worker log (blob e33aa730…) differs from the current file only by two committed imports and the new 84-line theorem; B3's statement equals DraftB; no set_option. (2) Statement review (worker-stated): the conclusion is the same text as the Higgs-trace conjunct of the approved §5 existence theorem, and a probe shows the provider can close it directly (Hreg₀ := H₀ − Hrough₀, hReg₀ := hSplit.2.1); hypotheses honest (data, frozen propagation witnesses, the remainder's uniform zero trace from B3); Hrough₀ + Hreg₀ = H₀ identified soundly even for junk integrals. (3) Proof via the committed exists_isContNegHolderOn_of_tendsto_norm_sub (Gauge/TraceTransfer.lean): sound. (4) Closure 273 modules, only the file itself uncommitted. (5) 672 lines, ≤99 codepoints, no forbidden tokens. (6) Compiles clean; axioms [propext, Classical.choice, Quot.sound]. Notes: (a) a covariant reroute of L7162–7177, not the TeX proof itself; (b) useful once the regular linear witness and B3 applied to the actual remainder are supplied; (c) some split and weak-trace hypotheses unused (harmless).
