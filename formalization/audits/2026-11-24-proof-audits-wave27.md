# Proof audits: wave 27 internal steps for #103 (§5)

Three worker jobs, each with one independent Claude Opus 5.5 audit by an agent that did not write it (read-only). All verdicts PASS WITH NOTES; no proof fix needed. Statements drafted by scan S25-E; each audit also reviewed the statement.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| W27-E1 | `deterministicBackground_losses_lt_top`, `exists_roughLinearHiggsContinuityNorm_le`, `exists_regularLinearHiggsContinuityNorm_le`, `deterministicHiggsContinuityNorm_le_regular_add_rough`, `continuousOn_scaled_deterministicContinuityNorm`, `eventually_exists_deterministicSystem_energy_le_of_small` | `Deterministic/SystemEstimates.lean` | PASS WITH NOTES |
| W27-E2 | `exists_largeHiggs_bounds_of_lp_trace`, `exists_largeHiggs_normDrops_of_lp_trace` | `Deterministic/LargeHiggsTraceEstimates.lean` | PASS WITH NOTES |
| W27-E3 | `higgsRemainder_isClassical_with_weakZeroTrace`, `exists_higgsCurrent_replace_large_le` (CONDITIONAL internal lemma) | `Deterministic/HiggsRemainderEstimates.lean` | PASS WITH NOTES |

## Audit W27-E1: six §5 estimates appended to Deterministic/SystemEstimates.lean (#103)

Auditor: independent Claude Opus 5.5 subagent (read-only). 2026-11-24.

**Verdict: PASS WITH NOTES.** (1) Additions only relative to the audited 703-line snapshot; all six statements identical to DraftE; no set_option. (2) Statement review: deterministicBackground_losses_lt_top gives finite curvNorm and gronwallPertLoss at every order (redundant hκ); the rough and regular linear-norm comparisons follow L6837–6839 and L6898–6901; the triangle inequality L6841–6844; continuity of the scaled running norm with toReal only after finiteness (redundant hT); the energy lift has the exact shape of approved estimate (3), with E and K uniform in κ and T; the doubled D07 constant is correct (two ordered words). No junk values; non-vacuous. (3) All private helpers proved; integrability exponents correct for κ < 1/2. (4) Closure 315 modules; uncommitted deps RestartEstimates, SystemInitialTrace, SystemNormTransfer. (5) 1348 lines (152 lines headroom), ≤100 codepoints. (6) Compiles clean; exact-type examples; axioms [propext, Classical.choice, Quot.sound]. Notes: the bootstrap (200–315 lines) needs a new file; continuousOn_scaled_deterministicContinuityNorm was placed in SystemEstimates instead of SystemNormTransfer.

## Audit W27-E2: large-Higgs bounds and norm drops in Deterministic/LargeHiggsTraceEstimates.lean (#103)

Auditor: independent Claude Opus 5.5 subagent (read-only). 2026-11-24.

**Verdict: PASS WITH NOTES.** (1) Both statements identical to DraftE; module form; no set_option. (2) Statement review: normDrops generalizes L6763–6774 (budget T‖h₀‖ₚ² ≤ Λ replaces ‖h₀‖ᵣ ≥ 1, valid by the TeX two-case argument; r ≥ 4 for the L⁴ clause); the L⁴ clause is e:shiggedet_decrease_L4 with interval integrability; bounds cover p ∈ [1, ∞], t^{1/r}|h| ≤ K‖h₀‖ᵣ, dissipation ≤ ‖h₀‖₂²/2; the witness hypothesis is honest; no junk values; non-vacuous. (3) Proof sound (Lʳ→Lᵖ trace with the volume factor, heat subsolution comparison, Jensen and Fubini, HiggsEvolution drop lemmas). (4) Closure 311 modules; uncommitted: the file and RestartEstimates (only a HEAD lemma used). (5) 609 lines, ≤100 codepoints. (6) Compiles clean; exact-type examples; axioms [propext, Classical.choice, Quot.sound]. Notes: Torus2 has volume 4π², so the TeX step ‖h₀‖ᵣ^{−2} ≤ ‖h₀‖ₚ^{−2} carries a factor (4π²)^{1/p−1/r} (absorbed by Λ; record in FINDINGS); docstring cites the proof lines but not the statement lines L6763–6774.

## Audit W27-E3: remainder equation and current replacement in Deterministic/HiggsRemainderEstimates.lean (#103)

Auditor: independent Claude Opus 5.5 subagent (read-only). 2026-11-24.

**Verdict: PASS WITH NOTES.** (1) Both statements identical to DraftE; module form; no set_option. (2) Statement review: higgsRemainder_isClassical_with_weakZeroTrace is exactly L7054–7057 with structural hypotheses only (w(0) = 0 read as a weak zero trace). exists_higgsCurrent_replace_large_le matches K′ of L7115–7135; its √T·M ≤ 1 and P-bound hypotheses are a predecessor's conclusions (Prop estimate (2)) — allowed only as an internal lemma and to be recorded CONDITIONAL, never as the source result; both are dischargeable from the Prop plus smallness. The local Function.update h 0 h₀ is confined to a private helper and not a junk exploit. No junk values (finiteness before every toReal; integrability before integral manipulations). Non-vacuous. (3) Proof sound (twelve private helpers; exists_deterministicHiggsCurrent_sub_timeNorms_le). (4) Closure 286 modules, only the file uncommitted; no DRAFT_SORRY anchor/provider. (5) 881 lines, ≤99 codepoints. (6) Compiles clean; exact-type examples; axioms [propext, Classical.choice, Quot.sound]. Notes: IsHiggsDataSplit dropped in the second theorem (harmless generalization); the a = 0 weight t^0 needs Real.rpow_zero to match higgsCurrentForceNorm.
