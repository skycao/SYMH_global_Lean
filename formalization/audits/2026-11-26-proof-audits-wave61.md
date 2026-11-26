# Proof audits, wave 61: #100 C3 at a random stopped state, C6 core, C3 candidate check

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited.

## J230 — C3 lifetime at a random stopped state

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- Files (lines): `Global/OrdinaryLifetimeAt.lean` (1454), `Global/OrdinaryLifetimeAtTwo.lean` (1405), `Global/OrdinaryLifetimeAtThree.lean` (1498).
- Statement: `universalLifetimeAtSmallCap_internal` equals the research contract line for line, plus `@[expose]`.
  - `LifetimeAtConclusion` is genuine: measurable cap, stopping time σ + τ, a.s. positivity and certification, and the conditional `condLExp` tail. The degenerate `condLExp` case is excluded, since `hσ.measurableSpace ≤ mΩ` and P is finite.
  - It is a conditional (strong-Markov) strengthening of `le:tau_tail_bound`.
- The "measure-zero extension" is sound.
  - `exists_ordinaryWienerWithPath_internal` builds a genuine cylindrical Wiener process on Ω ⊕ Unit. The band lemma it feeds is pathwise on a measurable `WienerFull` set, not an a.s. statement. So nothing about an arbitrary path is inferred from an a.s. statement.
  - The transfer to the shifted noise uses `ae_ordinaryRestart_mem_of_ae_ae`.
- Pathwise identifications: per-level size and distance hold in ℝ≥0∞ with no finiteness guard, so infinite values are covered via `iSup_congr`. `E` is a measurable intersection and is `WienerFull`.
- Forbidden constructs: none. Module form OK. `@[expose]` OK. The import closure (~996 modules) avoids the DRAFT_SORRY anchors. HARD RULE 2 OK. Naming OK.
- Notes:
  - `ordinaryJointCheckpoints_internal_thm` returns E = ∅ when no Wiener law exists in the universe. This is harmless, since `WienerFull` is then vacuous.
  - Some private helper names lack the `_internal` suffix (cosmetic).
  - `OrdinaryLifetimeAtThree` is 2 lines under the cap.

## J232 — C6 core: mid-step energy and replacement

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- Files: `Global/OrdinaryStepEnergy.lean` (269 lines), `Global/OrdinaryStepEnergyTwo.lean` (1339 lines).
- Statement: the research contract body with only `PreparedSlabBounds → PreparedSlabBoundsWeak`, under the packet prefix (lead-approved). The prefix has `∀ᶠ γ₁ in 𝓝[>] 4` before `a`, then `∃ c₄ cᵣ` from §5, then `∀ Krough > 0, ∃ Kmid ε₀`.
  - Why: the draft was false with universal `γ₁ c₄ cᵣ` (counterexample), and with the exact slab bound (F-§11-slab-constant).
- The a_det = 2a step is correct.
  - It uses `Proofs.iterationStep_bounds_internal`, the sealed §5 provider's internal lemma, which has the same filter prefix but `∀ Krough > 0`.
  - The eventual `a` filter is instantiated at 2a.
  - √(2π)·T^{−a} ≤ T^{−2a} holds on the cap (T ≤ ε ≤ ε₀), and the witness and other budgets are raised monotonically.
  - The conclusions do not mention `a`.
- Source fidelity: the energy inequality, the absolute replacement and the combined form match L13801–13850, with b = C·t^{−1+κ}. All are proved for every row choice.
- Quantifier note: `Krough` must be fixed before ε (ε₀ = ε₀(Krough), forced by §5's internal T₀). The weak preparation selection gives `Krough` after ε, so chaining the two needs `Krough` uniform in ε. This is a consumer-side issue, under analysis.
- Forbidden constructs: none. Module form OK. `@[expose]` OK. The import closure (820 modules) avoids the DRAFT_SORRY anchors. HARD RULE 2 OK. All conditional helpers are discharged.

## J234 — C3 candidate provability check

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- File: `Global/OrdinaryTauTailCheck.lean`. `tauTailAt_internal` is the source-facing C3 candidate `tauTailAt_candidate` (author review pending) copied verbatim (empty diff after whitespace normalization), and it is proved.
- Genuineness:
  - ε = min T₀ 10⁻¹⁰ is positive, and δ₀ = 1.
  - The restriction to caps ≤ T₀ comes only from the proved cap ≤ ε.
  - The γ₀ and a filters hold for all values, so the result is stronger than stated.
  - Nothing is vacuous.
- Source fidelity (defn:tau_L, le:tau_tail_bound): broadly faithful. The strict event, the condition `K ≥ T⁻¹`, the bound, and the quantifier order with c uniform all match.
- Forbidden constructs: none. Module form OK. The import closure (997 modules) avoids the DRAFT_SORRY anchors.
- Notes for the author review:
  - it is a conditional (strong-Markov) generalization with extra conclusions;
  - the preparation is universal, and C3 alone never supplies one;
  - the standalone C3 and the packet choose their own ε, which is why the packet carries the selected C3 clause;
  - the 10⁻¹⁰ ceiling and `Bext` are formalization devices.

