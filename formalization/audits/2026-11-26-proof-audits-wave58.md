# Proof audits, wave 58: #100 C7 measurable iteration terms

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited.

## J228 — C7 measurable iteration terms

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- Files: `Global/OrdinaryIterationTerms.lean` (312 lines), `Global/OrdinaryIterationTermsTwo.lean` (431 lines).
- Contract: the research draft plus exactly three data premises (checked by `diff -w`). Two followed Lean-verified counterexamples to the draft; the third is a standing parameter range.
  - `IsCylindricalWiener 𝓕 P W` (counterexample: sample-dependent W);
  - a.s. `IsYMFlowOn` of the second slab's smooth background (counterexample: a constant connection t⁻¹J dx₁ blocks the transfer rows). The packet satisfies it via `IsPrepared`;
  - `kappaOf ϰ < 1/2`, the standing range.
- Statement sanity: the conclusion is genuine. The rows (`IsStepEnergyTransfer`) are non-vacuous and their existence is proved; `F` equals `iterationTerms` for every row.
- Proof route:
  - jointly measurable kernels for the random background, and measurable closed-source slices;
  - terminal identification via kernel pairings;
  - existence and uniqueness of propagation;
  - `F` extended off a null set by a measurable embedding.
  No undischarged public conditional helper.
- Forbidden constructs: none. Module form OK. `@[expose]` OK. The import closure (798 modules) avoids the DRAFT_SORRY anchors. HARD RULE 2 OK. Naming OK.
- Notes: `IsCylindricalWiener` is stronger than needed (adaptedness and continuity suffice); acceptable as the standing hypothesis.
