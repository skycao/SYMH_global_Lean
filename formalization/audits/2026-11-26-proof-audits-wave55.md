# Proof audits, wave 55: #100 H12 forecast, C4 support

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited. The lead checked each statement textually against its reviewed or repaired target.

## J219 — H12 measurable smooth forecast

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- File: `Global/OrdinaryForecast.lean` (208 lines).
- Vocabulary fidelity (`defn:star_objects`, TeX L13911–13949; R-052):
  - `forecastIndex` is L★, the least integer ≥ 1 ∨ 𝖤^{1/10} at γ₂ = 3. The `.toReal` is safe, because finite energy is proved from smoothness.
  - `forecastCap` is (T¹∧T²)∧(L★)⁻¹ via `capOf`.
  - `forecastDecrease` is Dec★: the curvature drop plus the indicator terms with exponents γ₁+2 and 5, as in L13937–13947.
- Statement: data hypotheses only, including the source's standing `4 < γ₁` (L1969). The lead added it after the worker showed that the least-index clause fails for γ₁ = −1. The conclusion has content: a smooth YM flow, positivity, `IsLeast`, and joint measurability.
- Forbidden constructs: none. Module form OK. The import closure (316 modules) avoids the DRAFT_SORRY anchors. HARD RULE 2 OK. Naming OK.
- Notes:
  - The docstrings now cite the TeX; the lead replaced the job-number references.
  - `c₄`, `cᵣ` are free parameters, which consumers instantiate with the source constants.
  - `B` is existential; it is canonical by the sealed smooth-flow uniqueness.

## J220 — pathwise linear facts on all horizons

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- File: `Global/OrdinaryPathwiseFacts.lean` (208 lines).
- Statement: data hypotheses only. The a.s. event covers every horizon `s ∈ (0, T]`; the binder order is correct. `PathwiseLinearFacts` is a genuine pathwise property.
- Proof route: no circularity.
  - The `_thm` builds the #106 inputs at `T` from `IsPrepared` and applies the landed a.s. result.
  - It then restricts inside the event field by field: noise approximations, smooth responses (including the right endpoint), linear equations, block smoothness via the J207 restriction lemmas, early vanishing, and the remainder identity.
- Forbidden constructs: none, and no `set_option` of any kind. The reported kernel timeout was not fixed by an option.
- Module form OK. The import closure (739 modules) avoids the DRAFT_SORRY anchors. HARD RULE 2 OK. Naming OK.
- Notes: the two `Bext` hypotheses are unused and kept to match the consumer interface.

## J222 — C4 support: closed-step identification and uniform remainders

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- File: `Global/OrdinaryRemainderUniform.lean` (627 lines).
- `closedRestart_eqOn_internal` is true and proved honestly:
  - A and H agree as uniform limits of the same cutoff sequences;
  - U and Z agree by `IsRepresentedBy.testDual_eq` and the limit lemma;
  - the state agrees because the smooth parts are forced and the rough parts follow by `testDual_eq`;
  - `IsPrepared` and `τ ≤ cap` are genuinely needed.
- `closedStepRemaindersAtThreshold_internal`:
  - `Krem β` depends only on ϰ, β and the fixed parameters; the fallback value is used only off the β range.
  - Every threshold is monotone in ε, so all ε ∈ (0, ε₁] work.
  - `δ ≤ δ₀` was never needed.
  - One closed step serves every β, via the identification lemma.
- The private C4 helpers are copied faithfully; a diff shows only docstring wording changes.
- Forbidden constructs: none. Module form OK. `@[expose]` OK. The import closure (777 modules) avoids the DRAFT_SORRY anchors. HARD RULE 2 OK. Naming OK.
- Notes:
  - the χ-first order was the lead's request;
  - ε₁ ≤ 10⁻¹⁰ holds but is not stated;
  - some hypotheses are unused (inherited);
  - about 245 lines of copied private helpers, to refactor later by making the originals public.

