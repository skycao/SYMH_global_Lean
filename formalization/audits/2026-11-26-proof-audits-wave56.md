# Proof audits, wave 56: #100 packet vocabulary, weak preparation selection, C7 signed forecast

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited. The lead checked each statement textually against its reviewed or repaired target.

## J223 — packet vocabulary

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- File: `Global/OrdinaryPacketVocabulary.lean` (definitions only).
- Verbatim match: a script comparison of all 31 declarations, plus the universe, against the reviewed drafts gives MATCH. The lead later added `@[expose]` to six plain defs.
  - No `_candidate` or `_internal` proposition was copied.
  - No library definition is redefined.
- Forbidden constructs: none. Module form OK. The import closure (780 modules) avoids the DRAFT_SORRY anchors. No theorems.
- Definition risks:
  - R1: the last clause of `PreparedSlabBounds` is false in general by √(2π). The predicate is now marked in its docstring (F-§11-slab-constant).
  - R2: the `RestartState` measurable-space instance lacks `@[expose]`. This is pending; the lead applies it with the next vocabulary change.
  - R3: `SignedConditionalBound` and `LifetimeAtConclusion` take a bare σ-algebra and measure, so the junk value of `condLExp` applies off m ≤ mΩ. Every current use passes stopped-history σ-algebras and probability measures. Add m ≤ mΩ before freezing.
  - R4–R6 are real-valued suprema, integrals, `toReal` and rpow junk values in `OrdinaryBasicBounds`, `iterationTerms` and `RemainderAtSplit`. They are guarded in the current uses (finite-energy clauses, smooth data, 0 < τ). Optional hardening before freezing.

## J224 — preparation selection (weak form)

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- File: `Global/OrdinaryPreparationSelection.lean` (1135 lines).
- The requested target was false: in `PreparedSlabBounds`, the bound `‖t^{κ/2}e^{tΔ₊}Φ⁻‖_{L^∞L^4} ≤ T^{−a}` fails by vol(𝕋²)^{1/4} = √(2π).
  - The worker gave a Lean-verified counterexample (flat data at T = L⁻¹).
  - The auditor recomputed it independently (𝕋² = (ℝ/2πℤ)², vol = 4π²).
  - This is a genuine constant-level gap in the source's verification (L13719–13754 against L7246–7249), and the weak bound is sharp.
- `PreparedSlabBoundsWeak` differs from `PreparedSlabBounds` only in that right-hand side: `√(2π)·T^{−a}`. The weak selectors are stronger than H7 in the ε ceiling, and they are derived from H7's ingredients and the landed admissible-horizon results. There are no smuggled hypotheses, and the statements are non-vacuous.
- No false target remains anywhere in the library.
- Forbidden constructs: none. Module form OK. The import closure (783 modules) avoids the DRAFT_SORRY anchors. HARD RULE 2 OK. Naming OK.
- Notes:
  - The sealed §5 `deterministicIterationEnergy` takes the bare `≤ T^{−a}`, so consuming the weak bound needs an exponent change (a′ > a) or an author ruling. This is recorded as F-§11-slab-constant, with an author question.
  - The strict `PreparedSlabBounds` is marked as not satisfiable in general.
  - About 420 lines duplicate H7's private helpers (maintenance debt).

## J226 — C7 signed conditional forecast bound

Verdict: **PASS** (independent Claude Opus 5.5 audit, read-only).

- File: `Global/OrdinarySignedForecast.lean` (220 lines).
- Statement: true and meaningful.
  - The fresh-law hypothesis is exactly "N is independent of m, with law ν".
  - The row bounds force `bound ≥ 0`.
  - `SignedConditionalBound` is a genuine generalized conditional-expectation bound. Its finite conditional parts are proved, not junk, and the real `condExp` clause is guarded by integrability.
  - The `condLExp` junk cases cannot occur, because m ≤ mΩ and P is a probability measure.
- Proof route:
  - fresh-law transfer of conditional integrals;
  - localization on the m-measurable events `{max(du,dv) ≤ n}`;
  - integrability on each event;
  - a covering argument.
  Every σ-algebra is correct.
- Forbidden constructs: none. Module form OK. The import closure (781 modules) avoids the DRAFT_SORRY anchors. HARD RULE 2 OK. Naming OK.
- Notes:
  - The vocabulary `SignedConditionalBound` takes a bare σ-algebra m. Consumers must use m ≤ mΩ; the freeze should state this.
  - `bound` need not be measurable.

