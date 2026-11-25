# Proof audits: T7 (conditional on G7); #102 Lᵖ heat bounds

Each worker job below was audited once, read-only, by an independent Claude Opus 5.5 agent that
did not write it. J85 was audited twice: the first audit failed it, and the fix was re-audited.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J89 (#105 J12) | `localMap_fixedPoints_tendsto_of_remainderRows` | `LocalTheory/LocalMainProposition.lean` (1013 lines, sha256 `cb52238d…402a`) | PASS WITH NOTES |
| J84 (#102 Job 3) | five curvature-free Lᵖ lemmas | `YMFlow/RoughBackgroundHeatLpBounds.lean` (730 lines, sha256 `3073bfb6…db49`) | PASS WITH NOTES |
| J85 (#102 Job 4) | five curved Lᵖ lemmas | `YMFlow/RoughBackgroundCurvedHeatLpBounds.lean` (978 lines, sha256 `1b30c113…17c3`) | FAIL, then PASS after the fix |

## J89

- **Statement.** It is T7 verbatim, with the sealed distance, plus the three G7 hypotheses. The
  exact-type probe ran in the clean verification checkout. The name is distinct, and the docstring
  says the theorem is conditional (HARD RULE 2).
- **One witness.** One `(C, H)` and one propagation `v` serve every cutoff. T6's private witness
  argument is reproved verbatim, because T6's public statement quantifies the cutoff before
  `∃ C H`.
- **Proof.**
  - Each fixed point comes from Banach.
  - T5 gives a uniform defect, with a finite multiplier, and then the Cauchy argument and the limit.
  - The L^∞ estimate is honest without summability (`enorm_tsum_le_tsum_enorm`).
  - The constants are chosen before the data.
- **Axioms.** Standard, in the clean checkout.

## J84

The five lemmas are true and not vacuous: the kernel class is nonempty by the landed general-act
existence theorem.
- **Hypotheses.** Genuine data only: skewness, the flow, the kernel predicate, forcing continuity
  and Lᵖ envelopes.
- **Constants.** Uniform in `α ∈ [0, 1/2]` and in `q`.
- **Proof.** Minkowski's integral inequality via Hölder on a weighted measure, with Tonelli;
  integrability from a finite lintegral; Volterra exponents kept away from the endpoints uniformly.

## J85

- **First audit, FAIL.** Three lemmas put κ (or β) before `∀ᶠ C₀`, so the threshold could depend
  on κ, but the consumer needs one `C₀` for every κ. The proofs already used κ-free filter sets.
- **Fix, PASS.** A 37-line diff reorders the binders and the matching proof steps; nothing else
  changed. The re-audit confirmed uniformity by instantiating several κ and β values with one
  `C₀`.
- **Mathematics.** The kernel bounds come from the landed source-word and terminal-word Gaussians.
  `Gr(1+𝓕) ≤ M_T(B,1)`. The integration by parts is genuine.

## Checks common to all three

The forbidden-construct lint and the module check pass. No file uses `set_option` or declares an
instance, and no import closure contains a `DRAFT_SORRY` anchor or provider.

## Notes

- J89 duplicates about 650–700 lines of T6's private material. A variant of T6 quantifying
  `∃ C H` before the cutoffs would remove the duplication.
- J85 retains a redundant `t₀`, and its joint `ContDiffOn ℝ 1` hypothesis is stronger than the
  proof uses.
