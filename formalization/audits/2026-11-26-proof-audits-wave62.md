# Proof audits, wave 62: #100 C7 forecast majorant

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited.

## J233 — C7 forecast majorant

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- Files (lines): `Global/OrdinaryForecastMajorant.lean` (712), `…Two` (1456), `…Three` (1491), `…Four` (804), `…Five` (637).
- Statement: the research contract body under the lead-approved packet prefix, with `PreparedSlabBoundsWeak`.
  - `Cchange = 2·Csq + Ccross + Chiggs` is chosen before δ, the law, the cap and the history. Csq depends on Krough, Ccross on ε, Chiggs on K.
- Source fidelity (L13958–14040): `ForecastRowsBound` with mean ≤ Cchange/τ★★ is the fixed-history (e:one_step_change).
  - The majorant dominates via the Hessian identity, is nonnegative, and is proved integrable.
  - The curl-square bound matches the TeX display term by term.
  - The cross term is handled by a direct glued-window moment, the DF bound and the C8 adjacent-scale comparison.
  - The Higgs moment uses the √T variance.
- Side results:
  - `roughJumpForecastSquare_uniform_internal_thm` is a faithful re-quantification: the C₀ threshold is 108·‖S.bracket‖, depending only on S.
  - `selectPreparationForIteration_uniform_internal_thm` is correct: Krough is fixed from H7's constants before ε.
- Proof integrity: all conditional helpers are discharged. No junk-value shortcuts, no vacuity.
- Forbidden constructs: none. Module form OK. `@[expose]` OK. The import closure (885 modules) avoids the DRAFT_SORRY anchors. HARD RULE 2 OK. Naming OK.
- Notes:
  - Some private helpers are duplicated.
  - The proof route deviates from the TeX in places (Higgs pointwise endpoint bound; cross term without §10 `cross_term_expansion`; doubled exponent for the L^{2a} terms). The statements are unaffected.
