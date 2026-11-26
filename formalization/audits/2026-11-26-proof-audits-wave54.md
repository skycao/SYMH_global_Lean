# Proof audits, wave 54: #100 H6, C4 core, C3 core

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited. The lead checked each statement textually against its reviewed or repaired target.

## J213 — H6 uniform rough-start norm moments

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- Files: `Global/RoughRestartMoments.lean` (1344 lines), `Global/RoughRestartMomentsBox.lean` (1265 lines). The statement matches the reviewed plan target (lead's check).
- Uniformity: every constant is fixed before the probability space.
  - Connection: a reference-process `by_cases`, with matching universes; the no-process case is vacuous and handled correctly.
  - Higgs: coefficients come from deterministic row bounds.
  - The law equality of the row integrals is proved via characteristic functions and a π-system argument (`Noise/StoppedWiener.lean`). The box supremum is a measurable function of countably many rows, so the law fixes the `eLpNorm`.
- Statement sanity:
  - the a.e. linear limits are proved;
  - the ℝ≥0∞-valued tests carry meaningful moments;
  - the AEMeasurable clauses are proved;
  - the hypotheses are satisfiable;
  - the factor 2 is absorbed with strict slack.
- Forbidden constructs: none. Module form OK. The import closure avoids the DRAFT_SORRY anchors. No published file was modified. HARD RULE 2 OK (the conditional assembly is discharged). Naming OK.
- Notes:
  - the generic law-equality lemma has a narrow name;
  - the universe `u` is auto-bound;
  - consumers take the minimum of two `T₀` values;
  - the landed lollipop row lemmas were not re-audited.

## J215 — C4 core: closed-step remainder bounds

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- File: `Global/OrdinaryRemainder.lean` (1041 lines).
- `RemainderBounds` matches the reviewed plan vocabulary token for token.
- Hypotheses:
  - the H8 premises verbatim, with H8's free cap replaced by the actual admissible cap `capOf … L` (its bound `cap ≤ ε` is proved inside);
  - plus `IsLAdmissible` (unused) and the β range.
  - Nothing extra.
- Uniformity: `K` is built from constants fixed at the χ and β level, before `δ`, `ρ` and the pathwise data, matching the order of `remainder_estimate_candidate`.
- Non-vacuity: the hypotheses are satisfiable. The residual `Aminus − u.U t` is the genuine remainder (A − (B + S_det) − linear[B]), and the frozen global norm is a real claim.
- Source fidelity: TeX L13526–13541. Exponents, range and the T⁽¹⁾∧T⁽²⁾ term agree, with R-023 (1).
- Forbidden constructs: none. Module form OK. `@[expose]` OK. The import closure (776 modules) avoids the DRAFT_SORRY anchors. HARD RULE 2 OK (public conditional helpers have distinct internal names). Naming OK.
- Notes:
  - The source-facing C4 must still discharge H8's estimate-type premises: `InitialClass` at τ, the loss and Higgs bounds, `PathwiseLinearFacts`, from the preparation, the lifetime and an a.s. event.
  - The frozen `globalCovHolderNormCurv` docstring mentions α = −κ, but here α = β − 2δ_loss ≥ 0, following the reviewed vocabulary. Note this at freeze time.

## J218 — C3 core: fixed-input lifetime tail

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- File: `Global/OrdinaryLifetimeTail.lean`.
- Statement: the lead pre-approved `∀ χ` first (internal), because the sealed #106 exports choose their thresholds per cutoff.
  - Uniformity holds: `T₀` and `c` come from H6, #106 and the continuation loss, all fixed before the probability space.
  - The bound has the form of `le:tau_tail_bound` (TeX L13468–13492).
  - The hypotheses are satisfiable via H7. A consumer must ensure `cap ≤ T₀`.
- Proof route: the same χ feeds H6 and #106. The linear limits from H6 are restricted to the shorter horizon. The continuation loss on 2·cap is derived, not assumed. The thresholds match the source.
- Forbidden constructs: none. Module form OK. The import closure (880 modules) avoids the DRAFT_SORRY anchors. HARD RULE 2 OK. Naming OK.
- Notes, acted on by the lead before the gate:
  - (a) an unused public conditional helper, whose χ-uniform hypothesis is never discharged, was deleted;
  - (b) the main docstring now cites `le:tau_tail_bound`.

