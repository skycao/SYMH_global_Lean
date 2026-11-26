# Proof audits, wave 50: #100 H7 threading and identification

One independent Claude Opus 5.5 audit per worker job, plus a focused audit of the follow-up
changes. All were read-only, and no auditor wrote what it audited. The lead checked every existing
statement and every gate target textually.

J202 (#100 H7; YMFlow/RoughBackgroundCurvatureBounds.lean → 546 lines, RoughBackgroundPrescribedHorizon.lean → 587 lines; flat-history threading): PASS WITH NOTES (Opus, static).
- All existing statements are identical to HEAD (10 of 10 and 8 of 8). The companions differ from their originals only by the planned edits (a named binder, ∃ W, and the prepended certificate and trace conjuncts).
- Same u and W: each certificate comes from the same `obtain` that destructures the first-seam companion, and the prescribed-horizon trace is the same W. Nothing is re-obtained. The wrappers only project.
- The `norm_nonneg S.bracket.toContinuousBilinearMap` edit is proof-only and definitionally the same.
- Hygiene is clean, and no imports changed.
- Note: rebuild PrescribedHorizon and its consumers on the final state (covered by the gate).

J203 (#100 H7; Global/MeasurableRoughIdentification.lean, new, 614 lines): PASS WITH NOTES (Opus, static).
- The four statements match the gate targets, and none assumes equality. The identification compares two independent histories that share only B, u₀ and the physical identities.
- The short-slab contraction is sound. It uses continuity of each weighted jet at 0, the ball and contraction tests of `existsUnique_slabMildPath_of_lipschitz`, and the fact that each history is a fixed point of the same map.
- The extension to the whole slab is a genuine continuation argument.
- Positive-time uniqueness is a genuine connectedness argument, via `IsClosed.Icc_subset_of_forall_exists_gt` and the landed `exists_backgroundFlatMild_restart` on the shifted background. This is the right tool for the time-dependent forcing.
- The identified assembly returns w with the flat certificate, EqOn on the measurable slab, and the value, gradient and Hessian bounds. No junk values.
- Notes:
  - `set_option linter.unusedVariables false in` appears at :378 and :480; removed at landing.
  - The assembly drops the other first-exit outputs (A, D, H, X, X < 2Kv, the W trace, the G formula). It was widened before landing.
  - The α target (classical-only start) is bypassed by design.
  - The file needs a root import.

Focused follow-up audit (J203b): PASS (Opus, static).
- Linter overrides removed. Both theorems state the same propositions as their gate targets, up to binder placement and `_ha`.
- The widened assembly adds the landed first-exit outputs (A, D, H, X with X < 2Kv, the trace Wcap, and the remainder formula with G). All 16 components come from the same single first-exit call as w. All previous clauses are retained, and w is still identified with the measurable u p.
