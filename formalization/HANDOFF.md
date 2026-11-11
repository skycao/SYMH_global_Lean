# Handoff (current state for the next session)

Updated: 2026-11-10, end of session 1.

## Where we are

Both pilot anchors are PROVED (two-key) and re-exported from the root module:
`YangMillsGlobal.gronwall` (merged, PR #1) and `YangMillsGlobal.supermartingale_Z_bound`
(sealed 2026-11-11; committed on branch `formalization/z-graph`, PR to `main`). The source
graph (both roots, 24 nodes) is published with slice + global reviews. Reusable
`condLExp` layer: tower, pull-out, Jensen (affine infima), power inequality,
iteration (`YangMillsGlobal/Probability/`).

## Next steps (in order)

1. Merge the `formalization/z-graph` PR when the author is ready.
2. Phase 1: Propositions `prelim:prop-X-supermartingale` (L3630–3654) and
   `prelim:prop-stopping-time` (L3843–3857): candidate statements → audits → author
   approval → freeze. The latter reuses the Z-lemma's proof internals (R, A, B,
   time-shifted excursions) and needs optional stopping for unbounded stopping times.

## Open questions for the author

See the session-1 report: approval of the two exact declarations, R-001
(generalized conditional expectation), optional `0 < C` form, commit/branch.
