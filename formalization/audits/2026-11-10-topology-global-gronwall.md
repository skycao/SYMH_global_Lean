# Global root-closure review: `lemma:gronwall` graph (2026-11-10)

Reviewer: `global-review/opus-2` (fresh Opus 5.5 subagent; not the writer, not
an extractor, not the slice reviewer).

    GLOBAL_REVIEW: PASS
    ROOT lemma:gronwall: PASS

Checked: source sha256, manifest sha256 `aed74cc5…` = header, anchor identity
(`gronwall_v1`, file, export, ABI `ad70d845…`, contract, range 3551–3561,
A-001, NOT_SPLIT); non-anchor `FROZEN_*` all `-`; four root statement fields
reconstructed from L3551–3561 and matching; one edge root → SOURCE_GAP step,
faithful (no proof environment, no preceding justification, no citation — 0
Gronwall/Bellman entries in Library.bib/.bbl; paper's \qedsymbol omitted-proof
convention absent here, so SOURCE_GAP not EXTERNAL); no conditional
applications, routes, externals, assumptions, or cross-section edges in the
closure; coverage accounts for L3551–3565; no unreachable nodes.

Applied optional corrections: SCOPE paragraph in DEPGRAPH.md and coverage
preamble; L^inf convention marked interpretive; CONSTANT_SCOPE wording unified;
NOTE records the absent \qedsymbol marker.

Unresolved (author / later versions):
1. Source never states the range of T; anchor accepts any real T (only adds
   vacuous cases) — confirm intended.
2. "L^inf = essential supremum" is an interpretation (source gives no definition).
3. Later graph versions: L4631 premise f ∈ L^∞ via uncited "classical short-time
   heat kernel estimates" (SOURCE_GAP/external there); L4256 premise check after
   a monotonicity step; Gronwall-loss notation (L4061) changes the carrier to
   L¹_t L^∞_x.
