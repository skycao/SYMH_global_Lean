# Global root-closure review: both roots (2026-11-11)

Reviewer: `global-review/opus-4` (fresh Opus 5.5 subagent; not the writer, not an
extractor, not a slice reviewer). Supersedes `2026-11-10-topology-global-gronwall.md`
as the graph's GLOBAL_REVIEW_REF (that review remains valid for lemma:gronwall).

    ROOT lemma:gronwall: PASS
    ROOT prelim:lem-Z-supermartingale-bound: PASS
    GLOBAL_REVIEW: PASS

Checked: source sha256 and manifest hash = graph header; identity fields of both
roots vs manifest; 22 non-anchors `FROZEN_*: -`; 24 nodes / 41 edges, all
reachable, no routes. Z root's four statement fields reconstructed from
L3668–3678 and matching (incl. a.s. placement, min(...) + C, ∃C before the process).
R-001 strengthens (removes implicit integrability); bounded-Z_0 remark exclusion
sound. Constant chain R(α,c,p,K), A(…,R) → B(α,p,r,A) → S(γ) → C, all before the
process, closed at L3786 by the root's direct edges. Conditional applications
(time-shifted Step 3 in Step 4; Steps 3–4 in Step 5; Step 2 Jensen/Hölder)
discharge every premise. EXTERNAL_POLICY applied consistently (7 standard
probabilistic externals; deterministic facts in step nodes; only Step 1 SOURCE_GAP).
EDGE locators at consumer use sites; coverage L3683–3787 complete; 4 justified
exclusions. Nodes outside root closures: none.

Optional tidy-ups 1–4 applied (CONVENTIONS: K real, α/β/ν roles, natural log;
explicit process quantifiers on 7 nodes; α range on the two Step 1 displays; ∃C
in Step 5). Record-keeping: GLOBAL_REVIEWER/REF updated; slice-audit counts
reconciled.

Questions for the author: (1) K real (not dyadic) intended? (2) p > 3/2 only to
leave room for r ≥ 1 in Prop. prelim:prop-X-supermartingale (the lemma's proof needs
only p > r + 1/2)? (3) Step 1 left as SOURCE_GAP filled by the formalization — OK?
(4) Gronwall carry-overs: range of T; L^∞ as essential supremum.
