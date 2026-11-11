# Slice topology review: `prelim:lem-Z-supermartingale-bound` (2026-11-11)

Reviewer: `slice-review/opus-3` (fresh Opus 5.5 subagent; not the extractor/writer).
Spans: L3626–3666, L3668–3787, notation L2528–2649; downstream reuse L3802–3825,
L3864–3870, L3883, L3905, L3968, L3999, L4003.

## Round 1: FAIL (9/18 nodes, 6 coverage items)

- `#step2-concavity-inequality` false as stated (z = 0 gives 0 ≤ −β) → z ≥ 1.
- `eq-supermartingale`, `-simpler`: "(stopping time)" was a proof claim in
  SOURCE_HYPOTHESES; α range and H_m definition missing; missing hitting-time and
  additivity dependencies.
- `-application`, `eq-single-excursion`, `-starting-below`, `#step5-conclusion`:
  missing monotonicity/pull-out/additivity; dropped r/α premises (Step 5 replaced
  them by a derived fact); Step 3 not stated generically in the process (Step 4
  re-applies it to the shifted process).
- `ext:conditional-jensen` ill-formed at E[X|G] = +∞ under R-001;
  `ext:cond-exp-pull-out` did not cover E[c|G] = c.
- Missing: `ext:cond-exp-mono`, `ext:cond-exp-add`, `ext:discrete-hitting-time`,
  `#step5-series-bound`; coverage gaps (remark L3656–3658 does concern Z_0;
  section intro L3626–3628).
- Answers: (a) uncited-standard-fact externals faithful, with threshold added to
  EXTERNAL_POLICY; (b) Step 1 SOURCE_GAP correct; (c) time-shifted application
  faithful given a generic Step 3; (d) B(α,p,r,A) consistent (A unused; B =
  max(1,(2p/α)^{(p−r)/α}) suffices); root scope C(α,c,p,r,K) follows.

All replacement fragments applied verbatim by the writer (graph total 24 nodes: 22 in the Z closure + 2 Gronwall).

## Round 2 (re-review): PASS — 22/22 nodes, 14/14 Z coverage items (the reviewer's "15" was a miscount; 16 items in total incl. 2 Gronwall)

Optional cosmetic edits (hitting-time quantifiers; coverage REASON wording) applied.
