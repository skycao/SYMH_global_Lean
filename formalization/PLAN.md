# Campaign plan: formalizing `Yang-Mills_Global.tex`

Scale: 19,544 TeX lines, 335 pages, 14 sections. The full paper rests on
infrastructure Mathlib lacks (connections on 𝕋², covariant heat kernels,
Besov/Hölder spaces, paracontrolled calculus, regularity structures,
stochastic objects). The campaign proceeds in phases with stop/go gates.

## Phase 0 — pilot (COMPLETE 2026-11-11; both anchors PROVED, merged in PRs #1–#3)

Goal: run the whole pipeline end to end on a small surface:
source reconstruction → exact declarations → independent audits → author
approval → freeze (`DRAFT_SORRY`) → source dependency graph + independent
topology review → bounded proof tasks → seal → kernel/axiom/independent audit.

Pilot anchors (approved A-001/A-002; both PROVED):

| Anchor | Source | Why |
|---|---|---|
| `YangMillsGlobal.gronwall` | `lemma:gronwall` (3551–3561) | deterministic, used in §4 (4059, 4256, 4631); feasible to PROVE in the pilot |
| `YangMillsGlobal.supermartingale_Z_bound` | `prelim:lem-Z-supermartingale-bound` (3668–3678) | non-trivial 5-step proof → real dependency graph; feeds Props `prelim:prop-X-supermartingale`/`prelim:prop-stopping-time` → global theory (15318) |

Exit criteria (met and exceeded): Gronwall `PROVED` (two-key); Z-lemma reviewed
graph — in fact also `PROVED`; landing gate green.

## Phase 1 — §3.5 closure and preliminaries (DEFERRED by R-007, 2026-11-11)

Props `prelim:prop-X-supermartingale`, `prelim:prop-stopping-time`;
generalized conditional-expectation layer (tower, pull-out, Jensen, power
inequality, iteration: DONE in the pilot; still needed: conditional optional
stopping at unbounded stopping times, conditional Markov). Selected §3.4
analytic lemmas.

## Phase 2 — constitutional surface of the main results (COMPLETE 2026-11-27; both theorems PROVED)

Scope by R-007: the two §2.3 global theorems `thm:global_soft` and `thm:global_hard`,
built on a layered definitional closure (`formalization/PHASE2-DESIGN.md`).
Originally: select and freeze the main theorems of §2 (Thms in 2.1–2.4) and their
section gates. This requires an author-approved Lean model of the geometric
setting (𝕋², Lie group/algebra, connections, gauge action, Hölder–Besov
spaces) — a major design phase in itself, with definitions admitted only by
their mathematics (`lean-project-architecture`).

## Phase 3+ — section campaigns

One section family at a time along the reviewed graph's frontier.
