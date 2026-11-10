# Campaign plan: formalizing `Yang-Mills_Global.tex`

Scale: 19,544 TeX lines, 335 pages, 14 sections. The full paper rests on
infrastructure Mathlib lacks (connections on 𝕋², covariant heat kernels,
Besov/Hölder spaces, paracontrolled calculus, regularity structures,
stochastic objects). The campaign proceeds in phases with stop/go gates.

## Phase 0 — pilot (current)

Goal: run the whole pipeline end to end on a small surface:
source reconstruction → exact declarations → independent audits → author
approval → freeze (`DRAFT_SORRY`) → source dependency graph + independent
topology review → bounded proof tasks → seal → kernel/axiom/independent audit.

Pilot anchors (proposed; awaiting author approval):

| Anchor | Source | Why |
|---|---|---|
| `YangMillsGlobal.gronwall` | `lemma:gronwall` (3551–3561) | deterministic, used in §4 (4059, 4256, 4631); feasible to PROVE in the pilot |
| `YangMillsGlobal.supermartingale_Z_bound` | `prelim:lem-Z-supermartingale-bound` (3668–3678) | non-trivial 5-step proof → real dependency graph; feeds Props `prelim:prop-X-supermartingale`/`prelim:prop-stopping-time` → global theory (15318) |

Exit criteria: Gronwall `PROVED` (two-key); Z-lemma `FROZEN_UNPROVED` with a
reviewed graph and its infrastructure frontier identified; landing gate green.

## Phase 1 — §3.5 closure and preliminaries

Props `prelim:prop-X-supermartingale`, `prelim:prop-stopping-time`;
generalized conditional-expectation layer (`condLExp` tower, pull-out, Jensen,
conditional optional stopping). Selected §3.4 analytic lemmas.

## Phase 2 — constitutional surface of the main results

Select and freeze the main theorems of §2 (Thms in 2.1–2.4) and their
section gates. This requires an author-approved Lean model of the geometric
setting (𝕋², Lie group/algebra, connections, gauge action, Hölder–Besov
spaces) — a major design phase in itself, with definitions admitted only by
their mathematics (`lean-project-architecture`).

## Phase 3+ — section campaigns

One section family at a time along the reviewed graph's frontier.
