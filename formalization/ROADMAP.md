# Phase 2 roadmap: remaining layers and what can be done in parallel

Written 2026-11-15 by the orchestrator; updated 2026-11-19. Discussion and task requests:
[issue #11](https://github.com/skycao/SYMH_global_Lean/issues/11) (the index) and one tracking
issue per stream: A #16, B #17, C #18, D #19, E #20, plus #42 for the Yang–Mills gradient-flow
proofs (tasks are nested under them as sub-issues). This file keeps the canonical dependency table. Current state and next step:
`formalization/HANDOFF.md` (authoritative). How tasks, branches and PRs work: `CONTRIBUTING.md`;
policy and HARD RULES: `AGENTS.md`.

Phase 2 freezes exact Lean statements of `thm:global_soft` and `thm:global_hard` (ruling R-007).
This file splits the remaining definitional closure into independent work streams, so that
several collaborators can contribute at the same time. Item numbers refer to the table
"Definitional closure of the two theorems" in `formalization/PHASE2-DESIGN.md`.

## State on 2026-11-16

- Frozen on `main`: layer 1 (setting, ∇_A, F_A, YM flow), layer 2 (distributions, 𝒞^α_x for
  α < 0, C⁰_t, right limits), layer 3 (pathwise noise), layer 4a (Hölder norm for 0 < α < 1,
  𝒢_α for 1/2 < α < 1), layer 4b (approval A-007, PR #13: the smooth gauge action on
  one-forms and the actions of 𝒢_{1−κ} on 𝒞^{−κ} connections and Higgs fields).
- Heat layer (approval A-008, PR #25; items 6 and 10): Δ_A, Δ_A + 2F_A on one-forms, the
  covariant heat kernels 𝔭_B, 𝔮_B and the propagators e^{sΔ_A}, e^{sΔ^F_A} (relative to a given
  Yang–Mills flow B, ruling R-021), as 11 sealed definitions under `Frozen/Heat/`.
- Six existence-and-uniqueness theorems are frozen as `DRAFT_SORRY` (statement approved, proof
  owed): layer 4b's `existsUnique_isGaugeActionConn`, `existsUnique_isGaugeActionHiggs`, and the
  heat layer's `existsUnique_isCovHeatKernel`, `existsUnique_isCovHeatKernelCurv`,
  `existsUnique_isCovHeatPropagation`, `existsUnique_isCovHeatPropagationCurv`.
- **Proofs deferred (Sky Cao, 2026-11-16):** the proofs of these `DRAFT_SORRY` theorems wait
  until the two main theorems are stated and frozen; statements come first. Later statements
  use only the sealed predicates, so nothing on the statement path waits for these proofs.
  Consequences: no proof may import a `DRAFT_SORRY` anchor until it is proved (HARD RULE 4);
  and if one of them turned out false, its predicate and every statement built on it would
  need a new approved version, so before freezing a layer that leans on the propagators
  (item 7, the ℐ_T norm) the orchestrator has a fresh agent re-check the propagator uniqueness
  argument (`audits/2026-11-16-preapproval-heat-layer.md`, §2b).
- Verification policy R-019 (PR #14): `scripts/check_all.sh` runs one fresh `leanchecker`
  replay of the root module's import closure (Mathlib included) at every landing, about
  4 minutes. Consequences for contributors: an approved draft statement may import only its
  proof module (plain `import`) and modules already imported by the root, and a sealed result
  must be imported by the root before the gate runs.
- Items 5, 7, 8 (Yang–Mills flow from rough data, covariant Hölder norms, initial class ℐ_T)
  are frozen (A-009, PR #29, 2026-11-17), with the ℐ_T-flow uniqueness theorem as a
  `DRAFT_SORRY` anchor (proof deferred as above). The YM flow B⁺
  from smooth data (last item of stream A) is frozen (A-010), with its existence-and-uniqueness
  theorem `DRAFT_SORRY`; stream A's statements are complete (the global covariant Hölder norms
  moved to stream B, R-023). Stream D's gauge-invariant norm is frozen (A-011, PR #32), and
  stream C's constants and parameters (A-012, R-027, PR #36, 2026-11-17; orchestrator Bjoern
  Bringmann), with `mollifierClass_nonempty` `DRAFT_SORRY`. **As of 2026-11-18:** streams A, C, D
  closed; stream E claimed by the lead orchestrator (at Sky Cao's request) and frozen the same day
  (A-013, R-028). **As of 2026-11-19:** stream B frozen (A-015, R-030, PR #46; orchestrator Bjoern
  Bringmann, who released it and closed #17), with `timeScale2_eq` and `timeScale_pos`
  `DRAFT_SORRY`; all five streams are closed with their statements complete, and
  `thm:global_hard` is unblocked.
- Release preparation (later): `formalization/RELEASE-CHECKLIST.md`.

## Dependencies of what remains (checked against the source)

| Object (item) | Source | Needs |
|---|---|---|
| Covariant heat propagators e^{sΔ_A}, e^{sΔ^F_A} (6) | L6229–6241 | **frozen** (A-008), relative to a given flow B (R-021) |
| Covariant heat kernels 𝔭_B, 𝔮_B (10) | L1453–1465 | **frozen** (A-008) |
| Yang–Mills flow from rough data (5) | L1098, L1649–1658 | **frozen** (A-009) |
| Covariant Hölder norms ‖·‖_{𝒞^{−κ}_{A,T}} (7) | L6247–6262 | **frozen** (A-009), relative to a given flow B (R-021, R-022) |
| Initial class ℐ_T (8) | L1649–1658 | **frozen** (A-009), with the ℐ_T-flow uniqueness theorem (R-022 (9)) |
| Mollifier class 𝒫, ρ_ε; renormalisation constants, Casimir operators (11, 12) | L1679–1690, L1758–1770, L3303 | **frozen** (A-012; R-027), with `mollifierClass_nonempty` `DRAFT_SORRY` |
| Noise approximations ξ_{B,ε}, ζ_{B,ε} (11) | L1692–1701 | **frozen** (A-013; R-028), as the predicate `IsNoiseApprox` |
| SYMH-ε and its solution map 𝒮_{T,ρ,ε} (13) | L1705–1720 | **frozen** (A-013; R-028): `IsSYMHEpsSol` and the uniqueness theorem `DRAFT_SORRY`; no solution map |
| Gauge-invariant norm ‖·‖_{cov,−κ} (14) | L1928–1933, `lemma:invnorm-well-def` L6622–6624 | **frozen** (A-011; R-024), with the well-definedness theorem `DRAFT_SORRY` |
| Monotone quantity 𝖤 (15) | L1963–1967 | **frozen** (A-015; R-030) as `covEnergy` |
| YM gradient flow B⁺ = Ψ(A⁺) from smooth data | L1095–1099, L1976, L1997, L13367 | **frozen** (A-010; R-023 (2), (3)) |
| Time scales T^{(1)}, T^{(2)} (16) | L1986–1998 | **frozen** (A-015; R-030) as `timeScale1`, `timeScale2` (R-023 (1) drop-out branches), with `timeScale2_eq`, `timeScale_pos` `DRAFT_SORRY` |
| Global covariant Hölder norms (16) | L13363–13373 | **frozen** (A-015; R-030) as `globalCovHolderNormCurv`, `globalCovHolderNorm` (R-023 (4)) |
| Parameter hierarchy κ, r, γ₀, γ₁, γ₂, ε₀, δ_step, T₀ (17) | L2491–2526, L15367; ruling R-010 | **settled** (R-027 (7)–(10): quantifier prefix; `kappaOf`, `rOf` frozen, A-012) |

## Work streams that can run in parallel

- **Stream A, linear covariant heat theory:** items 6 and 10 (frozen, A-008), 5, 7, 8 (frozen,
  A-009), the YM flow B⁺ from smooth data (frozen, A-010). **Statements complete.** The global
  covariant Hölder norms moved to stream B (R-023). Each "the unique solution" object enters as a literal predicate plus
  a separate ∃! theorem (R-014). Largest stream; on the critical path.
- **Stream B, smooth-data quantities:** 𝖤, T^{(1)}, T^{(2)} and the global covariant Hölder norms
  (items 15, 16). Claimed by Bjoern Bringmann on 2026-11-18; frozen (A-015, R-030, PR #46,
  `Frozen/SmoothData/`). **Statements complete;** released and #17 closed on 2026-11-19. Its two
  `DRAFT_SORRY` theorems wait for `existsUnique_isSmoothYMFlowFrom` (#43).
- **Stream C, constants and parameters:** 𝒫, ρ_ε, the Casimir operators, σ²_{ρ,ε}, C_ρ, the
  renormalisation operators (item 12), and the parameter hierarchy (item 17): frozen (A-012,
  2026-11-17). **Statements complete.**
- **Stream D, gauge-invariant norm (item 14):** frozen (A-011, 2026-11-17). **Statements complete.**
- **Stream E, noise approximations and SYMH-ε (items 11, 13):** after stream A's kernels and
  stream C's 𝒫 (both frozen). Likely the hardest statement design (pathwise integrals with random
  𝓕_{t_m}-measurable kernels, R-015). Claimed by the lead orchestrator on 2026-11-18; frozen
  (A-013, R-028, PR #38). **Statements complete;** released and #20 closed on 2026-11-18.
- **Final step:** the two theorem statements. `thm:global_soft` is frozen (A-014, R-029, PR #40,
  2026-11-19; `Frozen/Main/`), together with `IsGlobalSYMHSol`, the items (i)–(ii) predicate shared
  with `thm:global_hard`. `thm:global_hard` is unblocked since Stream B's freeze (items (iii)–(v);
  not started).

Proofs are a separate, later phase: the proofs of the frozen `DRAFT_SORRY` theorems are
deferred until the two main theorems are frozen (Sky Cao, 2026-11-16; see "State" above).
**Exception (Sky Cao, 2026-11-19):** the two Yang–Mills gradient-flow theorems
`existsUnique_isSmoothYMFlowFrom` and `isInitialClassFlow_unique` may be proved now, at Wenhao
Zhao's proposal. Tracking issue #42 (label `proofs`), tasks #43 and #44: each is a proof plan
(source notes), then the Lean code once the orchestrator has fixed the helper statements; helpers
in new modules under `YangMillsGlobal/YMFlow/`, outside the root module until the anchor is sealed;
smooth-data uniqueness in a shared helper module, since HARD RULE 4 forbids importing the
`DRAFT_SORRY` anchor; sealing by the lead orchestrator. The smooth-data theorem has no proof in the
source (cited from Råde 1992, L1101, L6601, L6617). Model tiers and their ChatGPT/Codex
equivalents: #42. Both tasks are claimed by Wenhao Zhao; the stage-1 plans are accepted in outline
and stage 2 has started with batch 1 (#48, the shared smooth-data uniqueness); current state in
`HANDOFF.md`, session 11. Stream B's `timeScale2_eq` and `timeScale_pos` also wait for #43.

## What collaborators can pick up

Each item below becomes its own issue with a complete brief (files, model tier, HARD RULES)
before anyone starts. Ask for one on the stream's tracking issue (or on the index #11 for items
outside the streams), or claim one once it exists.

1. **Source notes and Mathlib search, per stream (A, B or C).** Transcribe the source passages
   above, list every object the definitions use, and find the Mathlib API they need.
   Deliverable: a new `formalization/source-notes/<stream>.md` in a PR.
2. **Proposed statement drafts, per stream.** A draft Lean candidate for a stream's
   definitions, elaborating against the frozen library. Drafts never enter the repository
   (HARD RULE 8): post the exact text in a comment on the stream's issue. The orchestrator then
   integrates it, has it independently audited, and puts it to an approver.
3. **Independent pre-approval audits** of candidates (any agent that did not write the
   candidate), for every new layer.
4. **Supporting lemmas for the layer-4b ∃! theorems** (frozen as `DRAFT_SORRY`). Deferred with
   the proofs (see "State" above): not scheduled until the main theorems are frozen. When the
   time comes: in new non-frozen modules, about frozen definitions only (these helper modules stay outside the
   root module until the theorem is sealed; the gate replays them per module):
   - the triangle inequality and homogeneity of `negHolderNorm`;
   - a distribution with zero `negHolderNorm` is zero;
   - ∂_j is bounded from `holderNormLtOne (1−κ)` to `negHolderNorm (−κ)`;
   - the product estimate 𝒞^{1−κ} × 𝒞^{−κ} → 𝒞^{−κ} for 0 < κ < 1/2;
   - for a smooth G-valued g, (∂_j g) g⁻¹ ∈ range ι (from `mem_range_ι` and closedness of G).

   The orchestrator fixes each exact statement in the brief.
5. **Approvals.** Any of the four authors (`CONTRIBUTING.md` §1.1) can approve a layer by
   commenting on its approval issue, so approvals need not wait for one person.

## What stays sequential

- Only the orchestrator writes `Frozen/`, the manifest and the records, so layers are frozen
  one at a time, and a layer is frozen only after the layers it imports. Freezing is
  mechanical; drafting, auditing and approval are where parallel work pays off.
- A draft built on an unapproved parent must be redone if the parent changes, so start a
  dependent stream only once its parent is at least audited.
- Builds are limited to two concurrent Lean-building workers per machine; the orchestrator
  does not run the landing gate while workers build (the gate's replay reads build files).
