# Phase 2 design: the §2.3 global theorems

Status: PROPOSAL (2026-11-11, session 2). Layers 1–3 approved and frozen 2026-11-13 (A-003,
A-004, A-005); the rest of this design is not yet approved.
Author direction (2026-11-11): "I would focus on the global theorems in Section 2.3."
Inventory of all of §2: `formalization/source-notes/section2-main-results.md`.

## Targets

| Id | Lines | Role |
|---|---|---|
| `thm:global_soft` | 1940–1954 | headline root ("perhaps the most important statement", L1962) |
| `thm:global_hard` | 2229–2249 | root; shares items (i)–(ii) with the soft theorem |
| `main:prop-YM-connection-decay-mechanism` | 2205–2222 | optional early root: the most self-contained §2.3 statement |

The soft and hard theorems are proved together (L15366–15369) from
`prop:modified-iteration-uniform-bounds` (L14299), `prop:det-time-energy-bound` (L15352),
`le:linear_mod_conditional_moments` and `main:thm-covariant-local`.

## Definitional closure of the two theorems (what must exist as approved Lean first)

| # | Object | Source | Kind |
|---|---|---|---|
| 1 | Setting 1.1: compact connected G, 𝔤, Ad-invariant ⟨,⟩, (V, ρ, ρ_*), mass m, the map 𝐁 | L965–974, L1108–1112 | standing data |
| 2 | 𝕋², ∇_A, F_A, Δ_A, ∇_A^*, curl | L985, L1052–1065, L2598–2634 | literal |
| 3 | C^α_x = closure of C^∞ in the Besov–Hölder norm; C⁰_tC^{−κ}_x, L^∞_{t,loc}C^{−κ}_x; right limits | L3415 | literal (norm only used qualitatively, Remark L1816) |
| 4 | 𝒢, 𝒢_α (closure of smooth gauge maps in C^α), the action g•A = Ad_g A − dg g⁻¹ on C^{−κ} | L1066–1075 | literal + a product extension (C^α × C^{α−1}) |
| 5 | YM flow; YM flow from rough data (convergence B(t) → A₀ in C^{−κ}) | L1098, L1649–1658 | predicate |
| 6 | covariant heat propagators e^{sΔ_A}, e^{sΔ^F_A} ("suppose there is a unique solution") | L6229–6241 | needs ∃! |
| 7 | covariant Hölder norms ‖·‖_{𝒞_{A,T}^{−κ}} | L6247–6262 | literal given #6 |
| 8 | initial class ℐ_T | L1649–1658 | literal (∃ YM flow …) |
| 9 | space-time white noises ξ (𝔤²-valued), ζ (V-valued), independent; filtration; stopping times | L1018, L1108 | probabilistic model |
| 10 | fundamental solutions 𝔭_B, 𝔮_B | L1453–1465 | needs ∃! |
| 11 | ρ ∈ 𝒫, ρ_ε, gauge-covariant noise approximations ξ_{B,ε}, ζ_{B,ε} (Wiener integrals of 𝔮_B, 𝔭_B) | L1679–1701 | literal given #9, #10 |
| 12 | renormalisation constants (σ²_{ρ,ε}, C_ρ, Casimir operators) | L1758–1770, L3303 | literal |
| 13 | SYMH-ε (L1707–1714) and its solution map 𝒮_{T,ρ,ε} ("the unique solution … provided it exists") | L1705–1720 | needs uniqueness |
| 14 | ‖·‖_{cov,−κ} (`main:def-invnorm`) — soft theorem only | L1928–1933 | needs `lemma:invnorm-well-def` (L6622) first |
| 15 | monotone quantity 𝖤 — hard theorem only | L1965–1967 | literal |
| 16 | T^{(1)}, T^{(2)}, global covariant Hölder norms ‖·‖_{𝒞_{A⁺,F}^{−κ}} — hard theorem only | L1986–1998, L13363–13373 | literal given #6, #7, the smooth YM flow B⁺ and #17 (the norms run up to (T^{(1)} ∧ T^{(2)})(A⁺, 0); corrected 2026-11-17, R-023) |
| 17 | parameter hierarchy: κ, r, γ₀, γ₁, γ₂ = 3, ε₀ (`\logtimestep`), δ_step (`\stepupperbound`), T₀ | L2491–2526, L15367 | reading needed |

## Decision status (2026-11-11)

| Decision | Status |
|---|---|
| G1 | RULED R-007: only the two global theorems; the decay mechanism is set aside |
| G2 | RULED R-008: for every ρ ∈ 𝒫; right-limit data, background, shifted noise as proposed; a.s. convergence |
| G3 | RULED R-009: any probability space |
| G4 | RULED R-011: ∫⁻ + a.e.-measurability in the conclusion |
| G5 | RULED R-010: nested "for all sufficiently small", in the order of §3 (L2491–2526) |
| G6 | RULED R-012: G a closed connected subgroup of O(n) |
| G7 | RULED R-013: 𝕋² as its own type `Fin 2 → AddCircle (2π)`; distributions layer still to design |
| G8 | RULED R-014: literal predicates + separate ∃! anchors; implicit existence made explicit |
| Noise model (layer #9) | RULED R-015: pathwise cylindrical Wiener process in periodic distributions (supersedes the isonormal draft) |
| Layer 1 (#1, #2, #5) | APPROVED (A-003, 2026-11-13) and FROZEN as 9 definition anchors under `YangMillsGlobal/Frozen/Setting/` (candidate sha256 `3839a14d…c25b`) |
| Layer 2 (#3: distributions, 𝒞^α_x for α < 0, C⁰_t, right limits, L^∞_loc, two-form norm) | APPROVED (A-004, 2026-11-13) and FROZEN as 16 definition anchors under `YangMillsGlobal/Frozen/Analysis/` + `Frozen/Setting/TwoFormNorm.lean` (candidate sha256 `b44b2b51…58b6`) |
| Layer 3 (#9: the pathwise noise; design decisions R-018) | APPROVED (A-005, 2026-11-13) and FROZEN as 3 definition anchors under `YangMillsGlobal/Frozen/Noise/` (`NoiseSpace`, `IsCylindricalWiener`, `shiftNoise`; candidate sha256 `927d1ea2…ffec`) |
| Layer 4a (#4, regularity and gauge-group predicates only) | APPROVED (A-006, 2026-11-14; GitHub trace in issue #9) and FROZEN as 5 definition anchors: `holderNormLtOne`, `littleHolderSpaceLtOne`, `gaugeMatrix`, `IsSmoothGauge`, `IsHolderGauge`; candidate sha256 `6c38d6ab…8f4e`. Original candidate independently audited PASS WITH NOTES; only the two identifier renamings followed, mechanically checked and re-elaborated. Covers 0 < α < 1 for the norm/space and 1/2 < α < 1 for gauge membership. Endpoint α=1, Ad and rough action deferred; see `source-notes/layer4-gauge.md`. |
| Layer 4b (#4, the gauge action) | APPROVED (A-007, 2026-11-16) and FROZEN under `Frozen/Gauge/`: 3 definition anchors `IsSmoothGaugeActionConn`, `IsGaugeActionConn`, `IsGaugeActionHiggs` and 2 `DRAFT_SORRY` theorem anchors `existsUnique_isGaugeActionConn`, `existsUnique_isGaugeActionHiggs` (empty quarantined providers under `Proofs/Gauge/`); candidate sha256 `3e2c2b7f…5a43`. Ad as a map, endpoint 𝒢_1 (unused by the source's statements) and a named gauge-equivalence predicate not included. |

## Decisions needed from the author

**G1 — Order of work.** Proposal: target the soft and hard theorems together (shared items (i)–(ii)).
Build the definitional layer bottom-up (#1–#17), each layer approved as exact Lean. The decay
mechanism can be frozen earlier as a first §2.3 anchor, because it needs only #1, #2, #5
(smooth case), #6, #9 and #10: no gauge group, no C^{−κ} solution theory, no stopping times.

**G2 — Meaning of item (i), "solves (intro:eq-SYMH) … is the limit of the smooth, gauge
covariant approximations".** The source leaves open:
- which ρ ∈ 𝒫: every ρ (the limit then does not depend on ρ), or some ρ? Theorem
  `main:thm-covariant-local` fixes one ρ, and its event E does not depend on ρ;
- what is approximated on (t_m, t_{m+1}]: SYMH-ε started at t_m from (A(t_m+), Φ(t_m+)),
  with background B = the YM flow from A(t_m+) and the noise shifted by t_m;
- the mode of convergence: almost surely (pathwise on the event of `main:thm-covariant-local`)?

**G3 — Probability model.** Proposal: the theorems hold for every probability space carrying a
filtration and independent ξ, ζ that are white noises with respect to it (isonormal Gaussian
processes on L²([0,∞) × 𝕋²; 𝔤²) and L²([0,∞) × 𝕋²; V), with independent increments relative
to the filtration). (A, Φ) and t_m are built on that space, and t_m are stopping times for that
filtration.

**G4 — Expectations of possibly non-measurable quantities** (E‖(A(t),Φ(t))‖^p_{cov,−κ}, E𝖤^p).
Proposal, in the spirit of R-001: use the lower Lebesgue integral ∫⁻ and add a.e.-measurability
to the conclusion, so the bound is not satisfied vacuously by a non-measurable process.

**G5 — Parameters.** The hard theorem's statement depends on r, γ₁, γ₂ = 3 (through 𝖤), and on
γ₀, ε₀, δ_step (through T^{(1)}, T^{(2)} in the norms of item (v)). The soft theorem depends only
on κ. Options:
- (a) nested "for all sufficiently small": ∃ ϰ₀ such that ∀ ϰ < ϰ₀ (κ, r per
  `prelim:eq-parameters`), ∃ thresholds such that ∀ γ₀, γ₁, ε₀, δ_step inside the thresholds
  (in the source's order), the statement holds;
- (b) "∃ an admissible choice" of the global constants: weaker, but matches L2526 "choose some
  δ_step small enough".

**G6 — Compact group model** (needed for 𝒢_{1−κ} in item (ii)). Mathlib has no Lie-group
calculus. Proposal: G is a closed connected subgroup of O(n), 𝔤 ⊆ 𝔰𝔬(n) is the Lie subalgebra
{X : exp(tX) ∈ G ∀t}, and ρ : G →* O(V) is continuous with infinitesimal generator ρ_* given as
data satisfying ρ(exp X) = exp(ρ_* X). This is WLOG by Peter–Weyl, which is not in Mathlib, so
it needs a ruling.

**G7 — Carriers.** Proposals: 𝕋² functions are 2πℤ²-periodic functions on ℝ²; periodic
distributions are Fourier-coefficient families of polynomial growth; C^{−κ}_x is the closure of
smooth functions in an equivalent Besov–Hölder norm. Any equivalent norm gives the same space
and topology, and §2.3 uses C^{−κ} only qualitatively (Remark L1816).

**G8 — Objects defined "as the unique solution" (#6, #10, #13).** Proposal: phrase the frozen
theorems through literal predicates instead of `def`s chosen from ∃!. Examples:
"for every kernel family satisfying the fundamental-solution property …" and "every family
(A_ε, Φ_ε) solving SYMH-ε on [t_m, t_{m+1}] converges to (A, Φ)". Each predicate is paired with
its own frozen ∃! theorem in the constitutional surface. Then the global theorems can be frozen
once the predicates are approved, without waiting for the ∃! proofs. The strict alternative,
"definition only after the proved ∃!", blocks the freeze until those PDE proofs are done.

## Rough size

Layers #1–#4 and #9 are general infrastructure absent from Mathlib. Layers #6, #10 and #13 each
need an existence-and-uniqueness theorem frozen and proved before its definition can land.
#14 needs `lemma:invnorm-well-def` proved. Realistically, the global theorems can be frozen only
after several approval rounds of definitions. Proving them is the whole paper.
