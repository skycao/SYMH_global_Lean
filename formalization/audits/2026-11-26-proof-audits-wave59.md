# Proof audits, wave 59: #100 C6 incoming basic bounds

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited.

## J231 — C6 ordinary incoming basic bounds

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- File: `Global/OrdinaryAdjacentBasic.lean` (1119 lines).
- Statement: the research contract restated under the packet's parameter prefix (lead-approved).
  - Reason: a Lean-verified counterexample at a = 1/50, ϰ = 1/1024 showed the fixed-parameter draft false without the source's small-parameter hierarchy.
  - Changes: `PreparedSlabBoundsWeak` replaces `PreparedSlabBounds` in both places, plus three positivity side conditions on free constants. The body is otherwise token-identical to the draft.
- Source fidelity: the clauses of `OrdinaryBasicBounds` match TeX `le:iteration_basic_bounds` (L13719–13752). The derivations are genuine (Gronwall and loss budgets, time scales, energy identity, deterministic-solution identification, the endpoint scale, crude remainder at β = 2δ_loss, L-admissibility). No premise contains a conclusion.
- The weakened √(2π) clause is never used, so F-§11-slab-constant does not affect this result.
- Non-vacuity: no contradiction, and no junk-value shortcut (real `⨆` bounded via `ciSup_le`; integrals genuine).
- Forbidden constructs: none. Module form OK. `@[expose]` OK. The import closure (785 modules) avoids the DRAFT_SORRY anchors. HARD RULE 2 OK (internal conditional helper). Naming OK.
- Notes:
  - it is not the full TeX lemma: the "first claim" (shifted assumptions) comes from the slab-2 premises;
  - clause 1 is a real-`⨆` bound only;
  - several premises are unused.
