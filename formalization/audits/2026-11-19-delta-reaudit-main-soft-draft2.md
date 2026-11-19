# Delta re-audit: `MainSoft.lean.txt` draft 2 (`thm:global_soft`)

Auditor: the pre-approval auditor of draft 1 (fresh Opus agent, not the author), 2026-11-19;
recorded by the lead orchestrator. Draft 2 sha256
`43356332ce0c7c71d4d203a69fad45a0c99e6cf86f1750a3895875fb0f35c5d5` (verified), 161 lines, one
`sorry` (L157). Probes in one `mktemp -d` file (candidate + probes), `nice -n 5 lake env lean`;
only diagnostic the expected `sorry` warning; temp directory deleted; repository untouched.

**Verdict: PASS WITH NOTES** (no blocking finding; F1 resolved).

1. **Diff against draft 1 — PASS.** `IsSYMHLimitOn ↔ SymB` (draft-1 bracketed form) by `Iff.rfl`:
   only the renames A₀/Φ₀ → `Ap`/`Φp`, q/p → `qK`/`pK` (F5), docstring updated. `IsGlobalSYMHSol ↔
   GlobB` by `Iff.rfl`: body unchanged; docstring ranges corrected (F2) and "R-029" added.
   `global_soft S : SoftB S` with the completeness hypothesis inserted right after
   `IsCylindricalWiener 𝓕 P W →`; nothing else changed. Module docstring: ranges corrected,
   R-029 cited (F3).
2. **Completeness hypothesis — PASS.** `P s` is the outer measure, so the hypothesis says every
   P-outer-null set is 𝓕₀- (hence 𝓕_t-) measurable (probes C1: subsets of null sets; C2: the
   complement of any a.s. event is in 𝓕_t); it forces (Ω, mΩ, P) complete (usual conditions).
   Non-vacuous by the usual augmentation of the layer-3 example: path fields unchanged,
   `adapted` (𝓕_t ⊆ 𝓕′_t), `gaussian` (P′ = P on mΩ), `indep` (B′ ∈ 𝓕′_s differs from B ∈ 𝓕_s by
   a null set), right-continuity (⋂_{u>t}(𝓕_u ∨ 𝒩) = 𝓕_{t+} ∨ 𝒩), probability measure. No
   conflict with `[𝓕.IsRightContinuous]` or `IsProbabilityMeasure`. Formally weaker than draft 1
   (ruled, R-029 (7)).
3. **F1 resolved — PASS.** With N the complement of the event where all a.s. clauses hold
   (N ∈ 𝓕₀), set (A, Φ) ≡ (A₀, Φ₀) and τ_m ≡ m on N: adaptedness (probe R2,
   `Measurable.piecewise`), stopping times (probe R1, `IsStoppingTime 𝓕 (N.piecewise _ τ)`),
   initial values, constant paths on N (probe R3, `negHolderNorm α 0 = 0` for α < 0;
   `IsRightLimitNegHolder` from `A₀ ∈ negHolderSpace (-κ)`). On the good event the every-ω path
   clauses follow from the a.s. clauses (each t > 0 lies in one (t_m, t_{m+1}]; uniform limits of
   the continuous ε-solution distributions are continuous; item (ii) gives the right limits at
   t_m). The accumulation event and the sup-attainment issue fall into N. Items (i)–(ii) and
   item (iii) are unaffected (agreement off N; `AEMeasurable.congr`, `lintegral_congr_ae`,
   probe R4). With completeness the every-ω clauses no longer over-claim beyond the source.
4. **Excess — PASS, EXCESS = 0.** New row: the completeness hypothesis, RULED (R-029 (7),
   reversing Q11). Counts: SOURCE 4, STANDING 2, TYPING 2, RULED 9.
5. **Hygiene — PASS.** One `sorry`, elaborates, no forbidden constructs, module form unchanged.

## Notes (non-blocking)

- **N1.** Post the R-029 GitHub trace before approval (R-017).
- **N2.** L89 of the `IsGlobalSYMHSol` docstring is 103 characters; reflow. **Applied in
  draft 3** (sha256 `9e67e68a554f8ee36c87978532f464cff4886d0e346d2887a1ce99edf810e90c`): a
  docstring-only line break, checked by `diff` against draft 2 (only L89–90 differ) and
  elaboration.
- **N3.** Proof obligations for the provider brief: the null-set repair (probes R1–R4 are
  ready-made lemmas), continuity of uniform limits in `negHolderNorm`, progressive measurability
  from adaptedness plus left-continuous paths (Mathlib has only the continuous-path version) if
  `measurable_stoppedValue` is needed for A(t_m), and F4 of the first audit.
- **N4.** `thm:global_hard` should carry the same completeness hypothesis in the same position.

```text
DECLARATION_FIDELITY: PASS
DRAFT_ALLOWLIST: PASS (single sorry, global_soft body)
PROOF_STATUS: FROZEN_UNPROVED (after freezing)
IsSYMHLimitOn / IsGlobalSYMHSol: DEFINITION_VERDICT PASS
EXCESS: 0
OVERALL: PASS WITH NOTES (N1–N4)
```
