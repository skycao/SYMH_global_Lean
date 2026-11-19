# Pre-approval statement audit: `MainSoft.lean.txt` draft 1 (`thm:global_soft`)

Auditor: fresh Opus agent (not the author), 2026-11-19, session 10; recorded by the lead
orchestrator. Candidate `formalization/candidates/MainSoft.lean.txt`, sha256
`c921d249fe54dfd517c42dd11f71a8f582809f03f92744af869e3938e0eb1648` (verified); source sha256
`ab21a814…e96b7c` (verified). Probes in a `mktemp -d` copy with `nice -n 5 lake env lean`; only
diagnostic the expected `declaration uses 'sorry'`; temp directory deleted; repository untouched.

**Verdict: FIX REQUIRED** (single blocking finding F1, an author decision; otherwise PASS).

## Checks

1. **Hash and hygiene — PASS.** One `sorry` (body of `global_soft`), no forbidden constructs,
   module form correct, 160 lines.
2. **Quantifier structure — PASS.** `global_soft S : SoftB S` against a fully bracketed
   restatement: S first (Q5); `∀ᶠ ϰ in 𝓝[>] 0`, κ = `kappaOf ϰ`; `∃ C : ℝ → ℝ` after ϰ and before
   Ω, P, 𝓕, W, data, ρ (Q1, Q12); `∀ ρ ∈ mollifierClass` before `∃ A Φ τ` (Q10). Item (iii)
   parses as `(⨆ t, ⨆ (_ : t ∈ Ici 0), ∫⁻ ω, (gaugeInvNorm …) ^ p ∂P) < ⊤` and
   `limsup (fun t => ∫⁻ …) atTop ≤ ofReal (C p)` (`rfl`). `IsGlobalSYMHSol ↔ GlobB` and
   `IsSYMHLimitOn ↔ SymB` by `Iff.rfl`; every `k` is `ℕ`. Every ω: adaptedness, stopping
   times, t₀ = 0, initial values, left-continuity and right limits (Q7, Q8 (d)); a.s. (three
   clauses): finiteness/increase/unboundedness of t_m, L^∞_loc, items (i)–(ii).
3. **Fidelity — PASS.** Clause table: L^∞_loc (a.s. `IsLocBddNegHolder`); stopping times
   (unboundedness implies `Tendsto τ atTop (𝓝 ⊤)`, probe); item (i) on `Ioc 0 (s'−s)` with
   ε = 2^{−k}, k ∈ ℕ₀ (`\sdyadic`, L269), data the right limit, every initial-class background,
   noise shifted by t_m; item (ii) with one g for both components; item (iii) per R-011 and Q9.
   Probes: `t ∈ Ioc 0 (s' − s) ↔ s + t ∈ Ioc s s'` (real subtraction);
   `τ ω = s → shiftNoise W τ ω t = W ω (s + t) − W ω s`.
4. **Non-vacuity and junk — PASS.** `InitialClass` supplies a background B and forces 0 < T;
   kernels exist by `existsUnique_isCovHeatKernel(Curv)`; existence of forcings and ε-solutions
   is asserted (R-014); on the a.s. event every m has s < s′ with τ m = s, τ (m+1) = s′;
   `kappaOf ϰ > 0` for ϰ > 0; ⊤ values of `negHolderNorm`/`gaugeInvNorm` and `ofReal` of a
   negative C only make claims harder; `shiftNoise` at ⊤ only on a null set. No degenerate
   witness satisfies the statement.
5. **Plausible truth.**
   (a) Every-ω clauses — **FIX REQUIRED (F1).** A(ω,0) = A₀, stopping times, t₀ = 0 and
   adaptedness are achievable without completeness; the stuck event (τ^{(L)} = 0, `defn:tau_L`
   L13453) is 𝓕_{t_m}-detectable (right-continuous filtration) and can be frozen adaptedly.
   But on the null event N = {all steps > 0, sup_m t_m = t* < ∞} (the paper shows only
   M_t < ∞ a.s., `prop:modified-iteration-uniform-bounds`, used at L15367) left-continuity at t*
   needs a left limit in 𝒞^{−κ}, which the gauge jumps g_{m+1}•A(t_m) − A(t_m) generically
   prevent; without completeness (Q11) N cannot be removed by an adapted null-set modification
   (N is not 𝓕_s-measurable for s < t*). Milder: every-ω left-continuity at t_{m+1} needs the
   sup in `defn:tau_L` attained pathwise. The source (remark L1959) derives left-continuity with
   right limits from (i)–(ii), which hold a.s. Not proved false, but an unproven strengthening.
   (b) Item (i)'s "for every B, kernel pair, forcing family, ε-solution family" — PASS: each is
   unique where read (`isInitialClassFlow_unique` for 0 < κ < 1/2; kernels on s < t; forcings on
   (0, T] × 𝕋²; `isSYMHEpsSol_unique`), so "every" = "the one".
   (c) Forcings and ε-solutions for every dyadic ε — PASS (inherited from R-028 (2) and Q4,
   `local:prop-main`).
   (d) Item (iii) with C before ρ and the probability space — PASS (`prop:det-time-energy-bound`
   gives C(δ_step, p); depends only on the law of W; Q12). Collapsed prefix equivalent to
   R-027 (9).
6. **Excess hypotheses — PASS, EXCESS = 0.** SOURCE 4 (A₀, Φ₀ and their memberships), STANDING 2
   (setting, S first), TYPING 2 (Ω, mΩ), RULED 8 (ϰ prefix, P, probability, 𝓕, right
   continuity, W, `IsCylindricalWiener`, ρ ∈ 𝒫). Antecedents inside `IsSYMHLimitOn` occur only in
   conclusion position; `IsGlobalSYMHSol` is used positively only.
7. **Reuse for `thm:global_hard` — PASS WITH NOTE.** Reusable verbatim with τ = (t̃_m),
   provided the hard theorem also puts `∀ ρ ∈ mollifierClass` before its `∃`.
8. **Docstrings — NOTE (F2).**

## Findings

- **F1 — BLOCKING (author decision on Q8 (d)).** Every-ω left-continuity on (0, ∞) and right
  limits on [0, ∞) are not obtainable from the paper's construction on the finite-accumulation
  null event, and an incomplete filtration does not allow an adapted repair. Proposed fix
  (elaborates): replace the two every-ω path clauses by
  ```lean
    (∀ φ : testFunctions, IsStronglyProgressive 𝓕 (fun (t : ℝ≥0) ω => A ω t φ) ∧
      IsStronglyProgressive 𝓕 (fun (t : ℝ≥0) ω => Φ ω t φ)) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t →
      Tendsto (fun s => negHolderNorm (-κ) (A ω s - A ω t)) (𝓝[<] t) (𝓝 0) ∧
        Tendsto (fun s => negHolderNorm (-κ) (Φ ω s - Φ ω t)) (𝓝[<] t) (𝓝 0)) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
      (∃ v, IsRightLimitNegHolder (-κ) (A ω) t v) ∧ ∃ v, IsRightLimitNegHolder (-κ) (Φ ω) t v) ∧
  ```
  (progressive measurability gives 𝓕_{t_m}-measurability of A(t_m) via
  `measurable_stoppedValue`; the adaptedness clause may stay for readability). Weaker
  alternative: keep every ω but only for times before some t_m (premise
  `∃ m, (t.toNNReal : WithTop ℝ≥0) ≤ τ m ω`); still needs pathwise sup attainment. If the
  authors keep the every-ω clause knowingly, F1 becomes a recorded risk and the verdict PASS WITH
  NOTES. Update the docstring bullet accordingly.
- **F2 — NON-BLOCKING.** Line ranges: remark L1956–1959 → L1958–1960; `thm:global_hard` items
  (i)–(ii) L2229–2238 → L2229–2233; `thm:global_soft` items (i)–(ii) L1940–1949 → L1940–1944.
- **F3 — NON-BLOCKING.** Record Q1–Q12 (and the F1 outcome) as R-029 with a GitHub trace before
  approval; cite R-029 in the module docstring; mark source notes §4 superseded (done).
- **F4 — NON-BLOCKING (inherited).** Item (i) on the closed interval assumes the sup in
  `defn:tau_L` is attained (as the source does); the forcings for t ∈ (ε², 2ε²) rely on R-028 (2).
  Record as proof obligations for the provider.
- **F5 — NON-BLOCKING (cosmetic).** In `IsSYMHLimitOn` rename the interval data `A₀ Φ₀` → `Ap Φp`
  and the Higgs kernel `p` → `pK` (the theorem uses `p` for the exponent).

## Verdicts

```text
DECLARATION_FIDELITY: PASS (modulo F1)
DRAFT_ALLOWLIST: PASS (single sorry, global_soft body)
PROOF_STATUS: FROZEN_UNPROVED (after freezing)
IsSYMHLimitOn: BODY_MATCH OK; PUBLIC_CARRIER OK; N/A_LITERAL; DEFINITION_VERDICT PASS
IsGlobalSYMHSol: BODY_MATCH OK except F1; PUBLIC_CARRIER OK; N/A_LITERAL; PASS after F1
EXCESS: 0
OVERALL: FIX REQUIRED (F1)
```
