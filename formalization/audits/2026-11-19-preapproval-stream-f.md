# Pre-approval statement audit: `StreamF.lean.txt` draft 1 (`thm:global_hard`, `IsSmoothRoughSplit`)

Recorded by the Stream F orchestrator (Bjoern Bringmann's session). Below is the auditor's report as
returned; the substance is unchanged. The "Orchestrator note" at the end was added afterwards.

**Who and what.** Independent Opus pre-approval auditor, 2026-11-19. I am not the author of the candidate.

**Hashes.**
- Candidate `formalization/candidates/StreamF.lean.txt`, 122 lines: sha256 `1970f04e61cc0d5ec18a8788d28b86f2da13795252faa73c5e421ccc65821f0d`. This matches the expected value. The file is git-ignored (`.gitignore:26`).
- Source `Yang-Mills_Global.tex`: sha256 `ab21a814…e96b7c`. This matches.

**How I ran the probes.**
- Probes were in one `mktemp -d` directory. It held the candidate copied as `.lean`, a probe file, `SplitOnly.lean` and `P9.lean`.
- Every run had the form `nice -n 5 lake env lean …`, one Lean process at a time.
- I also ran every probe with `-DautoImplicit=false -DrelaxedAutoImplicit=false`, so no identifier was silently auto-bound. The project's `lakefile.toml` sets `relaxedAutoImplicit = false`, but a scratch file does not inherit that.
- The only diagnostic for the candidate is the expected `declaration uses 'sorry'` at L83. The probes produced only linter warnings.
- The scratch directory was deleted at the end. So was one stray `$TMPDIR/h.txt` I had created by mistake.
- No lean-lsp tools were used.

**git status --short.**
- Before: `?? formalization/source-notes/main-hard.md`
- After: `?? formalization/source-notes/main-hard.md`
- They match; the repository is untouched.

**Verdict: PASS WITH NOTES.** There is no BLOCKING or FIX REQUIRED finding. EXCESS = 0. `global_hard` is judged plausibly TRUE.

---

## Checks

### 1. Hash and hygiene — PASS
- **`sorry`:** exactly one, at L118, the body of `global_hard`.
- **Forbidden constructs:** none of `admit`, `axiom`, `constant`, `opaque`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `elab`, `macro`, `syntax`, `run_cmd` or `set_option` (grep `-w`).
- **Module form:** `module` comes first, then `public import` only, then `@[expose] public section`.
- **Line length:** the maximum is 99 characters, counted as Unicode code points with Python. `awk` counts bytes and reports false hits.
- **Elaboration:** against `main` = `701618a`, with one `sorry` warning.

### 2. Quantifier structure — PASS
- **P1, the predicate.** `IsSmoothRoughSplit κ 𝓕 P A Φ τ Ap Am Φp Φm fA fΦ ↔ SplitB …` holds by `Iff.rfl`. `SplitB` is my fully bracketed transcription. It spells out:
  - `Filter.Eventually … (ae P)`;
  - `@Measurable Ω _ hτ.measurableSpace (borel _)`;
  - `WithTop.untopA (τ m ω)` coerced to ℝ;
  - `τ m ω = ((s : ℝ≥0) : WithTop ℝ≥0)`;
  - `ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)`, which is C^∞ and not analytic.

  So the predicate is three conjuncts:
  - a.s., the four parts satisfy `IsLocBddNegHolder (-κ)`;
  - every ω, m ≥ 1, `hτ` and φ: the four tested values at `untopA (τ m ω)` are 𝓕_{τ m}-measurable;
  - a.s., for every m ≥ 1 and s with τ m ω = s: the two sums at s, smoothness of `fA ω m` and `fΦ ω m`, and the two `IsRepresentedBy` clauses.
- **P2, the theorem.** `global_hard S : HardB.{u} S` elaborates. `HardB` is the fully bracketed statement:
  - nested `Filter.Eventually (fun γ₀ => …) (𝓝[>] 2)` for γ₀, then γ₁, then ϰ;
  - `∃ ε₀, ((0 < ε₀) ∧ (ε₀ ≤ (10 : ℝ) ^ (-10 : ℤ))) ∧ Filter.Eventually (fun δ => …) (𝓝[>] 0)`;
  - then `∃ C, ∃ C'`;
  - then Ω, mΩ, P, the probability-measure instance, 𝓕, right-continuity, W, `IsCylindricalWiener`, completeness, A₀, Φ₀ and their memberships, and `ρ ∈ mollifierClass`;
  - then `∃ A Φ τ Ap Am Φp Φm fA fΦ`;
  - then `IsGlobalSYMHSol … ∧ SplitB … ∧ ∀ p, 1 ≤ p → …`.

  Parses confirmed by this check:
  - Every `⨆ m ≥ 1` is `⨆ m, ⨆ (_ : m ≥ 1), lintegral P (fun ω => (X ω) ^ p)`.
  - `^ p` applies to the quantity inside the integral, not to the integral.
  - `γ₂` is `(3 : ℝ)`.
  - `-kappaOf ϰ` is `-(kappaOf ϰ)`.
  - Both suprema in (v) are separate summands under one `≤ ofReal (C p)`.
  - `limsup (fun m : ℕ => …) atTop`.
- **Position of `∃ C C'`:** after the full prefix (γ₀, γ₁, ϰ, ε₀, δ) and before Ω, the data and ρ.
- **Re-audit N4: hypotheses identical to `global_soft`.**
  - `diff` of candidate L87–95 against `GlobalSoft.lean` L47–55 differs only in the trailing comma after `(τ : ℕ → Ω → WithTop ℝ≥0)`, because more binders follow.
  - The `IsGlobalSYMHSol S (kappaOf ϰ) ρ 𝓕 P W A₀ Φ₀ A Φ τ` call is textually identical. It is at L98 of the candidate and L56 of `GlobalSoft.lean`.
  - Probe P2′ proves, from `global_hard`, the hard prefix followed by `∃ A Φ τ, IsGlobalSYMHSol …`, i.e. the soft items (i)–(ii).
  - ρ comes before the ∃, and the completeness hypothesis is in the same position.
- **F7 (Stream B).**
  - P3: the unparenthesised `⨆ m ≥ 1, f m + ⨆ m ≥ 1, g m` is `⨆ m ≥ 1, (f m + ⨆ …)` by `rfl`, so it does swallow the `+`.
  - P3′: in ℝ≥0∞ that swallowed form even equals the sum of the two suprema (`ENNReal.biSup_add'`, nonempty index set). The parenthesisation is therefore about readability only.
  - P3″: the body of `⨆` stops before `≤`, so `⨆ … ≤ c` is `(⨆ …) ≤ c` (`Iff.rfl`).
  - The candidate parenthesises everything anyway.

### 3. Fidelity to the source and to Q1–Q10 — PASS
| Clause | Source / decision | Candidate | Verdict |
|---|---|---|---|
| Prefix and parameters | L2227; R-027 (7)–(9) | γ₀, γ₁, ϰ, ∃ε₀ ∈ (0, 10⁻¹⁰], δ; κ = `kappaOf ϰ`, r = `rOf ϰ`, γ₂ = 3 | PASS |
| Setting, probability space, filtration, noise, data, ρ | A-014, R-029, N4 | verbatim from `global_soft` | PASS |
| Items (i)–(ii), t̃₀ = 0, t̃_m stopping times, a.s. → ∞ | L2229–2234, L2251 | `IsGlobalSYMHSol` verbatim | PASS |
| Parts are processes, a.s. in L^∞_{t,loc}𝒞^{−κ} | L2230; Q1 | `∀ᵐ ω, IsLocBddNegHolder (-κ)` for each of the four parts | PASS |
| (iii) at t̃_m, m ≥ 1, only, a.s. | L2235; Q2, Q3, Q10 | `∀ᵐ ω, ∀ m ≥ 1, ∀ s, τ m ω = s → A ω s = Ap ω s + Am ω s ∧ …` | PASS |
| Smooth parts are smooth | L13376–13389; Stream B F5 | `ContDiff ℝ (⊤ : ℕ∞) (fA ω m ∘ torusProj)`, `IsRepresentedBy (Ap ω s) (fA ω m)`, and the same for Φ | PASS |
| 𝓕_{t̃_m}-measurability | L14190–14194 (construction); Q4 | `Measurable[hτ.measurableSpace, borel _]` of the tested values at `(τ m ω).untopA`, which equals `stoppedValue` by `rfl` (probe) | PASS (decided strengthening) |
| a.e.-measurability of 𝖤 and of the two norms | Q4 "Both" | three `AEMeasurable` clauses for m ≥ 1 | PASS (decided strengthening) |
| (iv) sup | L2238–2240; Q5 (b) | `(⨆ m ≥ 1, ∫⁻ 𝖤(fA, fΦ)^p) ≤ ofReal (C' A₀ Φ₀ p)` | PASS |
| (iv) limsup | L2241–2244; Q6 | `limsup … atTop ≤ ofReal (C p)` | PASS |
| (v) | L2245–2248; Q6, Q8 | sum of two parenthesised sups ≤ `ofReal (C p)`; Ã⁻: `globalCovHolderNormCurv S S.bracket κ (−κ) ε₀ δ r γ₀ (fA ω m) (Am ω ·)`; Φ̃⁻: `globalCovHolderNorm S (coeLM ∘ ρStar) …`; base point is the smooth part Ã⁺ (`fA`) in both | PASS |
| p real, p ≥ 1 | Q7 | `∀ p : ℝ, 1 ≤ p →`, after the ∃ (the process does not depend on p) | PASS |

- **Argument order of the global norms.** The order (κ α ε₀ δ r γ₀) matches the frozen signatures.
- **Action maps.** `S.bracket` is the action used by `existsUnique_isCovHeatPropagationCurv`. `(ContinuousLinearMap.coeLM ℝ).comp S.ρStar` is the one used by `InitialClass`.
- **Deviations from the source.** Every one is covered by a decision:
  - the 𝓕_{t̃_m}-measurability and a.e.-measurability clauses (Q4);
  - C′ uniform over probability spaces and ρ (Q5);
  - the a.s. reading (Q3);
  - "genuine one-form" carries no Lean content (Q2, notes Finding 4).

### 4. EXCESS and DEFICIENCY — PASS, EXCESS = 0
- **Hypotheses by origin.**
  - STANDING: S.
  - RULED: the prefix (R-027 (9)), P, the probability-measure instance, 𝓕, right-continuity, W, `IsCylindricalWiener` (R-009, R-018), completeness (R-029 (7)), ρ ∈ 𝒫 (R-008, R-029 (8)).
  - TYPING: Ω, mΩ.
  - SOURCE: A₀, Φ₀ and their two memberships.
- **Antecedents inside the conclusion.** Both occur only in conclusion position and both are discharged:
  - `∀ hτ : IsStoppingTime 𝓕 (τ m)` is supplied by `IsGlobalSYMHSol` (probe P6).
  - `τ m ω = s →` is met for every m on the a.s. event, because `IsGlobalSYMHSol` gives τ m ≠ ⊤ (probe P7: a.s., for all m ≥ 1, the decomposition, smoothness and representation hold at `untopA (τ m ω)`).
- **DEFICIENCY: none uncovered.**
  - "Genuine one-form": Q2 (no content).
  - Smoothness at times other than t̃_m: not claimed by the source (Q1 follow-up).
  - Values at m = 0: not claimed by the source (Q10).

### 5. Non-vacuity and junk values — PASS (notes F1–F4)
- **The hypotheses are satisfiable.** They are those of `global_soft`, audited in A-014 together with its delta re-audit: the layer-3 example with the usual augmentation, `mollifierClass_nonempty`, and A₀ = Φ₀ = 0.
- **The conclusion cannot be met by a degenerate witness.**
  - *Zero smooth part* (Ap = 0, fA = fΦ = 0, Am = A). Probe P8 shows the representation and smoothness clauses hold, and 𝖤(0, 0) = 10 (`au_energy_zero`, Stream B audit). So (iv) becomes trivial, exactly as in the source. But (v) would then need a bound on E‖A(t̃_m)‖^p in the non-gauge-invariant norm 𝒞^{−κ}_{0,F} (horizon min(δ, ε₀)) that is uniform over m ≥ 1 and independent of the data. This includes m = 1, where A(t̃_1) ≈ A₀ for large data, so the zero split fails. (F1)
  - *Zero rough part.* It needs A(t̃_m) to be smooth, which is false almost surely.
  - *Junk values in the norms only make claims harder.* For smooth `fA`:
    - the horizon is ≤ ofReal ε₀, hence finite (`au_horizon_ne_top`), so `.toReal` loses nothing;
    - the horizon is > 0 by `timeScale_pos` (DRAFT_SORRY, judged TRUE);
    - with no smooth flow or no propagation, the norm is ⊤.
  - *Junk 𝖤 and T¹ for non-smooth A* (Stream B F5): excluded, because the `ContDiff` clause is asserted.
  - *Constants.* `ofReal` of a negative C or C′ only makes the claim harder, and C, C′ are existential.
  - *`IsRepresentedBy`'s junk value 0 for non-integrable f* is unreachable: f ∘ torusProj smooth implies f continuous on the compact 𝕋², so the integral is genuine.
- **`untopA` at ⊤.** Probe P3‴: `(⊤ : WithTop ℝ≥0).untopA = Classical.arbitrary ℝ≥0` by `rfl`. This is a junk time. It is only reached on {τ m = ⊤}, which is P-null by `IsGlobalSYMHSol`.
  - **The notes' claim that completeness handles this set is verified.** Probe P4: under completeness every P-null set is `hτ.measurableSpace`-measurable, using Mathlib's definition `MeasurableSet[⨆ t, 𝓕 t] s ∧ ∀ i, MeasurableSet[𝓕 i] (s ∩ {τ ≤ i})`. Probe P4′: 𝓕_τ-measurability survives an arbitrary change on a P-null set.
  - In (iv)–(v) the junk evaluation only affects a null set, so `lintegral` and `AEMeasurable` are unaffected. P5: on the event, `untopA` is the decomposition time.
- **Uniqueness of the smooth representative (notes' claim): true mathematically.** If ∫ φ(f − g) = 0 for all smooth φ and f − g is continuous, then f = g. It holds on the good event only, and it is not needed for soundness, since `fA` is existential. It does mean 𝖤 is determined by Ã⁺(t̃_m). (Not formalised.)
- **The predicate standalone.** The measurability clause is vacuous when τ m is not a stopping time. This is harmless in `global_hard` (P6). (F3)

### 6. Plausible truth — TRUE (plausible; conditional on the paper)
- **(iv) sup.**
  - Proof at L15367: `prop:modified-iteration-uniform-bounds` (L14299–14310) with A₀⁺ = Φ₀⁺ = 0 and L̃₀ as in `prop:det-time-energy-bound`. Then L̃₀ = 𝖤(0,0)^{1/10} + ‖A₀‖^{1/𝔞}_{𝒞^{−κ}_{0,F}} + ‖Φ₀‖^{1/𝔞}_{𝒞^{−κ}_0}.
  - This L̃₀ is deterministic and depends only on (A₀, Φ₀) and the parameters. So C′ = C_p(10^{4p} + L̃₀^{4p}), and C_p depends on p and δ_step only.
  - The bound for E[·|𝓕₀] implies the unconditional one.
  - The bound is uniform over probability spaces and filtrations because the law is determined by the law of W, as in soft audit 5(d). It is uniform in ρ as in R-029 Q12.
- **(iv) limsup.** The proposition gives limsup_m E[·|𝓕₀] ≤ C_p a.s. Since E[·|𝓕₀] is dominated by the deterministic constant C′, reverse Fatou gives limsup_m E[·] ≤ C_p. TRUE.
- **(v).**
  - Ã⁻ = Ã_lin + Ã_rem. `le:linear_mod_conditional_moments` (L14713) gives a conditional moment bound C_p on the linear part, independent of the data.
  - The remainder satisfies ‖Ã_rem(t̃_m)‖_{𝒞⁰} ≲ τ̃_m^{100𝔞} (L14468–14472), and ‖·‖_{𝒞^{−κ}} ≤ ‖·‖_{𝒞⁰} on horizons ≤ 1.
  - Hence the bound is independent of the data. Φ̃⁻ is handled the same way. TRUE per the source.
- **(iii).**
  - Smoothness at t̃_m follows from `defn:final_timestep`, `defn:L_admissible` and the heat propagation of the linear part at positive time.
  - L^∞_{t,loc}: if needed, use the piecewise-constant interpolation of the values at t̃_m (notes Finding 2). The values are in 𝒞^{−κ}, and a.s. only finitely many t̃_m lie in each [0, T].
  - 𝓕_{t̃_m}-measurability is the inductive hypothesis of the construction at L14190–14194. On the null set it is repaired by completeness (P4′), and this is compatible with the soft null-set repair (A ≡ A₀, τ_m ≡ m on N ∈ 𝓕₀).
- **What the paper does not provide (proof obligations, F6).**
  - *a.e.-measurability of the two global norms.* Each is an infimum over YM flows and over propagations. It needs measurable dependence of the flow and the propagation on the data, which uses the DRAFT_SORRY uniqueness theorems.
  - *Measurability of 𝖤.* Sketch: the representative is recovered pointwise by countable limits of tested values, then Carathéodory joint measurability gives the result.
  - *The soft obligations* (null-set repair, progressive measurability) are shared.
  - None of these looks false.

### 7. Imports — PASS
- Every import is SEALED and in the root closure: `IsLocBddNegHolder`, `IsRepresentedBy`, `TorusProj`, `IsGlobalSYMHSol`, `IsCylindricalWiener`, `KappaOf`, `ROf`, `MollifierClass`, `CovEnergy`, `GlobalCovHolderNorm`, `GlobalCovHolderNormCurv`.
- Each module is `public import`ed by `mathlib_project/YangMillsGlobal.lean`, and each anchor's `state` is `SEALED` in `frozen-anchors.json`.
- `Mathlib.Probability.Process.Stopping` is `public import`ed by `Frozen/Main/IsGlobalSYMHSol.lean`.
- There are no DRAFT_SORRY or provider imports (HARD RULE 4).

### 8. Layout for the freeze — NOTE (F8)
- **`Frozen/Main/IsSmoothRoughSplit.lean` (anchor `isSmoothRoughSplit_v1`, SEALED).**
  - Use the definition-anchor header comment and `@[expose] public section`.
  - Public imports: `Mathlib.Probability.Process.Stopping`, `Frozen.Analysis.IsLocBddNegHolder`, `Frozen.Analysis.IsRepresentedBy`, **`Frozen.Setting.OneFormVal`**, `Frozen.Setting.TorusProj`.
  - `OneFormVal` is needed: without it elaboration fails ("unknown identifier `OneFormVal`"). With these five imports it elaborates, checked in `SplitOnly.lean`.
  - Add the module to the root before sealing (guard rule 1).
- **`Frozen/Main/GlobalHard.lean` (anchor `global_hard_v1`, DRAFT_SORRY).**
  - Use the `GlobalSoft.lean` layout: `FROZEN_ANCHOR_*` markers, plain `public section` (not `@[expose]`), `universe u`, `by sorry` between the PROOF markers.
  - Public imports: `IsSmoothRoughSplit`, `IsGlobalSYMHSol`, `IsCylindricalWiener`, `KappaOf`, `ROf`, `MollifierClass`, `CovEnergy`, `GlobalCovHolderNorm`, `GlobalCovHolderNormCurv`.
  - Add `import YangMillsGlobal.Proofs.Main.GlobalHard`, an empty quarantined provider.
  - Do not import it from the root.
- **Wording.** Replace "UNAPPROVED candidate" with "Approval: `formalization/RULINGS.md#A-0xx`". Check `rfl` of the frozen declarations against the candidate.
- **Minor.** `open scoped ENNReal` is unused but harmless.

---

## Findings

**F1 (NOTE): (iv) alone is trivially satisfiable; (v) carries the content.**
- *Evidence:* probe P8; 𝖤(0, 0) = 10. The source has the same feature.
- *Fix:* none needed. Mention it in the approval walkthrough.

**F2 (NOTE): γ₀ (and r inside the norms) drop out of the statement semantically.**
- *Evidence:* probe P9, `timeScale1 S ε₀ δ r γ₀ A 0 = timeScale1 S ε₀ δ r' γ₀' A 0` by `simp [timeScale1]`. The ‖Φ‖_{L^r}-term is the ⊤ branch at Φ = 0 (R-023 (1)). r still enters through 𝖤.
- This is faithful to the source: constants may depend on γ₀ (L2227), and the prefix is R-027 (9).
- *Fix:* none, or an optional docstring remark.

**F3 (NOTE): the measurability clause of `IsSmoothRoughSplit` is vacuous if τ m is not a stopping time.**
- In `global_hard`, `IsGlobalSYMHSol` supplies the stopping-time proof (P6).
- *Fix:* optional docstring sentence: "meaningful together with `IsGlobalSYMHSol`".

**F4 (NOTE, verifies a claim in the notes): junk time `untopA ⊤ = Classical.arbitrary`.**
- It is reached only on a null set. Completeness makes the 𝓕_τ clause insensitive to it (P3‴, P4, P4′), and the estimates are unaffected.
- *Fix:* none.

**F5 (NOTE): name reuse `Ap` / `Φp`.**
- In the frozen `IsGlobalSYMHSol`, `Ap` and `Φp` name the right-limit data A(t_m+) = g•A(t_m). Here they name the smooth parts Ã⁺ and Φ̃⁺.
- *Fix:* optional. Rename before freezing, e.g. `Asm Arg Φsm Φrg`, or state the distinction in the docstring.

**F6 (NOTE): proof obligations beyond the paper.**
- a.e.-measurability of the two global norms at t̃_m.
- a.e.-measurability of 𝖤 at t̃_m.
- Keeping the 𝓕_{t̃_m}-measurability of the construction together with the null-set repair.
- The Stream B obligations (energy identity, smoothness facts) and the `global_soft` obligations, which are shared.
- *Fix:* record them in `PROGRESS.md` at landing.

**F7 (NOTE): citations and docstrings.**
- The measurability sentence in the source is L14190–14194; the measurability itself is at L14194.
- R-031 item numbers cited in the docstrings must match the ruling when it is written, and the ruling needs its R-017 GitHub trace before approval.
- The predicate docstring writes `fA m` / `fΦ m`; it should be `fA ω m`.
- *Fix:* docstring-level edits only.

**F8 (NOTE): freeze layout.**
- The split module needs `public import YangMillsGlobal.Frozen.Setting.OneFormVal`.
- The rest is as in check 8.

**F9 (NOTE): deliberate asymmetry with `global_soft`.**
- (iv)'s sup bound is a function C′(A₀, Φ₀, p), uniform over probability spaces, filtrations and ρ (Q5 (b)). `global_soft` states only finiteness (R-029 (1)).
- This is true by the proof (check 6). Record it in R-031.
- *Fix:* none.

**F10 (NOTE): Stream B F7 is resolved.**
- All suprema are parenthesised. The misparse would in fact be harmless in ℝ≥0∞ (P3′), and `≤` cannot be swallowed (P3″).
- *Fix:* none.

```text
DECLARATION_FIDELITY: PASS (IsSmoothRoughSplit ↔ SplitB by Iff.rfl; global_hard S : HardB S)
DRAFT_ALLOWLIST: PASS (single sorry, global_hard body)
IMPORTS: PASS (all SEALED, all in root closure; no DRAFT_SORRY/provider import)
IsSmoothRoughSplit: DEFINITION_VERDICT PASS
EXCESS: 0
TRUTH (global_hard): plausibly TRUE (conditional on the paper; measurability clauses are proof obligations, F6)
OVERALL: PASS WITH NOTES (F1–F10; no BLOCKING, no FIX REQUIRED)
```

Scratch directory deleted; `git status --short` was `?? formalization/source-notes/main-hard.md` before and after.

## Orchestrator note (after the audit)

- **Spot checks by the orchestrator:** hash `1970f04e…1f0d`; maximum line length 99 (counted in
  characters); the `fA m` slip of F7 (L44–45); the measurability sentence at L14194 of the source.
  All confirmed.
- **Draft 2 (2026-11-19).** Bjoern Bringmann: "Fixes + rename (Recommended)".
  - F7: `fA ω m`, `fΦ ω m` in the predicate docstring; measurability cited as L14194; R-031 item
    numbers cited as (1)–(10) = Q1–Q10.
  - F3: docstring sentence that the measurability clause is meaningful together with
    `IsGlobalSYMHSol`.
  - F2: docstring remark that γ₀ and r do not change the global norms (the L^r term drops out at
    Φ = 0), r still enters through 𝖤.
  - F5: the parts renamed `Asmooth`, `Arough`, `Φsmooth`, `Φrough` (`fA`, `fΦ` unchanged), with a
    docstring sentence distinguishing them from the right-limit data `Ap`, `Φp` of
    `IsGlobalSYMHSol`.
  - Checks: draft 2 elaborates against `main` = `701618a` with exactly one `sorry` warning; no line
    over 100 characters. Drafts 1 and 2 elaborated side by side in scratch namespaces: the two
    predicates are equal by `rfl` and the two theorems have equal types by `rfl`, for arbitrary
    universe levels (the change is bound-variable names and docstrings only). No delta re-audit is
    needed beyond this check. Draft 2: `formalization/candidates/StreamF.lean.txt`, 129 lines,
    sha256 `d22741959d6bfe34817a4e37520615581627f60ca1ac97230c4f4fb407a33a3e`; draft 1 kept as
    `StreamF.draft1.lean.txt`.
- **F1, F4, F9, F10:** no change (F1 for the walkthrough; F9 to be recorded in R-031).
- **F6:** proof obligations, to be recorded in `PROGRESS.md` at landing.
- **F8:** to be followed at the freeze (`OneFormVal` import in the predicate module; theorem in the
  `GlobalSoft.lean` layout with an empty quarantined provider `Proofs/Main/GlobalHard.lean`).
