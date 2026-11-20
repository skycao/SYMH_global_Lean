# Hard global well-posedness: source notes (Stream F, #51)

Status: research notes, 2026-11-19, Stream F orchestrator session (Bjoern Bringmann; claim on
[#51](https://github.com/skycao/SYMH_global_Lean/issues/51#issuecomment-7020928176), R-026).
Evidence only: nothing here is approved or frozen. I read the source passages against the pinned
source (sha256 `ab21a814…e96b7c`). The Lean sketch in §4 elaborates, with a binder check, in a
scratch probe against the frozen library at `main` = `8294506` (`nice -n 5 lake env lean`; one
`sorry` warning, no errors; probe outside the repository). Design questions are in §5; the author
decides them (Sky Cao on #51: "Bjoern should decide them.").

Proposed as one layer, **F1**: the theorem `global_hard` (`DRAFT_SORRY`, empty quarantined provider
under `Proofs/Main/`), with no new definitions if Q9 is answered as recommended.

## 1. Source passages

| Passage | Source | Content (paraphrased; macros expanded) |
|---|---|---|
| Statement | L2229–2249 (`thm:global_hard`) | For A₀ ∈ 𝒞^{−κ}(𝕋², 𝔤²), Φ₀ ∈ 𝒞^{−κ}(𝕋², V) there exist connection one-forms A, Ã⁺, a genuine one-form Ã⁻, Higgs fields Φ, Φ̃⁺, Φ̃⁻, all in L^∞_{t,loc}𝒞^{−κ}_x([0, ∞) × 𝕋²), and stopping times (t̃_m), t̃₀ = 0, a.s. → ∞, with items (i)–(v) |
| (i), (ii) | L2233–2234 | as in `thm:global_soft` (L2251: "exactly as in our soft result") |
| (iii) | L2235 | for all m ≥ 1: A(t̃_m) = Ã⁺(t̃_m) + Ã⁻(t̃_m), Φ(t̃_m) = Φ̃⁺(t̃_m) + Φ̃⁻(t̃_m) "into smooth and rough parts" |
| (iv) | L2236–2244 | for all p ≥ 1: sup_{m≥1} E[𝖤(Ã⁺(t̃_m), Φ̃⁺(t̃_m))^p] ≤ C(A₀, Φ₀, κ, p) and limsup_{m→∞} E[𝖤(…)^p] ≤ C(κ, p) (the latter independent of the data, L2244) |
| (v) | L2245–2248 | for all p ≥ 1: sup_{m≥1} E‖Ã⁻(t̃_m)‖^p_{𝒞^{−κ}_{Ã⁺(t̃_m),F}} + sup_{m≥1} E‖Φ̃⁻(t̃_m)‖^p_{𝒞^{−κ}_{Ã⁺(t̃_m)}} ≤ C(κ, p), the norms of `defn:covariant_Holder_global` |
| Constants | L2227 | "all explicit and implicit constants may depend on the parameters from `e:small_constants` and `e:constants_global_iteration`" (L2494, L2523) |
| Remark | L2251 | (i)–(ii) as in the soft result; (iii) "follow[s] directly from our definitions"; the content is in (iv)–(v) |
| Admissibility | L13376–13389 (`defn:L_admissible`) | a decomposition A = A⁺ + A⁻, Φ = Φ⁺ + Φ⁻ is L-admissible if **A⁺, Φ⁺ are smooth** and ‖A⁻‖_{𝒞^{−κ}_{A⁺,F}}, ‖Φ⁻‖_{𝒞^{−κ}_{A⁺}} ≤ L^𝔞 |
| Modified scheme | L14134–14215 (`defn:final_timestep`, `defn:time_steps_mod`) | defines t̃_m, Ã^±, Φ̃^±; the decomposition at t̃_m is 𝓕_{t̃_m}-measurable and L̃_m-admissible (L14190) |
| Uniform bounds | L14299–14310 (`prop:modified-iteration-uniform-bounds`) | sup_{m≥0} E[𝖤(Ã⁺(t̃_m), Φ̃⁺(t̃_m))^p ∣ 𝓕₀] ≤ C_p(𝖤(A₀⁺, Φ₀⁺)^{4p} + L̃₀^{4p}), limsup ≤ C_p; C_p depends on p and δ_step |
| Proof | L15366–15367 | (i)–(iii) from the scheme and `main:thm-covariant-local`; (iv) from the proposition with A₀⁺ = Φ₀⁺ = 0 and A₀⁻, Φ₀⁻ = A₀, Φ₀; (v) from `le:linear_mod_conditional_moments` and the remainder bounds; t̃_m ↑ ∞ a.s. from M_t < ∞ |

## 2. Objects used and the frozen API

| Source object | Frozen Lean (approval) |
|---|---|
| Prefix ("all constants may depend on the parameters") | R-027 (9): `∀ᶠ γ₀ in 𝓝[>] 2, ∀ᶠ γ₁ in 𝓝[>] 4, ∀ᶠ ϰ in 𝓝[>] 0, ∃ ε₀, (0 < ε₀ ∧ ε₀ ≤ 10 ^ (-10 : ℤ)) ∧ ∀ᶠ δ in 𝓝[>] 0, …`; κ = `kappaOf ϰ`, r = `rOf ϰ`, γ₂ = 3, δ_step = δ |
| Probability space, filtration, noise, data, ρ; items (i)–(ii); (t̃_m) | as `global_soft` (A-014, R-029): right-continuous and **complete** filtration, `IsCylindricalWiener`, A₀, Φ₀ ∈ `negHolderSpace (-κ)`, ρ ∈ `mollifierClass` before the ∃, `IsGlobalSYMHSol S κ ρ 𝓕 P W A₀ Φ₀ A Φ τ` verbatim (re-audit N4) |
| 𝖤 | `covEnergy S r γ₁ γ₂ A Φ` (A-015), A : 𝕋² → `OneFormVal 𝔤`, Φ : 𝕋² → V, values in ℝ≥0∞; junk (finite) on non-smooth A (Stream B audit F5) |
| ‖·‖_{𝒞^{−κ}_{A⁺,F}}, ‖·‖_{𝒞^{−κ}_{A⁺}} | `globalCovHolderNormCurv S act κ α ε₀ δ r γ₀ A u₀`, `globalCovHolderNorm S act κ α ε₀ δ r γ₀ A v₀` (A-015); act = `S.bracket` on 𝔤 (as `existsUnique_isCovHeatPropagationCurv`), `(ContinuousLinearMap.coeLM ℝ).comp S.ρStar` on V (as `InitialClass`); α = −κ |
| "smooth" | `ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)` (as `existsUnique_isSmoothYMFlowFrom`, `timeScale_pos`) |
| A smooth function as a distribution | `IsRepresentedBy u f` (A-004): u(φ) = ∫ φ f dx |
| E[X^p], sup, limsup | `∫⁻ ω, X ω ^ p ∂P` in ℝ≥0∞; `⨆ m ≥ 1, …`; `limsup (fun m : ℕ => …) atTop` (as `global_soft`) |

## 3. Key findings

1. **(i)–(ii) need nothing new.** `IsGlobalSYMHSol` already contains the stopping times (t̃₀ = 0,
   a.s. finite, increasing, unbounded), the L^∞_{t,loc}𝒞^{−κ} property of A and Φ, and items (i)–(ii).
   The parts Ã^±, Φ̃^± must be stated relative to the same τ.
2. **The parts are only used at the times t̃_m, m ≥ 1.** Items (iii)–(v) evaluate Ã^±, Φ̃^± only at
   t̃_m. The source also says the parts are processes in L^∞_{t,loc}𝒞^{−κ}. Given values at the t̃_m
   in 𝒞^{−κ}, that claim is almost free: a.s. only finitely many t̃_m lie in [0, T], so the piecewise
   constant interpolation is locally bounded. (It adds no adaptedness or path regularity; the
   theorem asserts none for the parts.) The values Ã⁻(t̃_m) ∈ 𝒞^{−κ} follow from A(t̃_m) ∈ 𝒞^{−κ}
   (from `IsGlobalSYMHSol`) and the smoothness of Ã⁺(t̃_m). Hence Q1.
3. **Smooth parts must be functions, rough parts distributions.** 𝖤 and the global norms take the
   smooth part as a function 𝕋² → `OneFormVal 𝔤` (resp. V); the rough parts are `TestDual`. The
   identity A(t̃_m) = Ã⁺(t̃_m) + Ã⁻(t̃_m) is an identity of distributions, so the smooth part enters
   through `IsRepresentedBy` (∃ u, `IsRepresentedBy u (Ã⁺ …)` ∧ A(t̃_m) = u + Ã⁻(t̃_m)). The smoothness
   assertion closes the F5 gap: without it, 𝖤 could be evaluated at a non-smooth junk part.
4. **"Genuine one-form" has no Lean content.** Ã⁻ transforms as a tensor under gauge transformations
   while A, Ã⁺ are connections; in Lean all three are `OneFormVal 𝔤`-valued, and the theorem does not
   transform the parts. Nothing to encode.
5. **Measurability.** E[…] of a non-measurable function is the lower integral in Mathlib
   (`lintegral`), which would make the bounds weaker than the source. `global_soft` asserts
   a.e.-measurability of the quantity inside E (R-029 (1)); the same is natural here (Q4). In the
   source the decomposition at t̃_m is 𝓕_{t̃_m}-measurable (L14190), but the theorem does not say so.
6. **Constants.** The sup bound in (iv) depends on the data; in the proof it is
   C_p(𝖤(0, 0)^{4p} + L̃₀^{4p}) with L̃₀ from the data (L15367), so it is uniform over probability
   spaces, filtrations and ρ. The limsup bound in (iv) and the bound in (v) are data-independent
   C(κ, p). All may depend on the prefix parameters (L2227). `global_soft` states its sup bound as
   finiteness and its limsup bound with a function C(p) chosen before the probability space, the data
   and ρ (R-029 (1), Q12). Hence Q5, Q6.
7. **Binders.** In (v), `⨆ m ≥ 1, X + ⨆ m ≥ 1, Y` would parse with the first `⨆` swallowing the `+`;
   parenthesized, it is the intended sum (checked by `Iff.rfl` in the probe; Stream B audit F7).
8. **No new definitions needed.** With the recommended answers, the statement uses only frozen
   SEALED definitions (no `DRAFT_SORRY` import; HARD RULE 4). Its imports are all in the root closure.

## 4. Lean sketch (elaborated in the probe; names provisional)

Recommended options (Q1–Q10 below). Header as `GlobalSoft.lean` (`universe u`, `open scoped Topology
NNReal ENNReal`, `open Filter MeasureTheory`), imports: `Main.IsGlobalSYMHSol`,
`Noise.IsCylindricalWiener`, `Params.KappaOf`, `Params.ROf`, `Renorm.MollifierClass`,
`SmoothData.CovEnergy`, `SmoothData.GlobalCovHolderNorm`, `SmoothData.GlobalCovHolderNormCurv`,
`Analysis.IsRepresentedBy`.

```lean
theorem global_hard (S : YMHSetting n 𝔤 V) :
    ∀ᶠ γ₀ in 𝓝[>] (2 : ℝ), ∀ᶠ γ₁ in 𝓝[>] (4 : ℝ), ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
    ∃ ε₀ : ℝ, (0 < ε₀ ∧ ε₀ ≤ 10 ^ (-10 : ℤ)) ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ C : ℝ → ℝ,
      ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous]
        (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)), IsCylindricalWiener 𝓕 P W →
        (∀ s : Set Ω, P s = 0 → MeasurableSet[𝓕 0] s) →
      ∀ (A₀ : TestDual (OneFormVal 𝔤)) (Φ₀ : TestDual V),
        A₀ ∈ negHolderSpace (-kappaOf ϰ) → Φ₀ ∈ negHolderSpace (-kappaOf ϰ) →
      ∀ ρ ∈ mollifierClass,
      ∃ (A : Ω → ℝ → TestDual (OneFormVal 𝔤)) (Φ : Ω → ℝ → TestDual V)
        (τ : ℕ → Ω → WithTop ℝ≥0)
        (Ap : Ω → ℕ → Torus2 → OneFormVal 𝔤) (Am : Ω → ℕ → TestDual (OneFormVal 𝔤))
        (Φp : Ω → ℕ → Torus2 → V) (Φm : Ω → ℕ → TestDual V),
        IsGlobalSYMHSol S (kappaOf ϰ) ρ 𝓕 P W A₀ Φ₀ A Φ τ ∧
        -- (iii) decomposition at t̃_m, m ≥ 1, into smooth and rough parts
        (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → ∀ s : ℝ≥0, τ m ω = s →
          ContDiff ℝ (⊤ : ℕ∞) (Ap ω m ∘ torusProj) ∧ ContDiff ℝ (⊤ : ℕ∞) (Φp ω m ∘ torusProj) ∧
          (∃ u, IsRepresentedBy u (Ap ω m) ∧ A ω s = u + Am ω m) ∧
          ∃ v, IsRepresentedBy v (Φp ω m) ∧ Φ ω s = v + Φm ω m) ∧
        ∀ p : ℝ, 1 ≤ p →
          -- measurability of the quantities inside E (Q4)
          (∀ m : ℕ, 1 ≤ m →
            AEMeasurable (fun ω => covEnergy S (rOf ϰ) γ₁ 3 (Ap ω m) (Φp ω m)) P ∧
            AEMeasurable (fun ω => globalCovHolderNormCurv S S.bracket (kappaOf ϰ)
              (-kappaOf ϰ) ε₀ δ (rOf ϰ) γ₀ (Ap ω m) (Am ω m)) P ∧
            AEMeasurable (fun ω => globalCovHolderNorm S
              ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (kappaOf ϰ) (-kappaOf ϰ) ε₀ δ
              (rOf ϰ) γ₀ (Ap ω m) (Φm ω m)) P) ∧
          -- (iv)
          (⨆ m ≥ 1, ∫⁻ ω, covEnergy S (rOf ϰ) γ₁ 3 (Ap ω m) (Φp ω m) ^ p ∂P) < ⊤ ∧
          limsup (fun m : ℕ => ∫⁻ ω, covEnergy S (rOf ϰ) γ₁ 3 (Ap ω m) (Φp ω m) ^ p ∂P)
              atTop ≤ ENNReal.ofReal (C p) ∧
          -- (v)
          (⨆ m ≥ 1, ∫⁻ ω, globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ) ε₀ δ
              (rOf ϰ) γ₀ (Ap ω m) (Am ω m) ^ p ∂P) +
            (⨆ m ≥ 1, ∫⁻ ω, globalCovHolderNorm S ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
              (kappaOf ϰ) (-kappaOf ϰ) ε₀ δ (rOf ϰ) γ₀ (Ap ω m) (Φm ω m) ^ p ∂P) ≤
            ENNReal.ofReal (C p) := by
  sorry
```

## 5. Questions for the authors (with recommendations)

- **Q1 (form of the parts).** (a) The parts as sequences indexed by m (their values at t̃_m),
  `Ap : Ω → ℕ → 𝕋² → OneFormVal 𝔤`, `Am : Ω → ℕ → TestDual (OneFormVal 𝔤)`, and likewise for Φ;
  the L^∞_{t,loc}𝒞^{−κ} claim for the parts is dropped (Finding 2: nearly free given (iii)–(v)).
  (b) The parts as processes on [0, ∞) with `IsLocBddNegHolder` for each; the smooth part then needs
  a distribution-valued process plus a smooth representative at each t̃_m, and the statement grows by
  about a third with no content beyond (a). *Recommendation:* (a), with the dropped clause recorded
  in `FINDINGS.md` as a deliberate simplification.
- **Q2 (decomposition).** Smooth parts as functions with `ContDiff ℝ ⊤ (· ∘ torusProj)` (Stream B audit
  F5), rough parts as distributions, and A(t̃_m) = u + Ã⁻(t̃_m) with `IsRepresentedBy u Ã⁺(t̃_m)`
  (Finding 3). *Recommendation:* as in the sketch.
- **Q3 (almost surely).** State (iii) almost surely, like item (i) in `IsGlobalSYMHSol`, or for every ω
  (the parts could be defined arbitrarily, e.g. smooth part 0, on the exceptional set, using the
  complete filtration as R-029 (7) does for the paths). Expectations do not see null sets.
  *Recommendation:* almost surely.
- **Q4 (measurability inside E).** (a) Assert a.e.-measurability of 𝖤(Ã⁺(t̃_m), Φ̃⁺(t̃_m)) and of the two
  rough-part norms for each m ≥ 1, as `global_soft` does for its norm (R-029 (1)); (b) assert nothing
  (the bounds then hold for lower integrals only, weaker than the source); (c) assert
  𝓕_{t̃_m}-measurability of the parts (true in the construction, L14190, but not in the theorem).
  *Recommendation:* (a). Proof obligation: measurability of the global norms (infima over flows and
  propagations).
- **Q5 (the data-dependent bound in (iv)).** (a) State sup_{m≥1} E[𝖤^p] < ∞, as `global_soft` states
  its sup bound (R-029 (1), Sky Cao's Q9 (b)); (b) state ≤ C′(A₀, Φ₀, p) with a function C′ chosen
  after the prefix and before the probability space (stronger: uniform over probability spaces,
  filtrations and ρ; true by the proof, Finding 6). *Recommendation:* (a), for consistency with
  `global_soft`, the two theorems being proved together; (b) is the alternative if you want the
  source's C(A₀, Φ₀, κ, p) literally.
- **Q6 (data-independent constants).** One function C(p) after the full prefix and before the
  probability space, the data and ρ, bounding both the limsup in (iv) and the sum in (v) (two
  functions are equivalent to one by taking the maximum). As R-029 (1), Q12: independent of the data,
  ρ and the probability space. *Recommendation:* as in the sketch.
- **Q7 (exponents).** p real with p ≥ 1, as `global_soft`. *Recommendation:* yes.
- **Q8 (norm and energy parameters).** 𝖤 with r = `rOf ϰ`, γ₁, γ₂ = 3; the global norms with
  κ = `kappaOf ϰ`, α = −κ, ε₀, δ_step = δ, r = `rOf ϰ`, γ₀ from the prefix; act = `S.bracket` for
  Ã⁻ and ρ_* for Φ̃⁻. *Recommendation:* yes (R-027 (9), R-030 (5), (6)).
- **Q9 (new definitions).** Inline item (iii) in the theorem (one file, no new definition anchor), or
  freeze a predicate for it (e.g. `IsSmoothRoughSplit`) for readability. *Recommendation:* inline;
  the statement stays readable (about 45 lines, items commented) and no new definition needs its own
  audit.
- **Q10 (index ranges).** Sup over m ≥ 1 in (iv) and (v), limsup over m → ∞ along ℕ; the parts at
  m = 0 are unconstrained (the source states (iii) for m ≥ 1 only; at m = 0 the smooth part is 0 in
  the proof). *Recommendation:* as the source.

### Author answers so far (Bjoern Bringmann, 2026-11-19; part of the future ruling R-031)

Answered in the Stream F orchestrator session by choosing among the options above.

- **Q1:** **processes on [0, ∞)** ("Processes on [0, ∞)"), keeping the source's claim that the
  parts are in L^∞_{t,loc}𝒞^{−κ}. Follow-up, encoding: "Distributions + smooth reps
  (Recommended)": all four parts are distribution-valued processes, each a.s. in
  L^∞_{t,loc}𝒞^{−κ} (`IsLocBddNegHolder`); at each t̃_m, m ≥ 1, the smooth parts are represented
  (`IsRepresentedBy`) by smooth functions fA(m), fΦ(m), on which 𝖤 and the global norms are
  evaluated. Smoothness is asserted only at the t̃_m, as in the source (no claim at other times).
- **Q4:** **𝓕_{t̃_m}-measurable parts** ("𝓕_{t̃_m}-measurable parts"): the tested values of the four
  parts at t̃_m are measurable for 𝓕_{t̃_m} (Mathlib's `IsStoppingTime.measurableSpace`; value at
  `(τ m ω).untopA`, as `stoppedValue`). Follow-up: "Both (Recommended)": in addition, 𝖤 and the two
  rough-part norms at t̃_m are a.e.-measurable, so that E[…] is a genuine integral.
- **Q5:** **a function C′(A₀, Φ₀, p)** ("Function C′(A₀, Φ₀, p)"), chosen after the prefix and before
  the probability space: sup_{m≥1} E[𝖤^p] ≤ C′(A₀, Φ₀, p), uniform over probability spaces,
  filtrations and ρ.
- **Q2, Q3, Q6–Q10:** after a discussion of each in the session, "Accept as recommended":
  - Q2: the identity A(t̃_m) = Ã⁺(t̃_m) + Ã⁻(t̃_m) (and for Φ) as distributions, **at the t̃_m only**
    (as item (iii); the construction splits at every time, the theorem does not say so); the
    smooth parts represented by functions with `ContDiff ℝ ⊤ (· ∘ torusProj)`; "genuine one-form"
    needs no encoding (Finding 4).
  - Q3: item (iii) **almost surely**, as item (i) in `IsGlobalSYMHSol`.
  - Q6: **one** data-independent function C(p), after the full prefix and before the probability
    space, the data and ρ, bounding both the limsup in (iv) and the sum in (v); C and C′ may depend
    on the prefix parameters (L2227).
  - Q7: real p ≥ 1.
  - Q8: 𝖤 with r = `rOf ϰ`, γ₁, γ₂ = 3; the norms with κ = `kappaOf ϰ`, α = −κ, ε₀, δ, r, γ₀ from the
    prefix; act = `S.bracket` on 𝔤, ρ_* on V.
  - Q9 (recommendation changed after Q1): **a frozen predicate** for the parts (L^∞_loc clauses,
    𝓕_{t̃_m}-measurability, the decomposition at the t̃_m with smooth representatives), the
    estimates (iv)–(v) and the a.e.-measurability staying in the theorem, as `global_soft` uses
    `IsGlobalSYMHSol`. One more definition anchor; a single target for the construction in the
    proof.
  - Q10: sups over m ≥ 1, each parenthesized (F7); limsup along ℕ; nothing required at m = 0.

Revised sketch (elaborates against `main` = `8294506`; one `sorry` warning):

```lean
    ∃ (C : ℝ → ℝ) (C' : TestDual (OneFormVal 𝔤) → TestDual V → ℝ → ℝ),
      ∀ (Ω : Type u) … (as before) …, ∀ ρ ∈ mollifierClass,
      ∃ (A : Ω → ℝ → TestDual (OneFormVal 𝔤)) (Φ : Ω → ℝ → TestDual V)
        (τ : ℕ → Ω → WithTop ℝ≥0)
        (Ap Am : Ω → ℝ → TestDual (OneFormVal 𝔤)) (Φp Φm : Ω → ℝ → TestDual V)
        (fA : Ω → ℕ → Torus2 → OneFormVal 𝔤) (fΦ : Ω → ℕ → Torus2 → V),
        IsGlobalSYMHSol S (kappaOf ϰ) ρ 𝓕 P W A₀ Φ₀ A Φ τ ∧
        (∀ᵐ ω ∂P, IsLocBddNegHolder (-kappaOf ϰ) (Ap ω) ∧ IsLocBddNegHolder (-kappaOf ϰ) (Am ω) ∧
          IsLocBddNegHolder (-kappaOf ϰ) (Φp ω) ∧ IsLocBddNegHolder (-kappaOf ϰ) (Φm ω)) ∧
        (∀ m : ℕ, 1 ≤ m → ∀ (hτ : IsStoppingTime 𝓕 (τ m)) (φ : testFunctions),
          Measurable[hτ.measurableSpace, borel (OneFormVal 𝔤)]
              (fun ω => Ap ω ((τ m ω).untopA : ℝ) φ) ∧ … (Am, Φp, Φm likewise)) ∧
        (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → ∀ s : ℝ≥0, τ m ω = s →
          A ω s = Ap ω s + Am ω s ∧ Φ ω s = Φp ω s + Φm ω s ∧
          ContDiff ℝ (⊤ : ℕ∞) (fA ω m ∘ torusProj) ∧ ContDiff ℝ (⊤ : ℕ∞) (fΦ ω m ∘ torusProj) ∧
          IsRepresentedBy (Ap ω s) (fA ω m) ∧ IsRepresentedBy (Φp ω s) (fΦ ω m)) ∧
        ∀ p : ℝ, 1 ≤ p →
          (∀ m : ℕ, 1 ≤ m → AEMeasurable (𝖤 at fA ω m, fΦ ω m) P ∧ AEMeasurable (two norms) P) ∧
          (⨆ m ≥ 1, ∫⁻ ω, covEnergy S (rOf ϰ) γ₁ 3 (fA ω m) (fΦ ω m) ^ p ∂P) ≤
              ENNReal.ofReal (C' A₀ Φ₀ p) ∧
          limsup (fun m : ℕ => ∫⁻ ω, covEnergy … ^ p ∂P) atTop ≤ ENNReal.ofReal (C p) ∧
          (⨆ m ≥ 1, ∫⁻ ω, globalCovHolderNormCurv S S.bracket … (fA ω m)
              (Am ω ((τ m ω).untopA : ℝ)) ^ p ∂P) +
            (⨆ m ≥ 1, ∫⁻ ω, globalCovHolderNorm S (… ρStar) … (fA ω m)
              (Φm ω ((τ m ω).untopA : ℝ)) ^ p ∂P) ≤ ENNReal.ofReal (C p)
```

Notes on the revised form: on the null set {τ m = ⊤}, `untopA` gives a junk time; the 𝓕_{t̃_m}-
measurability clause still holds there because every P-null set is 𝓕₀-measurable (the
completeness hypothesis, R-029 (7)). The representative fA(m) is unique when it exists (a
continuous function is determined by the distribution it represents), so 𝖤 does not depend on a
choice.

## 6. For the candidate and the audit

- Candidate `formalization/candidates/StreamF.lean.txt` (git-ignored), **draft 1**, 122 lines, sha256
  `1970f04e61cc0d5ec18a8788d28b86f2da13795252faa73c5e421ccc65821f0d`: the SEALED-to-be predicate
  `IsSmoothRoughSplit` (item (iii), Q1–Q4, Q9) and the `DRAFT_SORRY`-to-be theorem `global_hard`.
  Elaborates against `main` = `701618a` with exactly one `sorry` warning; no line over 100
  characters. Docstrings cite the ruling as R-031 (reserved on #11 with A-016,
  [comment](https://github.com/skycao/SYMH_global_Lean/issues/11#issuecomment-7021694004)).
- Independent pre-approval audit of draft 1: **PASS WITH NOTES** (F1–F10, no BLOCKING or FIX
  REQUIRED, EXCESS 0, `global_hard` plausibly TRUE): `audits/2026-11-19-preapproval-stream-f.md`.
- **Draft 2** (Bjoern Bringmann: "Fixes + rename (Recommended)"): docstring fixes F2, F3, F7 and the
  parts renamed `Asmooth`, `Arough`, `Φsmooth`, `Φrough` (F5); equal to draft 1 by `rfl`; 129 lines,
  sha256 `d22741959d6bfe34817a4e37520615581627f60ca1ac97230c4f4fb407a33a3e`.
- **Approved** (A-016): Bjoern Bringmann approved draft 2 on 2026-11-19 ("I looked through the
  draft. I approve it."), exactly the text with sha256
  `d22741959d6bfe34817a4e37520615581627f60ca1ac97230c4f4fb407a33a3e`; the GitHub trace is the
  A-016 comment from `bbringmann` on the PR.

- The audit should check: the parse of every `⨆` and `∫⁻` (Finding 7); that `IsGlobalSYMHSol` and the
  hypotheses before it equal `global_soft`'s verbatim (re-audit N4); non-vacuity (the hypotheses are
  satisfiable, the conclusion is not trivially true, e.g. that a decomposition with smooth part 0 does
  not make (iv)–(v) trivial: it does not, since (v) bounds the rough part by a data-independent C);
  EXCESS (no hypothesis beyond the source).
- Proof obligations to record at landing: measurability of 𝖤 and the global norms at t̃_m (Q4); the
  Stream B obligations (energy identity, smoothness facts); the `global_soft` obligations, shared.
