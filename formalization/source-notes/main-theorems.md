# The main theorems: source notes (final step; `thm:global_soft` first)

Status: research notes, started 2026-11-18 (session 9), lead orchestrator. Evidence only: nothing
here is approved or frozen. Source passages read against the pinned source (sha256
`ab21a814…e96b7c`). The Lean skeleton in §4 was elaborated in a scratch probe against the frozen
library at `main` = `1251b0e` (probe deleted). Rulings in force: R-007 (scope), R-008 (item (i)),
R-009 (any probability space), R-010 and R-027 (7)–(10) (parameters), R-011 (expectations),
R-014 (predicates and explicit existence), R-018 (noise, right-continuous filtration), R-028
(SYMH-ε, noise approximations).

Scope of these notes: `thm:global_soft` (L1940–1954) completely, and items (i)–(ii) that
`thm:global_hard` (L2229–2249) shares with it. Items (iii)–(v) of the hard theorem need Stream B
(𝖤, T^{(1)}, T^{(2)}, global covariant Hölder norms) and are left for later.

## Key findings

1. **Everything the soft theorem mentions is frozen** (table in §2). Nothing waits on Stream B.
2. **Matching the hard theorem's prefix costs nothing.** The soft theorem's statement depends
   only on κ. For a statement P that does not mention γ₀, γ₁, ε₀, δ, the prefix
   `∀ᶠ γ₀ in 𝓝[>] 2, ∀ᶠ γ₁ in 𝓝[>] 4, ∀ᶠ ϰ in 𝓝[>] 0, ∃ ε₀ ∈ (0, 10⁻¹⁰], ∀ᶠ δ in 𝓝[>] 0, P(ϰ)`
   is logically equivalent to `∀ᶠ ϰ in 𝓝[>] 0, P(ϰ)` (the filters are nontrivial and the
   interval for ε₀ is nonempty). So the soft theorem can be stated with `∀ᶠ ϰ in 𝓝[>] 0` and
   κ = `kappaOf ϰ`, which is the hard theorem's prefix with the vacuous quantifiers dropped
   (and is also equivalent to `∀ᶠ κ in 𝓝[>] 0`, since ϰ ↦ ϰ⁶⁴ maps 𝓝[>] 0 onto 𝓝[>] 0).
3. **The paper's construction supports the stopping-time properties** of answer 3: the steps
   τ_{m+1} = t_{m+1} − t_m are 𝓕-measurable with 0 < τ ≤ 1 (iteration scheme,
   `defn:time_steps_mod`), so t_m is strictly increasing and finite, and t_m ↑ ∞ a.s. follows
   from M_t < ∞ a.s. (`prop:modified-iteration-uniform-bounds`, L14305; proof of the theorems,
   L15367).
4. **The limsup constant depends on δ_step** (`prop:modified-iteration-uniform-bounds`: "C_p
   depends on p and δ_step"). In the soft theorem δ_step is fixed inside the (vacuous) prefix, so
   C(κ, p) is fine as a constant chosen after ϰ.
5. **The three-level quantifier structure of answer 1 elaborates:** for ϰ small, ∃ C : ℝ → ℝ,
   ∀ probability space, filtration and noise, ∀ data, ∃ (A, Φ, (t_m)), with item (iii) for every
   p ≥ 1 using C(p) for the limsup.

## 1. Transcription

`thm:global_soft` (L1940–1954). Let A₀ ∈ 𝒞^{−κ}_x(𝕋², 𝔤²) and Φ₀ ∈ 𝒞^{−κ}_x(𝕋², V). Then there exist
A ∈ L^∞_{t,loc}𝒞^{−κ}_x([0, ∞) × 𝕋², 𝔤²), Φ ∈ L^∞_{t,loc}𝒞^{−κ}_x([0, ∞) × 𝕋², V) and stopping
times (t_m)_{m≥0} with t₀ = 0, a.s. converging to infinity, such that:

- (i) on each (t_m, t_{m+1}], (A, Φ) solves SYMH; precisely, it is the limit of the
  approximations SYMH-ε in C⁰_t𝒞^{−κ}_x((t_m, t_{m+1}] × 𝕋²);
- (ii) (A(0), Φ(0)) = (A₀, Φ₀); for each m the right limit (A(t_m+), Φ(t_m+)) exists in
  𝒞^{−κ}_x, belongs to ℐ_{t_{m+1}−t_m}, and equals g_{m+1}•(A(t_m), Φ(t_m)) for some
  g_{m+1} ∈ 𝒢_{1−κ};
- (iii) for all p ≥ 1, sup_{t ≥ 0} E‖(A(t), Φ(t))‖^p_{cov,−κ} ≤ C(A₀, Φ₀, κ, p) and
  limsup_{t→∞} E‖(A(t), Φ(t))‖^p_{cov,−κ} ≤ C(κ, p).

L1956 and the remark L1958–1959: the process is left-continuous with right limits; (A, Φ) solves
SYMH only on short intervals, with gauge transformations in between. Proof: L15366–15369
(items (i)–(ii) from the iteration scheme and `main:thm-covariant-local`; item (iii) from
`prop:det-time-energy-bound`).

## 2. Ingredients (all frozen)

| Piece | Frozen declaration(s) |
|---|---|
| 𝒞^{−κ}_x data; L^∞_{t,loc}𝒞^{−κ}_x | `negHolderSpace`, `IsLocBddNegHolder` |
| probability space, right-continuous filtration, noise | `IsCylindricalWiener` (R-018), Mathlib `Filtration.IsRightContinuous` |
| stopping times, shift | Mathlib `IsStoppingTime` (τ : Ω → `WithTop ℝ≥0`), `shiftNoise` |
| (i) cutoffs, constants, kernels, forcings, SYMH-ε, convergence | `mollifierClass`, `renormA`, `renormPhi`, `IsCovHeatKernelCurv`, `IsCovHeatKernel`, `IsNoiseApprox`, `noiseConn`, `noiseHiggs`, `IsSYMHEpsSol`, `IsRepresentedBy`, `TendstoNegHolderUniformlyOn` |
| (ii) right limits, initial class, gauge equivalence | `IsRightLimitNegHolder`, `InitialClass`, `IsInitialClassFlow`, `IsGaugeActionConn`, `IsGaugeActionHiggs` |
| (iii) gauge-invariant norm, expectations | `gaugeInvNorm` (values in ℝ≥0∞), `∫⁻` and `AEMeasurable` (R-011) |
| κ | `kappaOf` |

## 3. Questions for the authors

### Answers so far (Sky Cao, 2026-11-18; preliminary, not yet a ruling)

- **Q1 (what depends on what).** Proposal: for κ small there is a function C(p) such that for all
  data there exist (A, Φ, t_m), and for every p, sup_t E[…] < ∞ and limsup_t E[…] ≤ C(p). Sky
  Cao: "1: your interpretation is correct."
- **Q2 (how "κ small" is quantified).** Sky Cao: "maybe better to match the hard theorem's
  prefix, if possible?" — Proposal (Finding 2): `∀ᶠ ϰ in 𝓝[>] 0` with κ = `kappaOf ϰ`, i.e. the
  hard prefix with its vacuous quantifiers dropped. *To confirm.*
- **Q3 (stopping times, adaptedness).** Sky Cao: "yes, should be stopping times for the filtration
  (which if I recall we assume to be right continuous). Also, a.s., the stopping times are
  strictly increasing and go to infinity. Yes, the process should be adapted to the filtration."
  Later: "The stopping times are a.s. finite for each m." (R-018 D2′: right-continuous filtration,
  yes.)
- **Q4 (which ε in item (i)).** Sky Cao: "I think it would be cleaner to have all dyadic epsilon, if
  possible." So existence of the ε-solutions for every ε = 2^{−k}, k ∈ ℕ₀ (consistent with
  `local:prop-main`, L9218–9229, which gives existence for all ε on the event of
  `main:thm-covariant-local`).

- **Q5:** Sky Cao: "Q5: sure." (setting first: `∀ S, ∀ᶠ ϰ …`).
- **Q6:** Sky Cao: "Q6: sure." (`∀ ρ ∈ 𝒫, ∀ᵐ ω, …`; the null set may depend on ρ).
- Q7: after the explanation, Sky Cao: "Q7: sure, I agree with your proposals."
- Q8: Sky Cao: "I guess the main thing we will need in the proof is that A(t_m) is F_{t_m}
  measurable. We will then define the background on (t_m, t_{m+1}] out of A(t_m), which we want to
  be independent of the noise after t_m. I think to get that A(t_m) is F_{t_m} measurable, we may
  perhaps need progressive measurability? Since A is continuous except at a discrete set of
  times, I suppose it should follow?" — open; see the discussion under Q8 and Q11.
- Q9: Sky Cao asked what a.e.-measurable means (answer: equal P-a.e. to a measurable function,
  Mathlib `AEMeasurable`); "(b) sure, maybe it's shorter to just say that the sup is finite.
  (c): yes, I agree that C(p) should not depend on the data. I agree with your technical points."
- Q8, continued: Sky Cao: "I feel like we can guarantee that our paths are left continuous surely.
  The only issue is the probability zero event that the noise is bad. On this event, the time
  interval is zero anyways." New option (d): state adaptedness (tested values, as
  `IsCylindricalWiener.adapted`) plus "for every ω, t ↦ (A(ω,t), Φ(ω,t)) is left-continuous on
  (0, ∞) with right limits everywhere, in the 𝒞^{−κ}_x norm (`negHolderNorm`)"; progressive
  measurability (adapted + left-continuous paths; Mathlib has only the continuous-path lemma)
  and 𝓕_{t_m}-measurability of A(t_m) (`measurable_stoppedValue`) and of A(t_m+) (right-continuous
  filtration) become lemmas for the proof, not statement content. Sky Cao: "Ok, I agree with your
  recommendation for Q8." (d) adopted; path regularity on the bad event is a proof obligation of
  the construction.
- Q7, amended: the left-continuity-with-right-limits property holds for every ω; finiteness,
  strict increase and divergence of t_m, the L^∞_loc bound and items (i)–(ii) a.s. Sky Cao:
  "Q7: sure." Precision: left-continuity in the 𝒞^{−κ} norm; Sky Cao: "I agree, should be
  measured in C^{-\kappa}."
- Q11: Sky Cao: "Q11: let's not assume then." (no completeness assumption on 𝓕).
- Q10: after the recap, Sky Cao agreed with points 2–4 (every initial-class background B from
  the right limit, every kernel pair for B, existence of forcings for every dyadic ε) and asked
  whether in point 5 the families converge to the same limit regardless of ρ. As drafted
  (∃ (A, Φ, t_m), ∀ ρ, …) the statement claims pathwise ρ-independence of the limit, which R-008
  ("Independence of ρ is not part of the statement") leaves out, and whose proof would go through
  `section:langevin` (L7695), pathwise or only in law not checked. Sky Cao: "Let's just claim the
  weaker thing that for every ρ, a limit (A, Φ) exists." **Decision (clarifies R-008):** ρ is
  quantified before the process: ∀ ρ ∈ 𝒫, ∃ (A, Φ, (t_m)) with items (i)–(iii) for that ρ; the
  process and the stopping times may depend on ρ. Q6 becomes moot (the null set depends on ρ
  automatically). Point 1 (every right limit) and point 5 otherwise as proposed. Open: whether
  the constant C(p) of item (iii) may depend on ρ (see Q12).

*Q10 point 1, revised.* Sky Cao: "isn't it a bit odd that the initial data is obtained as the
right limit? Because I would think that we first have initial data, then we obtain the solution
(A, Φ)". **Decision (construction order):** a.s., for each m there are g_{m+1} ∈ 𝒢_{1−κ} and data
(A⁺, Φ⁺) with g_{m+1}•(A(t_m), Φ(t_m)) = (A⁺, Φ⁺) (`IsGaugeActionConn`, `IsGaugeActionHiggs`) and
(A⁺, Φ⁺) ∈ ℐ_{t_{m+1}−t_m}, such that for every initial-class background B from A⁺ and every kernel
pair for B the SYMH-ε solutions started from (A⁺, Φ⁺) exist for every dyadic ε and every family
converges to (A, Φ) on (t_m, t_{m+1}]; and (A⁺, Φ⁺) is the right limit of (A, Φ) at t_m (item (ii),
as in the source). The "for every right limit" quantifier is dropped. The two formulations are
equivalent: each ε-solution is continuous on [0, T] with value (A⁺, Φ⁺) at 0, so a uniform limit
on (0, T] extends continuously to 0 with that value. Sky Cao: "Yes, please do".

*Answer:* Sky Cao: "Q12 follow up: the constant should not depend on ρ." **Decision:** ∃ C before
∀ ρ. With this, Q1–Q12 for `thm:global_soft` are all answered (to be recorded as one ruling,
R-029 or later, with a GitHub trace, when the work is pushed).

**Q12 — Position of ρ relative to the constant C(p).** *Recommendation:* ∃ C before ∀ ρ, i.e.
the limsup constant is uniform in ρ ∈ 𝒫 (the paper's C(κ, p) does not mention ρ, and the global
iteration constants come from the local theory, uniform over 𝒫 by its C_𝒫 bounds). The weaker
alternative puts ∀ ρ before ∃ C.

### Further questions

**Q5 — Order of the setting and the smallness of κ.** May the threshold for ϰ (and the constant
C(p)) depend on the setting (G, 𝔤, V, ρ, the mass)? *Recommendation:* yes: `∀ S, ∀ᶠ ϰ …`, the
setting first. The source's constants are never claimed uniform in the setting.

**Q6 — ρ versus the null set.** R-008: "for every ρ ∈ 𝒫 the limit exists" and "the limit holds
a.s.". Literal reading: `∀ ρ ∈ 𝒫, ∀ᵐ ω, …` (the exceptional null set may depend on ρ). A stronger
reading `∀ᵐ ω, ∀ ρ ∈ 𝒫, …` (one null set for all of the uncountably many ρ) is not claimed in the
source; `main:thm-covariant-local` fixes ρ before its event. *Recommendation:* the literal reading.

**Q7 — Everywhere versus almost surely.** *Recommendation:* (A(0), Φ(0)) = (A₀, Φ₀),
adaptedness, the stopping-time property and t₀ = 0 for every ω; L^∞_{t,loc}𝒞^{−κ}_x, finiteness
and strict increase of t_m, t_m → ∞, and items (i)–(ii) almost surely.

**Q8 — Meaning of "adapted".** *Recommendation:* as in `IsCylindricalWiener.adapted`: for every
t ≥ 0 and test function φ, ω ↦ A(ω, t)(φ) (and Φ) is 𝓕_t-measurable (Borel on the values). No
progressive measurability, and no measurability requirement on the right limits or on g_{m+1}
(the source states none).

*Discussion after Sky Cao's answer.* The proof needs the data of each interval, the right limit
(A(t_m+), Φ(t_m+)) = g_{m+1}•(A(t_m), Φ(t_m)), to be 𝓕_{t_m}-measurable, so that the background
built from it is independent of the noise after t_m. A right limit involves times after t_m; it is
𝓕_{t_m}-measurable because the filtration is right-continuous (𝓕_{t_m+} = 𝓕_{t_m}; R-018 D2′).
Mathlib: for a progressively measurable process (`IsStronglyProgressive`, formerly
`ProgMeasurable`) and a stopping time τ, `measurable_stoppedValue` gives
𝓕_τ-measurability of the value at τ; `StronglyAdapted.progMeasurable_of_continuous` covers
adapted processes with continuous paths (no left-continuous version in Mathlib). Adapted +
left-continuous paths ⇒ progressive is standard, but here left-continuity holds only a.s. (item
(i)), and without a complete filtration the paths on the null set are arbitrary. Options for the
statement: (a) adaptedness only (the proof establishes the rest internally); (b) progressive
measurability of the tested values, ∀ φ, `IsStronglyProgressive 𝓕 (fun t ω => A ω t φ)`, which
implies adaptedness and, via `measurable_stoppedValue`, 𝓕_{t_m}-measurability of A(t_m)(φ);
(c) state 𝓕_{t_m}-measurability of A(t_m)(φ) and of the right limits directly. *Recommendation:*
(b). See Q11 on completeness.

**Q11 — Completeness of the filtration** (open since the layer-3 audit; HANDOFF "Notes for the
theorem layer"). Should the theorems assume 𝓕 complete (usual conditions)? Not assuming it makes
the theorems stronger; with (b) of Q8 the measurability at the stopping times does not need it.
*Recommendation:* no completeness assumption, unless the authors expect the proof to need it.

**Q9 — Item (iii) precisely.** *Recommendation:* for every real p ≥ 1: (a) for each t ≥ 0,
ω ↦ ‖(A(t), Φ(t))‖_{cov,−κ} is a.e.-measurable (R-011); (b) sup_{t ≥ 0} ∫⁻ ‖…‖^p dP < ∞ (the
constant C(A₀, Φ₀, κ, p) is just "some finite number", so finiteness is the content);
(c) limsup_{t→∞} ∫⁻ ‖…‖^p dP ≤ C(p) with C chosen before the probability space and the data.
The norm takes values in [0, ∞] (⊤ without a witness), so (b) also says it is finite a.s.

**Q10 — Item (i) for every right limit and every background.** *Recommendation:* item (i)
quantifies over every right limit (A⁺, Φ⁺) of (A, Φ) at t_m (item (ii) asserts one exists),
every flow B with `IsInitialClassFlow S κ T A⁺ B`, T = t_{m+1} − t_m, and every pair of kernels
for B (as R-024, R-028 (4), (9)); then: for every k forcings with `IsNoiseApprox` exist (for the
𝔤²- and V-parts of `shiftNoise W t_m`), and for all such forcings, for every k an ε-solution
exists, and every family of ε-solutions converges to s ↦ (A, Φ)(t_m + s) on (0, T] in
C⁰_t𝒞^{−κ}_x (R-028 (10), option 1).

## 4. Lean skeleton (elaborated in a scratch probe; not a candidate)

**Superseded (session 10, 2026-11-19)** by the candidate `formalization/candidates/MainSoft.lean.txt`
draft 1 (sha256 `c921d249…1648`), which implements the answers to Q1–Q12: `IsSYMHLimitOn` (item (i)
on one interval), `IsGlobalSYMHSol` (items (i)–(ii) in construction order, stopping times,
adaptedness, sure left-continuity with right limits in 𝒞^{−κ}; shared with `thm:global_hard`) and
`global_soft` (∀ S, ∀ᶠ ϰ, ∃ C, ∀ probability space, data, ∀ ρ ∈ 𝒫, ∃ (A, Φ, t_m), item (iii)).
The skeleton below is kept for the record.

Elaborates against `main` = `1251b0e` with `import YangMillsGlobal` and
`Mathlib.Probability.Process.Stopping`. Item (i) is factored out as a helper predicate for
readability; the candidate may inline it.

```lean
def ItemOne (S : YMHSetting n 𝔤 V) (κ : ℝ) (ρ : ℝ → ℝ) (T : ℝ)
    (Ap : TestDual (OneFormVal 𝔤)) (Φp : TestDual V) (w : ℝ → TestDual (NoiseSpace 𝔤 V))
    (A : ℝ → TestDual (OneFormVal 𝔤)) (Φ : ℝ → TestDual V) : Prop :=
  ∀ B, IsInitialClassFlow S κ T Ap B →
  ∀ q, IsCovHeatKernelCurv S S.bracket T B q →
  ∀ p, IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
    (∀ k : ℕ, ∃ ξε ζε,
      IsNoiseApprox ρ ((2 : ℝ) ^ (-(k : ℤ))) T q (fun t => noiseConn (w t)) ξε ∧
      IsNoiseApprox ρ ((2 : ℝ) ^ (-(k : ℤ))) T p (fun t => noiseHiggs (w t)) ζε) ∧
    ∀ (ξε : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (ζε : ℕ → ℝ → Torus2 → V),
      (∀ k : ℕ, IsNoiseApprox … (ξε k) ∧ IsNoiseApprox … (ζε k)) →
      (∀ k : ℕ, ∃ Aε Φε, IsSYMHEpsSol S κ T Ap Φp B (renormA S ρ (2 ^ (-k)))
          (renormPhi S ρ (2 ^ (-k))) (ξε k) (ζε k) Aε Φε) ∧
      ∀ Aε Φε, (∀ k : ℕ, IsSYMHEpsSol … (Aε k) (Φε k)) →
        ∀ a φ, (∀ k, ∀ t ∈ Set.Ioc 0 T, IsRepresentedBy (a k t) (Aε k t) ∧
            IsRepresentedBy (φ k t) (Φε k t)) →
          TendstoNegHolderUniformlyOn (-κ) (Set.Ioc 0 T) a A atTop ∧
            TendstoNegHolderUniformlyOn (-κ) (Set.Ioc 0 T) φ Φ atTop

def SoftSkeleton (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∃ C : ℝ → ℝ,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) [𝓕.IsRightContinuous]
    (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)), IsCylindricalWiener 𝓕 P W →
  ∀ A₀ Φ₀, A₀ ∈ negHolderSpace (-kappaOf ϰ) → Φ₀ ∈ negHolderSpace (-kappaOf ϰ) →
  ∃ (A : Ω → ℝ → TestDual (OneFormVal 𝔤)) (Φ : Ω → ℝ → TestDual V)
    (τ : ℕ → Ω → WithTop ℝ≥0),
    (∀ (t : ℝ≥0) (φ : testFunctions), Measurable[𝓕 t, borel (OneFormVal 𝔤)] (fun ω => A ω t φ) ∧
        Measurable[𝓕 t, borel V] (fun ω => Φ ω t φ)) ∧
    (∀ m, IsStoppingTime 𝓕 (τ m)) ∧ (∀ ω, τ 0 ω = 0) ∧
    (∀ᵐ ω ∂P, (∀ m, τ m ω < ⊤ ∧ τ m ω < τ (m + 1) ω) ∧ Tendsto (fun m => τ m ω) atTop (𝓝 ⊤)) ∧
    (∀ ω, A ω 0 = A₀ ∧ Φ ω 0 = Φ₀) ∧
    (∀ᵐ ω ∂P, IsLocBddNegHolder (-kappaOf ϰ) (A ω) ∧ IsLocBddNegHolder (-kappaOf ϰ) (Φ ω)) ∧
    -- item (ii)
    (∀ᵐ ω ∂P, ∀ m (s s' : ℝ≥0), τ m ω = s → τ (m + 1) ω = s' → ∃ Ap Φp,
        IsRightLimitNegHolder (-kappaOf ϰ) (A ω) s Ap ∧ IsRightLimitNegHolder (-kappaOf ϰ) (Φ ω) s Φp ∧
        InitialClass S (kappaOf ϰ) (s' - s) Ap Φp ∧
        ∃ g, IsGaugeActionConn S (kappaOf ϰ) g (A ω s) Ap ∧ IsGaugeActionHiggs S (kappaOf ϰ) g (Φ ω s) Φp) ∧
    -- item (i)
    (∀ ρ ∈ mollifierClass, ∀ᵐ ω ∂P, ∀ m (s s' : ℝ≥0), τ m ω = s → τ (m + 1) ω = s' →
      ∀ Ap Φp, IsRightLimitNegHolder (-kappaOf ϰ) (A ω) s Ap → IsRightLimitNegHolder (-kappaOf ϰ) (Φ ω) s Φp →
        ItemOne S (kappaOf ϰ) ρ (s' - s) Ap Φp (shiftNoise W (τ m) ω)
          (fun t => A ω (s + t)) (fun t => Φ ω (s + t))) ∧
    -- item (iii)
    ∀ p : ℝ, 1 ≤ p →
      (∀ t : ℝ, 0 ≤ t → AEMeasurable (fun ω => gaugeInvNorm S (kappaOf ϰ) (A ω t) (Φ ω t)) P) ∧
      (⨆ t ∈ Set.Ici (0 : ℝ), ∫⁻ ω, gaugeInvNorm S (kappaOf ϰ) (A ω t) (Φ ω t) ^ p ∂P) < ⊤ ∧
      limsup (fun t : ℝ => ∫⁻ ω, gaugeInvNorm S (kappaOf ϰ) (A ω t) (Φ ω t) ^ p ∂P) atTop ≤
        ENNReal.ofReal (C p)
```

(The `…` above abbreviate repeated arguments; the probe spells them out, with every `k`
annotated `k : ℕ` — otherwise Lean infers `k : ℤ` from the cast `(k : ℤ)`.)

## 5. Notes for the hard theorem (later)

- Same items (i)–(ii) (with t̃_m), same skeleton; prefix of R-027 (9) in full, since 𝖤 and
  T^{(1)}, T^{(2)} depend on γ₀, γ₁, r, ε₀, δ.
- Items (iii)–(v) (decomposition, uniform bounds for the smooth and rough parts) need Stream B.
- The proof (L15367) builds both theorems from one iteration scheme, so the two statements should
  share their item (i)–(ii) helper, if one is frozen.

## 6. Pitfalls (for the drafts and the audit)

- `∀ k` with `(2 : ℝ) ^ (-(k : ℤ))` elaborates `k : ℤ` unless annotated (seen in the probe).
- Adaptedness needs explicit Borel σ-algebras on the value spaces (`Measurable[𝓕 t, borel _]`);
  `OneFormVal 𝔤` and `V` carry no `MeasurableSpace` instance.
- Real-valued time `s + t` with `s : ℝ≥0`: coercions; check the shifted interval is (t_m, t_{m+1}].
- `gaugeInvNorm` is ℝ≥0∞-valued; `^ p` is `ENNReal.rpow`; the limsup bound compares with
  `ENNReal.ofReal (C p)`.
- The `rfl` bracket check (Playbook) for any formula; here mostly quantifier structure: the audit
  should check binder scopes (`∀ᵐ` vs `∀`, the position of `∃ C`).
