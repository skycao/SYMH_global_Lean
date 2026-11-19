# Independent pre-approval audit: Stream B, smooth-data quantities 𝖤, T^{(1)}, T^{(2)} and the global covariant Hölder norms (`StreamB.lean.txt`)

The Stream B orchestrator (Bjoern Bringmann's session) recorded this from the auditor's returned
report. The substance below is unchanged; the "Orchestrator note" at the end was added afterwards.

Date: 2026-11-18. Auditor: an independent Claude Opus 5.5 sub-agent. It did not write the
candidate. The audit was read-only: nothing in the repository was edited or staged. `git status
--short` was the same before and after (only `?? formalization/source-notes/stream-b.md`).
Scratch directory: `mktemp -d`, deleted at the end (confirmed). Lean ran only as
`nice -n 5 lake env lean <scratch file>`, one process at a time, five runs in all.

**Inputs (hashes recomputed):**
- Source `Yang-Mills_Global.tex`: sha256
  `ab21a814b667c66785da8e514a00086d4a6007a8ae492fdd0ccb8d0892e96b7c`. It matches the pin.
- Candidate `formalization/candidates/StreamB.lean.txt` (UNAPPROVED), draft 1: sha256
  `a24dc027e12a659a0da039ab26892cbdfb04fc5b6afbcfd795dc9e7904b8257d`. It matches. 113 lines.

**What the auditor read:**
- `AGENTS.md`.
- `source-notes/stream-b.md`. §1–§6 were treated as claims to check, and the "Author answers"
  Q1–Q9 as the design decisions (the future R-029).
- `RULINGS.md`: R-010, R-014, R-021, R-022, R-023, R-024, R-027 in full.
- Source passages: L1955–2005, L13265–13305, L13350–13378, L6240–6265, L2225–2252, L2488–2530,
  L2594–2640, L1090–1102.
- Frozen files:
  - `Setting/`: Curvature, TwoFormNorm, CovDivCurvature, CovD, OneFormVal, Torus2, TorusProj,
    TorusPartial, IsYMFlowOn, YMHSetting.
  - `Initial/`: IsSmoothYMFlowFrom, ExistsUniqueSmoothYMFlowFrom, CovHolderNorm,
    CovHolderNormCurv, CovHolderNormOf, CovDOneForm, InitialClass, and IsInitialClassFlowUnique
    (for its layout).
  - `Heat/`: IsCovHeatPropagation, IsCovHeatPropagationCurv, IsPropagationFrom.
  - `Params/`: KappaOf, ROf.
  - `Analysis/TestDual`.
- The `frozen-anchors.json` entry `existsUnique_isSmoothYMFlowFrom_v1`.
- `scripts/root_closure.py` and `scripts/check_lean_modules.py`.
- The audit `2026-11-18-preapproval-stream-e.md`, for the format.

**What the auditor ran:**
1. The exact candidate text, as a scratch `.lean`: exit 0, exactly two `sorry` warnings
   (`timeScale2_eq`, `timeScale_pos`).
2. A root-closure probe (`import YangMillsGlobal`, then `header.moduleNames`).
3. Two runs of the probe file: the candidate, plus extra imports in the root closure
   (`Params.KappaOf`, `Params.ROf`, Mathlib `Lebesgue.Basic`, `ContDiff.Comp`,
   `SpecialFunctions.Exp`), plus all the probes below. Exit 0, exactly two `sorry` warnings (the
   candidate's own bodies).
4. The same probe file with `#print axioms`. Every conditional proof uses only
   `[propext, Classical.choice, Quot.sound]`.

Nothing under `YangMillsGlobal/Proofs/` and no `ExistsUniqueSmoothYMFlowFrom` module was
imported. The root-closure probe confirms that this module is **not** in the root closure.

**Verdict: PASS WITH NOTES. No BLOCKING finding.**
- All five definitions are faithful to the source, to R-023 (1) and to the answers Q1–Q9.
- Every `rfl` bracket check passes.
- Both theorems have EXCESS 0, are not vacuous, and are TRUE conditionally on the statement of
  `existsUnique_isSmoothYMFlowFrom`:
  - `timeScale2_eq`: proved in full from that hypothesis.
  - `timeScale_pos`: proved from it plus two elementary analytic consequences of smoothness,
    which are stated explicitly and not proved.
- One FIX REQUIRED (cosmetic): three docstring lines are longer than 100 characters.

```text
DECLARATION_FIDELITY: PASS (all 7 declarations)
DRAFT_ALLOWLIST: PASS (exactly two `sorry`: bodies of `timeScale2_eq` (L79) and `timeScale_pos` (L87))
PROOF_STATUS: FROZEN_UNPROVED (timeScale2_eq, timeScale_pos, once frozen as DRAFT_SORRY)
```

| Declaration | Verdict |
|---|---|
| `covEnergy` | PASS (`rfl` against bracketed L1966–1967; `covEnergy S r γ₁ γ₂ 0 0 = 10` for γ₁, γ₂ > 0; junk for non-smooth A, F5) |
| `timeScale1` | PASS (`rfl` against bracketed L1990; both R-023 (1) drop-outs are explicit ⊤; flat-A value proved; ‖F‖ = ⊤ junk gives 0, unreachable) |
| `timeScale2` | PASS (`rfl` against bracketed L1995 with the witness infimum of Q7; ≤ 1 when a flow exists; ⊤ when none exists) |
| `timeScale2_eq` | PASS; EXCESS 0; TRUE conditionally (full conditional proof) |
| `timeScale_pos` | PASS; EXCESS 0; TRUE conditionally (proof modulo two stated analytic smoothness facts) |
| `globalCovHolderNormCurv` | PASS (`rfl`-unfolded to L13367 with Ψ_s = B(s), horizon (T¹ ∧ T²)(A, 0); ⊤ without a flow) |
| `globalCovHolderNorm` | PASS (same, L13371) |

## Check 1: source reconstruction

**𝖤 (L1965–1967).**
- Formula: 𝖤(A⁺, Φ⁺) = ‖F_{A⁺}‖²_{L²_x} + ‖Φ⁺‖^{γ₁}_{L⁴_x} + ‖Φ⁺‖^{γ₂}_{L^r_x} + 10.
- Norms are L^p over 𝕋² = (ℝ/2πℤ)² with dx. The source does not normalise dx; Q4 chooses
  Lebesgue measure, total mass (2π)².
- |F| is the two-form norm with the ½ of L2606, (½ Σ_{ij}|F_ij|²)^{1/2}. |Φ| is the norm of V.
- Parameters: γ₁ > 4 > γ₂ = 3 (L1969, L2524); r = ϰ^{−128} ≫ 1.

**T^{(1)} (L1988–1992).**
- Formula: min{ε₀‖F_{A⁺}‖^{−1}_{L²} log(‖F_{A⁺}‖_{L²} ∨ 2), ‖Φ⁺‖^{−γ₀}_{L^r}, δ_step, ε₀}.
- ∨ is max and log is the natural log. 0 < ε₀ ≤ 10^{−10}, 0 < δ_step ≤ T₀, γ₀ > 2.
- R-023 (1): a term that is +∞ (F = 0, or Φ = 0) drops out of the minimum.

**T^{(2)} (L1994–1996).**
- Formula: inf{t > 0 : 2‖∇^*_{B⁺}F_{B⁺}‖²_{L²_{t,x}([0,t])} ≥ ε₀ t^{−1} log(t^{−1})}.
- B⁺ is the YM gradient flow ∂_t B = −∇_B^*F_B (L1098) starting from A⁺.
- ‖·‖²_{L²_{t,x}([0,t])} = ∫_0^t ∫_{𝕋²} |∇^*F(s,x)|² dx ds, with the one-form norm
  |C|² = Σ_j|C_j|² (L2601–2602).
- (∇_A^*F)_i = −∇_A^j F_{ji} (L2632).

**Global norms (L13366–13372).**
- ‖A⁻‖_{𝒞^α_{A⁺,F}} = sup_{0≤m≤1} sup_{s∈(0,(T¹∧T²)(A⁺)]} (s^{(−α+m)/2} ∧ 1)
  ‖∇^{(m)}_{Ψ_s(A⁺)} e^{sΔ^F_{A⁺}} A⁻‖_{L^∞}.
- Ψ_s(A⁺) = B⁺(s) (R-022 (10), R-023 (2)).
- e^{sΔ^F_{A⁺}} is the propagation (∂_t − Δ_{B⁺} − 2F_{B⁺})u = 0, u(0) = A⁻, taken relative to B⁺
  (notation:linear-propagation, R-021 (1)).
- ∇^{(1)} is the literal sum Σ_i ‖∇_i·‖_{L^∞} (R-022 (1)), acting componentwise on one-forms
  (R-022 (2)).
- The Higgs version is the same with e^{sΔ_{A⁺}}.
- (T¹∧T²)(A⁺) = (T¹∧T²)(A⁺, 0) (L13285, R-023 (1)).

**Do L1995 and L13283 agree?** Yes, exactly, factor 2 included.
- Under the frozen conventions (twoFormNorm with ½; covDivCurvature (∇^*F)_i = −Σ_j ∇_j F_{ji};
  IsYMFlowOn ∂_tB = −∇^*F), the first variation of the curvature is δF_{jk} = ∇_jC_k − ∇_kC_j.
  Then:
  - d/dε ½‖F‖² = ½ Σ_{jk}⟨F_{jk}, ∇_jC_k − ∇_kC_j⟩ (with the ½ of the two-form inner product)
  - = Σ_{jk}⟨F_{jk}, ∇_jC_k⟩
  - = −Σ_{jk}⟨∇_jF_{jk}, C_k⟩
  - = ⟨∇^*F, C⟩.
- This step uses integration by parts on 𝕋² and the skew-adjointness of ad, which follows from
  `inner_Ad` along exp(tX) ∈ G.
- Along the flow, therefore, d/dt ‖F_B‖² = −2‖∇_B^*F_B‖², so
  ‖F_A‖² − ‖F(Ψ_t A)‖² = 2∫_0^t‖∇^*F‖².
- The two forms agree. The identity is a proof obligation (F4).

**Other differences between L1986–1998 and L13276–13286:**
- (a) L13277 drops "0 <" on ε₀ and δ_step. Immaterial.
- (b) L13285 states "T^{(i)}(A) := T^{(i)}(A, 0)" explicitly.
- (c) L13281: T¹ is identical.
- (d) `rmk:tau_lower_bound` says the right side "turns negative at t = 1". It is 0 at t = 1 and
  negative for t > 1, so t = 1 always satisfies the condition and T² ≤ 1. Harmless.

Nothing else differs.

## Check 2: fidelity

- **R-023 (1).**
  - Both drop-out terms are explicit `if … = 0 then ⊤` branches (Q3), so Lean's `0⁻¹ = 0` and the
    real `0^(−γ₀) = 0` are never reached.
  - `timeScale1 … A 0` simplifies to the minimum without the L^r term, for every r and γ₀
    (`au_T1_zeroHiggs`).
  - The curvature drop-out tests ‖F_A‖_{L²} = 0. For smooth A this is equivalent to F_A ≡ 0,
    since F_A is continuous and Haar measure has full support.
- **"T^{(i)}(A) := T^{(i)}(A, 0)".** The horizon is
  `min (timeScale1 S ε₀ δ r γ₀ A 0) (timeScale2 S ε₀ A)`. ✓
- **Horizon `.toReal`.** min ≤ T¹ ≤ `ofReal ε₀` < ⊤, so the conversion loses nothing
  (`au_horizon_ne_top`).
- **ℝ≥0∞ comparison.**
  - `ofReal x ≤ 2∫⁻…` is equivalent to the real inequality whenever the left side of the source
    inequality is finite.
  - For t ≥ 1, x ≤ 0, so `ofReal x = 0` and the condition holds. The real inequality also holds
    there, since its left side is ≥ 0 ≥ its right side. ✓
  - For t ∈ (0, 1) the two agree.
- **Intervals.** `Set.Icc 0 t` is literally [0, t] (L1995). The time integral is `volume` on ℝ and
  the inner one is `volume` on `Torus2`. ✓
- **L^r exponent.** `ENNReal.ofReal r`. For r = `rOf ϰ` > 1 this is literal; junk only for r ≤ 0
  (check 5).
- **Witness infima.** `timeScale2` and both norms take ⨅ over B with `IsSmoothYMFlowFrom S A B`
  (Q6, Q7), so each is ⊤ when there is no flow (proved).
- **κ and α.** The order `covHolderNorm(Curv) … act κ α T B _` matches A-009 and `InitialClass`
  (`κ (-κ)`). κ is the class parameter of `IsPropagationFrom`; α is the weight exponent. The
  source's α < 1 is not imposed in the definition, which matches the R-024 (5) practice.
- **Pointwise norms (Q4).** The two-form norm is used for F and the `PiLp 2` one-form norm
  (`‖·‖ₑ`) for ∇^*F. ✓
- **Q5, Q9.** γ₂ is explicit and there is no helper definition. ✓

## Check 3: `rfl` bracket and parse checks (all elaborated)

```lean
noncomputable def auF (A) : ℝ≥0∞ :=
  eLpNorm (fun x => twoFormNorm (curvature S A x)) (2 : ℝ≥0∞) volume
noncomputable def auEnergy (r γ₁ γ₂ : ℝ) (A) (Φ : Torus2 → V) : ℝ≥0∞ :=
  ((((auF S A) ^ (2 : ℕ)) + ((eLpNorm Φ (4 : ℝ≥0∞) volume) ^ γ₁))
    + ((eLpNorm Φ (ENNReal.ofReal r) volume) ^ γ₂)) + (10 : ℝ≥0∞)
example : covEnergy S r γ₁ γ₂ A Φ = auEnergy S r γ₁ γ₂ A Φ := rfl

noncomputable def auT1 (ε₀ δ r γ₀ : ℝ) (A) (Φ) : ℝ≥0∞ :=
  min (if auF S A = 0 then (⊤ : ℝ≥0∞)
       else ENNReal.ofReal ((ε₀ * ((auF S A).toReal)⁻¹) *
         Real.log (max ((auF S A).toReal) 2)))
    (min (if eLpNorm Φ (ENNReal.ofReal r) volume = 0 then (⊤ : ℝ≥0∞)
          else ((eLpNorm Φ (ENNReal.ofReal r) volume) ^ (-γ₀)))
      (min (ENNReal.ofReal δ) (ENNReal.ofReal ε₀)))
example : timeScale1 S ε₀ δ r γ₀ A Φ = auT1 S ε₀ δ r γ₀ A Φ := rfl

noncomputable def auI (B) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Set.Icc (0 : ℝ) t, (∫⁻ x, ((‖covDivCurvature S (B s) x‖ₑ) ^ (2 : ℕ)))
def auCond (ε₀ : ℝ) (B) (t : ℝ) : Prop :=
  (0 < t) ∧ (ENNReal.ofReal ((ε₀ * t⁻¹) * Real.log (t⁻¹)) ≤ ((2 : ℝ≥0∞) * auI S B t))
noncomputable def auT2of (ε₀ : ℝ) (B) : ℝ≥0∞ :=
  ⨅ (t : ℝ), ⨅ (_ : auCond S ε₀ B t), ENNReal.ofReal t
noncomputable def auT2 (ε₀ : ℝ) (A) : ℝ≥0∞ :=
  ⨅ (B : ℝ → Torus2 → OneFormVal 𝔤), ⨅ (_ : IsSmoothYMFlowFrom S A B), auT2of S ε₀ B
example : timeScale2 S ε₀ A = auT2 S ε₀ A := rfl
-- right side of `timeScale2_eq`, verbatim, is auT2of; and its conclusion is defeq:
example (B) : (⨅ (t : ℝ) (_ : 0 < t ∧ ENNReal.ofReal (ε₀ * t⁻¹ * Real.log t⁻¹) ≤
    2 * ∫⁻ s in Set.Icc (0 : ℝ) t, ∫⁻ x, ‖covDivCurvature S (B s) x‖ₑ ^ 2),
    ENNReal.ofReal t) = auT2of S ε₀ B := rfl
example (hB : IsSmoothYMFlowFrom S A B) : timeScale2 S ε₀ A = auT2of S ε₀ B :=
  timeScale2_eq S ε₀ hB
```

Both global norms unfold by `rfl` to the fully written weighted quantity of L13367 / L13371:

```text
⨅ B (_ : IsSmoothYMFlowFrom S A B), ⨅ u (_ : IsCovHeatPropagationCurv S act κ (min (auT1 … A 0) (auT2 … A)).toReal B u₀ u),
  max (⨆ s ∈ Ioc 0 T, ofReal (min (s^(-α/2)) 1) * ⨆ x, ‖u s x‖ₑ)
      (⨆ s ∈ Ioc 0 T, ofReal (min (s^((-α+1)/2)) 1) * ∑ i, ⨆ x, ‖covDOneForm act (B s) i (u s) x‖ₑ)
```

The Higgs version is the same, with `IsCovHeatPropagation act κ` and `covD act (B s) i (v s)`.

**Parse conclusions:**
- `Real.log t⁻¹` is `Real.log (t⁻¹)`.
- In the proof-binder type, `∧` scopes over `≤`, and `2 * ∫⁻ s …, ∫⁻ x, ‖…‖ₑ ^ 2` is
  `2 * (∫⁻ s, (∫⁻ x, ‖…‖ₑ ^ 2))`, closed by the parenthesis.
- In 𝖤, `^ 2` is the ℕ power.
- No binder body absorbs a trailing `+`.

## Check 4: concrete-value probes (all proved, no `sorry`)

| Probe | Statement |
|---|---|
| `au_T1_zeroHiggs` | `timeScale1 S ε₀ δ r γ₀ A 0 = min (if auF S A = 0 then ⊤ else ofReal (…)) (min (ofReal δ) (ofReal ε₀))`, for all r, γ₀ |
| `au_curv_zero` | `curvature S 0 x = 0` |
| `au_T1_flat` | `timeScale1 S ε₀ δ r γ₀ 0 0 = min (ofReal δ) (ofReal ε₀)` |
| `au_energy_zero` | `0 < γ₁ → 0 < γ₂ → covEnergy S r γ₁ γ₂ 0 0 = 10` |
| `au_energy_zero_gamma1_zero` | `0 < γ₂ → covEnergy S r 0 γ₂ 0 0 = 11` (ℝ≥0∞ convention 0^0 = 1; outside γ₁ > 4) |
| `au_T2_le_one` | `IsSmoothYMFlowFrom S A B → timeScale2 S ε₀ A ≤ 1` (witness t = 1, log 1 = 0) |
| `au_T2_top`, `au_normCurv_top`, `au_norm_top` | no smooth flow from A ⇒ `timeScale2` and both global norms are ⊤ |
| `au_smooth_of_flow` | `IsSmoothYMFlowFrom S A B → ContDiff ℝ ⊤ (A ∘ torusProj)` (restrict `ContDiffOn` on `Ici 0 ×ˢ univ` to the slice s = 0) |
| `au_nonsmooth_T2_top` | ¬ smooth A ⇒ `timeScale2 S ε₀ A = ⊤` |
| `au_horizon_ne_top` | `min (timeScale1 … A 0) (timeScale2 S ε₀ A) ≤ ofReal ε₀` |

## Check 5: junk values and degeneracies

| Situation | Value | Reachable from `thm:global_hard` (iv)/(v)? |
|---|---|---|
| ‖F_A‖_{L²} = ⊤ | T¹ = 0 (`au_T1_curv_top`, proved) | No: only for non-smooth A, and then the norms are ⊤ (no flow). It is the natural limit ε₀ log F / F → 0. |
| A non-smooth | `timeScale2` = ⊤; norms = ⊤; but `covEnergy` and T¹ use `torusPartial` (Mathlib `deriv` junk 0), so 𝖤 can be a finite junk value | (v) no, because ⊤ would break the bound. (iv) **only if the theorem forgets to assert smoothness of A^{+,mod}(t_m)** (F5). |
| ε₀ ≤ 0 | T¹ = 0, so horizon = 0 (`au_T1_eps_nonpos`, proved); `covHolderNormOf D α 0 v = 0` (proved), so norms ∈ {0, ⊤}; also T² = 0 when a flow exists (not proved, elementary) | No: R-027 (8), ε₀ ∈ (0, 10^{−10}]. |
| δ ≤ 0 | T¹ = 0, horizon 0 | No: `∀ᶠ δ in 𝓝[>] 0`. |
| r ≤ 0 | `eLpNorm _ 0 = 0`: ⊤ branch in T¹, and contributes 0 to 𝖤 | No: r = ϰ^{−128} > 1. |
| γ₁ = 0 or γ₂ = 0 | 0^0 = 1 (proved) | No: γ₁ > 4, γ₂ = 3. |
| Φ not in L^r (impossible for smooth Φ) | ⊤^{−γ₀} = 0 | No. |

## Check 6: theorems

### `timeScale2_eq` (L73–79)

| Binder | Bin | Citation |
|---|---|---|
| `S : YMHSetting n 𝔤 V` | STANDING | Setting 1.1, A-003 |
| `ε₀ : ℝ` | TYPING | parameter, R-027 (9) |
| `{A}` | TYPING | A⁺ (L1987) |
| `{B}` | RULED | witness, R-029 Q7 (pattern R-022 (9)) |
| `hB : IsSmoothYMFlowFrom S A B` | RULED | R-029 Q7; R-023 (2), (3); A-010 |
| conclusion | RULED | R-029 Q7 (the definite article "the YM gradient flow", L1997) |

- **EXCESS: 0.**
- **Missing hypotheses: none.** No `hA` is needed, because smoothness of A follows from `hB`
  (`au_smooth_of_flow`).
- **Truth: TRUE conditionally.** The full conditional proof elaborates:

```lean
theorem au_timeScale2_eq_cond (ε₀ : ℝ) {A} {B} (hB : IsSmoothYMFlowFrom S A B)
    (hEU : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) →
      (∃ B, IsSmoothYMFlowFrom S A B) ∧
        ∀ B B', IsSmoothYMFlowFrom S A B → IsSmoothYMFlowFrom S A B' →
          ∀ t ∈ Set.Ici (0 : ℝ), B t = B' t) :
    timeScale2 S ε₀ A = ⨅ (t : ℝ) (_ : 0 < t ∧ ENNReal.ofReal (ε₀ * t⁻¹ * Real.log t⁻¹) ≤
          2 * ∫⁻ s in Set.Icc (0 : ℝ) t, ∫⁻ x, ‖covDivCurvature S (B s) x‖ₑ ^ 2),
        ENNReal.ofReal t := by
  have hU := (hEU (au_smooth_of_flow S hB)).2
  have key : ∀ B', IsSmoothYMFlowFrom S A B' → auT2of S ε₀ B' = auT2of S ε₀ B := by
    intro B' hB'
    have hI : ∀ t, auI S B' t = auI S B t := fun t =>
      setLIntegral_congr_fun measurableSet_Icc (fun s hs => by rw [hU B' B hB' hB s hs.1])
    simp only [auT2of, auCond, hI]
  show auT2 S ε₀ A = auT2of S ε₀ B
  exact le_antisymm (iInf₂_le B hB) (le_iInf₂ fun B' hB' => (key B' hB').ge)
```

The statement is not vacuous: by the existence half, a witness exists for every smooth A. It is
not provable without uniqueness, so `DRAFT_SORRY` is justified.

### `timeScale_pos` (L84–87)

| Binder | Bin | Citation |
|---|---|---|
| `S` | STANDING | A-003 |
| `{ε₀ δ : ℝ}` | TYPING | parameters, R-027 (9) |
| `(r γ₀ : ℝ)` | TYPING | irrelevant at Φ = 0 (proved) |
| `hε₀ : 0 < ε₀` | SOURCE | L1987 "0 < ε₀" |
| `hδ : 0 < δ` | SOURCE | L1987 "0 < δ_step" |
| `{A}` | TYPING | |
| `hA : ContDiff ℝ ⊤ (A ∘ torusProj)` | SOURCE | L1987 / L13366 "smooth connection" (same form as A-010) |
| conclusion | RULED | R-029 Q8. Source support: T¹ evidently positive; T² ≥ ε₀(‖F‖∨2)^{−2}log(‖F‖∨2) > 0 (`e:timestep2_lower_bound`, L13297–13299) |

- **EXCESS: 0.** The upper bounds ε₀ ≤ 10^{−10} and δ ≤ T₀ are omitted, which makes the statement
  stronger; it is still true.
- **Truth: TRUE conditionally.** Proved, with `#print axioms` clean, from three hypotheses:
  - the statement of `existsUnique_isSmoothYMFlowFrom`;
  - (i) `auF S A ≠ ⊤`;
  - (ii) for the flow B, ∃ C < ⊤ with ∫⁻ x, ‖∇^*F_{B(s)}‖ₑ² ≤ C on s ∈ [0, 1].
- Facts (i) and (ii) are elementary consequences of smoothness, but they were not proved:
  - (i): curvature is continuous on compact 𝕋², use `eLpNorm_le_of_ae_bound` on finite measure.
  - (ii): ∇^*F_{B(s)} is built from spatial derivatives up to order 2 of the `ContDiffOn` map on
    `Ici 0 ×ˢ univ`, hence continuous and bounded on [0, 1] × [0, 2π]². This needs
    torusProj(z + t e_j) = torusProj z + Pi.single j ↑t to identify `torusPartial` with `fderiv`
    of the lift.
- The key pieces:

```lean
theorem au_T1_pos (r γ₀) (hε₀ : 0 < ε₀) (hδ : 0 < δ) (hF : auF S A ≠ ⊤) :
    0 < timeScale1 S ε₀ δ r γ₀ A 0   -- proved
theorem au_T2of_pos (hε₀ : 0 < ε₀) (B) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∫⁻ x, ‖covDivCurvature S (B s) x‖ₑ ^ 2 ≤ C) :
    0 < auT2of S ε₀ B   -- proved
    -- t₀ := min (exp (−1)) (ε₀/(2c+1)), c = C.toReal; for t < t₀ the condition would give
    -- ε₀ t⁻¹ ≤ ε₀ t⁻¹ log t⁻¹ ≤ 2 * C * t ≤ 2c, contradicting ε₀ t⁻¹ > 2c+1
theorem au_timeScale_pos_cond … (hEU …) (hF …) (hbd …) :
    0 < min (timeScale1 S ε₀ δ r γ₀ A 0) (timeScale2 S ε₀ A) := by
  obtain ⟨B, hB⟩ := (hEU hA).1; obtain ⟨C, hC, hCb⟩ := hbd B hB
  refine lt_min (au_T1_pos S r γ₀ hε₀ hδ hF) ?_
  rw [au_timeScale2_eq_cond S ε₀ hB hEU]; exact au_T2of_pos S hε₀ B C hC hCb
```

## Check 7: usability (elaborates, no type mismatch)

```lean
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ϰ γ₀ γ₁ ε₀ δ : ℝ)
    (Ap : ℕ → Ω → Torus2 → OneFormVal 𝔤) (Φp : ℕ → Ω → Torus2 → V)
    (Am : ℕ → Ω → TestDual (OneFormVal 𝔤)) (Φm : ℕ → Ω → TestDual V) : Prop :=
  (∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
    ∫⁻ ω, covEnergy S (rOf ϰ) γ₁ 3 (Ap m ω) (Φp m ω) ^ p ∂P ≤ ENNReal.ofReal C) ∧
  (∀ p : ℝ, 1 ≤ p → ∃ C : ℝ,
    (⨆ m ≥ 1, ∫⁻ ω, globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ) ε₀ δ
        (rOf ϰ) γ₀ (Ap m ω) (Am m ω) ^ p ∂P) +
    (⨆ m ≥ 1, ∫⁻ ω, globalCovHolderNorm S ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
        (kappaOf ϰ) (-kappaOf ϰ) ε₀ δ (rOf ϰ) γ₀ (Ap m ω) (Φm m ω) ^ p ∂P) ≤ ENNReal.ofReal C)
```

- E = 𝔤 meets `InnerProductSpace` for `covHolderNormCurv`, and `coeLM ∘ ρStar : 𝔤 →ₗ V →ₗ V`
  fits `covHolderNorm`.
- The parentheses around each `⨆ m ≥ 1, …` are needed. Without them the first body absorbs
  `+ ⨆ …` (F7).

## Check 8: hygiene

- Module form is correct: `module`, `public import`s, `@[expose] public section`.
- Every import is in the root closure. The three Mathlib modules `LpSeminorm.Basic`,
  `SpecialFunctions.Log.Basic` and `Pow.NNReal` are confirmed in `header.moduleNames` of
  `import YangMillsGlobal`. All frozen imports are root-imported.
- No `DRAFT_SORRY` anchor or provider is imported. The provider of A-010's theorem is
  `YangMillsGlobal.Proofs.Initial.…`.
- No forbidden construct (`grep -w` is empty). Exactly two `sorry`. 113 lines.
- The docstring line citations (L1965–1967, L1986–1998, L1988–1992, L1994–1996, L13363–13373,
  L13366–13368, L13370–13372, L2601, L2606) are all correct.
- Three lines are longer than 100 characters: L58 (107), L81 (103), L92 (105). See F1.

## Findings

- **F1 (FIX REQUIRED, cosmetic).** Docstring lines L58, L81 and L92 are longer than 100
  characters. Fix: rewrap them; no change to any declaration.
- **F2 (NOTE): R-029 is not recorded yet.** The candidate cites R-029, but `RULINGS.md` stops at
  R-028, and `source-notes/stream-b.md` is untracked, so the author answers have no GitHub trace.
  Fix: reserve R-029 and record it with the author's words and a trace before approval, per the
  landing protocol of `CONTRIBUTING.md` §4.1.
- **F3 (NOTE): the Q8 rationale is slightly off.** The source notes say positivity "also needs the
  flow uniqueness". Uniqueness is one route, the one used in the conditional proof. Another route
  is existence plus a bound uniform over all flows from the energy identity,
  2∫_0^t‖∇^*F_B‖² ≤ ‖F_A‖², which gives the explicit bound of `e:timestep2_lower_bound`. Either
  way `DRAFT_SORRY` is right. Fix: none to the statement; correct the wording in the records if
  wanted.
- **F4 (NOTE): proof obligations owed.**
  - (a) The energy identity ‖F_A‖² − ‖F(Ψ_tA)‖² = 2∫_0^t‖∇^*F‖². The paper's arguments (L13283,
    `rmk:tau_lower_bound`, `le:tau_smallness`) use the L13283 form, so the proofs will need this
    identity as a lemma. It holds under the frozen conventions (check 1).
  - (b) The two smoothness facts (i) and (ii) of check 6.
  - Fix: record both in `PROGRESS.md` as owed lemmas.
- **F5 (NOTE, for the theorem drafting).** `covEnergy` and `timeScale1` take finite junk values
  for non-smooth A, through Mathlib's `deriv` = 0 inside `torusPartial`. Item (iv) would be
  weakened if A^{+,mod}(t_m) or Φ^{+,mod}(t_m) were not asserted smooth. Item (v) cannot be
  weakened this way, because the norms are ⊤ there. Fix: `thm:global_hard` must assert
  `ContDiff ℝ ⊤ (A⁺ ∘ torusProj)` and smoothness of Φ⁺ for the smooth parts (source (iii),
  `defn:L_admissible`).
- **F6 (NOTE): no witness-independence theorem for the global norms.** Unlike `timeScale2_eq`, the
  norms have no `_eq` companion. Independence follows from uniqueness in the same way, because the
  frozen norms read B only at s ∈ (0, T]. It is not needed for the statements, since an inf ≤ each
  witness value and they are equal by uniqueness. Fix: optional, if the theorem proofs want it.
- **F7 (NOTE, theorem stage).** In item (v), `⨆ m ≥ 1, E[…] + ⨆ m ≥ 1, E[…]` needs parentheses
  around each supremum (check 7).
- **F8 (NOTE): file layout at the freeze.**
  - Split into five definition files (`@[expose] public section`) and two theorem files in the
    DRAFT layout of `IsInitialClassFlowUnique.lean`: plain `public section`, `FROZEN_ANCHOR_*`
    markers, each file importing only the anchors it needs.
  - The future proofs of both theorems must wait until `existsUnique_isSmoothYMFlowFrom` is
    PROVED (HARD RULE 4).

**EXCESS counts: `timeScale2_eq` 0, `timeScale_pos` 0. Truth judgement:**
- `timeScale2_eq`: TRUE (conditional proof complete).
- `timeScale_pos`: TRUE (conditional proof complete modulo two elementary smoothness facts).
- Neither is vacuous.

**Probes (all in the deleted scratch directory):**
1. `StreamB.lean`: exact candidate.
2. `Closure.lean`: root-closure membership.
3. `Probe.lean`: candidate + probes (two runs).
4. `Probe2.lean`: `Probe.lean` + `#print axioms` and `#check`.

The scratch directory was deleted (confirmed). `git status --short` is unchanged
(`?? formalization/source-notes/stream-b.md` only), and the candidate sha256 is unchanged after
the audit.

## Orchestrator note (after the audit)

- **F1 applied (draft 2).** Four docstring line breaks changed (the three lines named, plus the
  line after L92, which the rewrap pushed to 104 characters). `diff` shows that only line breaks
  changed; the two files are identical after removing spaces and newlines. Draft 2 elaborates
  with exactly the two `sorry` warnings and has no line over 100 characters (counted in
  characters). Draft 2: `formalization/candidates/StreamB.lean.txt`, 114 lines, sha256
  `c69c6dcf4ee4b1ad45b09028e56fa56d3aaeb45249552119d6052dd205d4ef1c`. Draft 1 is kept as
  `StreamB.draft1.lean.txt` (`a24dc027…257d`). As for the docstring-only edits of A-010, no delta
  re-audit is needed beyond this `diff` and elaboration check.
- **F2:** open. The ruling is to be reserved on #11 and its trace posted from the author's account
  before approval. Renumbered on 2026-11-19: PR #40 (lead orchestrator, main theorems) took R-029
  and A-014, so the ruling is **R-030** and the approval **A-015**; "R-029" in the report above
  means R-030.
- **Draft 3 (renumbering only, 2026-11-19).** Bjoern Bringmann approved draft 2 in session, but its
  docstrings cite "R-029" (ten occurrences). Draft 3 replaces each with "R-030" and changes
  nothing else (`diff` checked: only those ten tokens; elaborates with exactly the two `sorry`
  warnings; no line over 100 characters). Draft 3: 114 lines, sha256
  `5f4d1106f7af8e4d26b3119bbd2d318b7e461d80a540d5a9fb3a4d61259d7bb0`. Draft 2 is kept as
  `StreamB.draft2.lean.txt`. No delta re-audit is needed beyond this check.
- **F3:** applied. The Q8 answer in `source-notes/stream-b.md` now names both routes.
- **F4, F6:** to be recorded in `PROGRESS.md` at landing (owed lemmas; optional companion).
- **F5, F7:** carried to the theorem drafting.
- **F8:** to be followed at the freeze.
- Spot checks by the orchestrator: hash `a24dc027…257d` and the three long lines (L58, L81, L92,
  in characters) confirmed independently.
