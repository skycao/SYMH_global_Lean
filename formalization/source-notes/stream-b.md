# Smooth-data quantities: source notes (Stream B, #17)

Status: research notes, 2026-11-18, Stream B orchestrator session (Bjoern Bringmann; claim on
[#17](https://github.com/skycao/SYMH_global_Lean/issues/17#issuecomment-6997731196), R-026).
Evidence only: nothing here is approved or frozen. I read the source passages against the pinned
source (sha256 `ab21a814…e96b7c`). The Lean sketches in §4 elaborate, together with three sanity
`example`s, in a scratch probe against the frozen library at `main` = `1251b0e`
(`nice -n 5 lake env lean`; no errors; probe outside the repository). Design items refer to
`formalization/PHASE2-DESIGN.md`: 15 (𝖤), 16 (T^{(1)}, T^{(2)} and the global covariant Hölder norms).

Proposed as one layer, **B1**: the curvature norm ‖F_A‖_{L²} (helper), 𝖤, T^{(1)}, T^{(2)}, and the
two global covariant Hölder norms, plus a positivity theorem for the time scales (Q8). After the
author answers (end of §5), B1 has 5 definitions (no helper; T^{(2)} a function of A⁺) and 2
`DRAFT_SORRY` theorems (`timeScale2_eq`, positivity).

## 1. Source passages

| Object | Source | Text (paraphrased; macros expanded) |
|---|---|---|
| Monotone quantity 𝖤 | L1965–1967 (`main:eq-covariant-energy`); L1969 | 𝖤(A⁺, Φ⁺) := ‖F_{A⁺}‖²_{L²_x} + ‖Φ⁺‖_{L⁴_x}^{γ₁} + ‖Φ⁺‖_{L^r_x}^{γ₂} + 10, with r ≫ 1 (`e:small_constants`) and γ₁ > 4 > γ₂ = 3 (`e:constants_global_iteration`) |
| Time scales | L1986–1998 (`main:def-time-scales`) | A⁺ : 𝕋² → 𝔤², Φ⁺ : 𝕋² → V smooth; 0 < ε₀ ≤ 10^{−10}, 0 < δ_step ≤ T₀. T^{(1)}(A⁺, Φ⁺) := min{ε₀‖F_{A⁺}‖_{L²}^{−1} log(‖F_{A⁺}‖_{L²} ∨ 2), ‖Φ⁺‖_{L^r}^{−γ₀}, δ_step, ε₀}; T^{(2)}(A⁺, Φ⁺) = T^{(2)}(A⁺) := inf{t > 0 : 2‖∇_{B⁺}^* F_{B⁺}‖²_{L²_{t,x}([0,t])} ≥ ε₀ t^{−1} log(t^{−1})}, B⁺ the YM gradient flow from A⁺; γ₀ > 2 |
| Time scales, restated | L13276–13286 (`defn:tau`) | T^{(1)} identical. **T^{(2)}(A) := inf{t > 0 : ‖F_A‖²_{L²} − ‖F(Ψ_t(A))‖²_{L²} ≥ ε₀ t^{−1} log t^{−1}}** (another form, Finding 1); "T^{(i)}(A) := T^{(i)}(A, 0)" (= R-023 (1)) |
| Well-definedness remark | L13289–13300 (`rmk:tau_lower_bound`) | the left side increases from 0, the right side decreases from ∞ and is negative for t > 1; lower bound T^{(2)}(A) ≥ ε₀(‖F_A‖ ∨ 2)^{−2} log(‖F_A‖ ∨ 2) |
| Global covariant Hölder norms | L13363–13373 (`defn:covariant_Holder_global`) | for α < 1: ‖A⁻‖_{𝒞^α_{A⁺,F}} := sup_{0≤m≤1} sup_{s ∈ (0, (T^{(1)} ∧ T^{(2)})(A⁺)]} (s^{(−α+m)/2} ∧ 1)‖∇^{(m)}_{Ψ_s(A⁺)} e^{sΔ^F_{A⁺}} A⁻‖_{L^∞}; the same for Φ⁻ with e^{sΔ_{A⁺}}. L13361: "a special case of the norm from `defn:covariant_Holder` since the time is always taken to be T^{(1)} ∧ T^{(2)}" |
| Use in `thm:global_hard` | L2229–2248, items (iv), (v) | sup_m 𝔼[𝖤(A^{+,mod}(t_m), Φ^{+,mod}(t_m))^p] ≤ C(A₀, Φ₀, κ, p), limsup ≤ C(κ, p); sup_m 𝔼[‖A^{−,mod}(t_m)‖^p_{𝒞^{−κ}_{A^{+,mod}(t_m),F}}] + sup_m 𝔼[‖Φ^{−,mod}(t_m)‖^p_{𝒞^{−κ}_{A^{+,mod}(t_m)}}] ≤ C(κ, p) |

Rulings that already fix the reading: R-022 (10) and R-023 (2), (3) (Ψ_s(A⁺) = B⁺(s), with B⁺ the
smooth YM flow on [0, ∞)); R-023 (1) (Φ omitted means Φ = 0, and the L^r term and the curvature term
each drop out of the minimum, because they are +∞); R-027 (7)–(9) (parameters as explicit real
arguments; T₀ drops out of the statements; the theorem prefix).

## 2. Objects used and the frozen API

| Source | Frozen Lean |
|---|---|
| F_A (smooth A), pointwise two-form norm \|F\| (L2606) | `curvature S A x : Fin 2 → Fin 2 → 𝔤`, `twoFormNorm` |
| ∇_B^* F_B, one-form norm (L2601, L2632) | `covDivCurvature S (B s) x : OneFormVal 𝔤` (a `PiLp 2`, so `‖·‖` is the one-form norm) |
| B⁺ = Ψ(A⁺) | `IsSmoothYMFlowFrom S A B` (A-010); ∃! is `existsUnique_isSmoothYMFlowFrom` (`DRAFT_SORRY`, never imported) |
| e^{sΔ^F_{A⁺}}, ∇_{Ψ_s(A⁺)}, weights, sup over m ≤ 1 | `covHolderNormCurv S act κ α T B u₀` (A-009): exactly the weighted quantity of L13367 with ∇ = `covDOneForm act (B s)`; ⊤ when no propagation exists |
| e^{sΔ_{A⁺}} on Φ⁻ | `covHolderNorm act κ α T B v₀` (A-009); in the theorem act = `(ContinuousLinearMap.coeLM ℝ).comp S.ρStar` (as `InitialClass`) |
| r, κ | `rOf ϰ`, `kappaOf ϰ` (A-012) |
| 𝕋², dx | `Torus2`, `volume` (product Haar = Lebesgue on (ℝ/2πℤ)², total mass (2π)²) |

Mathlib: `MeasureTheory.eLpNorm` (values in ℝ≥0∞; needs no measurability or integrability),
`ENNReal.rpow` (`ENNReal.zero_rpow_of_neg`: 0^y = ⊤ for y < 0), `MeasureTheory.lintegral` (`∫⁻`),
`ENNReal.ofReal`, `ENNReal.toReal`, `Real.log`, `iInf` over a proof binder (as in A-009/A-011).

## 3. Key findings

1. **Two forms of T^{(2)} in the source.** L1995 uses 2‖∇_{B⁺}^*F_{B⁺}‖²_{L²_{t,x}([0,t])}, while
   L13283 uses ‖F_A‖² − ‖F(Ψ_t A)‖². They agree along a smooth YM flow by the energy identity
   d/dt ‖F_B‖²_{L²} = −2‖∇_B^*F_B‖²_{L²}. I checked this against the conventions of L2600–2634: the
   ½ in the two-form inner product makes ⟨F, d_B C⟩ = ⟨∇_B^*F, C⟩. The identity is a proof step,
   though, so one form must be chosen for freezing (Q1).
2. **Values in [0, ∞] make R-023 (1) literal.** In ℝ≥0∞ the two dropped terms are exactly ⊤, as
   R-023 (1) says ("it is +∞"). T^{(1)} ≤ ε₀ < ⊤ always, so the horizon can be passed to the
   frozen norms (real `T`) by `.toReal` without loss. Probe: `timeScale1 … A 0` reduces by `simp` to
   the minimum without the L^r term, for every γ₀ and r.
3. **T^{(2)} ≤ 1 for every flow** (t = 1 satisfies the condition because log 1 = 0; proved in the
   probe), so its set is never empty. For a smooth flow and ε₀ > 0, T^{(2)} > 0: the left side is
   O(t) as t ↓ 0, while the right side tends to ∞. The source's own remark L13289 argues this.
4. **Degenerate-horizon risk.** If the horizon (T^{(1)} ∧ T^{(2)})(A⁺) were 0, the supremum over
   s ∈ (0, 0] would be empty, so the global norms would collapse to 0 and item (v) of
   `thm:global_hard` would become trivial. That cannot happen for smooth A⁺ and ε₀, δ_step > 0, but
   a frozen positivity theorem would guard against it (Q8).
5. **Witness pattern for B⁺.** The global norms need B⁺, which the frozen library gives only
   through a predicate. Following R-022 (9) and R-024 (2), they are infima over witnesses B with
   `IsSmoothYMFlowFrom S A⁺ B`, so they are ⊤ if no smooth flow exists. In particular they are ⊤
   for non-smooth A⁺, since `IsYMFlowOn` forces B, and so B(0) = A⁺, to be smooth. The frozen
   uniqueness theorem makes the choice of witness irrelevant.
6. **Junk values.** The definitions take any A⁺ : 𝕋² → 𝔤² and Φ⁺ : 𝕋² → V. For smooth data every
   L^p norm is finite and the formulas are literal. If ‖F_A‖_{L²} = ⊤ (impossible for smooth A),
   `toReal` gives 0 and the curvature term of T^{(1)} becomes 0. This is unreachable from the
   theorems, where A^{+,mod}(t_m) is smooth.
7. **Normalisation of dx.** The source does not normalise the measure on 𝕋². All frozen integrals
   (`IsRepresentedBy`, the noise layer, Stream E) use `volume` (mass (2π)²), so 𝖤 and T^{(1)}
   should too (Q4). The choice would change only constants, but it has to be fixed.

## 4. Lean sketches (elaborated in the probe; names provisional)

```lean
/-- ‖F_A‖_{L²_x} (two-form norm L2606, Lebesgue measure on 𝕋²). -/
noncomputable def curvL2 (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤) : ℝ≥0∞ :=
  eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume

/-- 𝖤(A, Φ) (L1965–1967). -/
noncomputable def covEnergy (S : YMHSetting n 𝔤 V) (r γ₁ γ₂ : ℝ)
    (A : Torus2 → OneFormVal 𝔤) (Φ : Torus2 → V) : ℝ≥0∞ :=
  curvL2 S A ^ 2 + eLpNorm Φ 4 volume ^ γ₁ + eLpNorm Φ (ENNReal.ofReal r) volume ^ γ₂ + 10

/-- T^{(1)}(A, Φ) (L1988–1992), with the R-023 (1) drop-out rules as explicit ⊤ branches. -/
noncomputable def timeScale1 (S : YMHSetting n 𝔤 V) (ε₀ δ r γ₀ : ℝ)
    (A : Torus2 → OneFormVal 𝔤) (Φ : Torus2 → V) : ℝ≥0∞ :=
  min (if curvL2 S A = 0 then ⊤ else
      ENNReal.ofReal (ε₀ * ((curvL2 S A).toReal)⁻¹ * Real.log (max (curvL2 S A).toReal 2)))
    (min (if eLpNorm Φ (ENNReal.ofReal r) volume = 0 then ⊤ else
        eLpNorm Φ (ENNReal.ofReal r) volume ^ (-γ₀))
      (min (ENNReal.ofReal δ) (ENNReal.ofReal ε₀)))

/-- T^{(2)} for a given flow B (L1994–1996, the ∇^*F form). -/
noncomputable def timeScale2 (S : YMHSetting n 𝔤 V) (ε₀ : ℝ) (B : ℝ → Torus2 → OneFormVal 𝔤) :
    ℝ≥0∞ :=
  ⨅ (t : ℝ) (_ : 0 < t ∧ ENNReal.ofReal (ε₀ * t⁻¹ * Real.log t⁻¹) ≤
      2 * ∫⁻ s in Set.Icc (0 : ℝ) t, ∫⁻ x, ‖covDivCurvature S (B s) x‖ₑ ^ 2),
    ENNReal.ofReal t

/-- ‖u₀‖_{𝒞^α_{A⁺,F}} (L13366–13368). -/
noncomputable def globalCovHolderNormCurv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (κ α ε₀ δ r γ₀ : ℝ) (A : Torus2 → OneFormVal 𝔤) (u₀ : TestDual (OneFormVal E)) : ℝ≥0∞ :=
  ⨅ (B : ℝ → Torus2 → OneFormVal 𝔤) (_ : IsSmoothYMFlowFrom S A B),
    covHolderNormCurv S act κ α (min (timeScale1 S ε₀ δ r γ₀ A 0) (timeScale2 S ε₀ B)).toReal B u₀

/-- ‖v₀‖_{𝒞^α_{A⁺}} (L13370–13372). -/
noncomputable def globalCovHolderNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (κ α ε₀ δ r γ₀ : ℝ)
    (A : Torus2 → OneFormVal 𝔤) (v₀ : TestDual E) : ℝ≥0∞ :=
  ⨅ (B : ℝ → Torus2 → OneFormVal 𝔤) (_ : IsSmoothYMFlowFrom S A B),
    covHolderNorm act κ α (min (timeScale1 S ε₀ δ r γ₀ A 0) (timeScale2 S ε₀ B)).toReal B v₀
```

Notes on the sketches: `Real.log t⁻¹` parses as `Real.log (t⁻¹)`; `ENNReal.ofReal` of the negative
right side for t > 1 is 0, which matches the real inequality there (left side ≥ 0); [0, t] vs
(0, t] in the time integral does not matter (measure zero). The `⨆`-parse check of the Playbook
applies: no binder body here is followed by a `+` term (`∫⁻ x, ‖…‖ₑ ^ 2` is the whole body, as
intended).

## 5. Questions for the authors (with recommendations)

- **Q1 (which T^{(2)}).** Freeze the L1995 form (the ∇^*F integral, the definition of the section
  where the theorems are stated) or the L13283 form (energy difference)? *Recommendation:* L1995.
  The L13283 form is equal along YM flows (Finding 1); a consistency theorem could be frozen
  `DRAFT_SORRY` if wanted.
- **Q2 (value type).** 𝖤, T^{(1)}, T^{(2)} and the global norms with values in ℝ≥0∞, with the
  horizon passed to the frozen norms by `.toReal`? *Recommendation:* yes, since it makes R-023 (1)
  literal (Finding 2). The theorems then state 𝔼[𝖤^p] as a lower Lebesgue integral bounded by a
  finite constant.
- **Q3 (drop-out encoding).** Encode the two dropped terms by explicit `if … = 0 then ⊤`, rather
  than relying on ℝ≥0∞'s 0⁻¹ = ⊤ and 0^{−γ₀} = ⊤? *Recommendation:* explicit. It is readable and
  correct for every γ₀ (the implicit version needs γ₀ > 0), and with explicit branches F = 0 never
  reaches the `toReal` of the curvature term.
- **Q4 (L^p norms and measure).** L^p norms as `eLpNorm` with respect to `volume` on 𝕋²
  (Lebesgue, mass (2π)²); pointwise the two-form norm for F, the norm of V for Φ, the one-form norm
  for ∇^*F; the exponent r as `ENNReal.ofReal r`. *Recommendation:* yes (Finding 7). Please confirm
  that no normalised measure is intended.
- **Q5 (parameters).** All parameters are explicit real arguments with no hypotheses in the
  definitions (R-027 (9)): `covEnergy S r γ₁ γ₂`, `timeScale1 S ε₀ δ r γ₀`, `timeScale2 S ε₀`. Keep
  γ₂ an explicit argument (the theorem passes 3), or fix γ₂ = 3 inside 𝖤? *Recommendation:*
  explicit, as the source writes γ₂ in the formula.
- **Q6 (global norms).** Take α and the propagation-class parameter κ as separate arguments (as
  the frozen `covHolderNorm`; source "for any α < 1"), keep E and act general ("𝔤-valued" in the
  source's generic sense; the theorem instantiates the bracket on 𝔤 and ρ_* on V), and take B⁺ by
  the witness infimum (Finding 5)? *Recommendation:* yes; the theorems use α = −κ.
- **Q7 (T^{(2)} of a flow).** Define T^{(2)} as a function of the flow B rather than of A⁺, so that
  the global norms supply B⁺ through their witness and T^{(2)} itself needs no witness?
  *Recommendation:* yes. T^{(2)} appears in the theorems only inside the global norms.
- **Q8 (positivity theorem).** Freeze a theorem: for ε₀, δ > 0, smooth A⁺ and every B with
  `IsSmoothYMFlowFrom S A⁺ B`, 0 < min (T^{(1)}(A⁺, 0)) (T^{(2)}(B)) (Finding 4)?
  *Recommendation:* yes, and try to prove it at landing (T^{(1)} is elementary; T^{(2)} needs a
  bound of the time integral by C·t on [0, 1], from the continuity of ∇^*F on [0, 1] × 𝕋²). If
  the proof is not ready, freeze it `DRAFT_SORRY` like the other deferred proofs.
- **Q9 (helper).** Freeze ‖F_A‖_{L²} as its own definition (`curvL2`, used three times in
  T^{(1)} and once in 𝖤), or inline it? *Recommendation:* a frozen helper.

### Author answers (Bjoern Bringmann, 2026-11-18; ruling R-030 once reserved, GitHub trace on the source-notes PR; first planned as R-029, which PR #40 took on 2026-11-19)

Answered in the Stream B orchestrator session, by choosing among the options above.

- **Q1:** the L1995 form (the ∇^*F integral). No consistency theorem with L13283.
- **Q2:** values in ℝ≥0∞; the horizon goes to the frozen norms through `.toReal`.
- **Q3:** explicit `if … = 0 then ⊤` branches for both dropped terms.
- **Q4:** `eLpNorm` with respect to `volume` on 𝕋² (Lebesgue, mass (2π)²), with the pointwise
  norms as proposed.
- **Q5:** γ₂ is an explicit argument (the theorem passes 3).
- **Q6:** as proposed: α and κ separate, E and act general, B⁺ through the witness infimum.
- **Q7:** **T^{(2)} is a function of A⁺** (not of the flow): T^{(2)}(A⁺) is the infimum, over all
  B with `IsSmoothYMFlowFrom S A⁺ B`, of the L1995 formula for B (⊤ when there is no flow).
  Bjoern Bringmann then asked whether this could be combined with a uniqueness result of the paper
  so that the ambiguity disappears. The frozen `existsUnique_isSmoothYMFlowFrom` (A-010; the
  paper's uniqueness of the smooth YM flow) does exactly that. He chose: **freeze a theorem
  `timeScale2_eq`**, saying that T^{(2)}(A⁺) equals the L1995 formula at every smooth flow B from
  A⁺. It is `DRAFT_SORRY` until `existsUnique_isSmoothYMFlowFrom` is proved (HARD RULE 4 forbids
  using that theorem earlier), and then follows from it, because the formula only reads B on
  [0, t].
- **Q8:** freeze the positivity theorem. Because of Q7, its proof needs either the flow
  uniqueness or existence together with a bound that holds uniformly over all flows from A⁺ (the
  energy identity gives 2∫_0^t‖∇^*F_B‖² ≤ ‖F_A‖², hence `e:timestep2_lower_bound`; audit F3). It is
  frozen `DRAFT_SORRY`. The per-flow part is elementary (Finding 3).
- **Q9:** **inline** ‖F_A‖_{L²}; there is no helper definition.

### Approval of the layer (2026-11-19; A-015 once reserved)

Independent pre-approval audit of draft 1: PASS WITH NOTES, no BLOCKING finding, EXCESS 0
(`audits/2026-11-18-preapproval-stream-b.md`). Draft 2 applies F1 (docstring line breaks only).
Draft 3 renumbers the ruling R-029 → R-030 in the docstrings (PR #40 took R-029 and A-014) and
changes nothing else. Bjoern Bringmann, in the Stream B orchestrator session, after reading the
draft: "I approve draft 3". Exact candidate `formalization/candidates/StreamB.lean.txt` draft 3,
114 lines, sha256 `5f4d1106f7af8e4d26b3119bbd2d318b7e461d80a540d5a9fb3a4d61259d7bb0`. The GitHub
trace (R-017) is still to be posted from the account `bbringmann` on the source-notes PR.

## 6. For the main theorems

- `thm:global_hard` (iv): 𝖤 at (A^{+,mod}(t_m), Φ^{+,mod}(t_m)) with parameters
  `rOf ϰ`, γ₁, 3; (v): the global norms with κ = `kappaOf ϰ`, α = −κ, ε₀, δ, r = `rOf ϰ`, γ₀ from
  the R-027 (9) prefix; act = `S.bracket` on 𝔤 and `(ContinuousLinearMap.coeLM ℝ).comp S.ρStar`
  on V.
- The decomposition in item (iii) needs A^{+,mod}(t_m) both as a smooth function (the argument of
  𝖤 and of the global norms) and as a distribution (A = A⁺ + A⁻ in 𝒞^{−κ}); the link is
  `IsRepresentedBy`. This belongs to the theorem drafting, not to B1.
- `thm:global_soft` uses none of the Stream B objects.
