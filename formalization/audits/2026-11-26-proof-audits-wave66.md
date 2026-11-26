# Proof audits, wave 66: #98 first wave

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited.

## J243 — inverse moments (`Global/UniformMomentBounds.lean`)

Verdict: **PASS WITH NOTES**.

- **Statements:** the three fixed statements match the brief, with one lead-approved correction:
  the lifetime hypothesis is `Measurable[mΩ] τ`. The worker found that a bare `Measurable τ`
  elaborated against the bound sub-σ-algebra `G`, which is a local instance. The five helpers are
  private, and `condMoment` is `@[expose]` with an Internal docstring.
- **σ-algebras: OK.** `P`, `IsProbabilityMeasure`, every `∀ᵐ` and the lifetime use the ambient
  σ-algebra; `hT` and the threshold `k` use `G`; `condLExp G P` conditions on `G`.
- **Fidelity: OK.**
  - The Gamma constant and the `T^{−p}` term match L14335–14362, and the cap bound matches
    L14363–14393.
  - The tail hypothesis is the last clause of the frozen `LifetimeAtConclusion`.
  - `inverseCap_internal` fits the packet's parameter prefix.
- **Notes:**
  - The consumer passes to the measurable version of the lifetime via `condLExp_congr_ae`.
  - The fixed-level tail of `inverseTail_moments_internal` needs a localization step from the
    frozen random-level form, and its hypothesis `T ≤ 1` is unused.
- **Integrity: OK.** No forbidden constructs, correct module form, and the imports avoid the
  DRAFT_SORRY anchors.

## J245 — transfer jet and curvature identity (`Global/OneStepEstimates.lean`)

Verdict: **PASS WITH NOTES**.

- **Statements:** byte-identical to the brief.
- **Fidelity: OK.**
  - The jet weights `(T/2)^{−κ/2}` and `(T/2)^{−(1+κ)/2}` with the running-test factor
    `T^{−λ₁}/2` are the bounds used for e:smoothed_lollipop_bound (L14417).
  - The six-term identity uses the ½ normalization of `twoFormNorm`, so `curvatureL2² = ∫‖F₀₁‖²`.
  - Every `∫` is parenthesized.
- **Non-vacuity: OK.** The ⊤ case of `linearConnTest` is excluded, not exploited, and the flow
  hypothesis is available from `IsCapPreparation` via
  `restart_isInitialClassFlow_of_smooth_slab`.
- **Notes:**
  - No public lemma yet shifts and restricts `IsYMFlowOn`.
  - The identity assumes C^∞ where the proof needs C¹.
- **Integrity: OK.**

## J246 — same-witness curvature (`YMFlow/RoughBackgroundSameWitnessCurvature.lean`)

Verdict: **PASS WITH NOTES**.

- **Statement:** byte-identical to the brief; the one extra lemma is private.
- **Fidelity: OK.**
  - The bound is on the same (B, g) as the frozen witness, read off
    `IsSmoothGaugeActionConn S (g t)⁻¹ (B t) (Bs t + U t)`.
  - `matrixAdjointOperator` is Ad_g.
  - With K = T^{−2a} it gives the T^{−1/2−κ/2−2a} needed at L14822.
  - The quantifier order fits both §5 producers.
- **Notes:**
  - The docstring overclaimed L14861–14864, which is the covariant-derivative case covered by the
    frozen witness; the lead removed that reference.
  - The witnesses from `deterministicIterationEnergy` do not carry the smallness condition, so the
    consumer must take the horizon small enough.
- **Integrity: OK.** The proof was re-read by hand.

## J244 — midpoint transfer identity (`Global/ModifiedLinearWindows.lean`)

Verdict: **PASS WITH NOTES**.

- **Statements:** the four definitions match the brief. `transferIdentity_internal` matches except
  for the lead-approved repair: `IsInitialClassFlow S (kappaOf ϰ) T d.A₀ d.B` replaces
  `IsYMFlowOn S (Ioc 0 T) d.B`, after the worker's 𝔰𝔬(3) counterexample to the reviewed form.
  The repair keeps horizon T and adds no Higgs-kernel hypothesis. The 11 helpers are private.
- **Fidelity: OK.**
  - It states Ψ[B](T) = e^{(T−h)Δ^F_{B(h)}}Ψ[B](h) + Ψ[B,1/2](T), with the time-dependent
    propagation along the same flow (notation L6230–6234).
  - It allows any h ∈ (0, T), a harmless generalization of the source's h = T/2.
  - T₀ = 1/128.
- **Non-vacuity: OK.**
  - Both standing hypotheses are conjuncts of the frozen `IsPrepared`.
  - The three fields are genuine Wiener-integral limits.
  - The auxiliary Higgs kernel is sound, because the connection projection of `cutoffLinearSum`
    does not depend on `p`.
- **Notes:**
  - The private helpers have no docstrings (style only).
  - Consumers supply cap ≤ 1/128, as the ordinary results already do.
- **Integrity: OK.** The imports avoid the DRAFT_SORRY anchors and use no untracked file. The bound
  σ-algebra pitfall does not occur.

## Lead's checks

The full gate on the combined state (`scripts/check_all.sh`, CHECK-ALL OK) includes:
- the build of the three modules from the root;
- the axiom audit;
- the `leanchecker` kernel replay.
