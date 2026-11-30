/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelMovingTerminalTorus
public import YangMillsGlobal.Global.OrdinaryRestart
public import YangMillsGlobal.Global.AdmissibleRestartHiggs

import YangMillsGlobal.Global.InitialClassHorizon

/-! # Prefix dependence of closed-slab noise versions

Lower-cutoff noise path integrals read the noise only on `[r, t]`. Two continuous closed-slab
versions whose tested noise paths agree on `[0, u]` therefore agree on `[0, u] × 𝕋²`
simultaneously, on one event of full measure. The kernel is deterministic. -/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace YangMillsGlobal

variable {Y : Type*} [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The pathwise noise integral over `[r, t]` depends only on the noise on `[r, t]`. -/
theorem noisePathIntegral_congr_noise {w₁ w₂ : ℝ → TestDual Y}
    (K : ℝ → Torus2 → Y →L[ℝ] Y) {r t : ℝ} (hrt : r ≤ t) (h : EqOn w₁ w₂ (Icc r t)) :
    noisePathIntegral w₁ K r t = noisePathIntegral w₂ K r t := by
  have hi : (∫ s in r..t, pairKernel (w₁ s) (fun y => deriv (fun s' => K s' y) s)) =
      ∫ s in r..t, pairKernel (w₂ s) (fun y => deriv (fun s' => K s' y) s) :=
    intervalIntegral.integral_congr_Ioo_of_le hrt fun s hs => by
      have e : w₁ s = w₂ s := h ⟨hs.1.le, hs.2.le⟩
      simp only [e]
  have ht : w₁ t = w₂ t := h ⟨hrt, le_rfl⟩
  have hr : w₁ r = w₂ r := h ⟨le_rfl, hrt⟩
  unfold noisePathIntegral
  rw [hi, ht, hr]

omit [FiniteDimensional ℝ Y] [MeasurableSpace Ω] in
/-- Agreement of all tested evaluations up to time `u` is agreement of the noise on `[0, u]`. -/
theorem eqOn_of_testedWienerPath_eq [FiniteDimensional ℝ Y] {Ω : Type*} [MeasurableSpace Ω]
    {W₁ W₂ : Ω → ℝ → TestDual Y} {ω : Ω} {u : ℝ}
    (h : ∀ i : ℝ≥0 × testFunctions × Y, (i.1 : ℝ) ≤ u →
      testedWienerPath W₁ ω i = testedWienerPath W₂ ω i) :
    EqOn (W₁ ω) (W₂ ω) (Icc 0 u) := fun s hs =>
  LinearMap.ext fun φ => ext_inner_right ℝ fun e => h (⟨s, hs.1⟩, φ, e) hs.2

/-- Clip the terminal time of the closed slab at `u`. -/
private noncomputable def slabPrefixClip {t₁ u : ℝ} (hu : 0 ≤ u)
    (p : Icc (0 : ℝ) t₁ × Torus2) : Icc (0 : ℝ) t₁ × Torus2 :=
  (⟨min (p.1 : ℝ) u, le_min p.1.2.1 hu, (min_le_left _ _).trans p.1.2.2⟩, p.2)

private theorem continuous_slabPrefixClip {t₁ u : ℝ} (hu : 0 ≤ u) :
    Continuous (slabPrefixClip (t₁ := t₁) hu) := by
  unfold slabPrefixClip
  exact (Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).min continuous_const) _).prodMk continuous_snd

private theorem slabPrefixClip_fst_le {t₁ u : ℝ} (hu : 0 ≤ u) (p : Icc (0 : ℝ) t₁ × Torus2) :
    ((slabPrefixClip hu p).1 : ℝ) ≤ u :=
  min_le_right _ _

private theorem slabPrefixClip_of_le {t₁ u : ℝ} (hu : 0 ≤ u) {p : Icc (0 : ℝ) t₁ × Torus2}
    (hp : (p.1 : ℝ) ≤ u) : slabPrefixClip hu p = p :=
  Prod.ext (Subtype.ext (min_eq_left hp)) rfl

/-- Prefix dependence on the closed slab. If two sample-continuous versions vanish
almost surely on an initial slice, have the lower-cutoff limits of the same deterministic
kernel at every positive terminal time, and come from noises with the same tested evaluations
on `[0, u]` at every `ω ∈ A`, then on one event of full measure they agree on `[0, u] × 𝕋²`
at every `ω ∈ A`. `A` need not be measurable. -/
theorem ae_forall_eq_closedSlab_of_testedWienerPath_eqOn
    {Φ : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {W₁ W₂ : Ω → ℝ → TestDual Y}
    {t₁ c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    {U₁ U₂ : (Icc (0 : ℝ) t₁ × Torus2) × Ω → Y}
    (hU₁ : ∀ ω, Continuous fun p => U₁ (p, ω)) (hU₂ : ∀ ω, Continuous fun p => U₂ (p, ω))
    (hz₁ : ∀ᵐ ω ∂P, ∀ p : Icc (0 : ℝ) t₁ × Torus2, (p.1 : ℝ) ≤ c → U₁ (p, ω) = 0)
    (hz₂ : ∀ᵐ ω ∂P, ∀ p : Icc (0 : ℝ) t₁ × Torus2, (p.1 : ℝ) ≤ c → U₂ (p, ω) = 0)
    (hl₁ : ∀ p : Icc (0 : ℝ) t₁ × Torus2, 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P, Tendsto
      (fun r => noisePathIntegral (W₁ ω) (Φ p.1 p.2) r p.1) (𝓝[>] (0 : ℝ)) (𝓝 (U₁ (p, ω))))
    (hl₂ : ∀ p : Icc (0 : ℝ) t₁ × Torus2, 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P, Tendsto
      (fun r => noisePathIntegral (W₂ ω) (Φ p.1 p.2) r p.1) (𝓝[>] (0 : ℝ)) (𝓝 (U₂ (p, ω))))
    {A : Set Ω}
    (hA : ∀ ω ∈ A, ∀ i : ℝ≥0 × testFunctions × Y, (i.1 : ℝ) ≤ u →
      testedWienerPath W₁ ω i = testedWienerPath W₂ ω i) :
    ∀ᵐ ω ∂P, ω ∈ A → ∀ p : Icc (0 : ℝ) t₁ × Torus2, (p.1 : ℝ) ≤ u →
      U₁ (p, ω) = U₂ (p, ω) := by
  classical
  have hpt : ∀ p : Icc (0 : ℝ) t₁ × Torus2, (p.1 : ℝ) ≤ u →
      ∀ᵐ ω ∂P, ω ∈ A → U₁ (p, ω) = U₂ (p, ω) := by
    intro p hpu
    rcases (p.1.2.1 : (0 : ℝ) ≤ p.1).lt_or_eq with hp | hp
    · filter_upwards [hl₁ p hp, hl₂ p hp] with ω h₁ h₂ hωA
      have hEq : EqOn (W₁ ω) (W₂ ω) (Icc 0 u) := eqOn_of_testedWienerPath_eq (hA ω hωA)
      have hz : ∀ᶠ r in 𝓝[>] (0 : ℝ),
          noisePathIntegral (W₁ ω) (Φ p.1 p.2) r p.1 =
            noisePathIntegral (W₂ ω) (Φ p.1 p.2) r p.1 := by
        filter_upwards [Ioo_mem_nhdsGT hp] with r hr
        exact noisePathIntegral_congr_noise _ hr.2.le
          (hEq.mono (Icc_subset_Icc hr.1.le hpu))
      exact tendsto_nhds_unique (h₁.congr' hz) h₂
    · filter_upwards [hz₁, hz₂] with ω h₁ h₂ _
      have hpc : (p.1 : ℝ) ≤ c := by rw [← hp]; exact hc
      rw [h₁ p hpc, h₂ p hpc]
  have hall := ae_forall_eq_of_continuous_of_forall_ae_eq
    (B := Icc (0 : ℝ) t₁ × Torus2) (ι := Unit) (P := P)
    (fun _ b ω => if ω ∈ A then U₁ (slabPrefixClip hu b, ω) else 0)
    (fun _ b ω => if ω ∈ A then U₂ (slabPrefixClip hu b, ω) else 0)
    (fun _ ω => by
      by_cases hω : ω ∈ A
      · simp only [hω, ↓reduceIte]
        exact (hU₁ ω).comp (continuous_slabPrefixClip hu)
      · simp only [hω, ↓reduceIte]
        exact continuous_const)
    (fun _ ω => by
      by_cases hω : ω ∈ A
      · simp only [hω, ↓reduceIte]
        exact (hU₂ ω).comp (continuous_slabPrefixClip hu)
      · simp only [hω, ↓reduceIte]
        exact continuous_const)
    (fun _ b => by
      filter_upwards [hpt (slabPrefixClip hu b) (slabPrefixClip_fst_le hu b)] with ω hω
      by_cases hωA : ω ∈ A
      · simp only [hωA, ↓reduceIte]
        exact hω hωA
      · simp only [hωA, ↓reduceIte])
  filter_upwards [hall] with ω hω hωA p hpu
  have h := hω () p
  simp only [hωA, ↓reduceIte, slabPrefixClip_of_le hu hpu] at h
  exact h

/-- Specialization to the regularized covariant kernel, in the exact shape of the conclusions
of the closed-slab theorems
`IsCovHeatKernel.exists_continuous_closedSlab_regularizedNoise_initial` and
`IsInitialClassFlow.exists_continuous_closedSlab_regularizedCurvatureNoise_initial`. -/
theorem ae_forall_eq_closedSlab_regularizedNoise_of_testedWienerPath_eqOn
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {ρ : ℝ → ℝ} {ε : ℝ}
    {W₁ W₂ : Ω → ℝ → TestDual Y} {t₁ u : ℝ} (ht₁ : 0 ≤ t₁) (hu : 0 ≤ u)
    {U₁ U₂ : (Icc (0 : ℝ) t₁ × Torus2) × Ω → Y}
    (hU₁ : ∀ ω, Continuous fun p => U₁ (p, ω)) (hU₂ : ∀ ω, Continuous fun p => U₂ (p, ω))
    (hz₁ : ∀ᵐ ω ∂P, ∀ p : Icc (0 : ℝ) t₁ × Torus2,
      (p.1 : ℝ) ≤ min t₁ (ε ^ 2) → U₁ (p, ω) = 0)
    (hz₂ : ∀ᵐ ω ∂P, ∀ p : Icc (0 : ℝ) t₁ × Torus2,
      (p.1 : ℝ) ≤ min t₁ (ε ^ 2) → U₂ (p, ω) = 0)
    (hl₁ : ∀ p : Icc (0 : ℝ) t₁ × Torus2, 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P, Tendsto
      (fun r => noisePathIntegral (W₁ ω) (regularizedCovariantHeatKernel K ρ ε p.1 p.2) r p.1)
      (𝓝[>] (0 : ℝ)) (𝓝 (U₁ (p, ω))))
    (hl₂ : ∀ p : Icc (0 : ℝ) t₁ × Torus2, 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P, Tendsto
      (fun r => noisePathIntegral (W₂ ω) (regularizedCovariantHeatKernel K ρ ε p.1 p.2) r p.1)
      (𝓝[>] (0 : ℝ)) (𝓝 (U₂ (p, ω))))
    {A : Set Ω}
    (hA : ∀ ω ∈ A, ∀ i : ℝ≥0 × testFunctions × Y, (i.1 : ℝ) ≤ u →
      testedWienerPath W₁ ω i = testedWienerPath W₂ ω i) :
    ∀ᵐ ω ∂P, ω ∈ A → ∀ p : Icc (0 : ℝ) t₁ × Torus2, (p.1 : ℝ) ≤ u →
      U₁ (p, ω) = U₂ (p, ω) :=
  ae_forall_eq_closedSlab_of_testedWienerPath_eqOn
    (Φ := regularizedCovariantHeatKernel K ρ ε) (le_min ht₁ (sq_nonneg ε)) hu
    hU₁ hU₂ hz₁ hz₂ hl₁ hl₂ hA

omit [FiniteDimensional ℝ Y] [MeasurableSpace Ω] in
/-- Bridge to the clipped history. Equal clipped restart paths at observation time `t`, with
`σ + u ≤ t`, give equal tested restarted paths on `[0, u]`. -/
theorem testedWienerPath_shiftNoise_eq_of_clippedOrdinaryRestartPath_eq
    [FiniteDimensional ℝ Y] {Ω : Type*} [MeasurableSpace Ω]
    {W W' : Ω → ℝ → TestDual Y} {σ : Ω → WithTop ℝ≥0} {t u : ℝ≥0} {ω : Ω}
    (hσu : σ ω + (u : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0))
    (h : clippedOrdinaryRestartPath W σ t ω = clippedOrdinaryRestartPath W' σ t ω) :
    ∀ i : ℝ≥0 × testFunctions × Y, (i.1 : ℝ) ≤ (u : ℝ) →
      testedWienerPath (shiftNoise W σ) ω i = testedWienerPath (shiftNoise W' σ) ω i := by
  intro i hi
  have hi' : σ ω + (i.1 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) :=
    (add_le_add le_rfl (WithTop.coe_le_coe.2 (NNReal.coe_le_coe.1 hi))).trans hσu
  exact (clippedOrdinaryRestartPath_eq_shiftNoise (W := W) i hi').symm.trans
    ((congrFun h i).trans (clippedOrdinaryRestartPath_eq_shiftNoise (W := W') i hi'))

section RestartPreparation

open scoped ContDiff ENNReal Matrix.Norms.Elementwise

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The prepared restart flow and the same time-zero gauge give initial data
on every actual positive step within the planned horizon (TeX L13644–13662).
The curvature loss and Higgs sizes use the planned horizon. -/
theorem YMHSetting.exists_ordinaryRestart_preparation_on_actual_step
    (S : YMHSetting n 𝔤 V) {κ ϰ a C₀ α γ₀ : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hκw : κ < roughDataWeightOf ϰ)
    (hw : roughDataWeightOf ϰ < 1) (ha : 0 < a) (he : 0 < (1 - κ) / 2 - 3 * a)
    (hC₀ : 0 ≤ C₀) (hα : 0 < α) (hγ₀ : 0 < γ₀) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ {ε δ r L T : ℝ}
      {A : Torus2 → OneFormVal 𝔤} {Φ : C(Torus2, V)} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {u₀ : TestDual (OneFormVal 𝔤)} {H₀ : TestDual V},
      IsSmoothYMFlowFrom S A B → u₀ ∈ negHolderSpace (-κ) → H₀ ∈ negHolderSpace (-κ) →
      0 < ε → ε ≤ ε₁ → 1 ≤ L → 0 < T →
      T ≤ (min (min (timeScale1 S ε δ r γ₀ A Φ) (timeScale2 S ε A))
        (ENNReal.ofReal L⁻¹)).toReal →
      globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ A u₀ ≤ ENNReal.ofReal (L ^ a) →
      globalCovHolderNorm S ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ (-κ) ε δ r γ₀
        A H₀ ≤ ENNReal.ofReal (L ^ a) →
      ∃ u : ℝ → C(Torus2, OneFormVal 𝔤), ∃ g : ℝ → Torus2 → S.G,
      ∃ B₀ : C(Torus2, OneFormVal 𝔤), ∃ A₀ : TestDual (OneFormVal 𝔤), ∃ H : TestDual V,
        let B_g (t : ℝ) := S.matrixGaugeActionConn (g t) (B t + ⇑(u t))
        (∀ x, g T x = 1) ∧
        ⇑B₀ = B 0 ∧ IsGaugeActionConn S κ (g 0) (torusContinuousTestDual B₀ + u₀) A₀ ∧
        IsGaugeActionHiggs S κ (g 0) H₀ H ∧
        lossFactor S C₀ ϰ T B_g ≤ ENNReal.ofReal (T ^ (-α)) ∧
        eLpNorm (fun x => S.ρ (g 0 x) (Φ x)) (ENNReal.ofReal r) volume ≤
          ENNReal.ofReal (T ^ (-γ₀⁻¹)) ∧
        (∀ τ ∈ Ioc (0 : ℝ) T, IsInitialClassFlow S κ τ A₀ B_g ∧
          covHolderNorm ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ (-κ) τ B_g H ≤
            ENNReal.ofReal (T ^ (-(2 * a))) ∧
          (∀ t ∈ Icc 0 τ, IsHolderGauge S (1 - κ) (g t)) ∧
          ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
            (Ioc 0 τ ×ˢ univ) ∧
          ∀ t ∈ Icc 0 τ, Tendsto
            (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S (g s) - gaugeMatrix S (g t)))
            (𝓝[Icc 0 τ] t) (𝓝 0)) ∧
        ∀ {H₀' : TestDual V}, H₀' ∈ negHolderSpace (-κ) →
          ∃ H' : TestDual V, IsGaugeActionHiggs S κ (g 0) H₀' H' ∧
            ∀ τ ∈ Ioc (0 : ℝ) T, InitialClass S κ τ A₀ H' := by
  obtain ⟨ε₁, hε₁, hPlan⟩ :=
    S.exists_rough_yangMills_loss_and_higgs_on_admissible_horizon_of_exponent_lt
      (β := 2 * a) hκ hκ' hκw hw ha he hC₀ hα hγ₀ (by linarith)
  refine ⟨ε₁, hε₁, ?_⟩
  intro ε δ r L T A Φ B u₀ H₀ hB hu₀ hH₀ hε hεcap hL hT hStep hUAdm hHAdm
  obtain ⟨u, g, B₀, A₀, H, hEnd, hHol, hg, hCont, hB₀, hgA, hFlow, _, hLoss, hgH, hSmooth,
    hHiggs, hOther⟩ := hPlan hB hu₀ hH₀ hε hεcap hL hT hStep hUAdm hHAdm
  refine ⟨u, g, B₀, A₀, H, hEnd, hB₀, hgA, hgH, hLoss, hSmooth, ?_, ?_⟩
  · intro τ hτ
    have hClosed : Icc (0 : ℝ) τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2
    refine ⟨hFlow.mono_horizon hτ.1 hτ.2,
      (covHolderNorm_le_of_horizon_le _ hτ.2 _ H).trans hHiggs,
      fun t ht => hHol t (hClosed ht),
      hg.mono (Set.prod_mono (Ioc_subset_Ioc_right hτ.2) Subset.rfl), ?_⟩
    exact fun t ht => (hCont t (hClosed ht)).mono_left (nhdsWithin_mono _ hClosed)
  · intro H₀' hH₀'
    obtain ⟨H', hgH', hClass⟩ := hOther hH₀'
    exact ⟨H', hgH', fun _ hτ => hClass.mono_horizon hτ.1 hτ.2⟩

end RestartPreparation

end YangMillsGlobal

end
