module

public import YangMillsGlobal.Stochastic.JumpKernel
public import YangMillsGlobal.Stochastic.WindowFieldChaos

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Heat.CurvatureGradientLocalization
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Stochastic.FluctuationMoments
import YangMillsGlobal.Stochastic.RefinedFluctuations
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap

/-! # Fluctuation moments of the jump field

Internal helpers for #107, §10.3 (L13146–13261), jump case, route (b).
The moment bounds hold for every jointly measurable version in the window limit. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

/-! ## J1-K. Deterministic kernel integrals of the §10.3 jump-case moments -/

section JumpKernelSquares

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem jump_windowKernel_measurable {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a σ : ℝ} {K : Torus2 → ℝ → Torus2 → E →L[ℝ] F}
    (hSmooth : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K x z.1 (torusProj z.2))
      (Ioo a σ ×ˢ univ))
    (hcont : ∀ s ∈ Ioo a σ, ∀ y, Continuous fun x => K x s y) :
    @Measurable (Torus2 × (ℝ × Torus2)) (E →L[ℝ] F) _ (borel _)
      (fun p => (Prod.fst ⁻¹' Ioo a σ).indicator (fun z => K p.1 z.1 z.2) p.2) := by
  classical
  let : MeasurableSpace (E →L[ℝ] F) := borel _
  let : BorelSpace (E →L[ℝ] F) := ⟨rfl⟩
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioo a σ
  refine measurable_uncurry_of_measurable_of_continuous_torus
    (J := fun x => D.indicator (fun z => K x z.1 z.2)) (fun x => ?_) (fun z => ?_)
  · have hQ : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) torusProj) :=
      IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
    have hc : ContinuousOn (fun z : ℝ × Torus2 => K x z.1 z.2) D := by
      rw [show D = Ioo a σ ×ˢ (univ : Set Torus2) by ext; simp [D]]
      apply continuousOn_iff_continuous_domRestrict.2
      apply (hQ.restrictPreimage (Ioo a σ ×ˢ (univ : Set Torus2))).continuous_comp_iff.1
      exact continuousOn_iff_continuous_domRestrict.1 (hSmooth x).continuousOn
    exact hc.measurable_piecewise continuousOn_const (measurableSet_Ioo.preimage measurable_fst)
  · by_cases hz : z ∈ D
    · simpa only [indicator_of_mem hz] using hcont z.1 hz z.2
    · simpa only [indicator_of_notMem hz] using
        (continuous_const (y := (0 : E →L[ℝ] F)) : Continuous fun _ : Torus2 => _)

private theorem jump_integral_window_of_slice_bound {a σ : ℝ} (haσ : a ≤ σ)
    {f : ℝ × Torus2 → ℝ} {C : ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (Prod.fst ⁻¹' Ioo a σ)))
    (hf₀ : ∀ z, 0 ≤ f z)
    (hf : ∀ s ∈ Ioo a σ, Integrable (fun y => f (s, y)) ∧ (∫ y, f (s, y)) ≤ C) :
    IntegrableOn f (Prod.fst ⁻¹' Ioo a σ) ∧
      (∫ z in Prod.fst ⁻¹' Ioo a σ, f z) ≤ C * (σ - a) := by
  rw [IntegrableOn]
  rw [show (Prod.fst ⁻¹' Ioo a σ : Set (ℝ × Torus2)) = Ioo a σ ×ˢ univ by
    ext z; simp, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hm ⊢
  have hs : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo a σ), s ∈ Ioo a σ :=
    ae_restrict_mem measurableSet_Ioo
  have hrow : Integrable (fun s => ∫ y, f (s, y)) (volume.restrict (Ioo a σ)) :=
    (integrable_const C).mono_nonneg hm.integral_prod_right'
      (Filter.Eventually.of_forall fun s => integral_nonneg fun y => hf₀ (s, y))
      (hs.mono fun s hs => (hf s hs).2)
  have hi : Integrable f ((volume.restrict (Ioo a σ)).prod (volume : Measure Torus2)) :=
    (integrable_prod_iff hm).2 ⟨hs.mono fun s hs => (hf s hs).1, by
      simpa only [Real.norm_of_nonneg (hf₀ _)] using hrow⟩
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  calc
    _ ≤ ∫ _s in Ioo a σ, C := integral_mono_ae hrow (integrable_const C)
      (hs.mono fun s hs => (hf s hs).2)
    _ = C * (σ - a) := by simp [Real.volume_real_Ioo_of_le haσ, mul_comm]

private theorem intervalIntegrable_jump_curvature_sup (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bm : ℝ → Torus2 → OneFormVal 𝔤} (haσ : a < σ) (hBm : IsYMFlowOn S (Icc a σ) Bm) :
    IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) volume a σ := by
  have hc := continuous_curvature_on_torus_slab S haσ (hBm.1.of_le (by simp))
  have hsup := (continuousOn_iSup_norm_torus_slab
    (F := fun r z => curvature S (Bm r) z 0 1)
    ((continuous_apply 1).comp ((continuous_apply 0).comp hc))).1
  exact hsup.intervalIntegrable_of_Icc haσ.le

private theorem norm_jumpKernel_le_window (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Ioc a σ) Bm)
    (hInt : IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) volume a σ)
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {s t : ℝ} (hs : s ∈ Ioo a σ) (ht : t ∈ Ioc σ (a + 2)) (y x : Torus2) :
    ‖Q s y t x‖ ≤
      Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        ((∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
          ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖)) *
        torusHeatKernel (t - s) (x - y) := by
  refine (norm_jumpKernel_le_of_Ioc S hBm hBp hqm hqp hKp hQ hs ht y x).trans ?_
  have hJ := intervalIntegral.integral_mono_interval hs.1.le hs.2.le le_rfl
    (ae_of_all _ fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hInt
  have hp := (torusHeatKernel_pos (sub_pos.mpr (hs.2.trans ht.1)) (x - y)).le
  gcongr

/-- Internal (L13146–13156, `le:cross_term_expansion` after integration by parts, jump case;
deterministic kernel integral). For `a < σ < t ≤ a + 2` and `ψ ∈ L²`,
`∫∫_{(a,σ) × 𝕋²} Σ_i (∫_x ⟨ψ(x), Q(s, y; t, x) e_i⟩)² ≤ Gr⁴ (σ − a) ‖ψ‖²_{L²}` (integrable).
Route: per slice `integral_sum_sq_integral_inner_le_of_norm_le_torusHeatKernel`
(`continuous_jumpKernel_field`, `norm_jumpKernel_le_of_Ioc` with the exponent bounded using
`intervalIntegral.integral_mono_interval` and `hInt`), measurability on the slab by
`contDiffOn_jumpKernel_source` and `continuous_jumpKernel_field` (Carathéodory), then integrate in
`s` over `(a, σ)` (as `setIntegral_sum_sq_integral_inner_isCovHeatKernelCurv_le`).
Generalized in place (#107, lead comment 7093356725): the pre-jump flow is on `Ioc a σ`,
with the integrability `hInt` of its curvature sup. -/
theorem setIntegral_sum_sq_integral_inner_jumpKernel_le (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Ioc a σ) Bm)
    (hInt : IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) volume a σ)
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    (haσ : a < σ) {t : ℝ} (hσt : σ < t) (ht : t ≤ a + 2)
    {ψ : Torus2 → OneFormVal 𝔤} (hψ : MemLp ψ 2) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (OneFormVal 𝔤)) :
    IntegrableOn (fun z : ℝ × Torus2 => ∑ i, (∫ x, inner ℝ (ψ x) (Q z.1 z.2 t x (e i))) ^ 2)
        (Prod.fst ⁻¹' Ioo a σ) ∧
      (∫ z in Prod.fst ⁻¹' Ioo a σ, ∑ i, (∫ x, inner ℝ (ψ x) (Q z.1 z.2 t x (e i))) ^ 2) ≤
        Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ *
          ((∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
            ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖)) * (σ - a) *
          ∫ x, ‖ψ x‖ ^ 2 := by
  let E := OneFormVal 𝔤
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioo a σ
  let ν : Measure (ℝ × Torus2) := volume.restrict D
  let J := (∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
    ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖
  let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ * J)
  have ht' : t ∈ Ioc σ (a + 2) := ⟨hσt, ht⟩
  have hcont {s : ℝ} (hs : s ∈ Ioo a σ) :=
    (continuous_jumpKernel_field S hBp hqm hqp hKp hQ hs ht').1
  let : MeasurableSpace (E →L[ℝ] E) := borel _
  let : BorelSpace (E →L[ℝ] E) := ⟨rfl⟩
  have hK := jump_windowKernel_measurable (K := fun x s y => Q s y t x)
    (contDiffOn_jumpKernel_source S hBp hqm hqp hKp hQ ht')
    (fun _ hs _ => (hcont hs).comp (continuous_const.prodMk continuous_id))
  have hD : MeasurableSet D := measurableSet_Ioo.preimage measurable_fst
  have hQm : AEStronglyMeasurable
      (fun z : (ℝ × Torus2) × Torus2 => Q z.1.1 z.1.2 t z.2) (ν.prod volume) := by
    have hKm : Measurable (fun z : (ℝ × Torus2) × Torus2 =>
        D.indicator (fun w => Q w.1 w.2 t z.2) z.1) := hK.comp measurable_swap
    apply hKm.aestronglyMeasurable.congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hD)] with z hz
    exact indicator_of_mem hz _
  have hm : AEStronglyMeasurable
      (fun z : ℝ × Torus2 => ∑ i, (∫ x, inner ℝ (ψ x) (Q z.1 z.2 t x (e i))) ^ 2) ν := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    exact (hψ.aestronglyMeasurable.comp_snd.inner (𝕜 := ℝ)
      ((ContinuousLinearMap.apply ℝ E (e i)).continuous.comp_aestronglyMeasurable
        hQm)).integral_prod_right'.pow 2
  have hb := jump_integral_window_of_slice_bound (C := G ^ 2 * ∫ x, ‖ψ x‖ ^ 2)
    haσ.le hm (fun z => by positivity) (fun s hs =>
      integral_sum_sq_integral_inner_le_of_norm_le_torusHeatKernel
        (sub_pos.mpr (hs.2.trans hσt)) (hcont hs)
        (norm_jumpKernel_le_window S hBm hInt hBp hqm hqp hKp hQ hs ht') hψ e)
  refine ⟨hb.1, hb.2.trans_eq ?_⟩
  rw [mul_right_comm, show G ^ 2 = Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ * J) by
    dsimp only [G]
    rw [← Real.exp_nat_mul]
    congr 1
    ring]

private theorem jump_kernel_pairing_gaussian_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {a σ t δ : ℝ}, a ≤ σ → σ < t → t - a ≤ 2 → 0 ≤ δ → δ ≤ 7 →
      ∀ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        {K : Torus2 → ℝ → Torus2 → E →L[ℝ] F} {L M : ℝ} (hM : 0 ≤ M)
        {β : Torus2 → F →L[ℝ] F →L[ℝ] ℝ},
      AEStronglyMeasurable β → (∀ x, ‖β x‖ ≤ M) →
      (∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K x z.1 (torusProj z.2))
        (Ioo a σ ×ˢ univ)) →
      (∀ s ∈ Ioo a σ, ∀ y, Continuous fun x => K x s y) →
      (∀ x, ∀ s ∈ Ioo a σ, ∀ y, ‖K x s y‖ ≤ L * torusHeatKernel (t - s + δ) (x - y)) →
      ∀ {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E),
      let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioo a σ
      let f (z : (ℝ × Torus2) × (ℝ × Torus2)) :=
        ∑ i, ∑ j, (∫ x, β x (K x z.1.1 z.1.2 (e i)) (K x z.2.1 z.2.2 (e j))) ^ 2
      IntegrableOn f (D ×ˢ D) ∧ (∫ z in D ×ˢ D, f z) ≤
        C * (Fintype.card ι : ℝ) ^ 2 * (M * L ^ 2) ^ 2 * (σ - a) := by
  obtain ⟨C, hC, hheat⟩ := exists_setIntegral_torusHeatKernel_sq_two_time_le
  refine ⟨C, hC, ?_⟩
  intro a σ t δ haσ hσt ht hδ hδmax E F _ _ _ _ _ _ K L M hM β hβ hβM hsmooth hcont hbound ι _ e D f
  let pairing (i j : ι) (z : (ℝ × Torus2) × (ℝ × Torus2)) :=
    ∫ x, β x (K x z.1.1 z.1.2 (e i)) (K x z.2.1 z.2.2 (e j))
  let γ (z : (ℝ × Torus2) × (ℝ × Torus2)) :=
    torusHeatKernel (2 * t - z.1.1 - z.2.1 + 2 * δ) (z.1.2 - z.2.2)
  have hD : MeasurableSet D := measurableSet_Ioo.preimage measurable_fst
  let ν : Measure ((ℝ × Torus2) × (ℝ × Torus2)) := volume.restrict (D ×ˢ D)
  let : MeasurableSpace (E →L[ℝ] F) := borel _
  let : BorelSpace (E →L[ℝ] F) := ⟨rfl⟩
  have hKm := jump_windowKernel_measurable hsmooth hcont
  have hmem := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Torus2))).ae
    (ae_restrict_mem (μ := volume) (hD.prod hD))
  have hK₁ : AEStronglyMeasurable (fun z : _ × Torus2 => K z.2 z.1.1.1 z.1.1.2)
      (ν.prod volume) := by
    have hm : Measurable (fun z : ((ℝ × Torus2) × (ℝ × Torus2)) × Torus2 =>
        D.indicator (fun w => K z.2 w.1 w.2) z.1.1) :=
      hKm.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
    exact hm.aestronglyMeasurable.congr (hmem.mono fun z hz => indicator_of_mem hz.1 _)
  have hK₂ : AEStronglyMeasurable (fun z : _ × Torus2 => K z.2 z.1.2.1 z.1.2.2)
      (ν.prod volume) := by
    have hm : Measurable (fun z : ((ℝ × Torus2) × (ℝ × Torus2)) × Torus2 =>
        D.indicator (fun w => K z.2 w.1 w.2) z.1.2) :=
      hKm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact hm.aestronglyMeasurable.congr (hmem.mono fun z hz => indicator_of_mem hz.2 _)
  have hf (i j : ι) : AEStronglyMeasurable (pairing i j) ν := by
    have heval (v : E) : Continuous (fun f : E →L[ℝ] F => f v) :=
      (ContinuousLinearMap.apply ℝ F v).continuous
    have hβ' := hβ.comp_snd (μ := ν)
    have hc₁ : Continuous (fun p : (F →L[ℝ] F →L[ℝ] ℝ) × F => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    have hc₂ : Continuous (fun p : (F →L[ℝ] ℝ) × F => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    have h₁ := hc₁.comp_aestronglyMeasurable
      (hβ'.prodMk ((heval (e i)).comp_aestronglyMeasurable hK₁))
    exact (hc₂.comp_aestronglyMeasurable
      (h₁.prodMk ((heval (e j)).comp_aestronglyMeasurable hK₂))).integral_prod_right'
  have hμ : ν = volume.restrict
      ((Prod.fst ⁻¹' Ioc a σ : Set (ℝ × Torus2)) ×ˢ (Prod.fst ⁻¹' Ioc a σ)) := by
    have h : (volume : Measure (ℝ × Torus2)).restrict D =
        volume.restrict (Prod.fst ⁻¹' Ioc a σ) := by
      rw [show D = Ioo a σ ×ˢ univ by ext; simp [D],
        show (Prod.fst ⁻¹' Ioc a σ : Set (ℝ × Torus2)) = Ioc a σ ×ˢ univ by ext; simp,
        Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
        restrict_Ioo_eq_restrict_Ioc]
    dsimp only [ν]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict, h]
  obtain ⟨hg, hgle⟩ := hheat (κ := 2 * δ) haσ hσt ht (by positivity) (by linarith)
  change Integrable (fun z => γ z ^ 2) _ at hg
  change (∫ z, γ z ^ 2 ∂_) ≤ C * (σ - a) at hgle
  rw [← hμ] at hg hgle
  have hpoint : ∀ᵐ z ∂ν, ∀ i j, |pairing i j z| ≤ (M * L ^ 2) * γ z := by
    filter_upwards [ae_restrict_mem (hD.prod hD)] with z hz i j
    have hpos (s : ℝ) (hs : s ∈ Ioo a σ) : 0 < t - s + δ := by linarith [hs.2]
    let p₁ (x : Torus2) := torusHeatKernel (t - z.1.1 + δ) (x - z.1.2)
    let p₂ (x : Torus2) := torusHeatKernel (t - z.2.1 + δ) (x - z.2.2)
    have hc₁ : Continuous p₁ :=
      (continuous_torusHeatKernel (hpos _ hz.1)).comp (continuous_id.sub continuous_const)
    have hc₂ : Continuous p₂ :=
      (continuous_torusHeatKernel (hpos _ hz.2)).comp (continuous_id.sub continuous_const)
    have hInt : Integrable (fun x => (M * L ^ 2) * (p₁ x * p₂ x)) :=
      ((hc₁.mul hc₂).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)
    calc
      _ ≤ ∫ x, (M * L ^ 2) * (p₁ x * p₂ x) := by
        refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
          (ae_of_all _ fun _ => abs_nonneg _) hInt (ae_of_all _ fun x => ?_))
        have hv : ‖K x z.1.1 z.1.2 (e i)‖ ≤ L * p₁ x :=
          (ContinuousLinearMap.le_opNorm _ _).trans (by
            simpa only [e.norm_eq_one, mul_one] using hbound x z.1.1 hz.1 z.1.2)
        have hw : ‖K x z.2.1 z.2.2 (e j)‖ ≤ L * p₂ x :=
          (ContinuousLinearMap.le_opNorm _ _).trans (by
            simpa only [e.norm_eq_one, mul_one] using hbound x z.2.1 hz.2 z.2.2)
        change |β x _ _| ≤ M * L ^ 2 * (p₁ x * p₂ x)
        rw [show M * L ^ 2 * (p₁ x * p₂ x) = M * (L * p₁ x) * (L * p₂ x) by ring]
        have hβnorm := (β x).le_opNorm₂ (K x z.1.1 z.1.2 (e i)) (K x z.2.1 z.2.2 (e j))
        rw [Real.norm_eq_abs] at hβnorm
        refine hβnorm.trans ?_
        have hp₁ := (norm_nonneg _).trans hv
        have hp₂ := (norm_nonneg _).trans hw
        gcongr
        exact hβM x
      _ = _ := by
        dsimp only [p₁, p₂, γ]
        rw [integral_const_mul, integral_torusHeatKernel_mul_sub_sub (hpos _ hz.1) (hpos _ hz.2)]
        congr 2
        ring
  obtain ⟨hi, hle⟩ := integrable_and_integral_sum_sq_le_of_abs_le hf hg hpoint
  refine ⟨hi, hle.trans ((mul_le_mul_of_nonneg_left hgle (by positivity)).trans_eq ?_)⟩
  ring

private theorem exists_jump_bracket_bilinear {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (b : G →L[ℝ] G →L[ℝ] G) (l₀ l₁ : E →L[ℝ] G)
    (hl₀ : ∀ u, ‖l₀ u‖ ≤ ‖u‖) (hl₁ : ∀ u, ‖l₁ u‖ ≤ ‖u‖)
    {F : Torus2 → G} {M : ℝ} (hF : AEStronglyMeasurable F) (hFM : ∀ x, ‖F x‖ ≤ M) :
    ∃ β : Torus2 → E →L[ℝ] E →L[ℝ] ℝ,
      AEStronglyMeasurable β ∧ (∀ x, ‖β x‖ ≤ ‖b‖ * M) ∧
        ∀ x u v, β x u v = inner ℝ (F x) (b (l₀ u) (l₁ v)) := by
  let br := b.bilinearComp l₀ l₁
  let β (x : Torus2) : E →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ E G ℝ (innerSL ℝ (F x))).comp br
  have hβeval (x : Torus2) (u v : E) :
      β x u v = inner ℝ (F x) (b (l₀ u) (l₁ v)) := rfl
  have hbcont : Continuous (fun v : G => ContinuousLinearMap.compL ℝ E G ℝ (innerSL ℝ v)) :=
    (ContinuousLinearMap.compL ℝ E G ℝ).continuous.comp (innerSL ℝ).continuous
  refine ⟨β, (hbcont.clm_comp_const br).comp_aestronglyMeasurable hF, ?_, hβeval⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hFM 0)
  intro x
  apply (β x).opNorm_le_bound₂ (show 0 ≤ ‖b‖ * M by positivity)
  intro u v
  rw [hβeval]
  calc
    _ ≤ ‖F x‖ * ‖b (l₀ u) (l₁ v)‖ := norm_inner_le_norm _ _
    _ ≤ M * (‖b‖ * ‖u‖ * ‖v‖) := mul_le_mul (hFM x)
      (b.le_of_opNorm₂_le_of_le le_rfl (hl₀ u) (hl₁ v))
      (norm_nonneg _) hM
    _ = _ := by ring

/-- Internal (L13208–13224, the second-chaos kernel bound of `le:decay_mechanism_fluctuations`,
jump case). For `a < σ < t ≤ a + 2` and `|F| ≤ M`, the kernel
`𝒦(s₁, y₁, s₂, y₂)(v ⊗ w) = ∫_x ⟨F, [(Q(s₁, y₁; t, x) v)⁰, (Q(s₂, y₂; t, x) w)¹]⟩` satisfies
`‖𝒦‖²_{L²(((a,σ) × 𝕋²)²)} ≤ C |ι|² ‖[·,·]‖² M² Gr⁸ (σ − a)`. Route: as
`exists_setIntegral_sum_sq_integral_inner_bracket_isCovHeatKernelCurv_le`, with
`norm_jumpKernel_le_of_Ioc` and an exponent bound from `intervalIntegral.integral_mono_interval`
with `hInt`,
`exists_setIntegral_torusHeatKernel_sq_two_time_le` and `e:boundIntegral` (L13220–13223).
Generalized in place (#107, lead comment 7093356725): the pre-jump flow is on `Ioc a σ`,
with the integrability `hInt` of its curvature sup. -/
theorem exists_setIntegral_sum_sq_integral_inner_bracket_jumpKernel_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {a σ t M : ℝ}
      {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤}
      {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} {F : Torus2 → 𝔤}
      {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (OneFormVal 𝔤)),
      IsYMFlowOn S (Ioc a σ) Bm →
      IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) volume a σ →
      IsYMFlowOn S (Icc σ (a + 2)) Bp →
      IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm →
      IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp →
      (∀ t ∈ Ioc σ (a + 2), ∀ x z,
        Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z))) →
      (∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
        Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z)) →
      a < σ → σ < t → t ≤ a + 2 →
      AEStronglyMeasurable F → (∀ x, ‖F x‖ ≤ M) →
      IntegrableOn (fun z : (ℝ × Torus2) × (ℝ × Torus2) => ∑ i, ∑ j,
          (∫ x, inner ℝ (F x)
            (S.bracket ((Q z.1.1 z.1.2 t x (e i)) 0) ((Q z.2.1 z.2.2 t x (e j)) 1))) ^ 2)
          ((Prod.fst ⁻¹' Ioo a σ) ×ˢ (Prod.fst ⁻¹' Ioo a σ)) ∧
        (∫ z in (Prod.fst ⁻¹' Ioo a σ) ×ˢ (Prod.fst ⁻¹' Ioo a σ), ∑ i, ∑ j,
          (∫ x, inner ℝ (F x)
            (S.bracket ((Q z.1.1 z.1.2 t x (e i)) 0) ((Q z.2.1 z.2.2 t x (e j)) 1))) ^ 2) ≤
          C * (Fintype.card ι : ℝ) ^ 2 * ‖S.bracket.toContinuousBilinearMap‖ ^ 2 * M ^ 2 *
            Real.exp (8 * ‖S.bracket.toContinuousBilinearMap‖ *
              ((∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
                ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖)) * (σ - a) := by
  obtain ⟨C, hC, hdet⟩ := jump_kernel_pairing_gaussian_bound
  refine ⟨C, hC, ?_⟩
  intro S a σ t M Bm Bp qm qp Kp Q F ι _ e hBm hInt hBp hqm hqp hKp hQ haσ hσt ht hF hFM
  let b := ‖S.bracket.toContinuousBilinearMap‖
  let J := (∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
    ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖
  let L := Real.exp (2 * b * J)
  have ht' : t ∈ Ioc σ (a + 2) := ⟨hσt, ht⟩
  obtain ⟨β, hβ, hβM, hβeval⟩ := exists_jump_bracket_bilinear
    S.bracket.toContinuousBilinearMap (PiLp.proj 2 (fun _ : Fin 2 => 𝔤) 0)
    (PiLp.proj 2 _ 1) (fun u => PiLp.norm_apply_le u 0) (fun u => PiLp.norm_apply_le u 1) hF hFM
  have hM : 0 ≤ M := (norm_nonneg _).trans (hFM 0)
  have h := hdet (δ := 0) haσ.le hσt (by linarith) le_rfl (by norm_num)
    (K := fun x s y => Q s y t x) (L := L) (M := b * M) (β := β)
    (mul_nonneg (norm_nonneg S.bracket.toContinuousBilinearMap) hM)
    hβ hβM (contDiffOn_jumpKernel_source S hBp hqm hqp hKp hQ ht')
    (fun _ hs _ => (continuous_jumpKernel_field S hBp hqm hqp hKp hQ hs ht').1.comp
      (continuous_const.prodMk continuous_id))
    (fun x _ hs y => by
      simpa only [add_zero] using
        norm_jumpKernel_le_window S hBm hInt hBp hqm hqp hKp hQ hs ht' y x) e
  simp only [hβeval] at h
  refine ⟨h.1, h.2.trans_eq ?_⟩
  have hexp : L ^ 4 = Real.exp (8 * b * J) := by
    dsimp only [L]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  change C * (Fintype.card ι : ℝ) ^ 2 * (b * M * L ^ 2) ^ 2 * (σ - a) =
    C * (Fintype.card ι : ℝ) ^ 2 * b ^ 2 * M ^ 2 * Real.exp (8 * b * J) * (σ - a)
  rw [mul_pow, ← pow_mul, hexp]
  ring

private theorem jump_weighted_gradient_mono (S : YMHSetting n 𝔤 V) {σ m t : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hσm : σ ≤ m) (hmt : m < t)
    (hB : ContDiffOn ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc σ t ×ˢ univ)) :
    0 ≤ weightedCurvatureGradient01L1 S S.bracket B m t ∧
      weightedCurvatureGradient01L1 S S.bracket B m t ≤
        weightedCurvatureGradient01L1 S S.bracket B σ t := by
  let R (r : ℝ) (x : Torus2) := curvature S (B r) x 0 1
  have hR := contDiffOn_curvature_component_on_slab S (hσm.trans_lt hmt) (m := 1)
    (by simpa only [one_add_one_eq_two] using hB) 0 1
  have hj (j : Fin 2) :
      Continuous (fun z : Icc σ t × Torus2 => covD S.bracket (B z.1) j (R z.1) z.2) := by
    apply continuous_torusLift_slab (f := fun r => covD S.bracket (B r) j (R r))
    have hp := contDiffOn_torusPartial_lift (f := R) (hσm.trans_lt hmt) (m := 0)
      (by simpa only [zero_add] using hR) j
    have hb := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp_continuousOn
      hB.continuousOn
    exact hp.continuousOn.add ((S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
      hb).clm_apply hR.continuousOn)
  have hc : Continuous (fun z : Icc σ t × Torus2 =>
      covariantGradient S.bracket (B z.1) (R z.1) z.2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.continuous.comp (continuous_pi hj)
  obtain ⟨hc', hle⟩ := continuousOn_iSup_norm_torus_slab
    (F := fun r z => covariantGradient S.bracket (B r) (R r) z) hc
  let U (r : ℝ) := 2 * ‖S.bracket.toContinuousBilinearMap‖ *
    (⨆ z : Torus2, ‖covariantGradient S.bracket (B r) (R r) z‖)
  have hU (r : ℝ) (hr : r ∈ Icc σ t) : 0 ≤ U r :=
    mul_nonneg (by positivity) ((norm_nonneg _).trans (hle r hr 0))
  have hcont (s : ℝ) : ContinuousOn (fun r => Real.sqrt (r - s) * U r) (Icc σ t) :=
    (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn.mul
      (hc'.const_mul _)
  change 0 ≤ (∫ r in m..t, Real.sqrt (r - m) * U r) ∧
    (∫ r in m..t, Real.sqrt (r - m) * U r) ≤ ∫ r in σ..t, Real.sqrt (r - σ) * U r
  have hsub : Icc m t ⊆ Icc σ t := Icc_subset_Icc_left hσm
  refine ⟨intervalIntegral.integral_nonneg hmt.le (fun r hr =>
    mul_nonneg (Real.sqrt_nonneg _) (hU r (hsub hr))), ?_⟩
  refine (intervalIntegral.integral_mono_on hmt.le
    (((hcont m).mono hsub).intervalIntegrable_of_Icc hmt.le)
    (((hcont σ).mono hsub).intervalIntegrable_of_Icc hmt.le) ?_).trans
    (intervalIntegral.integral_mono_interval hσm hmt.le le_rfl ?_
      ((hcont σ).intervalIntegrable_of_Icc (hσm.trans hmt.le)))
  · exact fun r hr => mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (sub_le_sub_left hσm _)) (hU r (hsub hr))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact mul_nonneg (Real.sqrt_nonneg _) (hU r (Ioc_subset_Icc_self hr))

private theorem exists_norm_terminalGradient_jumpKernel_le_window :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {a σ : ℝ} {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤}
      {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
      IsYMFlowOn S (Ioc a σ) Bm →
      IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) volume a σ →
      IsYMFlowOn S (Icc σ (a + 2)) Bp →
      IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm →
      IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp →
      (∀ t ∈ Ioc σ (a + 2), ∀ x z,
        Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z))) →
      (∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
        Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z)) →
      ∀ {s t : ℝ}, s ∈ Ioo a σ → t ∈ Ioc σ (a + 2) →
      ∀ (k : Fin 2) (y x : Torus2),
        ‖curvatureTerminalGradientKernel S Bp Q k s y t x‖ ≤
          C * Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ *
              ((∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
                ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖)) *
            (1 + weightedCurvatureGradient01L1 S S.bracket Bp σ t) / Real.sqrt ((t - σ) / 2) *
            torusHeatKernel (t - s + 7 * ((t - σ) / 2)) (x - y) := by
  obtain ⟨C, hC, hgrad⟩ := exists_norm_terminalGradient_jumpKernel_le_of_Ioc
    (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S a σ Bm Bp qm qp Kp Q hBm hInt hBp hqm hqp hKp hQ s t hs ht k y x
  let m := (σ + t) / 2
  have hσm : σ < m := by dsimp [m]; linarith [ht.1]
  have hmt : m < t := by dsimp [m]; linarith [ht.1]
  have hlag : t - m ≤ 1 := by dsimp [m]; linarith [ht.2, hs.1, hs.2]
  have h := hgrad S hBm hBp hqm hqp hKp hQ hs.1 hs.2 hσm hmt ht.2 hlag k y x
  rw [show t - m = (t - σ) / 2 by dsimp [m]; ring,
    show 8 * ((t - σ) / 2) + (m - s) = t - s + 7 * ((t - σ) / 2) by dsimp [m]; ring] at h
  refine h.trans ?_
  have hJ := intervalIntegral.integral_mono_interval hs.1.le hs.2.le le_rfl
    (ae_of_all _ fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hInt
  obtain ⟨hH₀, hH⟩ := jump_weighted_gradient_mono S hσm.le hmt
    ((hBp.1.of_le (by simp)).mono (prod_mono (Icc_subset_Icc_right ht.2) Subset.rfl))
  have hp := (torusHeatKernel_pos
    (show 0 < t - s + 7 * ((t - σ) / 2) by linarith [hs.2, ht.1]) (x - y)).le
  gcongr

/-- Internal (L13249–13261 and Q5f, jump case; the second-chaos kernel bound for a general linear
read-out of the terminal gradient). For a continuous linear `Λ : 𝔤² × 𝔤² → W` applied to
`(∇⁰Q, ∇¹Q)`, the kernel
`𝒦(s₁, y₁, s₂, y₂)(v ⊗ w) = ∫_x ⟨Λ(∇Q(s₁, y₁; t, x) v), Λ(∇Q(s₂, y₂; t, x) w)⟩`
satisfies `‖𝒦‖²_{L²(((a,σ) × 𝕋²)²)} ≤ C |ι|² ‖Λ‖⁴ e^{16‖[·,·]‖ J} (1 + 𝓕_{[σ,t],1})⁴ (σ − a)
(t − σ)^{−2}`,
`J = ∫_a^σ sup|F_{B⁻}| + ∫_σ^t sup|F_{B⁺}|`. The pre-jump flow is on `Ioc a σ`, and `hInt`
gives a bound uniform as `s ↓ a`. The in-place generalization of J3c,
`exists_setIntegral_sum_sq_integral_inner_terminalGradient_jumpKernel_le`, follows from this
bound with `Λ = fst` or `Λ = snd`. The choices `Λ(u, u') = u₁ − u'₀` (curl) and
`Λ(u, u') = u₀ + u'₁` (div) serve the curl/div fluctuations. Apply the private
`jump_kernel_pairing_gaussian_bound` with `β = innerSL ∘ (Λ × Λ)` and `M = ‖Λ‖²`. The private
`exists_norm_terminalGradient_jumpKernel_le_window` uses
`exists_norm_terminalGradient_jumpKernel_le_of_Ioc` and `intervalIntegral.integral_mono_interval`
with `hInt` to bound the exponent. Smoothness in the source and continuity in the target follow
from `contDiffOn_terminalGradient_jumpKernel_source` and `continuous_jumpKernel_field`,
respectively. -/
theorem exists_setIntegral_sum_sq_integral_inner_clm_terminalGradient_jumpKernel_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {a σ t : ℝ}
      {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤}
      {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      (Λ : OneFormVal 𝔤 × OneFormVal 𝔤 →L[ℝ] W)
      {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (OneFormVal 𝔤)),
      IsYMFlowOn S (Ioc a σ) Bm →
      IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) volume a σ →
      IsYMFlowOn S (Icc σ (a + 2)) Bp →
      IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm →
      IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp →
      (∀ t ∈ Ioc σ (a + 2), ∀ x z,
        Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z))) →
      (∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
        Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z)) →
      a < σ → σ < t → t ≤ a + 2 →
      IntegrableOn (fun z : (ℝ × Torus2) × (ℝ × Torus2) => ∑ i, ∑ j,
          (∫ x, inner ℝ
            (Λ (curvatureTerminalGradientKernel S Bp Q 0 z.1.1 z.1.2 t x (e i),
              curvatureTerminalGradientKernel S Bp Q 1 z.1.1 z.1.2 t x (e i)))
            (Λ (curvatureTerminalGradientKernel S Bp Q 0 z.2.1 z.2.2 t x (e j),
              curvatureTerminalGradientKernel S Bp Q 1 z.2.1 z.2.2 t x (e j)))) ^ 2)
          ((Prod.fst ⁻¹' Ioo a σ) ×ˢ (Prod.fst ⁻¹' Ioo a σ)) ∧
        (∫ z in (Prod.fst ⁻¹' Ioo a σ) ×ˢ (Prod.fst ⁻¹' Ioo a σ), ∑ i, ∑ j,
          (∫ x, inner ℝ
            (Λ (curvatureTerminalGradientKernel S Bp Q 0 z.1.1 z.1.2 t x (e i),
              curvatureTerminalGradientKernel S Bp Q 1 z.1.1 z.1.2 t x (e i)))
            (Λ (curvatureTerminalGradientKernel S Bp Q 0 z.2.1 z.2.2 t x (e j),
              curvatureTerminalGradientKernel S Bp Q 1 z.2.1 z.2.2 t x (e j)))) ^ 2) ≤
          C * (Fintype.card ι : ℝ) ^ 2 * ‖Λ‖ ^ 4 *
            Real.exp (16 * ‖S.bracket.toContinuousBilinearMap‖ *
              ((∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
                ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖)) *
            (1 + weightedCurvatureGradient01L1 S S.bracket Bp σ t) ^ 4 * (σ - a) /
            (t - σ) ^ 2 := by
  obtain ⟨C, hC, hdet⟩ := jump_kernel_pairing_gaussian_bound
  obtain ⟨L, hL, hgrad⟩ := exists_norm_terminalGradient_jumpKernel_le_window
    (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨4 * C * L ^ 4, by positivity, ?_⟩
  intro S a σ t Bm Bp qm qp Kp Q W _ _ Λ ι _ e hBm hInt hBp hqm hqp hKp hQ haσ hσt ht
  let E := OneFormVal 𝔤
  let : NormedAddCommGroup E := inferInstanceAs (NormedAddCommGroup (OneFormVal 𝔤))
  let : NormedSpace ℝ E := inferInstanceAs (NormedSpace ℝ (OneFormVal 𝔤))
  let b := ‖S.bracket.toContinuousBilinearMap‖
  let J := (∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
    ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖
  let H := 1 + weightedCurvatureGradient01L1 S S.bracket Bp σ t
  let d := (t - σ) / 2
  let A := L * Real.exp (4 * b * J) * H / Real.sqrt d
  have hd : 0 < d := by dsimp [d]; linarith
  have ht' : t ∈ Ioc σ (a + 2) := ⟨hσt, ht⟩
  let K (k : Fin 2) (x : Torus2) (s : ℝ) (y : Torus2) : E →L[ℝ] E :=
    curvatureTerminalGradientKernel S Bp Q k s y t x
  let pair : ((E →L[ℝ] E) × (E →L[ℝ] E)) →L[ℝ] (E →L[ℝ] E × E) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).toLinearIsometry.toContinuousLinearMap
  let β := (innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ).bilinearComp Λ Λ
  have hβ : ‖β‖ ≤ ‖Λ‖ ^ 2 := by
    apply β.opNorm_le_bound₂ (sq_nonneg _)
    intro u v
    change ‖inner ℝ (Λ u) (Λ v)‖ ≤ _
    calc
      _ ≤ ‖Λ u‖ * ‖Λ v‖ := norm_inner_le_norm _ _
      _ ≤ (‖Λ‖ * ‖u‖) * (‖Λ‖ * ‖v‖) :=
        mul_le_mul (Λ.le_opNorm u) (Λ.le_opNorm v) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hsmooth (k : Fin 2) (x : Torus2) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K k x z.1 (torusProj z.2))
        (Ioo a σ ×ˢ univ) :=
    contDiffOn_terminalGradient_jumpKernel_source S hBp hqm hqp hKp hQ k ht' x
  have hcont (k : Fin 2) (s : ℝ) (hs : s ∈ Ioo a σ) (y : Torus2) :
      Continuous (fun x => K k x s y) :=
    ((continuous_jumpKernel_field S hBp hqm hqp hKp hQ hs ht').2 k).comp
      (continuous_const.prodMk continuous_id)
  have h := hdet (δ := 7 * d) haσ.le hσt (by linarith) (by positivity)
    (by dsimp [d]; linarith) (K := fun x s y => (K 0 x s y).prod (K 1 x s y))
    (L := A) (M := ‖Λ‖ ^ 2) (sq_nonneg _) (β := fun _ => β)
    aestronglyMeasurable_const (fun _ => hβ)
    (fun x => pair.contDiff.comp_contDiffOn ((hsmooth 0 x).prodMk (hsmooth 1 x)))
    (fun s hs y => pair.continuous.comp ((hcont 0 s hs y).prodMk (hcont 1 s hs y)))
    (fun x _ hs y => by
      rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, max_le_iff]
      exact ⟨hgrad S hBm hInt hBp hqm hqp hKp hQ hs ht' 0 y x,
        hgrad S hBm hInt hBp hqm hqp hKp hQ hs ht' 1 y x⟩) e
  simp only [β, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.prod_apply,
    innerSL_apply_apply, K] at h
  refine ⟨h.1, h.2.trans_eq ?_⟩
  have hexp : Real.exp (4 * b * J) ^ 4 = Real.exp (16 * b * J) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hsqrt : Real.sqrt d ^ 4 = d ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hd.le]
  change C * (Fintype.card ι : ℝ) ^ 2 * (‖Λ‖ ^ 2 * A ^ 2) ^ 2 * (σ - a) =
    4 * C * L ^ 4 * (Fintype.card ι : ℝ) ^ 2 * ‖Λ‖ ^ 4 * Real.exp (16 * b * J) * H ^ 4 *
      (σ - a) / (t - σ) ^ 2
  rw [mul_pow, ← pow_mul, ← pow_mul]
  simp only [Nat.reduceMul, A, div_pow, mul_pow, hexp, hsqrt, d]
  field_simp [ne_of_gt (sub_pos.mpr hσt)]
  ring

/-- Internal (L13249–13261, the second-chaos kernel bound of `le:curl_square_fluctuations` as
printed, jump case, direction `k`). The kernel
`𝒦(s₁, y₁, s₂, y₂)(v ⊗ w) = ∫_x ⟨∇^k Q(s₁, y₁; t, x) v, ∇^k Q(s₂, y₂; t, x) w⟩` satisfies
`‖𝒦‖²_{L²(((a,σ) × 𝕋²)²)} ≤ C |ι|² e^{16‖[·,·]‖ J} (1 + 𝓕_{[σ,t],1})⁴ (σ − a)(t − σ)^{−2}`,
`J = ∫_a^σ sup|F_{B⁻}| + ∫_σ^t sup|F_{B⁺}|`. Apply
`exists_setIntegral_sum_sq_integral_inner_clm_terminalGradient_jumpKernel_le` with `Λ = fst`
or `Λ = snd`, according to `k`, and use `‖Λ‖ ≤ 1`.
Generalized in place (#107, lead comment 7093356725): the pre-jump flow is on `Ioc a σ`,
with the integrability `hInt` of its curvature sup. -/
theorem exists_setIntegral_sum_sq_integral_inner_terminalGradient_jumpKernel_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {a σ t : ℝ}
      {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤}
      {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} (k : Fin 2)
      {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (OneFormVal 𝔤)),
      IsYMFlowOn S (Ioc a σ) Bm →
      IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) volume a σ →
      IsYMFlowOn S (Icc σ (a + 2)) Bp →
      IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm →
      IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp →
      (∀ t ∈ Ioc σ (a + 2), ∀ x z,
        Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z))) →
      (∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
        Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z)) →
      a < σ → σ < t → t ≤ a + 2 →
      IntegrableOn (fun z : (ℝ × Torus2) × (ℝ × Torus2) => ∑ i, ∑ j,
          (∫ x, inner ℝ (curvatureTerminalGradientKernel S Bp Q k z.1.1 z.1.2 t x (e i))
            (curvatureTerminalGradientKernel S Bp Q k z.2.1 z.2.2 t x (e j))) ^ 2)
          ((Prod.fst ⁻¹' Ioo a σ) ×ˢ (Prod.fst ⁻¹' Ioo a σ)) ∧
        (∫ z in (Prod.fst ⁻¹' Ioo a σ) ×ˢ (Prod.fst ⁻¹' Ioo a σ), ∑ i, ∑ j,
          (∫ x, inner ℝ (curvatureTerminalGradientKernel S Bp Q k z.1.1 z.1.2 t x (e i))
            (curvatureTerminalGradientKernel S Bp Q k z.2.1 z.2.2 t x (e j))) ^ 2) ≤
          C * (Fintype.card ι : ℝ) ^ 2 *
            Real.exp (16 * ‖S.bracket.toContinuousBilinearMap‖ *
              ((∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
                ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖)) *
            (1 + weightedCurvatureGradient01L1 S S.bracket Bp σ t) ^ 4 * (σ - a) /
            (t - σ) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_setIntegral_sum_sq_integral_inner_clm_terminalGradient_jumpKernel_le
      (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S a σ t Bm Bp qm qp Kp Q k ι _ e hBm hInt hBp hqm hqp hKp hQ haσ hσt ht
  let E := OneFormVal 𝔤
  let J := (∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
    ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖
  let H := 1 + weightedCurvatureGradient01L1 S S.bracket Bp σ t
  have project (Λ : E × E →L[ℝ] E) (hΛ : ‖Λ‖ ≤ 1) :=
    (hbound S Λ e hBm hInt hBp hqm hqp hKp hQ haσ hσt ht).imp_right fun h =>
      h.trans (calc
        _ ≤ C * (Fintype.card ι : ℝ) ^ 2 * 1 *
            Real.exp (16 * ‖S.bracket.toContinuousBilinearMap‖ * J) * H ^ 4 * (σ - a) /
            (t - σ) ^ 2 := by
          have hpow : ‖Λ‖ ^ 4 ≤ 1 := by
            simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg Λ) hΛ 4
          gcongr
        _ = _ := by rw [mul_one])
  have hk : k = 0 ∨ k = 1 := by fin_cases k <;> decide
  rcases hk with rfl | rfl
  · simpa only [ContinuousLinearMap.coe_fst'] using
      project (ContinuousLinearMap.fst ℝ E E) (ContinuousLinearMap.norm_fst_le ℝ E E)
  · simpa only [ContinuousLinearMap.coe_snd'] using
      project (ContinuousLinearMap.snd ℝ E E) (ContinuousLinearMap.norm_snd_le ℝ E E)

private theorem jump_terminalGradient_column (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    {s t : ℝ} {y : Torus2} (hQ : ContDiff ℝ 1 (q s y t ∘ torusProj))
    (k l : Fin 2) (x : Torus2) (v : OneFormVal 𝔤) :
    curvatureTerminalGradientKernel S B q k s y t x v l =
      covD S.bracket (B t) k (fun z => q s y t z v l) x := by
  let Q := q s y t
  let L := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) l).comp
    (ContinuousLinearMap.apply ℝ (OneFormVal 𝔤) v)
  have hconnection :
      oneFormKernelConnection S.bracket (B t) k x (Q x v) l =
        S.bracket (B t x k) (Q x v l) := by
    classical
    change ∑ j : Fin 2, S.bracket (if j = l then B t x k else 0) (Q x v j) = _
    rw [Finset.sum_eq_single l]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  unfold curvatureTerminalGradientKernel covDTerminalKernel covD
  simp only [add_apply,
    ContinuousLinearMap.comp_apply, PiLp.add_apply]
  change (torusPartial k Q x) v l + oneFormKernelConnection S.bracket (B t) k x (Q x v) l = _
  exact congrArg₂ (· + ·) (torusPartial_clm_comp L hQ k x).symm hconnection

/-- Internal (J4b; L13136–13157, L13227–13261). The terminal-gradient kernel of the glued kernel
is the frozen `covD` of its columns: for `a < s < σ < t ≤ a + 2`,
`(∇^k Q(s, y; t, x) v)_l = covD_{B⁺(t), k}(Q(s, y; t, ·) v)_l (x)`. Route: the private
`jump_terminalGradient_column` (generic, hypothesis `ContDiff ℝ 1 (q s y t ∘ torusProj)`)
with `(contDiff_jumpKernel_target S hBp hqm hqp hKp hQ hs ht y).of_le (by simp)` (DraftJcd3 C3, in
`Stochastic/JumpKernel`). No `hBm`. -/
theorem curvatureTerminalGradientKernel_jump_apply (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {Bm : ℝ → Torus2 → OneFormVal 𝔤}
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    (k : Fin 2) {s t : ℝ} (hs : s ∈ Ioo a σ) (ht : t ∈ Ioc σ (a + 2)) (y x : Torus2)
    (v : OneFormVal 𝔤) (l : Fin 2) :
    curvatureTerminalGradientKernel S Bp Q k s y t x v l =
      covD S.bracket (Bp t) k (fun z => Q s y t z v l) x := by
  exact jump_terminalGradient_column S
    ((contDiff_jumpKernel_target S hBp hqm hqp hKp hQ hs ht y).of_le (by simp)) k l x v

/-- Internal (J4c; L13136–13157, L13227–13261, the anchors' kernel hypothesis). A kernel family
named by the frozen `covD` form on `(a, σ)` (the `hK` of `cross_term_expansion` and
`curl_square_fluctuations`, with `B = Bp`) equals `curvatureTerminalGradientKernel` there.
Route: `ContinuousLinearMap.ext`, `PiLp.ext`, `hK` and `curvatureTerminalGradientKernel_jump_apply`.
Feeds `tendsto_eLpNorm_noisePathIntegral_window_congr` (W1b). -/
theorem eq_curvatureTerminalGradientKernel_of_covD_jump (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {Bm : ℝ → Torus2 → OneFormVal 𝔤}
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    (k : Fin 2) {t : ℝ} (ht : t ∈ Ioc σ (a + 2))
    {K : Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ x, ∀ s ∈ Ioo a σ, ∀ y v i,
      K x s y v i = covD S.bracket (Bp t) k (fun x' => Q s y t x' v i) x) :
    ∀ x, ∀ s ∈ Ioo a σ, ∀ y, K x s y = curvatureTerminalGradientKernel S Bp Q k s y t x := by
  intro x s hs y
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro l
  exact (hK x s hs y v l).trans
    (curvatureTerminalGradientKernel_jump_apply S hBp hqm hqp hKp hQ k hs ht y x v l).symm

end JumpKernelSquares

private theorem exists_uniform_jump_windowKernel_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a σ t δ L : ℝ} (hgap : 0 < t - σ + δ)
    {K : Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hK : ∀ x, ∀ s ∈ Ioo a σ, ∀ y, ‖K x s y‖ ≤ L * torusHeatKernel (t - s + δ) (x - y)) :
    ∃ C : ℝ, ∀ x, ∀ s ∈ Ioo a σ, ∀ y, ‖K x s y‖ ≤ C := by
  obtain ⟨C, hC, hheat⟩ := exists_bound_torusLift_slab
    (f := torusHeatKernel) (a := t - σ + δ) (b := t - a + δ)
    (contDiffOn_torusHeatKernel_lift.continuousOn.mono
      (prod_mono (fun _ hd => hgap.trans_le hd.1) Subset.rfl))
  refine ⟨max 0 L * C, fun x s hs y => (hK x s hs y).trans ?_⟩
  have hd : t - s + δ ∈ Icc (t - σ + δ) (t - a + δ) :=
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hp := (torusHeatKernel_pos (hgap.trans_le hd.1) (x - y)).le
  exact mul_le_mul (le_max_right _ _) ((le_abs_self _).trans (hheat _ hd _))
    hp (le_max_left _ _)

/-! ## J3-C. The §10.3 jump-case fields and moments (route (b), W5) -/

section JumpFluctuationMoments

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- Internal (L13135 and L13136–13261 jump case, Q2 refinement, W5: the field
`Z(t) = e^{(t−σ)Δ^F_{B(σ+)}} Ψ_B(σ)` with a jump at `σ` has a jointly measurable version, in the
`L²` window mode). `IsCylindricalWiener.exists_stronglyMeasurable_windowField` with
`contDiffOn_jumpKernel_source`, the uniform bound from `norm_jumpKernel_le` (`s ↦ p(t − s, ·)`
bounded for `t − s ∈ [t − σ, t − a]`, as the private `exists_torusHeatKernel_bound_of_pos_lag`) and
`continuous_jumpKernel_field`. Mode: at each `x`, `L²(P)` limit of `∫_r^{σ'} Q(·, ·; t, x) ξ`
along `(𝓝[>] a) ×ˢ (𝓝[<] σ)`, a.s. equal to `cylindricalVectorIntegral` of the full row on
`(a, σ]`; a.s. convergence only along subsequences or summable exhaustions. -/
theorem IsCylindricalWiener.exists_stronglyMeasurable_jumpField
    (S : YMHSetting n 𝔤 V) {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W) {a σ : ℝ} (ha : 0 ≤ a) (haσ : a < σ)
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Icc a σ) Bm)
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {t : ℝ} (hσt : σ < t) (ht : t ≤ a + 2) :
    ∃ U : Torus2 × Ω → OneFormVal 𝔤, StronglyMeasurable U ∧ ∀ x,
      Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
          noisePathIntegral (W ω) (fun s y => Q s y t x) w.1 w.2 - U (x, ω)) 2 P)
        ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0) := by
  have hInt := intervalIntegrable_jump_curvature_sup S haσ hBm
  have ht' : t ∈ Ioc σ (a + 2) := ⟨hσt, ht⟩
  obtain ⟨C, hC⟩ := exists_uniform_jump_windowKernel_bound
    (a := a) (σ := σ) (t := t) (K := fun x s y => Q s y t x) (δ := 0) (by linarith)
    (fun x _ hs y => by
      simpa only [add_zero] using
        norm_jumpKernel_le_window S (hBm.mono Ioc_subset_Icc_self) hInt hBp hqm hqp hKp hQ
          hs ht' y x)
  exact hW.exists_stronglyMeasurable_windowField ha haσ
    (contDiffOn_jumpKernel_source S hBp hqm hqp hKp hQ ht') hC
    (fun _ hs _ => (continuous_jumpKernel_field S hBp hqm hqp hKp hQ hs ht').1.comp
      (continuous_const.prodMk continuous_id))

/-- Internal (L13136–13157 and L13227–13261 jump case, W5: the field `∇^k_{B(t)} Z` has a jointly
measurable version in the `L²` window mode). As the previous lemma with
`contDiffOn_terminalGradient_jumpKernel_source`, `exists_norm_terminalGradient_jumpKernel_le` at
`m = (σ + t)/2` (uniform bound) and `continuous_jumpKernel_field`. Mode: as the previous lemma,
for the kernel `∇^k_{B(t)} Q(·, ·; t, x)`. -/
theorem IsCylindricalWiener.exists_stronglyMeasurable_terminalGradient_jumpField
    (S : YMHSetting n 𝔤 V) {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W) {a σ : ℝ} (ha : 0 ≤ a) (haσ : a < σ)
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Icc a σ) Bm)
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {t : ℝ} (hσt : σ < t) (ht : t ≤ a + 2) (k : Fin 2) :
    ∃ U : Torus2 × Ω → OneFormVal 𝔤, StronglyMeasurable U ∧ ∀ x,
      Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
          noisePathIntegral (W ω) (fun s y => curvatureTerminalGradientKernel S Bp Q k s y t x)
            w.1 w.2 - U (x, ω)) 2 P)
        ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0) := by
  have hInt := intervalIntegrable_jump_curvature_sup S haσ hBm
  have ht' : t ∈ Ioc σ (a + 2) := ⟨hσt, ht⟩
  obtain ⟨L, _, hgrad⟩ := exists_norm_terminalGradient_jumpKernel_le_window
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨C, hC⟩ := exists_uniform_jump_windowKernel_bound
    (K := fun x s y => curvatureTerminalGradientKernel S Bp Q k s y t x)
    (δ := 7 * ((t - σ) / 2)) (by linarith)
    (fun x _ hs y => hgrad S (hBm.mono Ioc_subset_Icc_self) hInt hBp hqm hqp hKp hQ hs ht' k y x)
  exact hW.exists_stronglyMeasurable_windowField ha haσ
    (contDiffOn_terminalGradient_jumpKernel_source S hBp hqm hqp hKp hQ k ht') hC
    (fun _ hs _ => ((continuous_jumpKernel_field S hBp hqm hqp hKp hQ hs ht').2 k).comp
      (continuous_const.prodMk continuous_id))

/-- Internal (J3g; L13185–13224, the a.s. integrability conclusion of
`le:decay_mechanism_fluctuations`, background singular at `a`). Every version `U` of the jump
field `Z` (kernel `Q(·, ·; t, x)`) is in `L²(vol ⊗ P)`. Route:
`IsCylindricalWiener.memLp_windowField` (W2a) with `contDiffOn_jumpKernel_source`, the uniform
bound from the private `norm_jumpKernel_le_window` and
`exists_uniform_jump_windowKernel_bound` (as in
`IsCylindricalWiener.exists_stronglyMeasurable_jumpField`), and
`continuous_jumpKernel_field` (J2). Needed in this file because the uniform bound is
private here. -/
theorem IsCylindricalWiener.memLp_jumpField
    (S : YMHSetting n 𝔤 V) {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W) {a σ : ℝ} (ha : 0 ≤ a) (haσ : a < σ)
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Ioc a σ) Bm)
    (hInt : IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) volume a σ)
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {t : ℝ} (hσt : σ < t) (ht : t ≤ a + 2)
    {U : Torus2 × Ω → OneFormVal 𝔤}
    (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hlim : ∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) (fun s y => Q s y t x) w.1 w.2 - U (x, ω)) 2 P)
      ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0)) :
    MemLp U 2 ((volume : Measure Torus2).prod P) := by
  have ht' : t ∈ Ioc σ (a + 2) := ⟨hσt, ht⟩
  obtain ⟨C, hC⟩ := exists_uniform_jump_windowKernel_bound
    (a := a) (σ := σ) (t := t) (K := fun x s y => Q s y t x) (δ := 0) (by linarith)
    (fun x _ hs y => by
      simpa only [add_zero] using
        norm_jumpKernel_le_window S hBm hInt hBp hqm hqp hKp hQ hs ht' y x)
  exact hW.memLp_windowField ha haσ
    (contDiffOn_jumpKernel_source S hBp hqm hqp hKp hQ ht') hC
    (fun _ hs _ => (continuous_jumpKernel_field S hBp hqm hqp hKp hQ hs ht').1.comp
      (continuous_const.prodMk continuous_id)) hU hlim

/-- Internal (J3h; L13136–13157 and L13227–13261, the a.s. integrability conclusions of
`le:cross_term_expansion` and `le:curl_square_fluctuations`, background singular at `a`). Every
version `U` of the field `∇^k_{B(t)} Z` is in `L²(vol ⊗ P)`. Route: as J3g with
`contDiffOn_terminalGradient_jumpKernel_source` and the private
`exists_norm_terminalGradient_jumpKernel_le_window` (as in
`IsCylindricalWiener.exists_stronglyMeasurable_terminalGradient_jumpField`). -/
theorem IsCylindricalWiener.memLp_terminalGradient_jumpField
    (S : YMHSetting n 𝔤 V) {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W) {a σ : ℝ} (ha : 0 ≤ a) (haσ : a < σ)
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Ioc a σ) Bm)
    (hInt : IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) volume a σ)
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {t : ℝ} (hσt : σ < t) (ht : t ≤ a + 2) (k : Fin 2)
    {U : Torus2 × Ω → OneFormVal 𝔤}
    (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hlim : ∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) (fun s y => curvatureTerminalGradientKernel S Bp Q k s y t x)
          w.1 w.2 - U (x, ω)) 2 P) ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0)) :
    MemLp U 2 ((volume : Measure Torus2).prod P) := by
  have ht' : t ∈ Ioc σ (a + 2) := ⟨hσt, ht⟩
  obtain ⟨L, _, hgrad⟩ := exists_norm_terminalGradient_jumpKernel_le_window
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨C, hC⟩ := exists_uniform_jump_windowKernel_bound
    (K := fun x s y => curvatureTerminalGradientKernel S Bp Q k s y t x)
    (δ := 7 * ((t - σ) / 2)) (by linarith)
    (fun x _ hs y => hgrad S hBm hInt hBp hqm hqp hKp hQ hs ht' k y x)
  exact hW.memLp_windowField ha haσ
    (contDiffOn_terminalGradient_jumpKernel_source S hBp hqm hqp hKp hQ k ht') hC
    (fun _ hs _ => ((continuous_jumpKernel_field S hBp hqm hqp hKp hQ hs ht').2 k).comp
      (continuous_const.prodMk continuous_id)) hU hlim

private theorem jump_integral_inner_covD_eq_neg
    (S : YMHSetting n 𝔤 V) {A G Q : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hG : ContDiff ℝ 1 (G ∘ torusProj))
    (hQ : ContDiff ℝ 1 (Q ∘ torusProj)) (k : Fin 2) :
    (∫ x, inner ℝ (G x)
        (WithLp.toLp 2 (fun l => covD S.bracket A k (fun y => Q y l) x) : OneFormVal 𝔤)) =
      -∫ x, inner ℝ
        (WithLp.toLp 2 (fun l => covD S.bracket A k (fun y => G y l) x) : OneFormVal 𝔤)
        (Q x) := by
  have component {f : Torus2 → OneFormVal 𝔤} (hf : ContDiff ℝ 1 (f ∘ torusProj))
      (l : Fin 2) : ContDiff ℝ 1 ((fun y => f y l) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) l).contDiff.comp hf
  simp only [PiLp.inner_apply]
  rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_inner_covD_eq_neg S hA (component hG l) (component hQ l) k, neg_neg]
  · intro l _
    exact ((continuous_covD_bracket S hA (component hG l) k).inner
      (continuous_of_continuous_comp_torusProj (component hQ l).continuous))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  · intro l _
    exact ((continuous_of_continuous_comp_torusProj (component hG l).continuous).inner
      (continuous_covD_bracket S hA (component hQ l) k))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Internal (L13136–13157, `le:cross_term_expansion`, jump case, route (b), W5). Let `U` be any
version of the field `∇^k_{B(t)} Z(t, ·)` and `G` a `C¹` one-form (in the source `G = F_B(t)`).
For `p ≥ 2`,
`‖∫_x ⟨G, U(x, ·)⟩‖_{L^p} ≤ √(p + 2) Gr (σ − a)^{1/2} ‖∇^k_{B(t)} G‖_{L²}` with
`Gr = exp(2‖[·,·]‖ (∫_a^σ sup|F_{B⁻}| + ∫_σ^t sup|F_{B⁺}|))`. Route:
`IsCylindricalWiener.eLpNorm_integral_inner_windowField_le` (inputs as in
`IsCylindricalWiener.exists_stronglyMeasurable_terminalGradient_jumpField`); integration by parts
per component as in `IsCylindricalWiener.eLpNorm_integral_inner_terminalGradient_shiftField_le`
(`contDiff_jumpKernel_target` (DraftJcd3 C3, `.of_le`) for `hQx`); then
`setIntegral_sum_sq_integral_inner_jumpKernel_le` with `ψ = ∇^k G`. Mode of `hlim`: `L²(P)`
along `(𝓝[>] a) ×ˢ (𝓝[<] σ)` at every `x`, identified with `cylindricalVectorIntegral` of the full
row; no a.s. limit is used.
Generalized in place (#107, lead comment 7093356725): the pre-jump flow is on `Ioc a σ`,
with the integrability `hInt` of its curvature sup. -/
theorem IsCylindricalWiener.eLpNorm_integral_inner_terminalGradient_jumpField_le
    (S : YMHSetting n 𝔤 V) {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W) {a σ : ℝ} (ha : 0 ≤ a) (haσ : a < σ)
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Ioc a σ) Bm)
    (hInt : IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) volume a σ)
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {t : ℝ} (hσt : σ < t) (ht : t ≤ a + 2) (k : Fin 2)
    {U : Torus2 × Ω → OneFormVal 𝔤}
    (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hlim : ∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) (fun s y => curvatureTerminalGradientKernel S Bp Q k s y t x)
          w.1 w.2 - U (x, ω)) 2 P) ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0))
    {G : Torus2 → OneFormVal 𝔤} (hG : ContDiff ℝ 1 (G ∘ torusProj)) {p : ℝ} (hp : 2 ≤ p) :
    MemLp (fun ω => ∫ x, inner ℝ (G x) (U (x, ω))) (ENNReal.ofReal p) P ∧
      eLpNorm (fun ω => ∫ x, inner ℝ (G x) (U (x, ω))) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Real.sqrt (p + 2) *
          Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
            ((∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
              ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖)) *
          Real.sqrt (σ - a) *
          Real.sqrt (∫ x, ∑ l : Fin 2, ‖covD S.bracket (Bp t) k (fun y => G y l) x‖ ^ 2)) := by
  have ht' : t ∈ Ioc σ (a + 2) := ⟨hσt, ht⟩
  obtain ⟨L, _, hgrad⟩ := exists_norm_terminalGradient_jumpKernel_le_window
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨C, hC⟩ := exists_uniform_jump_windowKernel_bound
    (K := fun x s y => curvatureTerminalGradientKernel S Bp Q k s y t x)
    (δ := 7 * ((t - σ) / 2)) (by linarith)
    (fun x _ hs y => hgrad S hBm hInt hBp hqm hqp hKp hQ hs ht' k y x)
  let K x s y := curvatureTerminalGradientKernel S Bp Q k s y t x
  let e := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
  let ψ (x : Torus2) : OneFormVal 𝔤 :=
    WithLp.toLp 2 (fun l => covD S.bracket (Bp t) k (fun y => G y l) x)
  have hAt : ContDiff ℝ 1 (Bp t ∘ torusProj) :=
    (contDiff_torusLift_slice hBp.1 (Ioc_subset_Icc_self ht')).of_le (by simp)
  have hψc : Continuous ψ := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.continuous.comp
    apply continuous_pi
    intro l
    exact continuous_covD_bracket S hAt
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) l).contDiff.comp hG) k
  have hψ : MemLp ψ 2 := hψc.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hGc := continuous_of_continuous_comp_torusProj hG.continuous
  have hGLp : MemLp G 2 := hGc.memLp_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨hMem, hMoment⟩ := hW.eLpNorm_integral_inner_windowField_le (K := K) ha haσ
    (contDiffOn_terminalGradient_jumpKernel_source S hBp hqm hqp hKp hQ k ht') hC
    (fun _ hs _ => ((continuous_jumpKernel_field S hBp hqm hqp hKp hQ hs ht').2 k).comp
      (continuous_const.prodMk continuous_id)) hU hlim hGLp e hp
  have hPair (s : ℝ) (hs : s ∈ Ioo a σ) (y : Torus2) (v : OneFormVal 𝔤) :
      (∫ x, inner ℝ (G x) (K x s y v)) = -∫ x, inner ℝ (ψ x) (Q s y t x v) := by
    let E := OneFormVal 𝔤
    have hQx : ContDiff ℝ 1 (Q s y t ∘ torusProj) :=
      (contDiff_jumpKernel_target S hBp hqm hqp hKp hQ hs ht' y).of_le (by simp)
    have hQv : ContDiff ℝ 1 ((fun x => Q s y t x v) ∘ torusProj) := by
      change ContDiff ℝ 1 (⇑(ContinuousLinearMap.apply ℝ E v) ∘ (Q s y t ∘ torusProj))
      exact (ContinuousLinearMap.apply ℝ E v).contDiff.comp hQx
    refine (integral_congr_ae (ae_of_all _ fun x => congrArg (inner ℝ (G x)) ?_)).trans
      (jump_integral_inner_covD_eq_neg S hAt hG hQv k)
    apply PiLp.ext
    intro l
    exact curvatureTerminalGradientKernel_jump_apply S hBp hqm hqp hKp hQ k hs ht' y x v l
  refine ⟨hMem, hMoment.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hTranslate :
      (∫ z in Prod.fst ⁻¹' Ioo a σ, ∑ i, (∫ x, inner ℝ (G x) (K x z.1 z.2 (e i))) ^ 2) =
        ∫ z in Prod.fst ⁻¹' Ioo a σ, ∑ i, (∫ x, inner ℝ (ψ x) (Q z.1 z.2 t x (e i))) ^ 2 := by
    refine setIntegral_congr_fun (measurableSet_Ioo.preimage measurable_fst) fun z hz => ?_
    simp only [hPair z.1 hz z.2, neg_sq]
  let J := (∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
    ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖
  let A := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ * J)
  have hExp : Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ * J) = A ^ 2 := by
    dsimp only [A]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hKernel := (setIntegral_sum_sq_integral_inner_jumpKernel_le S hBm hInt hBp hqm hqp hKp hQ
    haσ hσt ht hψ e).2
  change _ ≤ Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ * J) * (σ - a) *
    ∫ x, ‖ψ x‖ ^ 2 at hKernel
  rw [hExp] at hKernel
  rw [hTranslate]
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hKernel) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ A ^ 2 * (σ - a)),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  simp only [ψ, PiLp.norm_sq_eq_of_L2, J, mul_assoc]

private theorem jump_secondChaos_rescale {C A D p : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hp : 0 ≤ p) (hD : D ≤ C * A ^ 2) :
    24 * p * Real.sqrt (2 * D) ≤ 24 * Real.sqrt (2 * C) * p * A := by
  calc
    _ ≤ 24 * p * Real.sqrt (2 * (C * A ^ 2)) := by gcongr
    _ = _ := by rw [← mul_assoc (2 : ℝ), Real.sqrt_mul (by positivity), Real.sqrt_sq hA]; ring

/-- Internal (L13185–13224, `le:decay_mechanism_fluctuations`, jump case, route (b), W5). Let `U`
be any version of the field `Z` and `|F| ≤ M`. With `X = ⟨F, [Z¹, Z²]⟩_{L²} =
∫_x ⟨F, [U(x)₀, U(x)₁]⟩`, `X` is integrable and for `p ≥ 2`
`‖X − E X‖_{L^p} ≤ C p ‖[·,·]‖ M Gr⁴ (σ − a)^{1/2}`. Route:
`IsCylindricalWiener.eLpNorm_sub_integral_bilinear_windowField_le` with `K₁ = K₂ = Q(·, ·; t, x)`
and `β_x(u, v) = ⟨F(x), [u₀, v₁]⟩`, and
`exists_setIntegral_sum_sq_integral_inner_bracket_jumpKernel_le` (as
`exists_eLpNorm_wick_integral_inner_bracket_shiftField_le`). Mode of the version hypothesis:
`L²(P)` along `(𝓝[>] a) ×ˢ (𝓝[<] σ)` at every `x`, identified with `cylindricalVectorIntegral` of
the full row; no a.s. limit is used.
Generalized in place (#107, lead comment 7093356725): the pre-jump flow is on `Ioc a σ`,
with the integrability `hInt` of its curvature sup. -/
theorem exists_eLpNorm_wick_integral_inner_bracket_jumpField_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {Ω : Type*} [mΩ : MeasurableSpace Ω]
      {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
      {W : Ω → ℝ → TestDual (OneFormVal 𝔤)} {a σ : ℝ} {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤}
      {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} {t M p : ℝ}
      {F : Torus2 → 𝔤} {U : Torus2 × Ω → OneFormVal 𝔤},
      IsCylindricalWiener 𝓕 P W → 0 ≤ a → a < σ →
      IsYMFlowOn S (Ioc a σ) Bm →
      IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) volume a σ →
      IsYMFlowOn S (Icc σ (a + 2)) Bp →
      IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm →
      IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp →
      (∀ t ∈ Ioc σ (a + 2), ∀ x z,
        Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z))) →
      (∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
        Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z)) →
      σ < t → t ≤ a + 2 →
      AEStronglyMeasurable F → (∀ x, ‖F x‖ ≤ M) →
      AEStronglyMeasurable U ((volume : Measure Torus2).prod P) →
      (∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
          noisePathIntegral (W ω) (fun s y => Q s y t x) w.1 w.2 - U (x, ω)) 2 P)
        ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0)) →
      2 ≤ p →
      Integrable (fun ω => ∫ x, inner ℝ (F x) (S.bracket (U (x, ω) 0) (U (x, ω) 1))) P ∧
        MemLp (fun ω => (∫ x, inner ℝ (F x) (S.bracket (U (x, ω) 0) (U (x, ω) 1))) -
            ∫ ω', (∫ x, inner ℝ (F x) (S.bracket (U (x, ω') 0) (U (x, ω') 1))) ∂P)
          (ENNReal.ofReal p) P ∧
        eLpNorm (fun ω => (∫ x, inner ℝ (F x) (S.bracket (U (x, ω) 0) (U (x, ω) 1))) -
            ∫ ω', (∫ x, inner ℝ (F x) (S.bracket (U (x, ω') 0) (U (x, ω') 1))) ∂P)
          (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (C * p * ‖S.bracket.toContinuousBilinearMap‖ * M *
            Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ *
              ((∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
                ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖)) *
            Real.sqrt (σ - a)) := by
  obtain ⟨C, hC, hdet⟩ := exists_setIntegral_sum_sq_integral_inner_bracket_jumpKernel_le
    (n := n) (𝔤 := 𝔤) (V := V)
  let N : ℝ := (Module.finrank ℝ (OneFormVal 𝔤) : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨24 * Real.sqrt (2 * (C * N ^ 2)), by positivity, ?_⟩
  intro S Ω mΩ 𝓕 P _ W a σ Bm Bp qm qp Kp Q t M p F U
    hW ha haσ hBm hInt hBp hqm hqp hKp hQ hσt ht hF hFM hU hlim hp
  have ht' : t ∈ Ioc σ (a + 2) := ⟨hσt, ht⟩
  obtain ⟨C₀, hbound⟩ := exists_uniform_jump_windowKernel_bound
    (a := a) (σ := σ) (t := t) (K := fun x s y => Q s y t x) (δ := 0) (by linarith)
    (fun x _ hs y => by
      simpa only [add_zero] using
        norm_jumpKernel_le_window S hBm hInt hBp hqm hqp hKp hQ hs ht' y x)
  let e := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
  let K (x : Torus2) (s : ℝ) (y : Torus2) := Q s y t x
  let b := ‖S.bracket.toContinuousBilinearMap‖
  let J := (∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
    ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖
  let A := b * M * Real.exp (4 * b * J) * Real.sqrt (σ - a)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hFM 0)
  have hA : 0 ≤ A := by dsimp [A, b]; positivity
  obtain ⟨β, hβ, hβM, hβeval⟩ := exists_jump_bracket_bilinear
    S.bracket.toContinuousBilinearMap (PiLp.proj 2 (fun _ : Fin 2 => 𝔤) 0)
    (PiLp.proj 2 _ 1) (fun u => PiLp.norm_apply_le u 0) (fun u => PiLp.norm_apply_le u 1) hF hFM
  have hsmooth := contDiffOn_jumpKernel_source S hBp hqm hqp hKp hQ ht'
  have hcont : ∀ s ∈ Ioo a σ, ∀ y, Continuous fun x => K x s y :=
    (fun _ hs _ => (continuous_jumpKernel_field S hBp hqm hqp hKp hQ hs ht').1.comp
      (continuous_const.prodMk continuous_id))
  obtain ⟨hIntegrable, hMem, hMoment⟩ := hW.eLpNorm_sub_integral_bilinear_windowField_le
    (K₁ := K) (K₂ := K) ha haσ hsmooth hsmooth hbound hbound hcont hcont
    hU hU hlim hlim hβ hβM e (one_le_two.trans hp)
  simp only [hβeval, K] at hIntegrable hMem hMoment
  have hdet' := (hdet S e hBm hInt hBp hqm hqp hKp hQ haσ hσt ht hF hFM).2
  rw [Fintype.card_fin] at hdet'
  have hDim : (Module.finrank ℝ (OneFormVal 𝔤) : ℝ) ≤ N := by dsimp [N]; linarith
  have hExp : Real.exp (8 * b * J) = (Real.exp (4 * b * J)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  refine ⟨hIntegrable, hMem, hMoment.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  refine (jump_secondChaos_rescale (C := C * N ^ 2) (by positivity) hA (by linarith)
    (hdet'.trans ?_)).trans_eq ?_
  · change C * (Module.finrank ℝ (OneFormVal 𝔤) : ℝ) ^ 2 * b ^ 2 * M ^ 2 *
      Real.exp (8 * b * J) * (σ - a) ≤ _
    rw [hExp]
    calc
      _ ≤ C * N ^ 2 * b ^ 2 * M ^ 2 * (Real.exp (4 * b * J)) ^ 2 * (σ - a) := by gcongr
      _ = _ := by dsimp only [A]; rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr haσ.le)]; ring
  · dsimp only [A, b, J]
    ring

/-- Internal (L13227–13261, `le:curl_square_fluctuations`, jump case, route (b), W5). Let `U` be
any version of the field `∇^k_{B(t)} Z`. Then `∫_x |U|²` is integrable and for `p ≥ 2`
`‖∫|U|² − E∫|U|²‖_{L^p} ≤ C p e^{8‖[·,·]‖ J} (1 + 𝓕_{[σ,t],1})² (σ − a)^{1/2} (t − σ)^{−1}`
(`J` as in the kernel lemma)
(printed: `C p Gr_t(2C₀F_B)(1 + 𝓕_{[σ,t],1})² σ^{1/2}(t − σ)^{−1}`). Route:
`IsCylindricalWiener.eLpNorm_sub_integral_bilinear_windowField_le` with `β = innerSL`,
`exists_setIntegral_sum_sq_integral_inner_terminalGradient_jumpKernel_le` (as
`exists_eLpNorm_wick_integral_sq_norm_terminalGradient_shiftField_le`). Mode of the version
hypothesis: `L²(P)` along `(𝓝[>] a) ×ˢ (𝓝[<] σ)` at every `x`, identified with
`cylindricalVectorIntegral` of the full row; no a.s. limit is used.
Generalized in place (#107, lead comment 7093356725): the pre-jump flow is on `Ioc a σ`,
with the integrability `hInt` of its curvature sup. -/
theorem exists_eLpNorm_wick_integral_sq_norm_terminalGradient_jumpField_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {Ω : Type*} [mΩ : MeasurableSpace Ω]
      {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
      {W : Ω → ℝ → TestDual (OneFormVal 𝔤)} {a σ : ℝ} {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤}
      {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} {t p : ℝ}
      (k : Fin 2) {U : Torus2 × Ω → OneFormVal 𝔤},
      IsCylindricalWiener 𝓕 P W → 0 ≤ a → a < σ →
      IsYMFlowOn S (Ioc a σ) Bm →
      IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) volume a σ →
      IsYMFlowOn S (Icc σ (a + 2)) Bp →
      IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm →
      IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp →
      (∀ t ∈ Ioc σ (a + 2), ∀ x z,
        Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z))) →
      (∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
        Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z)) →
      σ < t → t ≤ a + 2 →
      AEStronglyMeasurable U ((volume : Measure Torus2).prod P) →
      (∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
          noisePathIntegral (W ω) (fun s y => curvatureTerminalGradientKernel S Bp Q k s y t x)
            w.1 w.2 - U (x, ω)) 2 P)
        ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0)) →
      2 ≤ p →
      Integrable (fun ω => ∫ x, ‖U (x, ω)‖ ^ 2) P ∧
        MemLp (fun ω => (∫ x, ‖U (x, ω)‖ ^ 2) - ∫ ω', (∫ x, ‖U (x, ω')‖ ^ 2) ∂P)
          (ENNReal.ofReal p) P ∧
        eLpNorm (fun ω => (∫ x, ‖U (x, ω)‖ ^ 2) - ∫ ω', (∫ x, ‖U (x, ω')‖ ^ 2) ∂P)
          (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (C * p *
            Real.exp (8 * ‖S.bracket.toContinuousBilinearMap‖ *
              ((∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
                ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖)) *
            (1 + weightedCurvatureGradient01L1 S S.bracket Bp σ t) ^ 2 *
            Real.sqrt (σ - a) / (t - σ)) := by
  obtain ⟨C, hC, hdet⟩ :=
    exists_setIntegral_sum_sq_integral_inner_terminalGradient_jumpKernel_le
      (n := n) (𝔤 := 𝔤) (V := V)
  let N : ℝ := (Module.finrank ℝ (OneFormVal 𝔤) : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨24 * Real.sqrt (2 * (C * N ^ 2)), by positivity, ?_⟩
  intro S Ω mΩ 𝓕 P _ W a σ Bm Bp qm qp Kp Q t p k U
    hW ha haσ hBm hInt hBp hqm hqp hKp hQ hσt ht hU hlim hp
  have ht' : t ∈ Ioc σ (a + 2) := ⟨hσt, ht⟩
  obtain ⟨L, _, hgrad⟩ := exists_norm_terminalGradient_jumpKernel_le_window
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨C₀, hbound⟩ := exists_uniform_jump_windowKernel_bound
    (K := fun x s y => curvatureTerminalGradientKernel S Bp Q k s y t x)
    (δ := 7 * ((t - σ) / 2)) (by linarith)
    (fun x _ hs y => hgrad S hBm hInt hBp hqm hqp hKp hQ hs ht' k y x)
  let E := OneFormVal 𝔤
  let e := stdOrthonormalBasis ℝ E
  let K x s y := curvatureTerminalGradientKernel S Bp Q k s y t x
  let J := 8 * ‖S.bracket.toContinuousBilinearMap‖ *
    ((∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
      ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖)
  let H := 1 + weightedCurvatureGradient01L1 S S.bracket Bp σ t
  let A := Real.exp J * H ^ 2 * Real.sqrt (σ - a) / (t - σ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hsmooth := contDiffOn_terminalGradient_jumpKernel_source S hBp hqm hqp hKp hQ k ht'
  have hcont : ∀ s ∈ Ioo a σ, ∀ y, Continuous fun x => K x s y :=
    (fun _ hs _ => ((continuous_jumpKernel_field S hBp hqm hqp hKp hQ hs ht').2 k).comp
      (continuous_const.prodMk continuous_id))
  let β : Torus2 → E →L[ℝ] E →L[ℝ] ℝ := fun _ => innerSL ℝ
  have hβeval (x : Torus2) (u v : E) : β x u v = inner ℝ u v := rfl
  obtain ⟨hIntegrable, hMem, hMoment⟩ := hW.eLpNorm_sub_integral_bilinear_windowField_le
    (K₁ := K) (K₂ := K) ha haσ hsmooth hsmooth hbound hbound hcont hcont
    hU hU hlim hlim (β := β) aestronglyMeasurable_const
    (fun _ => norm_innerSL_le ℝ) e (one_le_two.trans hp)
  simp only [hβeval, real_inner_self_eq_norm_sq, K] at hIntegrable hMem hMoment
  have hdet' := (hdet S k e hBm hInt hBp hqm hqp hKp hQ haσ hσt ht).2
  rw [Fintype.card_fin] at hdet'
  have hDim : (Module.finrank ℝ E : ℝ) ≤ N := by dsimp [N, E]; linarith
  have hExp : Real.exp J ^ 2 = Real.exp (2 * J) := by
    rw [← Real.exp_nat_mul]
    norm_num
  refine ⟨hIntegrable, hMem, hMoment.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  refine (jump_secondChaos_rescale (C := C * N ^ 2) (by positivity) hA (by linarith)
    (hdet'.trans ?_)).trans_eq ?_
  · change C * (Module.finrank ℝ E : ℝ) ^ 2 * Real.exp _ * H ^ 4 * (σ - a) / (t - σ) ^ 2 ≤ _
    rw [show 16 * ‖S.bracket.toContinuousBilinearMap‖ *
      ((∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
        ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖) = 2 * J by dsimp only [J]; ring]
    calc
      _ ≤ C * N ^ 2 * Real.exp (2 * J) * H ^ 4 * (σ - a) / (t - σ) ^ 2 := by gcongr
      _ = _ := by
        dsimp only [A]
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr haσ.le), hExp]
        ring
  · dsimp only [A, J, H]
    ring

end JumpFluctuationMoments

end YangMillsGlobal
