module

public import YangMillsGlobal.Stochastic.SlabFieldChaos

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Stochastic.CylindricalKernelGaussianBounds
import YangMillsGlobal.Stochastic.CylindricalKernelMeasurability
import YangMillsGlobal.Stochastic.SlabFieldSecondChaos
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Window fields and their chaos estimates

Internal helpers for #107, the jump case, route (b). The window integrals converge in
`L²(P)` when both time endpoints approach the full noise interval. The limit is the
cylindrical vector integral of the full row, and admits a jointly measurable version.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

section WindowField

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}
  [IsProbabilityMeasure P]

private theorem ae_fst_ne_windowEndpoint (σ : ℝ) :
    ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)), z.1 ≠ σ := by
  rw [Measure.volume_eq_prod]
  exact Measure.quasiMeasurePreserving_fst.ae
    (show ∀ᵐ s ∂(volume : Measure ℝ), s ≠ σ by simp [ae_iff, measure_singleton])

private theorem restrict_window_eq_slab (a σ : ℝ) :
    (volume : Measure (ℝ × Torus2)).restrict (Prod.fst ⁻¹' Ioo a σ) =
      volume.restrict (Prod.fst ⁻¹' Ioc a σ) := by
  apply Measure.restrict_congr_set
  filter_upwards [ae_fst_ne_windowEndpoint σ] with z hz
  change (z.1 ∈ Ioo a σ) = (z.1 ∈ Ioc a σ)
  simp only [mem_Ioo, mem_Ioc, le_iff_lt_or_eq, hz, or_false]

private theorem volume_window_lt_top (a σ : ℝ) :
    (volume : Measure (ℝ × Torus2)) (Prod.fst ⁻¹' Ioo a σ) < ∞ := by
  rw [show (Prod.fst ⁻¹' Ioo a σ : Set (ℝ × Torus2)) = Ioo a σ ×ˢ univ by ext; simp,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

omit [FiniteDimensional ℝ Y] in
private theorem measurable_extend_windowKernel {K : ℝ → Torus2 → Y →L[ℝ] Y} {a σ : ℝ}
    (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (Ioo a σ ×ˢ univ)) :
    @Measurable (ℝ × Torus2) (Y →L[ℝ] Y) _ (borel _)
      ((Prod.fst ⁻¹' Ioo a σ).indicator (fun z => K z.1 z.2)) := by
  classical
  let : MeasurableSpace (Y →L[ℝ] Y) := borel _
  let : BorelSpace (Y →L[ℝ] Y) := ⟨rfl⟩
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioo a σ
  have hQ : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) torusProj) :=
    IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  have hc : ContinuousOn (fun z : ℝ × Torus2 => K z.1 z.2) D := by
    rw [show D = Ioo a σ ×ˢ (univ : Set Torus2) by ext; simp [D]]
    apply continuousOn_iff_continuous_domRestrict.2
    apply (hQ.restrictPreimage (Ioo a σ ×ˢ (univ : Set Torus2))).continuous_comp_iff.1
    exact continuousOn_iff_continuous_domRestrict.1 hSmooth.continuousOn
  exact hc.measurable_piecewise continuousOn_const (measurableSet_Ioo.preimage measurable_fst)

private theorem extend_windowRow_ae_eq_slabRow
    (K : ℝ → Torus2 → Y →L[ℝ] Y) (a σ : ℝ) (j : Fin (Module.finrank ℝ Y)) :
    cylindricalKernelRowOn (fun s y => (Ioo a σ).indicator (fun r => K r y) s) j a σ
      =ᵐ[volume] cylindricalKernelRowOn K j a σ := by
  filter_upwards [ae_fst_ne_windowEndpoint σ] with z hz
  by_cases hzD : z ∈ Prod.fst ⁻¹' Ioc a σ
  · have hz' : z.1 ∈ Ioo a σ := ⟨hzD.1, lt_of_le_of_ne hzD.2 hz⟩
    simp only [cylindricalKernelRowOn, indicator_of_mem hzD, cylindricalKernelRow_eq_adjoint,
      indicator_of_mem hz']
  · simp only [cylindricalKernelRowOn, indicator_of_notMem hzD]

private theorem memLp_extend_windowRow
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {a σ C : ℝ}
    (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (Ioo a σ ×ˢ univ))
    (hC : ∀ s ∈ Ioo a σ, ∀ y, ‖K s y‖ ≤ C) (j : Fin (Module.finrank ℝ Y)) :
    MemLp ((Prod.fst ⁻¹' Ioo a σ).indicator (cylindricalKernelRow K j)) 2 volume := by
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioo a σ
  have hD : MeasurableSet D := measurableSet_Ioo.preimage measurable_fst
  have : IsFiniteMeasure ((volume : Measure (ℝ × Torus2)).restrict D) :=
    isFiniteMeasure_restrict.2 (volume_window_lt_top a σ).ne
  let : MeasurableSpace (Y →L[ℝ] Y) := borel _
  let : BorelSpace (Y →L[ℝ] Y) := ⟨rfl⟩
  let : MeasurableSpace Y := borel _
  let : BorelSpace Y := ⟨rfl⟩
  let E := stdOrthonormalBasis ℝ Y
  have hadj : Continuous fun L : Y →L[ℝ] Y => L.adjoint (E j) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.clm_apply continuous_const
  have hm : Measurable (D.indicator (cylindricalKernelRow K j)) := by
    convert hadj.measurable.comp (measurable_extend_windowKernel hSmooth) using 1
    funext z
    change D.indicator (cylindricalKernelRow K j) z =
      (D.indicator (fun w => K w.1 w.2) z).adjoint (E j)
    by_cases hz : z ∈ D
    · simp only [indicator_of_mem hz, cylindricalKernelRow_eq_adjoint, E]
    · simp only [indicator_of_notMem hz, map_zero, zero_apply]
  rw [memLp_indicator_iff_restrict hD.nullMeasurableSet]
  refine MemLp.of_bound ((hm.stronglyMeasurable.aestronglyMeasurable (μ := volume.restrict D)).congr
    ((ae_restrict_mem hD).mono fun z hz => indicator_of_mem hz _)) C ?_
  filter_upwards [ae_restrict_mem hD] with z hz
  rw [cylindricalKernelRow_eq_adjoint]
  refine ((K z.1 z.2).adjoint.le_opNorm _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map, E.norm_eq_one, mul_one]
  exact hC z.1 hz z.2

private theorem eventually_valid_windows {a σ : ℝ} (haσ : a < σ) :
    ∀ᶠ w : ℝ × ℝ in (𝓝[>] a) ×ˢ (𝓝[<] σ), a < w.1 ∧ w.1 ≤ w.2 ∧ w.2 < σ := by
  have hr : Tendsto Prod.fst ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 a) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have ht : Tendsto Prod.snd ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 σ) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin (s := Ioi a)),
    hr.eventually_lt_const (show a < (a + σ) / 2 by linarith),
    ht.eventually_const_lt (show (a + σ) / 2 < σ by linarith),
    tendsto_snd.eventually (self_mem_nhdsWithin (s := Iio σ))] with w h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂.le.trans h₃.le, h₄⟩

private theorem noisePathIntegral_congr_of_eqOn_Icc
    (w : ℝ → TestDual Y) {K J : ℝ → Torus2 → Y →L[ℝ] Y} {r t : ℝ}
    (hrt : r ≤ t) (h : EqOn K J (Icc r t)) :
    noisePathIntegral w K r t = noisePathIntegral w J r t := by
  have hh (s : ℝ) (hs : s ∈ Ioo r t) :
      (fun y => deriv (fun u => K u y) s) = fun y => deriv (fun u => J u y) s := by
    funext y
    have hn : ∀ᶠ u in 𝓝 s, u ∈ Ioo r t := isOpen_Ioo.mem_nhds hs
    have he : (fun u => K u y) =ᶠ[𝓝 s] fun u => J u y :=
      hn.mono fun u hu => congrFun (h ⟨hu.1.le, hu.2.le⟩) y
    exact he.deriv_eq
  have hi : (∫ s in r..t, pairKernel (w s) (fun y => deriv (fun u => K u y) s)) =
      ∫ s in r..t, pairKernel (w s) (fun y => deriv (fun u => J u y) s) :=
    intervalIntegral.integral_congr_Ioo_of_le hrt fun s hs => congrArg (pairKernel (w s)) (hh s hs)
  have ht : K t = J t := h ⟨hrt, le_rfl⟩
  have hr : K r = J r := h ⟨le_rfl, hrt⟩
  unfold noisePathIntegral
  rw [ht, hr, hi]

/-- Internal (W1a; L13136–13261, the frozen kernels `K_x` are pinned only on `(a, σ)`). If two
kernels agree on `(a, σ) × 𝕋²`, then eventually along `(𝓝[>] a) ×ˢ (𝓝[<] σ)` their frozen window
integrals agree for every noise path. Route: the private `eventually_valid_windows` (`a < r ≤
σ' < σ`), then a private copy in this file of the private
`noisePathIntegral_congr_of_eqOn_Icc` (`Stochastic/CylindricalDyadicReconstruction`:78; its
inputs are only `EqOn` on `Icc r σ'` and `Filter.EventuallyEq.deriv_eq` on the open interval). -/
theorem eventually_noisePathIntegral_window_eq {K K' : ℝ → Torus2 → Y →L[ℝ] Y} {a σ : ℝ}
    (haσ : a < σ) (hKK' : ∀ s ∈ Ioo a σ, ∀ y, K s y = K' s y) :
    ∀ᶠ w : ℝ × ℝ in (𝓝[>] a) ×ˢ (𝓝[<] σ), ∀ u : ℝ → TestDual Y,
      noisePathIntegral u K w.1 w.2 = noisePathIntegral u K' w.1 w.2 := by
  filter_upwards [eventually_valid_windows haσ] with w hw u
  apply noisePathIntegral_congr_of_eqOn_Icc u hw.2.1
  intro s hs
  exact funext fun y => hKK' s ⟨hw.1.trans_le hs.1, hs.2.trans_lt hw.2.2⟩ y

omit [IsProbabilityMeasure P] in
/-- Internal (W1b; L13136–13261). The `L²(P)` window limit depends only on the kernel on
`(a, σ) × 𝕋²`. Route: `eventually_noisePathIntegral_window_eq` and `Tendsto.congr'`
(`eLpNorm_congr_ae` is not needed: the integrands agree for every `ω`). Consumers:
`cross_term_expansion`, `curl_square_fluctuations` (frozen-`covD` kernel `K x` →
`curvatureTerminalGradientKernel S B Q k · · t x`, with J4c),
`centered_curl_square_fluctuations` (curl/div kernel → its terminal-gradient form). -/
theorem tendsto_eLpNorm_noisePathIntegral_window_congr {K K' : ℝ → Torus2 → Y →L[ℝ] Y}
    {a σ : ℝ} (haσ : a < σ) (hKK' : ∀ s ∈ Ioo a σ, ∀ y, K s y = K' s y) {L : Ω → Y}
    (hlim : Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) K w.1 w.2 - L ω) 2 P) ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0)) :
    Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) K' w.1 w.2 - L ω) 2 P) ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0) := by
  refine hlim.congr' ?_
  filter_upwards [eventually_noisePathIntegral_window_eq haσ hKK'] with w hw
  simp only [hw]

private theorem exists_ae_vectorIntegral_valid_window
    (hW : IsCylindricalWiener 𝓕 P W) {K : ℝ → Torus2 → Y →L[ℝ] Y} {a σ r t : ℝ}
    (ha : 0 ≤ a) (hr : a < r) (hrt : r ≤ t) (ht : t < σ)
    (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (Ioo a σ ×ˢ univ)) :
    ∃ F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ j, (F j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn K j r t) ∧
      (fun ω => noisePathIntegral (W ω) K r t) =ᵐ[P] hW.cylindricalVectorIntegral F := by
  let r₀ : ℝ≥0 := ⟨r, ha.trans hr.le⟩
  let t₀ : ℝ≥0 := ⟨t, (ha.trans hr.le).trans hrt⟩
  exact hW.exists_ae_noisePathIntegral_eq_cylindricalVectorIntegral (r := r₀) (t := t₀)
    isOpen_Ioo hrt (fun _ hz => ⟨hr.trans_le hz.1, hz.2.trans_lt ht⟩) hSmooth

private theorem exists_window_row_family
    (hW : IsCylindricalWiener 𝓕 P W) {K : ℝ → Torus2 → Y →L[ℝ] Y} {a σ : ℝ}
    (ha : 0 ≤ a)
    (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (Ioo a σ ×ˢ univ)) :
    ∃ H : (ℝ × ℝ) → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      ∀ w, (a < w.1 ∧ w.1 ≤ w.2 ∧ w.2 < σ) →
        (∀ j, (H w j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn K j w.1 w.2) ∧
        (fun ω => noisePathIntegral (W ω) K w.1 w.2) =ᵐ[P] hW.cylindricalVectorIntegral (H w) := by
  classical
  have hex (w : ℝ × ℝ) :
      ∃ H : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
        (a < w.1 ∧ w.1 ≤ w.2 ∧ w.2 < σ) →
        (∀ j, (H j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn K j w.1 w.2) ∧
        (fun ω => noisePathIntegral (W ω) K w.1 w.2) =ᵐ[P] hW.cylindricalVectorIntegral H := by
    by_cases hw : a < w.1 ∧ w.1 ≤ w.2 ∧ w.2 < σ
    · obtain ⟨H, hH⟩ := exists_ae_vectorIntegral_valid_window hW ha hw.1 hw.2.1 hw.2.2 hSmooth
      exact ⟨H, fun _ => hH⟩
    · exact ⟨fun _ => 0, fun h => (hw h).elim⟩
  choose H hH using hex
  exact ⟨H, hH⟩

omit [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] in
private theorem tendsto_Lp_windowRow
    {R : ℝ × Torus2 → Y} {a σ : ℝ}
    (hR : MemLp R 2 volume) (hzero : ∀ z, z.1 ∉ Ioo a σ → R z = 0) :
    Tendsto (fun w : ℝ × ℝ =>
      (hR.indicator (measurableSet_Ioc.preimage measurable_fst).nullMeasurableSet).toLp
        ((Prod.fst ⁻¹' Ioc w.1 w.2).indicator R))
      ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 (hR.toLp R)) := by
  let μ : Measure (ℝ × Torus2) := volume
  let f (w : ℝ × ℝ) := (Prod.fst ⁻¹' Ioc w.1 w.2).indicator R
  have hf (w : ℝ × ℝ) : MemLp (f w) 2 μ :=
    hR.indicator (measurableSet_Ioc.preimage measurable_fst).nullMeasurableSet
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf R hR).2
  have heq (z : ℝ × Torus2) :
      (fun w => f w z) =ᶠ[(𝓝[>] a) ×ˢ (𝓝[<] σ)] fun _ => R z := by
    by_cases hz : z.1 ∈ Ioo a σ
    · have hr : Tendsto Prod.fst ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 a) :=
        tendsto_fst.mono_right nhdsWithin_le_nhds
      have ht : Tendsto Prod.snd ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 σ) :=
        tendsto_snd.mono_right nhdsWithin_le_nhds
      filter_upwards [hr.eventually_lt_const hz.1, ht.eventually_const_lt hz.2] with w hw hw'
      have hwD : z ∈ Prod.fst ⁻¹' Ioc w.1 w.2 := ⟨hw, hw'.le⟩
      exact indicator_of_mem hwD _
    · exact Eventually.of_forall fun w => by simp [f, hzero z hz]
  have hlim : Tendsto (fun w => ∫⁻ z, ‖(f w - R) z‖ₑ ^ (2 : ℝ) ∂μ)
      ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0) := by
    rw [← lintegral_zero (μ := μ)]
    apply tendsto_lintegral_filter_of_dominated_convergence' (fun z => ‖R z‖ₑ ^ (2 : ℝ))
    · exact .of_forall fun w => ((hf w).aestronglyMeasurable.sub hR.aestronglyMeasurable).enorm
        |>.pow_const _
    · refine .of_forall fun w => ae_of_all _ fun z => ?_
      by_cases hz : z ∈ Prod.fst ⁻¹' Ioc w.1 w.2 <;>
        simp [f, hz, enorm_neg]
    · exact (by
        simpa only [ENNReal.toReal_ofNat] using
          (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
            (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ∞) hR.eLpNorm_lt_top).ne)
    · refine ae_of_all _ fun z => tendsto_const_nhds.congr' ?_
      filter_upwards [heq z] with w hw
      simp [Pi.sub_apply, hw]
  have hn (w : ℝ × ℝ) := eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ∞)
    ((hf w).aestronglyMeasurable.sub hR.aestronglyMeasurable)
  simp_rw [hn, ENNReal.toReal_ofNat]
  simpa [Function.comp_def] using ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0)
    |>.comp hlim

/-- Internal (Q2 refinement, route (b); the lead's instruction "use the `L²` identification for
the cylindrical integral"). Let `K` be smooth on `(a, σ) × 𝕋²` and bounded there. Then the full
rows on `(a, σ]` lie in `cylindricalIntervalClosure Y` (`F j` a.e. equal to
`cylindricalKernelRowOn K j a σ`; the slice `s = σ` is null), and the frozen window integrals
`∫_r^{σ'} K ξ` converge in `L²(P)` to `hW.cylindricalVectorIntegral F` as `r ↓ a`, `σ' ↑ σ`.
Route: for `a < r ≤ σ' < σ` (eventually in the filter; `0 ≤ a` makes `r, σ'` nonnegative),
`IsCylindricalWiener.exists_ae_noisePathIntegral_eq_cylindricalVectorIntegral` with `U = Ioo a σ`
gives window rows `F_{r,σ'} j` in the closure, a.e. the row on `(r, σ']`; the rows converge in
`L²(vol)` to the row on `(a, σ]` by dominated convergence (bound `C · dim Y`, finite slab), so the
limit is in the closed submodule; `hW.cylindricalIntegration` is an isometry, so the vector
integrals converge in `L²(P)` (`IsCylindricalWiener.integral_sq_norm_kernelVectorIntegral` on the
difference). Mode: `L²(P)` limit along `(𝓝[>] a) ×ˢ (𝓝[<] σ)`, identified with
`hW.cylindricalVectorIntegral` of the full row; no a.s. claim here.
The proof uses the trace norm bound for vector-integral differences. -/
theorem IsCylindricalWiener.exists_tendsto_eLpNorm_noisePathIntegral_window
    (hW : IsCylindricalWiener 𝓕 P W) {K : ℝ → Torus2 → Y →L[ℝ] Y} {a σ : ℝ} (ha : 0 ≤ a)
    (haσ : a < σ)
    (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (Ioo a σ ×ˢ univ))
    {C : ℝ} (hC : ∀ s ∈ Ioo a σ, ∀ y, ‖K s y‖ ≤ C) :
    ∃ F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ j, (F j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn K j a σ) ∧
      Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
          noisePathIntegral (W ω) K w.1 w.2 - hW.cylindricalVectorIntegral F ω) 2 P)
        ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0) := by
  classical
  let μ : Measure (ℝ × Torus2) := volume
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioo a σ
  let R (j : Fin (Module.finrank ℝ Y)) := D.indicator (cylindricalKernelRow K j)
  have hR (j : Fin (Module.finrank ℝ Y)) : MemLp (R j) 2 μ :=
    memLp_extend_windowRow hSmooth hC j
  let L (j : Fin (Module.finrank ℝ Y)) := (hR j).toLp (R j)
  have hLae (j : Fin (Module.finrank ℝ Y)) : (L j : ℝ × Torus2 → Y) =ᵐ[μ]
      cylindricalKernelRowOn K j a σ := by
    refine (hR j).coeFn_toLp.trans ?_
    filter_upwards [ae_fst_ne_windowEndpoint σ] with z hz
    have h : (z ∈ D) = (z ∈ Prod.fst ⁻¹' Ioc a σ) := by
      change (z.1 ∈ Ioo a σ) = (z.1 ∈ Ioc a σ)
      simp only [mem_Ioo, mem_Ioc, le_iff_lt_or_eq, hz, or_false]
    simp only [R, cylindricalKernelRowOn, indicator_apply, h]
  obtain ⟨H, hH⟩ := exists_window_row_family hW ha hSmooth
  have hvalid := eventually_valid_windows haσ
  have hLim (j : Fin (Module.finrank ℝ Y)) :
      Tendsto (fun w => (H w j : Lp Y 2 μ)) ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 (L j)) := by
    have hzero (z : ℝ × Torus2) (hz : z.1 ∉ Ioo a σ) : R j z = 0 :=
      indicator_of_notMem (show z ∉ D from hz) _
    refine (tendsto_Lp_windowRow (hR j) hzero).congr' ?_
    filter_upwards [hvalid] with w hw
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans (EventuallyEq.trans ?_ ((hH w hw).1 j).symm)
    apply ae_of_all
    intro z
    by_cases hz : z ∈ Prod.fst ⁻¹' Ioc w.1 w.2
    · have hzD : z ∈ D := ⟨hw.1.trans hz.1, hz.2.trans_lt hw.2.2⟩
      simp only [cylindricalKernelRowOn, R, indicator_of_mem hz, indicator_of_mem hzD]
    · simp only [cylindricalKernelRowOn, indicator_of_notMem hz]
  have hclosed : IsClosed (cylindricalIntervalClosure Y : Set (Lp Y 2 μ)) :=
    (cylindricalIntervalSteps Y).isClosed_topologicalClosure
  let F (j : Fin (Module.finrank ℝ Y)) : cylindricalIntervalClosure Y :=
    ⟨L j, hclosed.mem_of_tendsto (hLim j) (Eventually.of_forall fun w => (H w j).property)⟩
  refine ⟨F, hLae, ?_⟩
  have hrow (j : Fin (Module.finrank ℝ Y)) :
      Tendsto (fun w => ‖H w j - F j‖ ^ 2) ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0) := by
    have hd : Tendsto (fun w => (H w j : Lp Y 2 μ) - L j)
        ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0) := by
      simpa only [sub_self] using (hLim j).sub
        (tendsto_const_nhds (x := L j))
    change Tendsto (fun w => ‖(H w j : Lp Y 2 μ) - L j‖ ^ 2)
      ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0)
    have h := (continuous_norm.continuousAt.tendsto.comp hd).pow 2
    simpa only [Function.comp_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using h
  have hsum : Tendsto (fun w => ∑ j, ‖H w j - F j‖ ^ 2)
      ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => hrow j)
  have hbound : Tendsto (fun w => ENNReal.ofReal (Real.sqrt (2 * ∑ j, ‖H w j - F j‖ ^ 2)))
      ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => ENNReal.ofReal (Real.sqrt (2 * s))) :=
      ENNReal.continuous_ofReal.comp
        (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))
    simpa [Function.comp_def] using (hc.continuousAt (x := 0)).tendsto.comp hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hvalid] with w hw
  have hEq : (fun ω => noisePathIntegral (W ω) K w.1 w.2 - hW.cylindricalVectorIntegral F ω)
      =ᵐ[P] fun ω =>
        hW.cylindricalVectorIntegral (H w) ω - hW.cylindricalVectorIntegral F ω :=
    (hH w hw).2.sub EventuallyEq.rfl
  rw [eLpNorm_congr_ae hEq]
  simpa using hW.eLpNorm_sub_cylindricalVectorIntegral_le_trace (H w) F 1 (by decide)

private theorem exists_continuous_window_rows
    (hW : IsCylindricalWiener 𝓕 P W) {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
    {a σ C : ℝ} (ha : 0 ≤ a) (haσ : a < σ)
    (hSmooth : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K x z.1 (torusProj z.2))
      (Ioo a σ ×ˢ univ))
    (hC : ∀ x, ∀ s ∈ Ioo a σ, ∀ y, ‖K x s y‖ ≤ C)
    (hcont : ∀ s ∈ Ioo a σ, ∀ y, Continuous fun x => K x s y) :
    ∃ F : Torus2 → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ j, Continuous fun x => F x j) ∧
      (∀ x j, (F x j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn
          (fun s y => (Ioo a σ).indicator (fun r => K x r y) s) j a σ) ∧
      (∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) (K x) w.1 w.2 - hW.cylindricalVectorIntegral (F x) ω) 2 P)
        ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0)) := by
  choose F hF hlim using fun x =>
    hW.exists_tendsto_eLpNorm_noisePathIntegral_window ha haσ (hSmooth x) (hC x)
  let J (x : Torus2) (s : ℝ) (y : Torus2) := (Ioo a σ).indicator (fun r => K x r y) s
  have hRep (x : Torus2) (j : Fin (Module.finrank ℝ Y)) :
      (F x j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (J x) j a σ :=
    (hF x j).trans (extend_windowRow_ae_eq_slabRow (K x) a σ j).symm
  refine ⟨F, fun j => ?_, hRep, hlim⟩
  let B (x : Torus2) : Lp Y 2 (volume : Measure (ℝ × Torus2)) := F x j
  have hMem (x : Torus2) : MemLp (cylindricalKernelRowOn (J x) j a σ) 2 volume :=
    (Lp.memLp (B x)).ae_eq (hRep x j)
  have hBound (x : Torus2) (s : ℝ) (_ : s ∈ Ioc a σ) (y : Torus2) :
      ‖J x s y‖ ≤ max C 0 := by
    by_cases hs : s ∈ Ioo a σ
    · exact (by simpa only [J, indicator_of_mem hs] using (hC x s hs y).trans (le_max_left C 0))
    · simp only [J, indicator_of_notMem hs, norm_zero, le_max_right]
  have hc (s : ℝ) (_ : s ∈ Ioc a σ) (y : Torus2) : Continuous fun x => J x s y := by
    by_cases hs : s ∈ Ioo a σ
    · simpa only [J, indicator_of_mem hs] using hcont s hs y
    · simpa only [J, indicator_of_notMem hs] using
        (continuous_const (y := (0 : Y →L[ℝ] Y)) : Continuous fun _ : Torus2 => _)
  apply continuous_induced_rng.2
  change Continuous B
  have hToLp (x : Torus2) :
      (hMem x).toLp (cylindricalKernelRowOn (J x) j a σ) = B x :=
    Lp.ext ((hMem x).coeFn_toLp.trans (hRep x j).symm)
  apply continuous_iff_continuousAt.2
  intro x₀
  change Tendsto B (𝓝 x₀) (𝓝 (B x₀))
  simpa only [hToLp] using
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun x => cylindricalKernelRowOn (J x) j a σ)
      hMem _ (hMem x₀)).2
      (tendsto_eLpNorm_sub_cylindricalKernelRowOn_of_measurable hBound hc j
        (fun x => (hMem x).aestronglyMeasurable) x₀)

/-- Internal (W5 for route (b): a jointly measurable version of the window field exists). For a
family `K_x` smooth and uniformly bounded on `(a, σ) × 𝕋²` and continuous in `x`, there is a
strongly measurable `U : 𝕋² × Ω → Y` which at every `x` is the `L²(P)` window limit. Route: the
full rows of `K_x` (previous lemma) are continuous in `x` into the closure (dominated convergence,
as `tendsto_eLpNorm_sub_cylindricalKernelRowOn_of_continuous`), then
`IsCylindricalWiener.exists_measurable_cylindricalVectorIntegral_family_of_continuous` on the
compact `𝕋²` and, at each `x`, the previous lemma with `eLpNorm_congr_ae`. Mode: at each `x`,
`L²(P)` limit along `(𝓝[>] a) ×ˢ (𝓝[<] σ)`, a.s. equal to `hW.cylindricalVectorIntegral` of the
full row of `K_x`; a.s. convergence only along subsequences or summable exhaustions. -/
theorem IsCylindricalWiener.exists_stronglyMeasurable_windowField
    (hW : IsCylindricalWiener 𝓕 P W) {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a σ : ℝ}
    (ha : 0 ≤ a) (haσ : a < σ)
    (hSmooth : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K x z.1 (torusProj z.2))
      (Ioo a σ ×ˢ univ))
    {C : ℝ} (hC : ∀ x, ∀ s ∈ Ioo a σ, ∀ y, ‖K x s y‖ ≤ C)
    (hcont : ∀ s ∈ Ioo a σ, ∀ y, Continuous fun x => K x s y) :
    ∃ U : Torus2 × Ω → Y, StronglyMeasurable U ∧ ∀ x,
      Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
          noisePathIntegral (W ω) (K x) w.1 w.2 - U (x, ω)) 2 P)
        ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0) := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨F, hFc, _, hlim⟩ := exists_continuous_window_rows hW ha haσ hSmooth hC hcont
  obtain ⟨U, hU, hRep⟩ := hW.exists_measurable_cylindricalVectorIntegral_family_of_continuous F hFc
  refine ⟨U, hU.stronglyMeasurable, fun x => (hlim x).congr fun w => ?_⟩
  exact eLpNorm_congr_ae (EventuallyEq.rfl.sub (hRep x).symm)

/-- Internal (W5 for route (b): versions agree). Two `vol ⊗ P`-a.e.-strongly measurable maps that
are, at every `x`, `L²(P)` window limits of the same kernel family agree `vol ⊗ P`-a.e. Route: the
window integrals are a.s. equal to vector integrals (hence a.e.-strongly measurable; first lemma's
proof), so for a.e. `x` (`MeasureTheory.AEStronglyMeasurable.prodMk_left`)
`eLpNorm (U(x) − U'(x)) 2 P ≤ eLpNorm (N − U(x)) + eLpNorm (N − U'(x)) → 0` along the `NeBot`
filter (`a < σ`); then Tonelli on `{U ≠ U'}` as in `ae_eq_of_pathwise_tendsto_slabField`.
Mode of `hlim`, `hlim'`: `L²(P)` along `(𝓝[>] a) ×ˢ (𝓝[<] σ)` at every `x` (each limit is a.s.
the `cylindricalVectorIntegral` of the full row).
The proof uses almost-sure uniqueness of limits in measure at each field point. -/
theorem IsCylindricalWiener.ae_eq_of_tendsto_eLpNorm_windowField
    (hW : IsCylindricalWiener 𝓕 P W) {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a σ : ℝ}
    (ha : 0 ≤ a) (haσ : a < σ)
    (hSmooth : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K x z.1 (torusProj z.2))
      (Ioo a σ ×ˢ univ))
    {U U' : Torus2 × Ω → Y} (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hU' : AEStronglyMeasurable U' ((volume : Measure Torus2).prod P))
    (hlim : ∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) (K x) w.1 w.2 - U (x, ω)) 2 P) ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0))
    (hlim' : ∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) (K x) w.1 w.2 - U' (x, ω)) 2 P) ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0)) :
    U =ᵐ[(volume : Measure Torus2).prod P] U' := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have hsection (x : Torus2) : (fun ω => U (x, ω)) =ᵐ[P] fun ω => U' (x, ω) := by
    obtain ⟨H, hH⟩ := exists_window_row_family hW ha (hSmooth x)
    have hRep := (eventually_valid_windows haσ).mono fun w hw => (hH w hw).2
    exact tendstoInMeasure_ae_unique
      ((tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hlim x)).congr'
        hRep EventuallyEq.rfl)
      ((tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hlim' x)).congr'
        hRep EventuallyEq.rfl)
  have hmk : hU.mk U =ᵐ[(volume : Measure Torus2).prod P] hU'.mk U' := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun hU.stronglyMeasurable_mk.measurable
        hU'.stronglyMeasurable_mk.measurable)).2
    filter_upwards [Measure.ae_ae_of_ae_prod hU.ae_eq_mk,
      Measure.ae_ae_of_ae_prod hU'.ae_eq_mk] with x hx hx'
    filter_upwards [hx, hx', hsection x] with ω h₁ h₂ h₃
    exact h₁.symm.trans (h₃.trans h₂)
  exact hU.ae_eq_mk.trans (hmk.trans hU'.ae_eq_mk.symm)

/-- Internal (the lead's instruction: "if the application needs an almost-sure endpoint limit,
state the mode and exhaustion"). Along any sequential exhaustion `(r_n, σ'_n) → (a⁺, σ⁻)` there is
a subsequence along which the window integrals converge almost surely to the `L²` window limit.
Route: the window integrals are a.e.-strongly measurable (first lemma's proof),
`tendstoInMeasure_of_tendsto_eLpNorm` and `TendstoInMeasure.exists_seq_tendsto_ae`. Mode: the
hypothesis is the `L²(P)` limit along `(𝓝[>] a) ×ˢ (𝓝[<] σ)`; the conclusion is a.s. convergence
along a subsequence only (for summable exhaustions `∑ ((r_n − a) + (σ − σ'_n)) < ∞` the whole
sequence converges a.s. by the `L²` rate and Borel–Cantelli; not stated, no consumer needs it). -/
theorem IsCylindricalWiener.exists_subseq_ae_tendsto_noisePathIntegral_window
    (hW : IsCylindricalWiener 𝓕 P W) {K : ℝ → Torus2 → Y →L[ℝ] Y} {a σ : ℝ} (ha : 0 ≤ a)
    (haσ : a < σ)
    (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (Ioo a σ ×ˢ univ))
    {L : Ω → Y} (hL : AEStronglyMeasurable L P)
    (hlim : Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) K w.1 w.2 - L ω) 2 P) ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0))
    {u : ℕ → ℝ × ℝ} (hu : Tendsto u atTop ((𝓝[>] a) ×ˢ (𝓝[<] σ))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P,
      Tendsto (fun k => noisePathIntegral (W ω) K (u (φ k)).1 (u (φ k)).2) atTop (𝓝 (L ω)) := by
  obtain ⟨H, hH⟩ := exists_window_row_family hW ha hSmooth
  let X (w : ℝ × ℝ) := hW.cylindricalVectorIntegral (H w)
  have hRep : ∀ᶠ w in (𝓝[>] a) ×ˢ (𝓝[<] σ),
      (fun ω => noisePathIntegral (W ω) K w.1 w.2) =ᵐ[P] X w :=
    (eventually_valid_windows haσ).mono fun w hw => (hH w hw).2
  have hMeasure := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hlim).congr'
    hRep hL.ae_eq_mk
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually hRep)
  have hTail : Tendsto (fun n : ℕ => u (n + N)) atTop ((𝓝[>] a) ×ˢ (𝓝[<] σ)) :=
    (tendsto_add_atTop_iff_nat N).2 hu
  obtain ⟨φ, hφ, hφae⟩ := (hMeasure.comp hTail).exists_seq_tendsto_ae
  refine ⟨fun k => φ k + N, fun i j hij => Nat.add_lt_add_right (hφ hij) N, ?_⟩
  filter_upwards [hφae, hL.ae_eq_mk, ae_all_iff.2 (fun k => hN (φ k + N) (Nat.le_add_left ..))]
    with ω hω hLω hXω
  rw [hLω]
  exact hω.congr fun k => (hXω k).symm

omit [FiniteDimensional ℝ Y] in
private theorem measurable_extend_windowKernel_family
    {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a σ : ℝ}
    (hSmooth : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K x z.1 (torusProj z.2))
      (Ioo a σ ×ˢ univ))
    (hcont : ∀ s ∈ Ioo a σ, ∀ y, Continuous fun x => K x s y) :
    @Measurable (Torus2 × (ℝ × Torus2)) (Y →L[ℝ] Y) _ (borel _)
      (fun p => (Prod.fst ⁻¹' Ioc a σ).indicator
        (fun z => (Ioo a σ).indicator (fun s => K p.1 s z.2) z.1) p.2) := by
  classical
  let : MeasurableSpace (Y →L[ℝ] Y) := borel _
  let : BorelSpace (Y →L[ℝ] Y) := ⟨rfl⟩
  have hJ := measurable_uncurry_of_measurable_of_continuous_torus
    (fun x => measurable_extend_windowKernel (hSmooth x)) (fun z => ?_)
  · convert hJ using 1
    funext p
    change (Prod.fst ⁻¹' Ioc a σ).indicator
        (fun z : ℝ × Torus2 => (Ioo a σ).indicator (fun s => K p.1 s z.2) z.1) p.2 =
      (Prod.fst ⁻¹' Ioo a σ).indicator (fun z : ℝ × Torus2 => K p.1 z.1 z.2) p.2
    by_cases hp : p.2.1 ∈ Ioo a σ
    · have hIoc : p.2 ∈ Prod.fst ⁻¹' Ioc a σ := Ioo_subset_Ioc_self hp
      have hIoo : p.2 ∈ Prod.fst ⁻¹' Ioo a σ := hp
      rw [indicator_of_mem hIoc, indicator_of_mem hIoo, indicator_of_mem hp]
    · have hIoo : p.2 ∉ Prod.fst ⁻¹' Ioo a σ := hp
      rw [indicator_of_notMem hIoo, indicator_apply]
      split_ifs with h
      · rw [indicator_of_notMem hp]
      · rfl
  · by_cases hz : z ∈ Prod.fst ⁻¹' Ioo a σ
    · simpa only [indicator_of_mem hz] using hcont z.1 hz z.2
    · simpa only [indicator_of_notMem hz] using
        (continuous_const (y := (0 : Y →L[ℝ] Y)) : Continuous fun _ : Torus2 => _)

omit [FiniteDimensional ℝ Y] in
private theorem norm_extend_windowKernel_le
    {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a σ C : ℝ}
    (hC : ∀ x, ∀ s ∈ Ioo a σ, ∀ y, ‖K x s y‖ ≤ C)
    (x : Torus2) (s : ℝ) (y : Torus2) :
    ‖(Ioo a σ).indicator (fun r => K x r y) s‖ ≤ max C 0 := by
  by_cases hs : s ∈ Ioo a σ
  · rw [indicator_of_mem hs]
    exact (hC x s hs y).trans (le_max_left _ _)
  · simp only [indicator_of_notMem hs, norm_zero, le_max_right]

private theorem memLp_windowField_of_continuous_rows
    (hW : IsCylindricalWiener 𝓕 P W)
    (F : Torus2 → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (hF : ∀ j, Continuous fun x => F x j)
    {U : Torus2 × Ω → Y} (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hRep : ∀ᵐ x ∂(volume : Measure Torus2),
      (fun ω => U (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F x)) :
    MemLp U 2 ((volume : Measure Torus2).prod P) := by
  have hc : Continuous fun x => ∑ j, ‖F x j‖ ^ 2 :=
    continuous_finsetSum _ fun j _ => (hF j).norm.pow 2
  have hi : Integrable (fun x => ∑ j, ‖F x j‖ ^ 2) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm : AEStronglyMeasurable (fun p => ‖U p‖ ^ 2) ((volume : Measure Torus2).prod P) :=
    hU.norm.pow 2
  rw [memLp_two_iff_integrable_sq_norm hU, integrable_prod_iff hm]
  constructor
  · filter_upwards [hRep] with x hx
    have h := (hW.memLp_cylindricalVectorIntegral (F x)).ae_eq hx.symm
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  · apply hi.congr
    filter_upwards [hRep] with x hx
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact (hW.integral_sq_norm_cylindricalVectorIntegral (F x)).symm.trans
      (integral_congr_ae (hx.symm.fun_comp fun y => ‖y‖ ^ 2))

/-- Internal (W2a; L13146–13261, every version of the window field is in `L²(𝕋² × Ω)`). Under the
hypotheses of `IsCylindricalWiener.eLpNorm_integral_inner_windowField_le`, `U ∈ L²(vol ⊗ P)`.
Route: as the first lines of that lemma: the private `exists_continuous_window_rows`, the a.s.
identification `hRep` by `tendstoInMeasure_ae_unique`, then the private
`memLp_windowField_of_continuous_rows`. Mode of `hlim`: `L²(P)` along
`(𝓝[>] a) ×ˢ (𝓝[<] σ)` at every `x`. Consumers: through J3g, J3h and the jump-curl/div
analogue, the a.s.-integrability conclusions of the five §10.3 anchors. -/
theorem IsCylindricalWiener.memLp_windowField
    (hW : IsCylindricalWiener 𝓕 P W) {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a σ : ℝ}
    (ha : 0 ≤ a) (haσ : a < σ)
    (hSmooth : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K x z.1 (torusProj z.2))
      (Ioo a σ ×ˢ univ))
    {C : ℝ} (hC : ∀ x, ∀ s ∈ Ioo a σ, ∀ y, ‖K x s y‖ ≤ C)
    (hcont : ∀ s ∈ Ioo a σ, ∀ y, Continuous fun x => K x s y)
    {U : Torus2 × Ω → Y} (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hlim : ∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) (K x) w.1 w.2 - U (x, ω)) 2 P) ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0)) :
    MemLp U 2 ((volume : Measure Torus2).prod P) := by
  obtain ⟨F, hFc, _, hLim⟩ := exists_continuous_window_rows hW ha haσ hSmooth hC hcont
  have hRep : ∀ᵐ x ∂(volume : Measure Torus2),
      (fun ω => U (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F x) :=
    ae_of_all _ fun x => tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hlim x))
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hLim x))
  exact memLp_windowField_of_continuous_rows hW F hFc hU hRep

omit [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] in
/-- Internal (W2b; L13146–13261, a.s. in `ω` the field is in `L²(𝕋²)`). For `U ∈ L²(vol ⊗ P)`,
`∀ᵐ ω, U(·, ω) ∈ L²(𝕋²)`. Route: `memLp_two_iff_integrable_sq_norm`, `Integrable.swap` (or
`integrable_prod_iff'`) on `‖U‖²` for the swapped product, `AEStronglyMeasurable.prod_swap` and
`AEStronglyMeasurable.prodMk_right`-type sections. Consumers: the `∀ᵐ ω, Integrable (x ↦ ‖U‖²)`
conclusions of `curl_square_fluctuations` and `centered_curl_square_fluctuations` (with
`‖U₀‖ ≤ ‖U‖`), and the Hölder step for `⟨F, [U₀, U₁]⟩` in `decay_mechanism_fluctuations`. -/
theorem ae_memLp_two_section_of_memLp_prod {U : Torus2 × Ω → Y}
    (hU : MemLp U 2 ((volume : Measure Torus2).prod P)) :
    ∀ᵐ ω ∂P, MemLp (fun x => U (x, ω)) 2 := by
  have hsw : MemLp (U ∘ Prod.swap) 2 (P.prod (volume : Measure Torus2)) :=
    hU.comp_measurePreserving (Measure.measurePreserving_swap
      (μ := P) (ν := (volume : Measure Torus2)))
  have hi := (memLp_two_iff_integrable_sq_norm hsw.aestronglyMeasurable).1 hsw
  filter_upwards [hi.prod_right_ae, hsw.aestronglyMeasurable.prodMk_left] with ω hω hmeas
  exact (memLp_two_iff_integrable_sq_norm hmeas).2 hω

omit [FiniteDimensional ℝ Y] in
/-- Internal (W2c; L13146–13148, L13169–13171, the a.s. integrability of the first-chaos
pairings). For `U ∈ L²(vol ⊗ P)` and `G ∈ L²(𝕋²)`, `∀ᵐ ω, x ↦ ⟨G x, U(x, ω)⟩` is integrable.
Route: `ae_memLp_two_section_of_memLp_prod`, then `MemLp.integrable_inner` (or
`integrable_inner` via Cauchy–Schwarz `L² · L² ⊂ L¹`). Consumers: `cross_term_expansion`
(provider-local `G = toLp (Pi.single j F₀₁(t))`, `⟪G x, u⟫ = ⟪F₀₁ x, u j⟫`),
`phi_cross_term_estimate` (`G = |Φ|²Φ`). -/
theorem ae_integrable_inner_section_of_memLp_prod {U : Torus2 × Ω → Y}
    (hU : MemLp U 2 ((volume : Measure Torus2).prod P)) {G : Torus2 → Y} (hG : MemLp G 2) :
    ∀ᵐ ω ∂P, Integrable (fun x => inner ℝ (G x) (U (x, ω))) := by
  filter_upwards [ae_memLp_two_section_of_memLp_prod hU] with ω hω
  have h := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hG.toLp G) (hω.toLp _)
  refine h.congr ?_
  filter_upwards [hG.coeFn_toLp, hω.coeFn_toLp] with x h1 h2
  rw [h1, h2]

/-- Internal (L13146–13148 and L13169–13171, first chaos, route (b)). For every version `U` of the
window field, `G ∈ L²(𝕋²; Y)` and `p ≥ 2`, `X = ∫_x ⟨G, U(·, ω)⟩` is in `L^p(P)` and
`‖X‖_{L^p} ≤ √(p + 2) (∫∫_{(a,σ) × 𝕋²} Σ_i (∫_x ⟨G, K_x e_i⟩)²)^{1/2}`. Route: at each `x`,
`U(x, ·) = Σ_j I(row_j(x)) e_j` a.s. (first lemma and uniqueness of `L²` limits); from there the
proof of `IsCylindricalWiener.exists_cylindricalIntegration_ae_eq_integral_inner_slabField` and
`IsCylindricalWiener.eLpNorm_integral_inner_slabField_le` uses only these rows and their
continuity in `x`: factor it as a private "from rows" core in `SlabFieldChaos` and instantiate
(the `(a, σ]` and `(a, σ)` slab integrals agree). Mode of `hlim`: `L²(P)` along
`(𝓝[>] a) ×ˢ (𝓝[<] σ)` at every `x`, identified with `cylindricalVectorIntegral` of the full row;
no a.s. limit is used.
The shared row core is public for use across the slab and window modules. -/
theorem IsCylindricalWiener.eLpNorm_integral_inner_windowField_le
    (hW : IsCylindricalWiener 𝓕 P W) {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a σ : ℝ}
    (ha : 0 ≤ a) (haσ : a < σ)
    (hSmooth : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K x z.1 (torusProj z.2))
      (Ioo a σ ×ˢ univ))
    {C : ℝ} (hC : ∀ x, ∀ s ∈ Ioo a σ, ∀ y, ‖K x s y‖ ≤ C)
    (hcont : ∀ s ∈ Ioo a σ, ∀ y, Continuous fun x => K x s y)
    {U : Torus2 × Ω → Y} (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hlim : ∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) (K x) w.1 w.2 - U (x, ω)) 2 P) ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0))
    {G : Torus2 → Y} (hG : MemLp G 2) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Y)
    {p : ℝ} (hp : 2 ≤ p) :
    MemLp (fun ω => ∫ x, inner ℝ (G x) (U (x, ω))) (ENNReal.ofReal p) P ∧
      eLpNorm (fun ω => ∫ x, inner ℝ (G x) (U (x, ω))) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Real.sqrt (p + 2) * Real.sqrt (∫ z in Prod.fst ⁻¹' Ioo a σ,
          ∑ i, (∫ x, inner ℝ (G x) (K x z.1 z.2 (e i))) ^ 2)) := by
  obtain ⟨F, hFc, hF, hLim⟩ := exists_continuous_window_rows hW ha haσ hSmooth hC hcont
  have hRep : ∀ᵐ x ∂(volume : Measure Torus2),
      (fun ω => U (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F x) :=
    ae_of_all _ fun x => tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hlim x))
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hLim x))
  obtain ⟨_, _, h, hEq, hNorm⟩ :=
    hW.exists_cylindricalIntegration_ae_eq_integral_inner_slabField_of_rows
      (fun x s _ y => norm_extend_windowKernel_le hC x s y)
      (measurable_extend_windowKernel_family hSmooth hcont) F hFc hF hU hRep hG e
  have hKernel : ‖h‖ ^ 2 =
      ∫ z in Prod.fst ⁻¹' Ioo a σ, ∑ i, (∫ x, inner ℝ (G x) (K x z.1 z.2 (e i))) ^ 2 := by
    rw [hNorm, ← restrict_window_eq_slab a σ]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.preimage measurable_fst)] with z hz
    have hz' : z.1 ∈ Ioo a σ := hz
    simp only [indicator_of_mem hz']
  have hZero : (hW.cylindricalIntegration (0 : cylindricalIntervalClosure Y) : Ω → ℝ) =ᵐ[P] 0 := by
    rw [map_zero]
    exact Lp.coeFn_zero _ _ _
  have hSub : (fun ω => hW.cylindricalIntegration h ω - hW.cylindricalIntegration 0 ω) =ᵐ[P]
      (hW.cylindricalIntegration h : Ω → ℝ) := by
    filter_upwards [hZero] with ω hω
    rw [hω, Pi.zero_apply, sub_zero]
  have hn := hW.eLpNorm_sub_cylindricalIntegration_le_sqrt_add_two h 0 hp
  rw [eLpNorm_congr_ae hSub, sub_zero] at hn
  have hSqrt : Real.sqrt (∫ z in Prod.fst ⁻¹' Ioo a σ,
      ∑ i, (∫ x, inner ℝ (G x) (K x z.1 z.2 (e i))) ^ 2) = ‖h‖ := by
    rw [← hKernel, Real.sqrt_sq (norm_nonneg _)]
  rw [← eLpNorm_congr_ae hEq, ← hSqrt] at hn
  exact ⟨memLp_iff.2 (hn.trans_lt ENNReal.ofReal_lt_top), hn⟩

/-- Internal (L13194–13205 and L13231–13241, second chaos, route (b)). For versions `U₁, U₂` of
two window fields (same noise), `β` measurable with `‖β_x‖ ≤ M` and `p ≥ 1`, the centered pairing
`X − E X`, `X = ∫_x β_x(U₁, U₂)`, is in `L^p(P)` with
`‖X − E X‖_{L^p} ≤ 24 p (2 ∫∫_{((a,σ) × 𝕋²)²} Σ_{i,j} (∫_x β_x(K₁ e_i, K₂ e_j))²)^{1/2}`. Route:
as the previous lemma, through a "from rows" core of
`IsCylindricalWiener.exists_mem_secondChaos_integral_bilinear_slabField` and
`IsCylindricalWiener.eLpNorm_le_of_mem_secondChaos`. Mode of `hlim₁`, `hlim₂`: `L²(P)` along
`(𝓝[>] a) ×ˢ (𝓝[<] σ)` at every `x`, identified with `cylindricalVectorIntegral` of the full rows;
no a.s. limit is used. -/
theorem IsCylindricalWiener.eLpNorm_sub_integral_bilinear_windowField_le
    (hW : IsCylindricalWiener 𝓕 P W) {K₁ K₂ : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a σ : ℝ}
    (ha : 0 ≤ a) (haσ : a < σ)
    (hSmooth₁ : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => K₁ x z.1 (torusProj z.2)) (Ioo a σ ×ˢ univ))
    (hSmooth₂ : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => K₂ x z.1 (torusProj z.2)) (Ioo a σ ×ˢ univ))
    {C₁ C₂ : ℝ} (hC₁ : ∀ x, ∀ s ∈ Ioo a σ, ∀ y, ‖K₁ x s y‖ ≤ C₁)
    (hC₂ : ∀ x, ∀ s ∈ Ioo a σ, ∀ y, ‖K₂ x s y‖ ≤ C₂)
    (hcont₁ : ∀ s ∈ Ioo a σ, ∀ y, Continuous fun x => K₁ x s y)
    (hcont₂ : ∀ s ∈ Ioo a σ, ∀ y, Continuous fun x => K₂ x s y)
    {U₁ U₂ : Torus2 × Ω → Y}
    (hU₁ : AEStronglyMeasurable U₁ ((volume : Measure Torus2).prod P))
    (hU₂ : AEStronglyMeasurable U₂ ((volume : Measure Torus2).prod P))
    (hlim₁ : ∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) (K₁ x) w.1 w.2 - U₁ (x, ω)) 2 P) ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0))
    (hlim₂ : ∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) (K₂ x) w.1 w.2 - U₂ (x, ω)) 2 P) ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0))
    {β : Torus2 → Y →L[ℝ] Y →L[ℝ] ℝ} (hβ : AEStronglyMeasurable β) {M : ℝ}
    (hβM : ∀ x, ‖β x‖ ≤ M) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Y)
    {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun ω => ∫ x, β x (U₁ (x, ω)) (U₂ (x, ω))) P ∧
      MemLp (fun ω => (∫ x, β x (U₁ (x, ω)) (U₂ (x, ω))) -
        ∫ ω', (∫ x, β x (U₁ (x, ω')) (U₂ (x, ω'))) ∂P) (ENNReal.ofReal p) P ∧
      eLpNorm (fun ω => (∫ x, β x (U₁ (x, ω)) (U₂ (x, ω))) -
          ∫ ω', (∫ x, β x (U₁ (x, ω')) (U₂ (x, ω'))) ∂P) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (24 * p * Real.sqrt (2 *
          ∫ z in (Prod.fst ⁻¹' Ioo a σ) ×ˢ (Prod.fst ⁻¹' Ioo a σ),
            ∑ i, ∑ j, (∫ x, β x (K₁ x z.1.1 z.1.2 (e i)) (K₂ x z.2.1 z.2.2 (e j))) ^ 2)) := by
  obtain ⟨F, hFc, hF, hLim₁⟩ := exists_continuous_window_rows hW ha haσ hSmooth₁ hC₁ hcont₁
  obtain ⟨G, hGc, hG, hLim₂⟩ := exists_continuous_window_rows hW ha haσ hSmooth₂ hC₂ hcont₂
  have hRep₁ : ∀ᵐ x ∂(volume : Measure Torus2),
      (fun ω => U₁ (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F x) :=
    ae_of_all _ fun x => tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hlim₁ x))
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hLim₁ x))
  have hRep₂ : ∀ᵐ x ∂(volume : Measure Torus2),
      (fun ω => U₂ (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (G x) :=
    ae_of_all _ fun x => tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hlim₂ x))
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hLim₂ x))
  obtain ⟨_, hInt, _, Z, hZ, hEq, hZsq⟩ :=
    hW.exists_mem_secondChaos_integral_bilinear_slabField_of_rows
      (fun x s _ y => norm_extend_windowKernel_le hC₁ x s y)
      (fun x s _ y => norm_extend_windowKernel_le hC₂ x s y)
      (measurable_extend_windowKernel_family hSmooth₁ hcont₁)
      (measurable_extend_windowKernel_family hSmooth₂ hcont₂) F G hFc hGc hF hG
      (memLp_windowField_of_continuous_rows hW F hFc hU₁ hRep₁)
      (memLp_windowField_of_continuous_rows hW G hGc hU₂ hRep₂) hRep₁ hRep₂ hβ hβM e
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioo a σ
  let E : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc a σ
  have hμ : (volume : Measure ((ℝ × Torus2) × (ℝ × Torus2))).restrict (D ×ˢ D) =
      volume.restrict (E ×ˢ E) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict]
    exact congrArg₂ Measure.prod (restrict_window_eq_slab a σ) (restrict_window_eq_slab a σ)
  rw [← hμ] at hZsq
  have hD : MeasurableSet D := measurableSet_Ioo.preimage measurable_fst
  have hKernel :
      (∫ z in D ×ˢ D, ∑ i, ∑ j, (∫ x, β x
        ((Ioo a σ).indicator (fun s => K₁ x s z.1.2) z.1.1 (e i))
        ((Ioo a σ).indicator (fun s => K₂ x s z.2.2) z.2.1 (e j))) ^ 2) =
      ∫ z in D ×ˢ D, ∑ i, ∑ j,
        (∫ x, β x (K₁ x z.1.1 z.1.2 (e i)) (K₂ x z.2.1 z.2.2 (e j))) ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hD.prod hD)] with z hz
    have hz₁ : z.1.1 ∈ Ioo a σ := hz.1
    have hz₂ : z.2.1 ∈ Ioo a σ := hz.2
    simp only [indicator_of_mem hz₁, indicator_of_mem hz₂]
  rw [hKernel] at hZsq
  have hNorm := (hW.eLpNorm_le_of_mem_secondChaos hZ hp).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hZsq)
      (by positivity : 0 ≤ 24 * p)))
  rw [← eLpNorm_congr_ae hEq] at hNorm
  exact ⟨hInt, memLp_iff.2 (hNorm.trans_lt ENNReal.ofReal_lt_top), hNorm⟩

end WindowField

/-! ## Linearity of window fields (#107, U_curl) -/

/-! ## U-A. Kernel level (generic; posted on #106; interim private copies in #107's
`WindowFieldChaos`) -/

section KernelLevel

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Internal (U-A1; L13973, the frozen pairing commutes with a fixed operator). For a smooth
spatial kernel `K` and `Λ : Y →L Y`, `⟪u, Λ ∘ K⟫ = Λ ⟪u, K⟫`. Route:
`pairKernel_eq_sum_matrixTests` for `K` and for `Λ ∘ K` (smooth by `Λ.contDiff.comp`, via
`ContinuousLinearMap.compL`); the `(a, c)` entry test of `Λ ∘ K` is
`Σ_b ⟨e_c, Λ e_b⟩ • (entry (a, b) of K)` (`OrthonormalBasis.sum_repr'` on `K y e_a`), `u` is
linear (`TestDual = testFunctions →ₗ[ℝ] Y`), and `Σ_c ⟨e_c, Λ e_b⟩ e_c = Λ e_b`. Cf. the
scalar case `pairKernel_smul_of_contDiff`. -/
private theorem pairKernel_clm_comp_of_contDiff (u : TestDual Y) (K : Torus2 → Y →L[ℝ] Y)
    (hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj)) (Λ : Y →L[ℝ] Y) :
    pairKernel u (fun y => Λ.comp (K y)) = Λ (pairKernel u K) := by
  have hΛK : ContDiff ℝ (⊤ : ℕ∞) ((fun y => Λ.comp (K y)) ∘ torusProj) :=
    (ContinuousLinearMap.compL ℝ Y Y Y Λ).contDiff.comp hK
  set e := stdOrthonormalBasis ℝ Y with he
  have htest (i j : Fin (Module.finrank ℝ Y)) :
      pairKernelMatrixTest (fun y => Λ.comp (K y)) hΛK i j =
        ∑ c, inner ℝ (e j) (Λ (e c)) • pairKernelMatrixTest K hK i c := by
    apply Subtype.ext
    funext y
    simp only [pairKernelMatrixTest, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [← e.sum_repr' (K y (e i))]
    simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  rw [pairKernel_eq_sum_matrixTests _ _ hΛK, pairKernel_eq_sum_matrixTests _ _ hK]
  simp only [htest, map_sum, map_smul, sum_inner, real_inner_smul_left, Finset.sum_smul]
  conv_rhs =>
    arg 2; ext i; arg 2; ext c
    rw [← e.sum_repr' (Λ (e c))]
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : Ω → ℝ → TestDual Y}

-- Private copies of helpers from CylindricalDyadicReconstruction.
omit [FiniteDimensional ℝ Y] in
private theorem contDiff_kernelSlice
    {L : ℝ → Torus2 → Y →L[ℝ] Y} {U : Set ℝ}
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => L p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) {s : ℝ} (hs : s ∈ U) :
    ContDiff ℝ (⊤ : ℕ∞) (L s ∘ torusProj) := by
  apply contDiffOn_univ.mp
  exact hL.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ _ => ⟨hs, mem_univ _⟩)

omit [FiniteDimensional ℝ Y] in
private theorem contDiffOn_kernelTimeDeriv
    {L : ℝ → Torus2 → Y →L[ℝ] Y} {U : Set ℝ} (hU : IsOpen U)
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => L p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => torusTimeDeriv L p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ))) := by
  let F (p : ℝ × (Fin 2 → ℝ)) := L p.1 (torusProj p.2)
  have hO : IsOpen (U ×ˢ (univ : Set (Fin 2 → ℝ))) := hU.prod isOpen_univ
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) (U ×ˢ (univ : Set (Fin 2 → ℝ))) :=
    hL.fderiv_of_isOpen hO (by simp)
  let e : ℝ × (Fin 2 → ℝ) := (1, 0)
  refine (((ContinuousLinearMap.apply ℝ (Y →L[ℝ] Y) e).contDiff).comp_contDiffOn hd).congr ?_
  intro p hp
  have hD := (hL.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
  have hline : HasDerivAt (fun s : ℝ => (s, p.2)) (1, (0 : Fin 2 → ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hD.hasFDerivAt.comp_hasDerivAt p.1 hline).deriv

private theorem pairKernel_add_of_contDiff
    (w : TestDual Y) (K L : Torus2 → Y →L[ℝ] Y)
    (hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj))
    (hL : ContDiff ℝ (⊤ : ℕ∞) (L ∘ torusProj)) :
    pairKernel w (fun y => K y + L y) = pairKernel w K + pairKernel w L := by
  have hKL : ContDiff ℝ (⊤ : ℕ∞) ((fun y => K y + L y) ∘ torusProj) := hK.add hL
  have he (i j : Fin (Module.finrank ℝ Y)) :
      pairKernelMatrixTest (fun y => K y + L y) hKL i j =
        pairKernelMatrixTest K hK i j + pairKernelMatrixTest L hL i j := by
    apply Subtype.ext
    funext y
    exact inner_add_right _ _ _
  rw [pairKernel_eq_sum_matrixTests _ _ hKL, pairKernel_eq_sum_matrixTests _ _ hK,
    pairKernel_eq_sum_matrixTests _ _ hL]
  simp only [he, map_add, inner_add_left, add_smul, Finset.sum_add_distrib]

private theorem pairKernel_finsetSum_of_contDiff {ι : Type*}
    (w : TestDual Y) (I : Finset ι) (K : ι → Torus2 → Y →L[ℝ] Y)
    (hK : ∀ i ∈ I, ContDiff ℝ (⊤ : ℕ∞) (K i ∘ torusProj)) :
    pairKernel w (fun y => ∑ i ∈ I, K i y) = ∑ i ∈ I, pairKernel w (K i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [zero_smul] using pairKernel_smul_of_contDiff w
      (fun _ => (0 : Y →L[ℝ] Y)) contDiff_const 0
  | insert i I hi ih =>
    have hI (j : ι) (hj : j ∈ I) := hK j (Finset.mem_insert_of_mem hj)
    have hSum : ContDiff ℝ (⊤ : ℕ∞) ((fun y => ∑ j ∈ I, K j y) ∘ torusProj) :=
      ContDiff.sum hI
    simp only [Finset.sum_insert hi]
    rw [pairKernel_add_of_contDiff _ _ _ (hK i (Finset.mem_insert_self _ _))
      hSum, ih hI]

private theorem noisePathIntegral_finsetSum_of_contDiffOn
    (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω)
    {ι : Type*} (I : Finset ι) (K : ι → ℝ → Torus2 → Y →L[ℝ] Y)
    {U : Set ℝ} (hU : IsOpen U) {r t : ℝ≥0} (hrt : r ≤ t)
    (hS : Icc (r : ℝ) (t : ℝ) ⊆ U)
    (hK : ∀ i ∈ I, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => K i p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    noisePathIntegral (W ω) (fun s y => ∑ i ∈ I, K i s y) r t =
      ∑ i ∈ I, noisePathIntegral (W ω) (K i) r t := by
  have hr : (r : ℝ) ≤ t := NNReal.coe_le_coe.mpr hrt
  have hPair (s : ℝ) (hs : s ∈ Icc (r : ℝ) t) :
      pairKernel (W ω s) (fun y => ∑ i ∈ I, K i s y) =
        ∑ i ∈ I, pairKernel (W ω s) (K i s) :=
    pairKernel_finsetSum_of_contDiff _ I _ (fun i hi => contDiff_kernelSlice (hK i hi) (hS hs))
  have hInt (i : ι) (hi : i ∈ I) : IntervalIntegrable
      (fun s => pairKernel (W ω s) (torusTimeDeriv (K i) s)) volume r t :=
    (hW.continuousOn_pairKernel_timeDerivative ω (K i) hU hS (hK i hi)).intervalIntegrable_of_Icc hr
  have hDer (s : ℝ) (hs : s ∈ Ioo (r : ℝ) t) :
      (fun y => deriv (fun v => ∑ i ∈ I, K i v y) s) =
        fun y => ∑ i ∈ I, torusTimeDeriv (K i) s y := by
    funext y
    obtain ⟨z, rfl⟩ := torusProj_surjective y
    apply deriv_fun_sum
    intro i hi
    have hOpen : IsOpen (U ×ˢ (univ : Set (Fin 2 → ℝ))) := hU.prod isOpen_univ
    have hsU : (s, z) ∈ U ×ˢ univ := ⟨hS ⟨hs.1.le, hs.2.le⟩, mem_univ _⟩
    have hd := ((hK i hi).contDiffAt (hOpen.mem_nhds hsU)).differentiableAt (by simp)
    have hline : DifferentiableAt ℝ (fun v : ℝ => (v, z)) s :=
      (differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const z)
    exact hd.comp s hline
  have hIntegral :
      (∫ s in (r : ℝ)..(t : ℝ), pairKernel (W ω s)
        (fun y => deriv (fun v => ∑ i ∈ I, K i v y) s)) =
        ∑ i ∈ I, ∫ s in (r : ℝ)..(t : ℝ), pairKernel (W ω s) (torusTimeDeriv (K i) s) := by
    rw [← intervalIntegral.integral_finsetSum hInt]
    apply intervalIntegral.integral_congr_Ioo_of_le hr
    intro s hs
    change pairKernel (W ω s) (fun y => deriv (fun v => ∑ i ∈ I, K i v y) s) =
      ∑ i ∈ I, pairKernel (W ω s) (torusTimeDeriv (K i) s)
    rw [hDer s hs]
    exact pairKernel_finsetSum_of_contDiff _ I _
      (fun i hi => contDiff_kernelSlice (contDiffOn_kernelTimeDeriv hU (hK i hi))
        (hS ⟨hs.1.le, hs.2.le⟩))
  unfold noisePathIntegral
  rw [hPair _ ⟨hr, le_rfl⟩, hPair _ ⟨le_rfl, hr⟩, hIntegral]
  simp only [Finset.sum_sub_distrib]
  rfl

/-- The single-map step. -/
private theorem noisePathIntegral_clm_comp (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω)
    (Λ : Y →L[ℝ] Y) (K : ℝ → Torus2 → Y →L[ℝ] Y)
    {U : Set ℝ} (hU : IsOpen U) {r t : ℝ≥0} (hrt : r ≤ t) (hS : Icc (r : ℝ) (t : ℝ) ⊆ U)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    noisePathIntegral (W ω) (fun s y => Λ.comp (K s y)) r t =
      Λ (noisePathIntegral (W ω) K r t) := by
  have hr : (r : ℝ) ≤ t := NNReal.coe_le_coe.mpr hrt
  have hInt : IntervalIntegrable
      (fun s => pairKernel (W ω s) (torusTimeDeriv K s)) volume r t :=
    (hW.continuousOn_pairKernel_timeDerivative ω K hU hS hK).intervalIntegrable_of_Icc hr
  have hDer (s : ℝ) (hs : s ∈ Ioo (r : ℝ) t) :
      (fun y => deriv (fun v => Λ.comp (K v y)) s) =
        fun y => Λ.comp (torusTimeDeriv K s y) := by
    funext y
    obtain ⟨z, rfl⟩ := torusProj_surjective y
    have hOpen : IsOpen (U ×ˢ (univ : Set (Fin 2 → ℝ))) := hU.prod isOpen_univ
    have hsU : (s, z) ∈ U ×ˢ univ := ⟨hS ⟨hs.1.le, hs.2.le⟩, mem_univ _⟩
    have hd := (hK.contDiffAt (hOpen.mem_nhds hsU)).differentiableAt (by simp)
    have hline : DifferentiableAt ℝ (fun v : ℝ => (v, z)) s :=
      (differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const z)
    have hK' : DifferentiableAt ℝ (fun v => K v (torusProj z)) s :=
      DifferentiableAt.comp (g := fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2)) s hd hline
    exact ((ContinuousLinearMap.compL ℝ Y Y Y Λ).hasFDerivAt.comp_hasDerivAt s
      hK'.hasDerivAt).deriv
  have hIntegral :
      (∫ s in (r : ℝ)..(t : ℝ), pairKernel (W ω s)
        (fun y => deriv (fun v => Λ.comp (K v y)) s)) =
        Λ (∫ s in (r : ℝ)..(t : ℝ), pairKernel (W ω s) (torusTimeDeriv K s)) := by
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm Λ hInt]
    apply intervalIntegral.integral_congr_Ioo_of_le hr
    intro s hs
    change pairKernel (W ω s) (fun y => deriv (fun v => Λ.comp (K v y)) s) =
      Λ (pairKernel (W ω s) (torusTimeDeriv K s))
    rw [hDer s hs]
    exact pairKernel_clm_comp_of_contDiff _ _
      (contDiff_kernelSlice (contDiffOn_kernelTimeDeriv hU hK) (hS ⟨hs.1.le, hs.2.le⟩)) Λ
  unfold noisePathIntegral
  rw [pairKernel_clm_comp_of_contDiff _ _ (contDiff_kernelSlice hK (hS ⟨hr, le_rfl⟩)),
    pairKernel_clm_comp_of_contDiff _ _ (contDiff_kernelSlice hK (hS ⟨le_rfl, hr⟩)), hIntegral]
  simp only [map_sub]
  rfl

/-- Internal (U-A2; L13973, linearity of the frozen path integral in the kernel, every path).
For a finite family of kernels `Kᵢ` smooth on `U × 𝕋²`, `[r, t] ⊆ U` open, and fixed
`Λᵢ : Y →L Y`, for every `ω`:
`∫_r^t (Σᵢ Λᵢ ∘ Kᵢ) ξ = Σᵢ Λᵢ ∫_r^t Kᵢ ξ`. Route: as the private
`noisePathIntegral_finsetSum_of_contDiffOn` (`Stochastic/CylindricalDyadicReconstruction`:163):
`pairKernel_clm_comp_of_contDiff` with the private `pairKernel_finsetSum_of_contDiff` at the
endpoints and on the time derivative (`deriv_fun_sum`, `HasDerivAt` of `Λ.comp ∘ K` by
`(ContinuousLinearMap.compL ℝ Y Y Y Λ).hasFDerivAt.comp_hasDerivAt`), integrability of each
`s ↦ ⟪W ω s, ∂_s Kᵢ⟫` by `IsCylindricalWiener.continuousOn_pairKernel_timeDerivative`, then
`intervalIntegral.integral_finsetSum` and `ContinuousLinearMap.intervalIntegral_comp_comm`. -/
private theorem IsCylindricalWiener.noisePathIntegral_sum_clm_comp (hW : IsCylindricalWiener 𝓕 P W)
    (ω : Ω) {ι : Type*} [Fintype ι] (Λ : ι → Y →L[ℝ] Y) (K : ι → ℝ → Torus2 → Y →L[ℝ] Y)
    {U : Set ℝ} (hU : IsOpen U) {r t : ℝ≥0} (hrt : r ≤ t) (hS : Icc (r : ℝ) (t : ℝ) ⊆ U)
    (hK : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => K i p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    noisePathIntegral (W ω) (fun s y => ∑ i, (Λ i).comp (K i s y)) r t =
      ∑ i, Λ i (noisePathIntegral (W ω) (K i) r t) := by
  rw [noisePathIntegral_finsetSum_of_contDiffOn hW ω Finset.univ
    (fun i s y => (Λ i).comp (K i s y)) hU hrt hS
    (fun i _ => (contDiffOn_const (c := Λ i)).clm_comp (hK i))]
  exact Finset.sum_congr rfl fun i _ => noisePathIntegral_clm_comp hW ω (Λ i) (K i) hU hrt hS (hK i)

end KernelLevel

/-! ## U-B / U-C. Limit and field level (generic) -/

section LimitLevel

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : Ω → ℝ → TestDual Y} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Internal (U-B1; L14008, the `L²` window limit is linear in the kernel; jump mode). Let `Kᵢ`
be smooth on `(a, σ) × 𝕋²`, `J = Σᵢ Λᵢ ∘ Kᵢ` on `(a, σ)` (only there; `J` is the kernel the
consumer names), and `Lᵢ` the `L²(P)` window limits of `∫_r^{σ'} Kᵢ ξ` along
`(𝓝[>] a) ×ˢ (𝓝[<] σ)`. Then `Σᵢ Λᵢ Lᵢ` is the `L²(P)` window limit of `∫_r^{σ'} J ξ`. Route:
eventually `a < r ≤ σ' < σ` (the private `eventually_valid_windows`, copied); there
`noisePathIntegral_congr_of_eqOn_Icc` (private copy in `WindowFieldChaos`) and
`IsCylindricalWiener.noisePathIntegral_sum_clm_comp` with `U = Ioo a σ` and `r, σ' ≥ 0` from
`ha`, for every `ω`; then `eLpNorm_sum_le` (no measurability needed: `eLpNorm_add_le` holds
for all functions in this Mathlib), `eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul` with
`ContinuousLinearMap.le_opNorm` (`eLpNorm (Λᵢ ∘ f) ≤ ‖Λᵢ‖₊ · eLpNorm f`; its input
`AEStronglyMeasurable (Λᵢ ∘ f)` holds eventually, because `hL` makes `eLpNorm f` eventually finite:
`aestronglyMeasurable_of_eLpNorm_ne_top`, then `Λᵢ.continuous.comp_aestronglyMeasurable`),
`ENNReal.Tendsto.const_mul`
and `tendsto_finsetSum`, squeezed by `tendsto_of_tendsto_of_tendsto_of_le_of_le'`. No uniform
kernel bound. -/
theorem IsCylindricalWiener.tendsto_eLpNorm_noisePathIntegral_window_sum_clm
    (hW : IsCylindricalWiener 𝓕 P W) {a σ : ℝ} (ha : 0 ≤ a) (haσ : a < σ)
    {ι : Type*} [Fintype ι] (Λ : ι → Y →L[ℝ] Y) {K : ι → ℝ → Torus2 → Y →L[ℝ] Y}
    (hSmooth : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K i z.1 (torusProj z.2))
      (Ioo a σ ×ˢ univ))
    {J : ℝ → Torus2 → Y →L[ℝ] Y} (hJ : ∀ s ∈ Ioo a σ, ∀ y, J s y = ∑ i, (Λ i).comp (K i s y))
    {L : ι → Ω → Y}
    (hL : ∀ i, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) (K i) w.1 w.2 - L i ω) 2 P) ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0)) :
    Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) J w.1 w.2 - ∑ i, Λ i (L i ω)) 2 P)
      ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0) := by
  let l := (𝓝[>] a) ×ˢ (𝓝[<] σ)
  let f (i : ι) (w : ℝ × ℝ) (ω : Ω) := noisePathIntegral (W ω) (K i) w.1 w.2 - L i ω
  let b (w : ℝ × ℝ) := ∑ i, (‖Λ i‖₊ : ℝ≥0∞) * eLpNorm (f i w) 2 P
  have hb : Tendsto b l (𝓝 0) := by
    have hterm (i : ι) : Tendsto (fun w => (‖Λ i‖₊ : ℝ≥0∞) * eLpNorm (f i w) 2 P)
        l (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul (a := (‖Λ i‖₊ : ℝ≥0∞)) (hL i) (Or.inr ENNReal.coe_ne_top)
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hterm i)
  have hfinite : ∀ᶠ w in l, ∀ i, eLpNorm (f i w) 2 P < ∞ :=
    Filter.eventually_all.2 fun i => (hL i).eventually_lt_const ENNReal.zero_lt_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_valid_windows haσ, hfinite] with w hw hwfinite
  let r : ℝ≥0 := ⟨w.1, ha.trans hw.1.le⟩
  let t : ℝ≥0 := ⟨w.2, r.2.trans hw.2.1⟩
  have hI : Icc (r : ℝ) (t : ℝ) ⊆ Ioo a σ :=
    fun _ hs => ⟨hw.1.trans_le hs.1, hs.2.trans_lt hw.2.2⟩
  have hpath (ω : Ω) : noisePathIntegral (W ω) J w.1 w.2 =
      ∑ i, Λ i (noisePathIntegral (W ω) (K i) w.1 w.2) := by
    calc
      _ = noisePathIntegral (W ω) (fun s y => ∑ i, (Λ i).comp (K i s y)) w.1 w.2 :=
        noisePathIntegral_congr_of_eqOn_Icc (W ω) hw.2.1
          (fun s hs => funext (hJ s (hI hs)))
      _ = _ := hW.noisePathIntegral_sum_clm_comp ω Λ K isOpen_Ioo
        (r := r) (t := t) hw.2.1 hI hSmooth
  have hdiff : (fun ω => noisePathIntegral (W ω) J w.1 w.2 - ∑ i, Λ i (L i ω)) =
      ∑ i, (fun ω => Λ i (f i w ω)) := by
    funext ω
    simp only [hpath, Finset.sum_apply, f, map_sub, Finset.sum_sub_distrib]
  rw [hdiff]
  refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (Finset.sum_le_sum ?_)
  intro i _
  have hf := aestronglyMeasurable_of_eLpNorm_ne_top (hwfinite i).ne
  simpa only [ENNReal.smul_def, smul_eq_mul] using
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      ((Λ i).continuous.comp_aestronglyMeasurable hf)
      (ae_of_all P fun ω => (Λ i).le_opNNNorm (f i w ω)) 2

omit [IsProbabilityMeasure P] in
/-- Internal (U-C1; L14008, one field point, jump mode). In the setting of U-B1, any `L²(P)`
window limit `M` of `∫_r^{σ'} J ξ` is a.s. `Σᵢ Λᵢ Lᵢ`. Route: U-B1 and
`tendstoInMeasure_ae_unique` (two `tendstoInMeasure_of_tendsto_eLpNorm`, the filter is `NeBot`
by `a < σ` and countably generated), as in
`IsCylindricalWiener.ae_eq_of_tendsto_eLpNorm_windowField`. No measurability hypothesis: a
finite `eLpNorm` limit forces eventual a.e.-strong measurability in this Mathlib. -/
theorem IsCylindricalWiener.ae_eq_sum_clm_of_tendsto_eLpNorm_window
    (hW : IsCylindricalWiener 𝓕 P W) {a σ : ℝ} (ha : 0 ≤ a) (haσ : a < σ)
    {ι : Type*} [Fintype ι] (Λ : ι → Y →L[ℝ] Y) {K : ι → ℝ → Torus2 → Y →L[ℝ] Y}
    (hSmooth : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K i z.1 (torusProj z.2))
      (Ioo a σ ×ˢ univ))
    {J : ℝ → Torus2 → Y →L[ℝ] Y} (hJ : ∀ s ∈ Ioo a σ, ∀ y, J s y = ∑ i, (Λ i).comp (K i s y))
    {L : ι → Ω → Y}
    (hL : ∀ i, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) (K i) w.1 w.2 - L i ω) 2 P) ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0))
    {M : Ω → Y}
    (hM : Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) J w.1 w.2 - M ω) 2 P) ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0)) :
    M =ᵐ[P] fun ω => ∑ i, Λ i (L i ω) := by
  exact tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hM)
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (hW.tendsto_eLpNorm_noisePathIntegral_window_sum_clm ha haσ Λ hSmooth hJ hL))

/-- Internal (U-C2; L14008 with L13983–14029, the common event, jump mode, W5: every family of
versions). Let `Uᵢ`, `V` be `vol ⊗ P`-a.e.-strongly measurable maps that are, at every `x`, the
`L²(P)` window limits for `K_{i,x}` and `J_x`, with `J_x = Σᵢ Λᵢ ∘ K_{i,x}` on `(a, σ)`.
Then `V = Σᵢ Λᵢ Uᵢ` `vol ⊗ P`-a.e., and there is one full-measure event of `ω` on which
`V(x, ω) = Σᵢ Λᵢ Uᵢ(x, ω)` for a.e. `x`. Route: U-C1 at every `x` gives the sections; then
Tonelli on `{V ≠ Σᵢ Λᵢ Uᵢ}` for strongly measurable modifications, as in
`IsCylindricalWiener.ae_eq_of_tendsto_eLpNorm_windowField` (`Measure.ae_prod_iff_ae_ae`,
`Measure.ae_ae_of_ae_prod`); the `ω`-first form by `Measure.ae_ae_comm` (or `Measure.prod_swap`)
on the measurable set `{z | mk V z = Σᵢ Λᵢ (mk Uᵢ z)}`. -/
theorem IsCylindricalWiener.ae_eq_sum_clm_windowField
    (hW : IsCylindricalWiener 𝓕 P W) {a σ : ℝ} (ha : 0 ≤ a) (haσ : a < σ)
    {ι : Type*} [Fintype ι] (Λ : ι → Y →L[ℝ] Y) {K : ι → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
    (hSmooth : ∀ i x, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => K i x z.1 (torusProj z.2)) (Ioo a σ ×ˢ univ))
    {J : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
    (hJ : ∀ x, ∀ s ∈ Ioo a σ, ∀ y, J x s y = ∑ i, (Λ i).comp (K i x s y))
    {U : ι → Torus2 × Ω → Y} {V : Torus2 × Ω → Y}
    (hU : ∀ i, AEStronglyMeasurable (U i) ((volume : Measure Torus2).prod P))
    (hV : AEStronglyMeasurable V ((volume : Measure Torus2).prod P))
    (hUlim : ∀ i x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) (K i x) w.1 w.2 - U i (x, ω)) 2 P)
      ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0))
    (hVlim : ∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) (J x) w.1 w.2 - V (x, ω)) 2 P)
      ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0)) :
    V =ᵐ[(volume : Measure Torus2).prod P] (fun z => ∑ i, Λ i (U i z)) ∧
      ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure Torus2), V (x, ω) = ∑ i, Λ i (U i (x, ω)) := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let S (z : Torus2 × Ω) := ∑ i, Λ i (U i z)
  have hS : AEStronglyMeasurable S ((volume : Measure Torus2).prod P) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (Λ i).continuous.comp_aestronglyMeasurable (hU i)
  have hsection (x : Torus2) : (fun ω => V (x, ω)) =ᵐ[P] fun ω => S (x, ω) :=
    hW.ae_eq_sum_clm_of_tendsto_eLpNorm_window ha haσ Λ (fun i => hSmooth i x)
      (hJ x) (fun i => hUlim i x) (hVlim x)
  have hmk : hV.mk V =ᵐ[(volume : Measure Torus2).prod P] hS.mk S := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun hV.stronglyMeasurable_mk.measurable
        hS.stronglyMeasurable_mk.measurable)).2
    filter_upwards [Measure.ae_ae_of_ae_prod hV.ae_eq_mk,
      Measure.ae_ae_of_ae_prod hS.ae_eq_mk] with x hxV hxS
    filter_upwards [hxV, hxS, hsection x] with ω hωV hωS hω
    exact hωV.symm.trans (hω.trans hωS)
  have heq := hV.ae_eq_mk.trans (hmk.trans hS.ae_eq_mk.symm)
  have hswap := Measure.measurePreserving_swap (μ := P) (ν := (volume : Measure Torus2))
  exact ⟨heq, Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae heq)⟩

end LimitLevel

end YangMillsGlobal
