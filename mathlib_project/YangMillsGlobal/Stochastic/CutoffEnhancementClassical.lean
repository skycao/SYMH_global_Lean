/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs
public import YangMillsGlobal.Stochastic.CutoffEnhancementRealizations

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.LocalTheory.CutoffAnsatzQuadratic
import YangMillsGlobal.Stochastic.CutoffLinearEquations
import YangMillsGlobal.Stochastic.CutoffPathwiseRegularityFour
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.CylindricalKernelCutoffScale
import YangMillsGlobal.Stochastic.CylindricalKernelTerminalRegulator
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap

/-! Classical cutoff equations and positive-time smoothness of the quadratic blocks. -/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology TensorProduct

namespace YangMillsGlobal.Proofs.CutoffEnhancement

private abbrev Cover := Fin 2 → ℝ
private abbrev Terminal := ℝ × Cover
private abbrev Source := ℝ × Torus2
private abbrev slab (T : ℝ) := Ioc (0 : ℝ) T ×ˢ (univ : Set Cover)
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

section Integral

variable {X Z F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint continuity on the compact source gives a uniform derivative remainder. -/
private theorem hasFDerivWithinAt_compact_integral {Q : Set X} (hQ : Convex ℝ Q)
    {f : X × Z → F} {g : X × Z → X →L[ℝ] F}
    (hf : ContinuousOn f (Q ×ˢ univ)) (hg : ContinuousOn g (Q ×ˢ univ))
    (hd : ∀ x ∈ Q, ∀ y, HasFDerivWithinAt (fun v => f (v, y)) (g (x, y)) Q x)
    {x : X} (hx : x ∈ Q) :
    HasFDerivWithinAt (fun v => ∫ y, f (v, y) ∂μ) (∫ y, g (x, y) ∂μ) Q x := by
  have hfi (z : X) (hz : z ∈ Q) : Integrable (fun y => f (z, y)) μ := by
    have hc : Continuous (fun y => f (z, y)) :=
      hf.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨hz, mem_univ y⟩)
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hgi : Integrable (fun y => g (x, y)) μ := by
    have hc : Continuous (fun y => g (x, y)) :=
      hg.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨hx, mem_univ y⟩)
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [hasFDerivWithinAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun e he => ?_
  let η := e / (μ.real univ + 1)
  have hm : 0 ≤ μ.real (univ : Set Z) := measureReal_nonneg
  have hη : 0 < η := div_pos he (by linarith)
  obtain ⟨U, hU, hUV⟩ := isCompact_univ.mem_uniformity_of_prod (f := fun v y => g (v, y)) hg hx
    (Metric.dist_mem_uniformity hη)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
  filter_upwards [inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr))] with z hz
  let L := Q ∩ Metric.ball x r
  have hxL : x ∈ L := ⟨hx, Metric.mem_ball_self hr⟩
  have hzL : z ∈ L := hz
  have hbound (y : Z) : ‖f (z, y) - f (x, y) - g (x, y) (z - x)‖ ≤ η * ‖z - x‖ := by
    have h := (hQ.inter (convex_ball x r)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun v => f (v, y) - g (x, y) (v - x))
      (s := L) (fun v hv => ((hd v hv.1 y).sub
        (((g (x, y)).hasFDerivAt.comp v ((hasFDerivAt_id v).sub_const x)).hasFDerivWithinAt)).mono
          inter_subset_left)
      (fun v hv => by
        have h : dist (g (v, y)) (g (x, y)) < η := hUV v (hball ⟨hv.2, hv.1⟩) y (mem_univ y)
        simpa only [dist_eq_norm, ContinuousLinearMap.comp_id] using h.le) hxL hzL
    simpa [sub_right_comm] using h
  have hsub : Integrable (fun y => f (z, y) - f (x, y)) μ := (hfi z hz.1).sub (hfi x hx)
  rw [← integral_sub (hfi z hz.1) (hfi x hx), ContinuousLinearMap.integral_apply hgi,
    ← integral_sub hsub (hgi.apply_continuousLinearMap (z - x))]
  apply (norm_integral_le_of_norm_le_const (ae_of_all μ hbound)).trans
  have hημ : η * μ.real (univ : Set Z) ≤ e := by
    dsimp [η]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < μ.real (univ : Set Z) + 1)]
    nlinarith
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hημ (norm_nonneg _)

end Integral

universe u

/-- Every terminal derivative can be integrated over the same compact source slab. -/
private theorem contDiffOn_fixed_source_integral {a T : ℝ} (ha : 0 < a) (k : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {f : Terminal → Source → F},
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Terminal × Terminal =>
        f p.1 (p.2.1, torusProj p.2.2)) (slab T ×ˢ slab T) →
      ContDiffOn ℝ (k : WithTop ℕ∞) (fun z => ∫ y in Icc a T ×ˢ univ, f z y) (slab T) := by
  classical
  let B : Set Source := Icc a T ×ˢ univ
  have hB : IsCompact B := isCompact_Icc.prod isCompact_univ
  have hBm : MeasurableSet B := hB.measurableSet
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let μ : Measure B := (volume : Measure Source).comap Subtype.val
  let : IsFiniteMeasure μ := ⟨by
    change Measure.comap Subtype.val (volume : Measure Source) (univ : Set B) < ⊤
    rw [Measure.comap_apply _ Subtype.val_injective
      (MeasurableEmbedding.subtype_coe hBm).measurableSet_image' _ MeasurableSet.univ]
    simpa using hB.measure_lt_top (μ := (volume : Measure Source))⟩
  let π : Terminal × Terminal → Terminal × Source := Prod.map id (Prod.map id torusProj)
  have hπ : IsOpenQuotientMap π :=
    IsOpenQuotientMap.id.prodMap (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap)
  let Q := slab T
  have hQ : Convex ℝ Q := (convex_Ioc _ _).prod convex_univ
  have hU : UniqueDiffOn ℝ Q := (uniqueDiffOn_Ioc _ _).prod uniqueDiffOn_univ
  have hCont {F : Type u} [TopologicalSpace F] {f : Terminal → Source → F}
      (hf : ContinuousOn (fun p : Terminal × Terminal => f p.1 (p.2.1, torusProj p.2.2))
        (Q ×ˢ Q)) :
      ContinuousOn (fun p : Terminal × B => f p.1 p.2) (Q ×ˢ univ) := by
    have hf' : ContinuousOn (Function.uncurry f) (Q ×ˢ (Ioc 0 T ×ˢ univ)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hπ.restrictPreimage _).continuous_comp_iff.mp
        (continuousOn_iff_continuous_domRestrict.mp hf)
    exact hf'.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1, ⟨ha.trans_le p.2.2.1.1, p.2.2.1.2⟩, mem_univ _⟩)
  have hInt {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (f : Terminal → Source → F) (z : Terminal) :
      (∫ y : B, f z y ∂μ) = ∫ y in B, f z y := integral_subtype_comap hBm _
  induction k with
  | zero =>
    intro F _ _ _ f hf
    rw [Nat.cast_zero, contDiffOn_zero]
    have hf' := hCont (f := f) hf.continuousOn
    have h := continuousOn_integral_bilinear_of_locally_integrable_of_compact_support
      (f := fun z (y : B) => f z y)
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) isCompact_univ hf'
      (fun _ y _ hy => (hy (mem_univ y)).elim)
      ((integrable_const (μ := μ) (1 : ℝ)).integrableOn (s := univ))
    simp only [ContinuousLinearMap.lsmul_apply, one_smul] at h
    exact h.congr fun z _ => (hInt f z).symm
  | succ k ih =>
    intro F _ _ _ f hf
    let g (z : Terminal) (y : Source) := fderivWithin ℝ (fun v => f v y) Q z
    let L := ContinuousLinearMap.inl ℝ Terminal Terminal
    have hd (z : Terminal) (hz : z ∈ Q) (y : Source) (hy : y.1 ∈ Ioc 0 T) :
        HasFDerivWithinAt (fun v => f v y) (g z y) Q z := by
      obtain ⟨η, hη⟩ := torusProj_surjective y.2
      have hxy : (z, y.1, η) ∈ Q ×ˢ Q := ⟨hz, hy, mem_univ _⟩
      have hs := hf.differentiableOn (by simp) _ hxy
      have hmap : MapsTo (fun v : Terminal => (v, y.1, η)) Q (Q ×ˢ Q) :=
        fun _ hv => ⟨hv, hxy.2⟩
      have hin : HasFDerivWithinAt (fun v : Terminal => (v, y.1, η)) L Q z :=
        ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (y.1, η) z)).hasFDerivWithinAt
      have h := (hs.hasFDerivWithinAt.comp z hin hmap).differentiableWithinAt
      have h' : DifferentiableWithinAt ℝ (fun v => f v y) Q z := by
        change DifferentiableWithinAt ℝ (fun v => f v (y.1, torusProj η)) Q z at h
        rwa [hη] at h
      exact h'.hasFDerivWithinAt
    have hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Terminal × Terminal =>
        g p.1 (p.2.1, torusProj p.2.2)) (Q ×ˢ Q) := by
      let M := (ContinuousLinearMap.compL ℝ Terminal (Terminal × Terminal) F).flip L
      refine (M.contDiff.comp_contDiffOn
        (hf.fderivWithin (hU.prod hU) (by simp))).congr ?_
      intro p hp
      have hin : HasFDerivWithinAt (fun v : Terminal => (v, p.2)) L Q p.1 :=
        ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)).hasFDerivWithinAt
      have hm : MapsTo (fun v : Terminal => (v, p.2)) Q (Q ×ˢ Q) :=
        fun _ hv => ⟨hv, hp.2⟩
      have h := (hf.differentiableOn (by simp) p hp).hasFDerivWithinAt.comp p.1 hin hm
      exact h.fderivWithin (hU p.1 hp.1)
    have hDer (z : Terminal) (hz : z ∈ Q) : HasFDerivWithinAt
        (fun z => ∫ y in B, f z y) (∫ y in B, g z y) Q z := by
      rw [← hInt g z]
      exact (hasFDerivWithinAt_compact_integral (μ := μ) hQ (hCont hf.continuousOn)
        (hCont hg.continuousOn) (fun z hz y => hd z hz y
          ⟨ha.trans_le y.2.1.1, y.2.1.2⟩) (hx := hz)).congr (fun z _ => (hInt f z).symm)
          (hInt f z).symm
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hU]
    exact ⟨fun z hz => (hDer z hz).differentiableWithinAt, by simp,
      (ih hg).congr fun z hz => (hDer z hz).fderivWithin (hU z hz)⟩

/-- The lag cutoff extends the integrand smoothly by zero across the moving diagonal. -/
private theorem liftSmooth_dyadicDuhamel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : ℝ → (Torus2 → E) → Torus2 → E} {K : Kernel E} {T : ℝ}
    (hK : IsFundamentalSolOn A T K) {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {N a : ℝ} (hN : 0 < N) (ha : 0 < a) {F : ℝ → Torus2 → E}
    (hF : LiftSmooth T F) (hF₀ : ∀ s ≤ a, ∀ y, F s y = 0) :
    LiftSmooth T (dyadicDuhamel K χ N F) := by
  let w := dyadicCutoffN χ N
  let δ := (1 / 32 : ℝ) / N ^ 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := hχ.1.comp (contDiff_const.mul contDiff_id)
  have hw₀ (u : ℝ) (hu : u ∈ Icc 0 δ) : w u = 0 := by
    by_contra hne
    have hl : (1 / 16 : ℝ) ≤ N ^ 2 * u := (hχ.2.2.1 hne).1
    have hh := (le_div_iff₀ (pow_pos hN 2)).mp hu.2
    rw [mul_comm] at hh
    linarith
  let G (z : Terminal) (y : Source) :=
    zeroExtendedLagKernel K w z.1 (torusProj z.2) y.1 y.2 (F y.1 y.2)
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Terminal × Terminal =>
      G p.1 (p.2.1, torusProj p.2.2)) (slab T ×ˢ slab T) := by
    have hmap : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : Terminal × Terminal => ((p.2.1, p.1), p.2.2)) := by fun_prop
    have hm : MapsTo (fun p : Terminal × Terminal => ((p.2.1, p.1), p.2.2))
        (slab T ×ˢ slab T) ((Ioi 0 ×ˢ (Iic T ×ˢ (univ : Set Cover))) ×ˢ univ) :=
      fun _ hp => ⟨⟨hp.2.1.1, hp.1.1.2, hp.1.2⟩, mem_univ _⟩
    exact ((contDiffOn_zeroExtendedLagKernel hK hw hδ hw₀).comp hmap.contDiffOn hm).clm_apply
        (hF.comp contDiff_snd.contDiffOn fun _ hp => hp.2)
  let B : Set Source := Icc a T ×ˢ univ
  refine (contDiffOn_infty.mpr fun k => contDiffOn_fixed_source_integral ha k hG).congr ?_
  intro z hz
  let D : Set Source := Ioo 0 z.1 ×ˢ univ
  have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  have hB : MeasurableSet B := measurableSet_Icc.prod MeasurableSet.univ
  change (∫ y in D, dyadicKernel K χ N z.1 (torusProj z.2) y.1 y.2 (F y.1 y.2)) =
    ∫ y in B, G z y
  calc
    _ = ∫ y in D, G z y := setIntegral_congr_fun hD fun y hy => by
      simp [G, zeroExtendedLagKernel, hy.1.2, w, dyadicKernel]
    _ = ∫ y in D ∩ B, G z y := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD inter_subset_left
      intro y hy
      have hya : y.1 ≤ a := le_of_not_ge fun h =>
        hy.2 ⟨hy.1, ⟨⟨h, hy.1.1.2.le.trans hz.1.2⟩, mem_univ _⟩⟩
      simp [G, hF₀ _ hya]
    _ = _ := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hB inter_subset_right
      intro y hy
      have hyz : ¬ y.1 < z.1 := fun h =>
        hy.2 ⟨⟨⟨ha.trans_le hy.1.1.1, h⟩, mem_univ _⟩, hy.1⟩
      simp [G, zeroExtendedLagKernel, hyz]

section Responses

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}

omit [FiniteDimensional ℝ E] in
private theorem gapBound_of_heatEnvelope {T : ℝ} (hT : T ≤ 1) {K : Kernel E} {G : ℝ}
    (hG : 0 ≤ G)
    (hK : ∀ {s t : ℝ}, 0 < s → s < t → t ≤ T → ∀ y x,
      ‖K s y t x‖ ≤ G * torusHeatKernel (t - s) (x - y)) :
    ∀ b ∈ Ioc (0 : ℝ) T, ∀ δ > 0, ∃ M : ℝ, ∀ {s t : ℝ},
      0 < s → t ∈ Icc b T → δ ≤ t - s → ∀ x y, ‖K s y t x‖ ≤ M := by
  obtain ⟨C, hC₀, hC⟩ := exists_torusHeatKernel_le_div_of_le_one
  intro b _ δ hδ
  refine ⟨G * (C / δ), fun hs ht hgap x y => ?_⟩
  have hlag := hδ.trans_le hgap
  exact (hK hs (sub_pos.mp hlag) ht.2 y x).trans
    (mul_le_mul_of_nonneg_left
      ((hC hlag ((sub_le_self _ hs.le).trans (ht.2.trans hT)) (x - y)).trans
        (div_le_div_of_nonneg_left (zero_le_one.trans hC₀) hδ hgap)) hG)

private theorem ae_smoothResponse [IsProbabilityMeasure P]
    (hW : IsCylindricalWiener 𝓕 P W) {T : ℝ} (hT : 0 < T)
    {A : ℝ → (Torus2 → E) → Torus2 → E} {K : Kernel E} (hK : IsFundamentalSolOn A T K)
    (hComp : ∀ {s r t : ℝ}, 0 < s → s < r → r < t → t ≤ T → ∀ y x,
      K s y t x = ∫ z, (K r z t x).comp (K s y r z))
    (hBound : ∀ b ∈ Ioc (0 : ℝ) T, ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b T → δ ≤ t - s → ∀ x y, ‖K s y t x‖ ≤ M)
    {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0) :
    ∀ᵐ ω ∂P, SmoothResponse T K a (W ω) := by
  filter_upwards [ae_exists_smooth_limit_weightedNoisePathIntegral
    hW hT hK hComp hBound a ha hδ ha₀] with ω hω
  obtain ⟨U, hU, hLim⟩ := hω
  have he : EqOn (fun z : Terminal => pathwiseResponse (W ω)
      (fun s y => a (z.1 - s) • K s y z.1 (torusProj z.2)) z.1) U (slab T) := by
    intro z hz
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Terminal) E (fun _ => 0)
    have h := L.continuous.continuousAt.tendsto.comp
      ((hLim z.1 hz.1 0).tendsto_at (x := z) ⟨⟨le_rfl, hz.1.2⟩, hz.2⟩)
    simp only [Function.comp_def, L, ContinuousMultilinearMap.apply_apply,
      iteratedFDerivWithin_zero_apply] at h
    exact (ite_eq_left hz.1.1).trans h.limUnder_eq
  refine ⟨hU.congr he, fun b hb k => (hLim b hb k).congr_right ?_⟩
  intro z hz
  exact (iteratedFDerivWithin_congr he ⟨⟨hb.1.trans_le hz.1.1, hz.1.2⟩, hz.2⟩ k).symm

private theorem ae_smoothRhoResponses [IsProbabilityMeasure P]
    (hW : IsCylindricalWiener 𝓕 P W) {T : ℝ} (hT : 0 < T)
    {A : ℝ → (Torus2 → E) → Torus2 → E} {K : Kernel E} (hK : IsFundamentalSolOn A T K)
    (hComp : ∀ {s r t : ℝ}, 0 < s → s < r → r < t → t ≤ T → ∀ y x,
      K s y t x = ∫ z, (K r z t x).comp (K s y r z))
    (hBound : ∀ b ∈ Ioc (0 : ℝ) T, ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b T → δ ≤ t - s → ∀ x y, ‖K s y t x‖ ≤ M)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, SmoothResponse T K (rhoEps ρ ε) (W ω) ∧
      SmoothResponse T K (deriv (rhoEps ρ ε)) (W ω) := by
  have ha : ContDiff ℝ (⊤ : ℕ∞) (rhoEps ρ ε) :=
    hρ.1.comp (contDiff_const.mul contDiff_id)
  have ha' : ContDiff ℝ (⊤ : ℕ∞) (deriv (rhoEps ρ ε)) :=
    (ha.of_le (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).deriv'
  have hδ : 0 < ε ^ 2 := sq_pos_of_pos hε
  exact (ae_smoothResponse hW hT hK hComp hBound ha hδ
    (fun _ => rhoEps_eq_zero_of_mem_Icc_lag hρ hε)).and
    (ae_smoothResponse hW hT hK hComp hBound ha' hδ
      (fun _ => deriv_rhoEps_eq_zero_of_mem_Icc hρ hε))

omit [MeasurableSpace Ω] in
private theorem liftSmooth_noiseApprox {T ε : ℝ} {K : Kernel E} {ρ : ℝ → ℝ}
    {w : ℝ → TestDual E} {ξ : ℝ → Torus2 → E}
    (hξ : IsNoiseApprox ρ ε T K w ξ) (hs : SmoothResponse T K (deriv (rhoEps ρ ε)) w) :
    LiftSmooth T ξ := by
  apply hs.1.congr
  intro z hz
  have h := (hξ z.1 hz.1 (torusProj z.2)).limUnder_eq
  exact h.symm.trans (ite_eq_left hz.1.1).symm

end Responses

variable {n : ℕ} {𝔤 V Ω : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace Ω]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Conn" => OneFormVal 𝔤
local notation "Y" => NoiseSpace 𝔤 V

private theorem cutoffLinearSum_eq_zero_early (I : Inputs S χ Ω) (hρ : I.ρ ∈ mollifierClass)
    (ω : Ω) (m : ℕ) {t : ℝ} (ht : t ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2) : I.L ω m t = 0 := by
  funext x
  unfold Inputs.L cutoffLinearSum linSum
  exact Finset.sum_eq_zero fun j _ => by
    simp only [cutoffLinearConn, cutoffLinearHiggs,
      cutoffLinearBlock_eq_zero_of_early _ _ hρ m j ht x, map_zero, add_zero]

private theorem liftSmooth_quadraticBlocks (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass)
    (hρ : I.ρ ∈ mollifierClass) (ϰ : ℝ) (ω : Ω) (m j : ℕ)
    (hB : LiftSmooth I.T I.B) (hL : LiftSmooth I.T (I.L ω m))
    (hq : IsCovHeatKernelCurv S S.bracket I.T I.B I.q)
    (hp : IsCovHeatKernel (higgsAct S) I.T I.B I.p) :
    LiftSmooth I.T ((I.D ϰ ω m).ansatz.quadraticConn j) ∧
    LiftSmooth I.T ((I.D ϰ ω m).ansatz.quadraticHiggsCurrent j) ∧
    LiftSmooth I.T ((I.D ϰ ω m).ansatz.quadraticMixed j) := by
  let L := I.L ω m
  let d (i : Fin 2) (s : ℝ) := covD (yAct S) (I.B s) i (L s)
  let Q := slab I.T
  let P := (WithLp.prodContinuousLinearEquiv 2 ℝ Conn V).toContinuousLinearMap
  let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)
  let act : 𝔤 →L[ℝ] Y →L[ℝ] Y := (yAct S).toContinuousBilinearMap
  have hd (i : Fin 2) : LiftSmooth I.T (d i) := by
    have hBi := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn hB
    have hpart := contDiffOn_torusPartial_Ioc (f := L) (m := (⊤ : ℕ∞))
      (hL.of_le (by simp)) i
    have hact := (act.contDiff.comp_contDiffOn hBi).clm_apply hL
    exact hpart.add hact
  have hconn {f : ℝ → Torus2 → Y} (hf : LiftSmooth I.T f) (i : Fin 2) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Terminal => (f z.1 (torusProj z.2)).fst i) Q :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn
      (((ContinuousLinearMap.fst ℝ Conn V).comp P).contDiff.comp_contDiffOn hf)
  have hhiggs {f : ℝ → Torus2 → Y} (hf : LiftSmooth I.T f) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Terminal => (f z.1 (torusProj z.2)).snd) Q :=
    ((ContinuousLinearMap.snd ℝ Conn V).comp P).contDiff.comp_contDiffOn hf
  have hL₀ (s : ℝ) (hs : s ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2) (y : Torus2) :
      cutoffLinearSum I.T χ I.ρ I.q I.p (I.W ω) m s y = 0 :=
    congrFun (cutoffLinearSum_eq_zero_early I hρ ω m hs) y
  have hN : 0 < (2 : ℝ) ^ j := by positivity
  have ha : 0 < (((2 : ℝ) ^ m)⁻¹) ^ 2 := by positivity
  change LiftSmooth I.T (cutoffQuadraticConn S I.B I.T χ I.ρ I.q I.p (I.W ω) m j) ∧
    LiftSmooth I.T (cutoffQuadraticHiggsCurrent S I.B I.T χ I.ρ I.q I.p (I.W ω) m j) ∧
    LiftSmooth I.T (cutoffQuadraticMixed S I.B I.T χ I.ρ I.q I.p (I.W ω) m j)
  unfold cutoffQuadraticConn cutoffQuadraticHiggsCurrent cutoffQuadraticMixed
  refine ⟨liftSmooth_dyadicDuhamel hq hχ hN ha ?_ ?_,
    liftSmooth_dyadicDuhamel hq hχ hN ha ?_ ?_, liftSmooth_dyadicDuhamel hp hχ hN ha ?_ ?_⟩
  · apply C.symm.contDiff.comp_contDiffOn
    apply contDiffOn_pi.mpr
    intro a
    apply ContDiffOn.sum
    intro i _
    have hbr (k l : Fin 2) :=
      (S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn (hconn hL i)).clm_apply
        (hconn (hd k) l)
    exact ((hbr i a).const_smul (2 : ℝ)).sub (hbr a i)
  · intro s hs y
    simp [hL₀ s hs y, Pi.zero_def]
  · apply C.symm.contDiff.comp_contDiffOn
    apply contDiffOn_pi.mpr
    intro a
    let J := (TensorProduct.curry (bil S)).toContinuousBilinearMap
    exact (J.contDiff.comp_contDiffOn (hhiggs hL)).clm_apply (hhiggs (hd a))
  · intro s hs y
    simp [hL₀ s hs y, Pi.zero_def]
  · apply ContDiffOn.const_smul
    apply ContDiffOn.sum
    intro i _
    exact (S.ρStar.toContinuousLinearMap.contDiff.comp_contDiffOn (hconn hL i)).clm_apply
      (hhiggs (hd i))
  · intro s hs y
    simp [hL₀ s hs y]

theorem ae_cutoffLinearEquationsAndQuadraticIdentity (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (_hχ : χ ∈ dyadicCutoffClass) (_hT₀ : T₀ ≤ 1 / 128)
    (_hκ : 0 < kappaOf ϰ) (_hκ₁ : kappaOf ϰ < 1)
    (_hI : I.Admissible C₀ ϰ T₀) :
    ∀ᵐ ω ∂I.P, I.LinearFacts ϰ ω := by
  obtain ⟨_, _, hLinear⟩ := ae_cutoffLinearRealizations I _hχ _hT₀ _hκ _hκ₁ _hI
  obtain ⟨hProb, hW, ⟨hT, hTT₀⟩, hρ, hB, _, hq, hp', hp⟩ := _hI
  let : IsProbabilityMeasure I.P := hProb
  have hShort := hTT₀.trans _hT₀
  have hT₁ : I.T ≤ 1 := hShort.trans (by norm_num)
  change IsInitialClassFlow S (kappaOf ϰ) I.T I.A₀ I.B at hB
  have hflow := hB.1.2.1
  have hCQ {s r t : ℝ} (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ I.T)
      (y x : Torus2) : I.q s y t x = ∫ z, (I.q r z t x).comp (I.q s y r z) :=
    isCovHeatKernelCurv_bracket_comp S hflow hq hs hsr hrt ht y x
  have hCP {s r t : ℝ} (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ I.T)
      (y x : Torus2) : I.p s y t x = ∫ z, (I.p r z t x).comp (I.p s y r z) :=
    isCovHeatKernel_comp (higgsAct S) S.inner_rhoStar_left hp hs hsr hrt ht
      (hflow.1.mono (fun _ hz => ⟨⟨(hs.trans hsr).trans_le hz.1.1, hz.1.2⟩, hz.2⟩)) y x
  obtain ⟨G, hG⟩ := hB.exists_norm_isCovHeatKernelCurv_le_uniform _hκ₁ hq
  have hBQ := gapBound_of_heatEnvelope hT₁ G.coe_nonneg
    (fun {s t} hs hst ht y x => hG s t hs hst ht y x)
  have hBP := gapBound_of_heatEnvelope (K := I.p) hT₁ (G := 1) zero_le_one
    (fun {s t} hs hst ht y x => by
      simpa only [one_mul] using
        norm_isCovHeatKernel_le_torusHeatKernel_of_skew (higgsAct S) S.inner_rhoStar_left hp
          hs hst ht (fun r hr => contDiff_torusLift_slice (f := I.B) (hflow.1.of_le (by simp))
            ⟨hs.trans hr.1, hr.2.le.trans ht⟩) y x)
  have hClassical := ae_cutoffLinearSum_classical_internal S hW _hκ _hκ₁ hB hq hp
    _hχ hρ hT hShort
  have hQ (m : ℕ) := ae_smoothRhoResponses hW.noiseConn hT hq hCQ hBQ hρ
    (show 0 < ((2 : ℝ) ^ m)⁻¹ by positivity)
  have hP (m : ℕ) := ae_smoothRhoResponses hW.noiseHiggs hT hp hCP hBP hρ
    (show 0 < ((2 : ℝ) ^ m)⁻¹ by positivity)
  filter_upwards [hClassical, hLinear, ae_all_iff.2 hQ, ae_all_iff.2 hP] with ω hC hLinear hQ hP
  intro m
  obtain ⟨ξ, ζ, hξ, hζ, hConn, hHiggs, _, hJet⟩ := hC m
  let ε := ((2 : ℝ) ^ m)⁻¹
  have ha : 0 < ε ^ 2 := by dsimp [ε]; positivity
  have hBclosed : ContinuousOn (Function.uncurry I.B) (Icc (ε ^ 2) I.T ×ˢ univ) :=
    continuousOn_torus_slab_of_lift (hflow.1.continuousOn.mono
      (fun _ hz => ⟨⟨ha.trans_le hz.1.1, hz.1.2⟩, hz.2⟩))
  have hL : LiftSmooth I.T (I.L ω m) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ Conn V).symm.contDiff.comp_contDiffOn
      (hConn.1.prodMk hHiggs.1)
  refine ⟨ξ, ζ, hξ, hζ, liftSmooth_noiseApprox hξ (hQ m).2,
    liftSmooth_noiseApprox hζ (hP m).2, (hQ m).1, (hP m).1, (hQ m).2, (hP m).2, hConn, hHiggs,
    fun j =>
      ⟨(hLinear m j).1, liftSmooth_quadraticBlocks I _hχ hρ ϰ ω m j hflow.1 hL hq hp⟩,
    fun t ht => cutoffLinearSum_eq_zero_early I hρ ω m ht.2, ?_⟩
  have hId := cutoffEnhancedAnsatz_quadratic_identity S I.B (ϰ := ϰ) I.q I.p' I.p (I.W ω) m
    hT hShort _hχ hρ hq hp' hp hBclosed hJet
  intro j hj t ht x
  have hEq : linSum I.T (m + 1) (I.D ϰ ω m).ansatz.linear = I.L ω m := by
    funext s y
    unfold linSum Inputs.L cutoffLinearSum
    exact Finset.sum_congr rfl fun k _ => cutoffLinear_eq_raw I _hχ hρ ϰ ω m k s y
  rw [← hEq]
  exact hId j hj t ht x

end YangMillsGlobal.Proofs.CutoffEnhancement

end
