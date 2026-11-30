/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Section5.HasUniformZeroInitialTrace

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Stochastic.SharpDerivativeBandRows
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-! # Variation of constants with a rough background and uniform zero trace -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem exists_slices_with_time_derivative {a b : ℝ} (hab : a < b)
    {u : ℝ → Torus2 → E}
    (hu : ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Icc a b ×ˢ univ)) :
    ∃ U : ℝ → C(Torus2, E), Continuous U ∧
      (∀ r ∈ Icc a b, (U r : Torus2 → E) = u r) ∧
      ∀ r ∈ Ioo a b, ∃ A : C(Torus2, E), HasDerivAt U A r ∧
        ∀ x, A x = deriv (fun s => u s x) r := by
  let uSlab : C(Icc a b × Torus2, E) := ⟨_, continuous_torusLift_slab hu.continuousOn⟩
  let U := IccExtend hab.le uSlab.curry
  have hU : Continuous U := uSlab.curry.continuous.Icc_extend'
  have hUval (r : ℝ) (hr : r ∈ Icc a b) : (U r : Torus2 → E) = u r := by
    rw [show U r = IccExtend hab.le uSlab.curry r from rfl, IccExtend_of_mem _ _ hr]
    rfl
  let d (r : ℝ) (x : Torus2) := derivWithin (fun s => u s x) (Icc a b) r
  have hd : Continuous (fun z : Icc a b × Torus2 => d z.1 z.2) := by
    apply continuous_torusLift_slab (f := d)
    refine ((ContinuousLinearMap.apply ℝ E (1, 0)).continuous.comp_continuousOn
      (hu.continuousOn_fderivWithin ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ)
        (by simp))).congr ?_
    rintro ⟨s, y⟩ hs
    have hline : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
    have hMap : MapsTo (fun t : ℝ => (t, y)) (Icc a b)
        (Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))) := fun _ hz => ⟨hz, mem_univ _⟩
    exact ((hu.differentiableOn (by simp) _ hs).hasFDerivWithinAt.comp_hasDerivWithinAt
      s hline.hasDerivWithinAt hMap).derivWithin (uniqueDiffOn_Icc hab s hs.1)
  let dSlab : C(Icc a b × Torus2, E) := ⟨_, hd⟩
  let D := IccExtend hab.le dSlab.curry
  have hD : Continuous D := dSlab.curry.continuous.Icc_extend'
  have hDval (s : ℝ) (hs : s ∈ Ioo a b) (x : Torus2) :
      D s x = deriv (fun t => u t x) s := by
    rw [show D s = IccExtend hab.le dSlab.curry s from rfl,
      IccExtend_of_mem _ _ (Ioo_subset_Icc_self hs)]
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
  refine ⟨U, hU, hUval, fun r hr => ⟨D r, ?_, hDval r hr⟩⟩
  have hPrim := intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable a r)
    hD.aestronglyMeasurable.stronglyMeasurableAtFilter hD.continuousAt
  refine (hPrim.const_add (U a)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  ext x
  let ev : C(Torus2, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ x
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le
    (ev.continuous.comp hU).continuousOn (f' := fun s => ev (D s)) (fun s hs => by
      have hs' : s ∈ Ioo a b := ⟨hs.1, hs.2.trans ht.2⟩
      change HasDerivAt (fun q => U q x) (D s x) s
      rw [hDval s hs' x]
      obtain ⟨y, rfl⟩ := torusProj_surjective x
      have hMap : MapsTo (fun t : ℝ => (t, y)) (Icc a b)
          (Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))) := fun _ hz => ⟨hz, mem_univ _⟩
      have hd' := (hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        hMap).differentiableOn (by simp) s (Ioo_subset_Icc_self hs')
      exact ((hd'.differentiableAt (Icc_mem_nhds hs'.1 hs'.2)).hasDerivAt).congr_of_eventuallyEq
        (by filter_upwards [Icc_mem_nhds hs'.1 hs'.2] with q hq; exact congrFun (hUval q hq) _))
    ((ev.continuous.comp hD).intervalIntegrable a t)
  rw [ev.intervalIntegral_comp_comm (hD.intervalIntegrable a t)] at hFTC
  change ev (∫ s in a..t, D s) = U t x - U a x at hFTC
  change U t x = U a x + ev (∫ s in a..t, D s)
  rw [hFTC]
  abel

end Slices

private theorem curved_variation_on_window (S : YMHSetting n 𝔤 V)
    {T a b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {u F : ℝ → Torus2 → OneFormVal 𝔤}
    (hu : IsClassicalSolOn (fun s f y => covLapCurv S S.bracket (B s) f y + F s y)
      (Icc a b) u)
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ)) (x : Torus2) :
    u b x = (∫ y, q a y b x (u a y)) + ∫ s in a..b, ∫ y, q s y b x (F s y) := by
  obtain ⟨U, hU, hUval, hDer⟩ := exists_slices_with_time_derivative hab
    (hu.1.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp))
  let Fslab : C(Icc a b × Torus2, OneFormVal 𝔤) :=
    ⟨_, hF.comp_continuous (continuous_subtype_val.prodMap continuous_id)
      (fun z => ⟨z.1.property, mem_univ _⟩)⟩
  let G := IccExtend hab.le Fslab.curry
  have hG : Continuous G := Fslab.curry.continuous.Icc_extend'
  have hGval (s : ℝ) (hs : s ∈ Icc a b) (y : Torus2) : G s y = F s y := by
    rw [show G s = IccExtend hab.le Fslab.curry s from rfl, IccExtend_of_mem _ _ hs]
    rfl
  let d := a / 2
  have hd : 0 < d := half_pos ha
  have hda : d < a := half_lt_self ha
  have hB' : IsYMFlowOn S (Icc 0 (T - d)) (fun s => B (d + s)) :=
    (hB.comp_const_add d).mono (fun s hs => show d + s ∈ Ioc 0 T from
      ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hq' := IsCovHeatKernelCurv.comp_const_add S S.bracket hd.le hq
  have hlt : a - d < b - d := sub_lt_sub_right hab d
  have hSlab (s : ℝ) (hs : s ∈ Ioo (a - d) (b - d)) : d + s ∈ Ioo a b :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hRep := covariantCurvature_variationOfConstants S S.bracket S.inner_bracket_left
    (sub_pos.mpr hda) hlt (sub_le_sub_right hb d) hB' hq'
    (fun s => U (d + s)) (fun s => G (d + s))
    (hU.comp (continuous_const.add continuous_id)).continuousOn
    (hG.comp (continuous_const.add continuous_id)).continuousOn
    (fun s hs => by
      have hs' := Ioo_subset_Icc_self (hSlab s hs)
      rw [hUval _ hs']
      exact (contDiff_torusLift_slice hu.1 hs').of_le (by simp))
    (fun s hs => by
      have hs' := hSlab s hs
      obtain ⟨A, hA, hAval⟩ := hDer _ hs'
      refine ⟨A - G (d + s), ?_, fun y => ?_⟩
      · simpa only [Function.comp_def, one_smul, sub_add_cancel] using
          hA.scomp s ((hasDerivAt_id s).const_add d)
      · rw [ContinuousMap.sub_apply, hAval, (hu.2 _ (by rwa [interior_Icc]) y).deriv,
          hGval _ (Ioo_subset_Icc_self hs'), add_sub_cancel_right,
          hUval _ (Ioo_subset_Icc_self hs')]) x
  have ha' : d + (a - d) = a := by ring
  have hb' : d + (b - d) = b := by ring
  simp only [ha', hb'] at hRep
  rw [intervalIntegral.integral_comp_add_left
    (fun r => ∫ y, q r y b x (G r y)) d, ha', hb'] at hRep
  rw [hUval b ⟨hab.le, le_rfl⟩, hUval a ⟨le_rfl, hab.le⟩] at hRep
  rw [hRep]
  congr 1
  exact intervalIntegral.integral_congr_Ioo_of_le hab.le fun s hs =>
    integral_congr_ae (Eventually.of_forall fun y =>
      congrArg (q s y b x) (hGval s (Ioo_subset_Icc_self hs) y))

section KernelLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem kernel_row_norm_integral_le {K : Torus2 → E →L[ℝ] E}
    {u : Torus2 → E} {M D d : ℝ} (hM : 0 ≤ M) (hd : 0 < d) (x : Torus2)
    (hK : ∀ y, ‖K y‖ ≤ M * torusHeatKernel d (x - y)) (hu : ∀ y, ‖u y‖ ≤ D) :
    (∫ y, ‖K y (u y)‖) ≤ M * D := by
  have hFlat : Continuous (fun y : Torus2 => torusHeatKernel d (x - y)) :=
    (continuous_torusHeatKernel hd).comp (continuous_const.sub continuous_id)
  have hInt : Integrable (fun y : Torus2 => (M * D) * torusHeatKernel d (x - y)) :=
    (hFlat.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ ≤ ∫ y, (M * D) * torusHeatKernel d (x - y) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _) hInt
      refine Eventually.of_forall fun y => ((K y).le_opNorm _).trans ?_
      calc
        ‖K y‖ * ‖u y‖ ≤ (M * torusHeatKernel d (x - y)) * D :=
          mul_le_mul (hK y) (hu y) (norm_nonneg _)
            (mul_nonneg hM (torusHeatKernel_pos hd _).le)
        _ = _ := mul_right_comm _ _ _
    _ = _ := by
      let lag : ℝ≥0 := ⟨d, hd.le⟩
      have hMass : (∫ y, torusHeatKernel d (x - y)) = 1 := by
        have h := flatHeatEvolution_apply_pos_kernel_sub (t := lag) hd
          (ContinuousMap.const Torus2 (1 : ℝ)) x
        simpa only [flatHeatEvolution_const, ContinuousMap.const_apply, smul_eq_mul, mul_one,
          show (lag : ℝ) = d by rfl]
          using h.symm
      rw [integral_const_mul, hMass, mul_one]

private theorem kernel_duhamel_of_positive_windows
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T t : ℝ} (ht : t ∈ Ioc 0 T)
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hK : IsFundamentalSolOn L T K)
    {F u : ℝ → Torus2 → E} (hF : ContinuousOn (Function.uncurry F) (Ioc 0 T ×ˢ univ))
    (hTrace : HasUniformZeroInitialTrace T u) {M : ℝ} (hM : 0 ≤ M)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 T)
    (hgF : ∀ s ∈ Ioc 0 T, ∀ y, ‖F s y‖ ≤ g s) (x : Torus2)
    (hPoint : ∀ s ∈ Ioo 0 t, ∀ y, ‖K s y t x‖ ≤ M * torusHeatKernel (t - s) (x - y))
    (hWindow : ∀ a ∈ Ioo 0 t,
      u t x = (∫ y, K a y t x (u a y)) + ∫ s in a..t, ∫ y, K s y t x (F s y)) :
    IntegrableOn (fun z : ℝ × Torus2 => K z.1 z.2 t x (F z.1 z.2)) (Ioo 0 t ×ˢ univ) ∧
      u t x = ∫ z in Ioo 0 t ×ˢ (univ : Set Torus2), K z.1 z.2 t x (F z.1 z.2) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 t)
  let f (z : ℝ × Torus2) := K z.1 z.2 t x (F z.1 z.2)
  have hμ : (volume : Measure (ℝ × Torus2)).restrict (Ioo 0 t ×ˢ univ) = μ.prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  have hKc : ContinuousOn (fun z : ℝ × Torus2 => K z.1 z.2 t x) (Ioo 0 t ×ˢ univ) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    apply continuousOn_torus_slab_of_lift (f := fun z => K z.1 z.2 t (torusProj ξ))
    let P (z : ℝ × (Fin 2 → ℝ)) := (z.1, z.2, t, ξ)
    have hP : Continuous P :=
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
    exact hK.1.continuousOn.comp hP.continuousOn
      (fun _ hz => ⟨hz.1.1, hz.1.2, ht.2⟩)
  have hfc : ContinuousOn f (Ioo 0 t ×ˢ univ) :=
    hKc.clm_apply (hF.mono (prod_mono (Ioo_subset_Ioc_self.trans
      (Ioc_subset_Ioc_right ht.2)) Subset.rfl))
  have hfm : AEStronglyMeasurable f (μ.prod volume) :=
    hμ ▸ hfc.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have hg' : IntervalIntegrable g volume 0 t := hg.mono_set (by
    rw [uIcc_of_le ht.1.le, uIcc_of_le (ht.1.le.trans ht.2)]
    exact Icc_subset_Icc_right ht.2)
  have hDom : Integrable (fun s => M * g s) μ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp (hg'.const_mul M)
  have hInt : Integrable f (μ.prod volume) := by
    refine (integrable_prod_iff hfm).2 ⟨?_, ?_⟩
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
      exact (hfc.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨hs, mem_univ _⟩)).integrable_of_hasCompactSupport (.of_compactSpace _)
    · apply hDom.mono_nonneg hfm.norm.integral_prod_right'
        (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
        kernel_row_norm_integral_le hM (sub_pos.mpr hs.2) x (hPoint s hs)
          (hgF s ⟨hs.1, hs.2.le.trans ht.2⟩)
  refine ⟨by rw [IntegrableOn, hμ]; exact hInt, ?_⟩
  let row (s : ℝ) := ∫ y, f (s, y)
  have hRow : IntervalIntegrable row volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).2 hInt.integral_prod_left
  have hSmall : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 t :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨t, ht.1, Subset.rfl⟩
  have hCont : ContinuousOn (fun a => ∫ s in a..t, row s) (Icc 0 t) := by
    rw [← uIcc_of_le ht.1.le]
    apply intervalIntegral.continuousOn_primitive_interval_left
    rw [uIcc_of_le ht.1.le, IntegrableOn, ← restrict_Ioc_eq_restrict_Icc]
    exact hRow.1
  have hLim := (hCont 0 ⟨le_rfl, ht.1.le⟩).mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hSmall.mono fun _ hs =>
      Ioo_subset_Icc_self hs)))
  let U (s : ℝ) := ⨆ y : Torus2, ‖u s y‖ₑ
  have hTr : Tendsto U (𝓝[>] 0) (𝓝 0) := by
    have h := hTrace
    change Tendsto U (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) at h
    rwa [nhdsWithin_Ioc_eq_nhdsGT (ht.1.trans_le ht.2)] at h
  have hZero : Tendsto (fun a => ∫ y, K a y t x (u a y)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun a => M * (U a).toReal) ?_ ?_
    · have hFin := hTr.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))
      filter_upwards [hSmall, hFin] with a ha hFa
      refine (norm_integral_le_integral_norm _).trans
        (kernel_row_norm_integral_le hM (sub_pos.mpr ha.2) x (hPoint a ha) (fun y => ?_))
      simpa only [toReal_enorm] using ENNReal.toReal_mono hFa.ne (le_iSup (fun z => ‖u a z‖ₑ) y)
    · simpa only [Function.comp_def, ENNReal.toReal_zero, mul_zero] using
        ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hTr).const_mul M
  have hSum := hZero.add hLim
  rw [zero_add] at hSum
  have hEq : u t x = ∫ s in 0..t, row s :=
    tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hSum
      (hSmall.mono fun a ha => hWindow a ha)
  rw [hEq, intervalIntegral.integral_of_le ht.1.le, ← restrict_Ioo_eq_restrict_Ioc,
    ← integral_prod f hInt]
  exact congrArg (fun m : Measure (ℝ × Torus2) => ∫ z, f z ∂m) hμ.symm

end KernelLimit

/-- Internal. A scalar forced covariant evolution with uniform zero trace equals its Duhamel
integral for a positive-time background and integrably bounded forcing. -/
theorem scalar_duhamel_of_uniformZeroInitialTrace (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} (hp : IsCovHeatKernel act T B p)
    {F u : ℝ → Torus2 → V} (hF : ContinuousOn (Function.uncurry F) (Ioc 0 T ×ˢ univ))
    (hu : IsClassicalSolOn (fun s f y => covLap act (B s) f y + F s y) (Ioc 0 T) u)
    (hTrace : HasUniformZeroInitialTrace T u) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 T) (hgF : ∀ s ∈ Ioc 0 T, ∀ y, ‖F s y‖ ≤ g s)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    IntegrableOn (fun z : ℝ × Torus2 => p z.1 z.2 t x (F z.1 z.2)) (Ioo 0 t ×ˢ univ) ∧
      u t x = ∫ z in Ioo 0 t ×ˢ (univ : Set Torus2), p z.1 z.2 t x (F z.1 z.2) := by
  refine kernel_duhamel_of_positive_windows ht (show IsFundamentalSolOn _ _ _ from hp)
    hF hTrace zero_le_one hg hgF x ?_ ?_
  · intro s hs y
    rw [one_mul]
    exact norm_isCovHeatKernel_le_torusHeatKernel_of_skew act hSkew hp hs.1 hs.2 ht.2
      (fun r hr => (contDiff_torusLift_slice hB.1
        ⟨hs.1.trans hr.1, hr.2.le.trans ht.2⟩).of_le (by simp)) y x
  · intro a ha
    have hSub : Icc a t ⊆ Ioc 0 T := fun _ hs => ⟨ha.1.trans_le hs.1, hs.2.trans ht.2⟩
    exact eq_integral_isCovHeatKernel_add_duhamel_of_isClassicalSolOn_act S act hSkew hB hp
      ha.1 ha.2 ht.2 (hF.mono (prod_mono hSub Subset.rfl))
      ⟨hu.1.mono (prod_mono hSub Subset.rfl), fun s hs => hu.2 s (interior_mono hSub hs)⟩ x

/-- Internal. A curvature-coupled forced evolution with uniform zero trace equals its Duhamel
integral along an initial-class Yang–Mills flow. -/
theorem curved_duhamel_of_uniformZeroInitialTrace (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {F u : ℝ → Torus2 → OneFormVal 𝔤}
    (hF : ContinuousOn (Function.uncurry F) (Ioc 0 T ×ˢ univ))
    (hu : IsClassicalSolOn (fun s f y => covLapCurv S S.bracket (B s) f y + F s y)
      (Ioc 0 T) u)
    (hTrace : HasUniformZeroInitialTrace T u) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 T) (hgF : ∀ s ∈ Ioc 0 T, ∀ y, ‖F s y‖ ≤ g s)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    IntegrableOn (fun z : ℝ × Torus2 => q z.1 z.2 t x (F z.1 z.2)) (Ioo 0 t ×ˢ univ) ∧
      u t x = ∫ z in Ioo 0 t ×ˢ (univ : Set Torus2), q z.1 z.2 t x (F z.1 z.2) := by
  let m := ∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  let M := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ * m)
  have hFlow := hB.1.2.1
  obtain ⟨_, _, _, _, _, _, hLoss⟩ := hB.curvatureLoss_le_fullInterval hκ
  refine kernel_duhamel_of_positive_windows ht (show IsFundamentalSolOn _ _ _ from hq)
    hF hTrace (show 0 ≤ M from Real.exp_nonneg _) hg hgF x ?_ ?_
  · intro s hs y
    refine (norm_isCovHeatKernelCurv_le_torusHeatKernel S S.bracket S.inner_bracket_left
      (hFlow.1.of_le (by simp)) hq hs.1 hs.2 ht.2 y x).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hLoss hs.1 hs.2 ht.2).2.2.1)
      (torusHeatKernel_pos (sub_pos.mpr hs.2) _).le
  · intro a ha
    have hSub : Icc a t ⊆ Ioc 0 T := fun _ hs => ⟨ha.1.trans_le hs.1, hs.2.trans ht.2⟩
    exact curved_variation_on_window S hFlow hq ha.1 ha.2 ht.2
      ⟨hu.1.mono (prod_mono hSub Subset.rfl), fun s hs => hu.2 s (interior_mono hSub hs)⟩
      (hF.mono (prod_mono hSub Subset.rfl)) x

end YangMillsGlobal.Proofs
