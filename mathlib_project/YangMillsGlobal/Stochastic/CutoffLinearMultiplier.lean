/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs
public import YangMillsGlobal.Stochastic.CutoffEnhancementRealizations
public import YangMillsGlobal.Stochastic.CutoffLinearJetMoments
import YangMillsGlobal.Stochastic.WickTimeHolder
import YangMillsGlobal.Stochastic.WickBandSum
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.Stochastic.CylindricalNoiseSpaceTimeIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Deterministic multipliers of the cutoff linear response -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

private theorem integral_norm_restrict_le
    {E : Type*} [NormedAddCommGroup E] {μ ν : Measure ℝ} {f : ℝ → E}
    {q B d : ℝ} (hq : 1 ≤ q) (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hν : ν ≤ μ) (hv : ν univ ≤ ENNReal.ofReal d)
    (hf : AEStronglyMeasurable f μ) (hn : eLpNorm f (ENNReal.ofReal q) μ ≤ ENNReal.ofReal B) :
    (∫ t, ‖f t‖ ∂ν) ≤ B * d ^ (1 - 1 / q) := by
  have hq' : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 hq
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  have hexp : 0 ≤ 1 - 1 / q := by
    simpa only [one_div, inv_one] using
      sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hq)
  have hfv := hf.mono_measure hν
  have hLp : eLpNorm f 1 ν ≤ ENNReal.ofReal (B * d ^ (1 - 1 / q)) := by
    rw [ENNReal.ofReal_mul hB, ← ENNReal.ofReal_rpow_of_nonneg hd hexp]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq' hfv).trans ?_
    rw [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hq₀]
    exact mul_le_mul' ((eLpNorm_mono_measure f hν).trans hn)
      (ENNReal.rpow_le_rpow hv hexp)
  have hi : Integrable f ν :=
    memLp_one_iff_integrable.mp (hLp.trans_lt ENNReal.ofReal_lt_top)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB (Real.rpow_nonneg hd _))).1
  rw [ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ fun _ => norm_nonneg _)]
  simpa only [ofReal_norm, ← eLpNorm_one_eq_lintegral_enorm hfv] using hLp

/-- Internal. Time integration of lag-orthogonal rows with an `L^q` bound gains the minimum of
the interval length and twice the lag width. -/
theorem norm_setIntegral_Ioc_sq_le_of_lag_orthogonal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {a b R q B : ℝ} (hab : a ≤ b) (hR : 0 ≤ R) (hq : 1 ≤ q) (hB : 0 ≤ B)
    (hf : MemLp f (ENNReal.ofReal q) (volume.restrict (Ioc a b)))
    (hn : eLpNorm f (ENNReal.ofReal q) (volume.restrict (Ioc a b)) ≤ ENNReal.ofReal B)
    (hzero : ∀ s ∈ Ioc a b, ∀ t ∈ Ioc a b, R < |t - s| → inner ℝ (f s) (f t) = 0) :
    ‖∫ t in Ioc a b, f t‖ ^ 2 ≤
      B ^ 2 * (b - a) ^ (1 - 1 / q) * (min (b - a) (2 * R)) ^ (1 - 1 / q) := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  let δ := min (b - a) (2 * R)
  let η := 1 - 1 / q
  have hδ : 0 ≤ δ := le_min (sub_nonneg.2 hab) (by positivity)
  have hv : μ univ = ENNReal.ofReal (b - a) := by
    rw [show μ = volume.restrict (Ioc a b) from rfl, Measure.restrict_apply_univ, Real.volume_Ioc]
  let : IsFiniteMeasure μ := ⟨hv ▸ ENNReal.ofReal_lt_top⟩
  have hi : Integrable f μ := hf.integrable (ENNReal.one_le_ofReal.2 hq)
  let V : E := ∫ t, f t ∂μ
  have hrow (s : ℝ) (hs : s ∈ Ioc a b) :
      (∫ t, inner ℝ (f s) (f t) ∂μ) ≤ ‖f s‖ * (B * δ ^ η) := by
    let U := Icc (s - R) (s + R)
    have hU : MeasurableSet U := measurableSet_Icc
    have hvol : (μ.restrict U) univ ≤ ENNReal.ofReal δ := by
      rw [Measure.restrict_apply_univ]
      have hlen : μ U ≤ ENNReal.ofReal (b - a) := (measure_mono (subset_univ U)).trans_eq hv
      have hwidth : μ U ≤ ENNReal.ofReal (2 * R) := by
        refine (Measure.restrict_le_self U).trans_eq ?_
        rw [Real.volume_Icc, show s + R - (s - R) = 2 * R by ring]
      rcases le_total (b - a) (2 * R) with h | h
      · simpa only [δ, min_eq_left h] using hlen
      · simpa only [δ, min_eq_right h] using hwidth
    calc
      _ ≤ ∫ t, U.indicator (fun t => ‖f s‖ * ‖f t‖) t ∂μ := by
        apply integral_mono_ae (hi.const_inner (f s)) ((hi.norm.const_mul _).indicator hU)
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
          with t ht
        by_cases htU : t ∈ U
        · rw [indicator_of_mem htU]
          exact real_inner_le_norm _ _
        · rw [indicator_of_notMem htU, hzero s hs t ht]
          exact lt_of_not_ge fun h => htU ⟨by linarith [(abs_le.mp h).1],
            by linarith [(abs_le.mp h).2]⟩
      _ = ‖f s‖ * ∫ t, ‖f t‖ ∂μ.restrict U := by
        rw [integral_indicator hU, integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (integral_norm_restrict_le hq hB hδ Measure.restrict_le_self hvol
          hf.aestronglyMeasurable hn) (norm_nonneg _)
  change ‖V‖ ^ 2 ≤ _
  rw [← real_inner_self_eq_norm_sq V, ← integral_inner hi V]
  calc
    _ ≤ ∫ t, ‖f t‖ * (B * δ ^ η) ∂μ := by
      apply integral_mono_ae (hi.const_inner V) (hi.norm.mul_const _)
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
        with s hs
      rw [real_inner_comm, ← integral_inner hi (f s)]
      exact hrow s hs
    _ = (∫ t, ‖f t‖ ∂μ) * (B * δ ^ η) := integral_mul_const _ _
    _ ≤ (B * (b - a) ^ η) * (B * δ ^ η) := mul_le_mul_of_nonneg_right
      (integral_norm_restrict_le hq hB (sub_nonneg.2 hab) le_rfl hv.le
        hf.aestronglyMeasurable hn) (by positivity)
    _ = _ := by ring

/-- Internal. Interpolating the restricted window trades temporal regularity for
a power of the lag width. -/
theorem sqrt_lag_window_rpow_le {d R η σ : ℝ} (hd : 0 ≤ d) (hR : 0 < R)
    (hη : 0 < η) (hσ : 0 ≤ σ) (hσ' : σ ≤ η / 2) :
    Real.sqrt (d ^ η * (min d R) ^ η) ≤ d ^ (η - σ) * R ^ σ := by
  rcases hd.eq_or_lt with rfl | hd
  · simp only [Real.zero_rpow hη.ne', zero_mul, Real.sqrt_zero]
    positivity
  have hm : 0 < min d R := lt_min hd hR
  rw [Real.sqrt_eq_rpow, Real.mul_rpow (Real.rpow_nonneg hd.le _) (Real.rpow_nonneg hm.le _),
    ← Real.rpow_mul hd.le, ← Real.rpow_mul hm.le,
    show η * (1 / 2) = η / 2 by ring]
  calc
    _ = d ^ (η / 2) * ((min d R) ^ (η / 2 - σ) * (min d R) ^ σ) := by
      congr 1
      rw [← Real.rpow_add hm, sub_add_cancel]
    _ ≤ d ^ (η / 2) * (d ^ (η / 2 - σ) * R ^ σ) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.rpow_le_rpow hm.le (min_le_left _ _) (sub_nonneg.2 hσ'))
          (Real.rpow_le_rpow hm.le (min_le_right _ _) hσ) (Real.rpow_nonneg hm.le _)
          (Real.rpow_nonneg hd.le _)) (Real.rpow_nonneg hd.le _)
    _ = _ := by
      rw [← mul_assoc, ← Real.rpow_add hd]
      congr 2
      ring

/-- Internal. Joint measurability and time-section integrability imply a.e. measurability
for the exact negative temporal norm. -/
theorem aestronglyMeasurable_timeRegLrENorm_of_joint
    {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {P : Measure Ω} [IsProbabilityMeasure P] {T a : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (ha : -1 < a) (ha₀ : a < 0)
    {r : ℝ≥0∞} (hr : 1 ≤ r) (hrt : r ≠ ⊤)
    {Q : ℝ → Torus2 → Ω → F}
    (hQ : Measurable (fun z : (ℝ × Torus2) × Ω => Q z.1.1 z.1.2 z.2))
    (hInt : ∀ x : Torus2, ∀ᵐ ω ∂P, IntervalIntegrable (fun t => Q t x ω) volume 0 T) :
    AEStronglyMeasurable
      (fun ω => timeRegLrENorm T a r (fun t x => Q t x ω)) P := by
  let p := 2 / (-a)
  have hp : 1 ≤ p := by
    apply (le_div_iff₀ (neg_pos.2 ha₀)).2
    linarith
  have hgap : p⁻¹ < 1 - (1 + a) := by
    dsimp only [p]
    rw [inv_div]
    linarith
  have h := (eLpNorm_timeRegLrENorm_le_of_interval_moments
    (γ := 1 + a) (β := 1) (C := ⊤) hT hT₁ (by linarith) (by linarith)
    hp hgap hr hrt hQ hInt (by
      intro s t _ hst _
      rcases hst.eq_or_lt with rfl | h
      · simp only [intervalIntegral.integral_same, sub_self, Real.rpow_one,
          ENNReal.ofReal_zero, mul_zero]
        change eLpNorm (fun _ : Ω => eLpNorm (0 : Torus2 → F) r volume) _ _ ≤ _
        rw [eLpNorm_zero]
        change eLpNorm (0 : Ω → ℝ≥0∞) _ _ ≤ _
        simp only [eLpNorm_zero, le_refl]
      · rw [Real.rpow_one, ENNReal.top_mul (ne_of_gt (ENNReal.ofReal_pos.2 (sub_pos.2 h)))]
        exact le_top)).1
  simpa only [show 1 + a - 1 = a by ring] using h

/-- Internal. The exact negative temporal norm depends only on the time-space a.e. class. -/
theorem timeRegLrENorm_congr_slab_ae
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T a : ℝ} (ha : a < 0)
    (r : ℝ≥0∞) {f g : ℝ → Torus2 → F}
    (hEq : Function.uncurry f =ᵐ[(volume.restrict (Ioc 0 T)).prod volume] Function.uncurry g) :
    timeRegLrENorm T a r f = timeRegLrENorm T a r g := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let ν : Measure Torus2 := volume
  have hSecs : ∀ᵐ x ∂ν, (fun t => f t x) =ᵐ[μ] fun t => g t x :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hEq)
  have hMeas : AEStronglyMeasurable (Function.uncurry f) (μ.prod ν) ↔
      AEStronglyMeasurable (Function.uncurry g) (μ.prod ν) :=
    ⟨fun h => h.congr hEq, fun h => h.congr hEq.symm⟩
  have hInt : (∀ᵐ x ∂ν, IntegrableOn (fun s => f s x) (Ioc 0 T)) ↔
      (∀ᵐ x ∂ν, IntegrableOn (fun s => g s x) (Ioc 0 T)) :=
    ⟨fun h => (h.and hSecs).mono fun _ h => h.1.congr h.2,
      fun h => (h.and hSecs).mono fun _ h => h.1.congr h.2.symm⟩
  have hPrim (t : ℝ) (ht : t ∈ Icc 0 T) :
      (fun x => ∫ s in 0..t, f s x) =ᵐ[ν] fun x => ∫ s in 0..t, g s x := by
    filter_upwards [hSecs] with x hx
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hx)
  rw [timeRegLrENorm, timeRegLrENorm, ite_eq_left ha, ite_eq_left ha]
  by_cases hf : AEStronglyMeasurable (Function.uncurry f) (μ.prod ν) ∧
      ∀ᵐ x ∂ν, IntegrableOn (fun s => f s x) (Ioc 0 T)
  · rw [ite_eq_left hf, ite_eq_left ((and_congr hMeas hInt).mp hf)]
    unfold timeHolderLrENorm
    congr 1
    · exact iSup_congr fun t => iSup_congr fun ht => eLpNorm_congr_ae (hPrim t ht)
    · refine iSup_congr fun s => iSup_congr fun hs => iSup_congr fun t => iSup_congr fun ht => ?_
      rw [eLpNorm_congr_ae ((hPrim t ⟨hs.1.trans ht.1.le, ht.2⟩).sub (hPrim s hs))]
  · rw [ite_eq_right hf, ite_eq_right (mt (and_congr hMeas hInt).mpr hf)]

/-- Internal. One full spatial measure set suffices for the time sections of an
a.e. strongly measurable multiplier in the mixed norm. -/
theorem ae_memLp_time_sections_of_mixed_eLpNorm
    {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ} [SFinite μ] {q : ℝ≥0∞}
    {G : ℝ → Torus2 → E}
    (hG : AEStronglyMeasurable (Function.uncurry G) (μ.prod (volume : Measure Torus2))) :
    let M := eLpNorm (fun t => eLpNorm (G t) ⊤ volume) q μ
    M < ⊤ → ∀ᵐ x ∂(volume : Measure Torus2),
      MemLp (fun t => G t x) q μ ∧ eLpNorm (fun t => G t x) q μ ≤ M := by
  intro M hM
  let ν : Measure Torus2 := volume
  let U := Function.uncurry G
  let U' := hG.mk U
  let N (t : ℝ) := eLpNorm (G t) ⊤ ν
  let hN : AEMeasurable N μ := (show MemLp N q μ from hM).aestronglyMeasurable.aemeasurable
  let N' := hN.mk N
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hU' : StronglyMeasurable U' := hG.stronglyMeasurable_mk
  have hBound : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, ‖U' (t, x)‖ₑ ≤ N' t := by
    filter_upwards [Measure.ae_ae_of_ae_prod hG.ae_eq_mk, hN.ae_eq_mk, hG.prodMk_left]
      with t ht hn hm
    have hSlice : AEStronglyMeasurable (G t) ν := hm
    change ∀ᵐ x ∂ν, ‖U' (t, x)‖ₑ ≤ hN.mk N t
    rw [← hn, show N t = eLpNormEssSup (G t) ν from eLpNorm_exponent_top hSlice]
    filter_upwards [ht, ae_le_eLpNormEssSup (f := G t) (μ := ν)] with x hx h
    change G t x = U' (t, x) at hx
    rwa [← hx]
  have hSwap := (Measure.ae_ae_comm (p := fun t x => ‖U' (t, x)‖ₑ ≤ N' t) (μ := μ)
    (ν := ν) (measurableSet_le hU'.measurable.enorm
      (hN.measurable_mk.comp measurable_fst))).1 hBound
  have hEq : ∀ᵐ x ∂ν, ∀ᵐ t ∂μ, G t x = U' (t, x) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hG.ae_eq_mk)
  filter_upwards [hSwap, hG.prod_swap.prodMk_left, hEq]
    with x hx hm he
  have hNorm : eLpNorm (fun t => G t x) q μ ≤ M := by
    apply eLpNorm_mono_enorm_ae hm
    filter_upwards [he, hx, hN.ae_eq_mk] with t ht hb hn
    change N t = N' t at hn
    change ‖G t x‖ₑ ≤ ‖N t‖ₑ
    simpa only [ht, hn, enorm_eq_self] using hb
  exact ⟨hNorm.trans_lt hM, hNorm⟩

variable {n : ℕ} {𝔤 V Ω : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V
local notation "Row" => cylindricalIntervalClosure Y
local notation "ιY" => Fin (Module.finrank ℝ Y)

/-- Internal. A measurable scalar multiplier can be integrated against a continuous
Wiener row in terminal time. Its integrated sample agrees with the Wiener integral
of the integrated deterministic row. -/
theorem integrable_and_ae_intervalIntegral_wiener_mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W)
    {a b : ℝ} (hab : a ≤ b) {A : ℝ → cylindricalIntervalClosure E}
    (hA : ContinuousOn A (Icc a b)) {g : ℝ → ℝ} (hg : Measurable g)
    (hgInt : IntegrableOn g (Ioc a b))
    {X : ℝ × Ω → ℝ} (hX : Measurable X)
    (hEq : ∀ t ∈ Ioc a b, (fun ω => X (t, ω)) =ᵐ[P] hW.cylindricalIntegration (A t)) :
    let μ := volume.restrict (Ioc a b)
    let J := ∫ t, g t • A t ∂μ
    Integrable (fun z : ℝ × Ω => g z.1 * X z) (μ.prod P) ∧
      (∀ᵐ ω ∂P, IntervalIntegrable (fun t => g t * X (t, ω)) volume a b) ∧
      (fun ω => ∫ t in a..b, g t * X (t, ω)) =ᵐ[P] hW.cylindricalIntegration J := by
  intro μ J
  let : CompleteSpace (cylindricalIntervalClosure E) :=
    (cylindricalIntervalSteps E).isClosed_topologicalClosure.completeSpace_coe
  have hBounded := (isCompact_Icc.image_of_continuousOn hA.norm).bddAbove
  obtain ⟨D, hD⟩ := hBounded
  have hAm : AEStronglyMeasurable A μ :=
    hA.aestronglyMeasurable_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have hInt : Integrable (fun t => g t • A t) μ := by
    refine (hgInt.norm.const_mul D).mono' (hg.aestronglyMeasurable.smul hAm) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
      with t ht
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hD ⟨t, Ioc_subset_Icc_self ht, rfl⟩) (norm_nonneg _)
  have hProd := integrable_and_ae_integral_eq_integral_Lp_two_of_joint
    (X := fun z : ℝ × Ω => g z.1 * X z)
    ((hW.cylindricalIntegration.toContinuousLinearMap).integrable_comp hInt)
    ((hg.comp measurable_fst).mul hX)
    (by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
        with t ht
      change (fun ω => g t * X (t, ω)) =ᵐ[P] hW.cylindricalIntegration (g t • A t)
      rw [map_smul]
      filter_upwards [hEq t ht, Lp.coeFn_smul (g t) (hW.cylindricalIntegration (A t))]
        with ω hω hw
      rw [hω, hw]
      rfl)
  refine ⟨hProd.1, ?_, ?_⟩
  · exact hProd.1.prod_left_ae.mono fun _ h =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 h
  · simp only [intervalIntegral.integral_of_le hab]
    rw [hW.cylindricalIntegration.toContinuousLinearMap.integral_comp_comm hInt] at hProd
    exact hProd.2

/-- Internal. The interval integral of a scalar deterministic multiplier of one lag-localized
Wiener row is integrable and has Gaussian moments with the restricted lag width. -/
theorem wiener_mul_interval_moments
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W)
    {a b R q B D : ℝ} (hab : a ≤ b) (hR : 0 ≤ R) (hq : 1 ≤ q) (hB : 0 ≤ B) (hD : 0 ≤ D)
    {A : ℝ → cylindricalIntervalClosure E}
    (hA : ContinuousOn A (Icc a b)) (hBound : ∀ t ∈ Ioc a b, ‖A t‖ ≤ D)
    (hLag : ∀ s ∈ Ioc a b, ∀ t ∈ Ioc a b, R < |t - s| → inner ℝ (A s) (A t) = 0)
    {g : ℝ → ℝ} (hg : Measurable g)
    (hgq : eLpNorm g (ENNReal.ofReal q) (volume.restrict (Ioc a b)) ≤ ENNReal.ofReal B)
    {X : ℝ × Ω → ℝ} (hX : Measurable X)
    (hEq : ∀ t ∈ Ioc a b, (fun ω => X (t, ω)) =ᵐ[P] hW.cylindricalIntegration (A t)) :
    let U (ω : Ω) := ∫ t in a..b, g t * X (t, ω)
    (∀ᵐ ω ∂P, IntervalIntegrable (fun t => g t * X (t, ω)) volume a b) ∧
      Integrable U P ∧ AEStronglyMeasurable U P ∧
      ∀ p : ℝ, 2 ≤ p → eLpNorm U (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Real.sqrt (p + 2) * D * B *
          Real.sqrt ((b - a) ^ (1 - 1 / q) * (min (b - a) (2 * R)) ^ (1 - 1 / q))) := by
  intro U
  let μ := volume.restrict (Ioc a b)
  let J := ∫ t, g t • A t ∂μ
  let : CompleteSpace (cylindricalIntervalClosure E) :=
    (cylindricalIntervalSteps E).isClosed_topologicalClosure.completeSpace_coe
  have hgi : IntegrableOn g (Ioc a b) :=
    (show MemLp g (ENNReal.ofReal q) μ from hgq.trans_lt ENNReal.ofReal_lt_top).integrable
      (ENNReal.one_le_ofReal.2 hq)
  obtain ⟨_, hPaths, hInt⟩ :=
    integrable_and_ae_intervalIntegral_wiener_mul hW hab hA hg hgi hX hEq
  have hi : Integrable U P :=
    ((Lp.memLp (hW.cylindricalIntegration J)).integrable (by norm_num)).congr hInt.symm
  refine ⟨hPaths, hi, hi.aestronglyMeasurable, fun p hp => ?_⟩
  have hAm : AEStronglyMeasurable A μ :=
    hA.aestronglyMeasurable_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have hN : eLpNorm (fun t => g t • A t) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (D * B) := by
    refine (eLpNorm_mono_ae (g := fun t => D • g t) (hg.aestronglyMeasurable.smul hAm) ?_).trans ?_
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
        with t ht
      change ‖g t • A t‖ ≤ ‖D • g t‖
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hD, mul_comm D]
      exact mul_le_mul_of_nonneg_left (hBound t ht) (norm_nonneg _)
    · change eLpNorm (D • g) _ _ ≤ _
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hD, ENNReal.ofReal_mul hD]
      exact mul_le_mul_right hgq _
  have hSq := norm_setIntegral_Ioc_sq_le_of_lag_orthogonal hab hR hq (mul_nonneg hD hB)
    (hN.trans_lt ENNReal.ofReal_lt_top) hN (by
      intro s hs t ht hst
      calc
        inner ℝ (g s • A s) (g t • A t) =
            g s * (g t * inner ℝ (A s) (A t)) :=
          (real_inner_smul_left (A s) (g t • A t) (g s)).trans
            (congrArg (g s * ·) (real_inner_smul_right (A s) (A t) (g t)))
        _ = 0 := by rw [hLag s hs t ht hst, mul_zero, mul_zero])
  have hNorm : ‖J‖ ≤ D * B *
      Real.sqrt ((b - a) ^ (1 - 1 / q) * (min (b - a) (2 * R)) ^ (1 - 1 / q)) := by
    have hs := Real.sqrt_le_sqrt hSq
    rw [Real.sqrt_sq (norm_nonneg _)] at hs
    refine hs.trans_eq ?_
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg (D * B)), Real.sqrt_sq (mul_nonneg hD hB)]
  have he : (fun ω => hW.cylindricalIntegration J ω - hW.cylindricalIntegration 0 ω) =ᵐ[P] U := by
    filter_upwards [hInt, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω hω hz
    simp only [map_zero, hz, Pi.zero_apply, sub_zero]
    exact hω.symm
  rw [← eLpNorm_congr_ae he]
  refine (hW.eLpNorm_sub_cylindricalIntegration_le_sqrt_add_two J 0 hp).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [sub_zero]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg (p + 2))

/-- Internal. Finite-dimensional operator multipliers of continuous Wiener rows have
integrable terminal-time primitives and Gaussian interval moments. -/
theorem exists_wiener_operator_interval_moments
    (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    ∃ K > (0 : ℝ), ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
      {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W)
      {a b R q B D : ℝ}, a ≤ b → 0 ≤ R → 1 ≤ q → 0 ≤ B → 0 ≤ D →
      ∀ (A : ℝ → Fin (Module.finrank ℝ E) → cylindricalIntervalClosure E),
      (∀ k, ContinuousOn (fun t => A t k) (Icc a b)) →
      (∀ t ∈ Ioc a b, ∀ k, ‖A t k‖ ≤ D) →
      (∀ s ∈ Ioc a b, ∀ t ∈ Ioc a b, ∀ k, R < |t - s| → inner ℝ (A s k) (A t k) = 0) →
      ∀ (G : ℝ → E →L[ℝ] F), StronglyMeasurable G →
      eLpNorm G (ENNReal.ofReal q) (volume.restrict (Ioc a b)) ≤ ENNReal.ofReal B →
      ∀ (X : ℝ × Ω → E), StronglyMeasurable X →
      (∀ t ∈ Ioc a b, (fun ω => X (t, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (A t)) →
      let Q (z : ℝ × Ω) := G z.1 (X z)
      let U (ω : Ω) := ∫ t in a..b, Q (t, ω)
      Integrable Q ((volume.restrict (Ioc a b)).prod P) ∧
        (∀ᵐ ω ∂P, IntervalIntegrable (fun t => Q (t, ω)) volume a b) ∧
        Integrable U P ∧ AEStronglyMeasurable U P ∧
        ∀ p : ℝ, 2 ≤ p → eLpNorm U (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (K * Real.sqrt (p + 2) * D * B *
            Real.sqrt ((b - a) ^ (1 - 1 / q) * (min (b - a) (2 * R)) ^ (1 - 1 / q))) := by
  classical
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let ι := Fin (Module.finrank ℝ F) × Fin (Module.finrank ℝ E)
  let c := Module.finBasis ℝ F
  let e := stdOrthonormalBasis ℝ E
  let ℓ (i : Fin (Module.finrank ℝ F)) : F →L[ℝ] ℝ := (c.coord i).toContinuousLinearMap
  let K := 1 + ∑ i : ι, ‖c i.1‖ * ‖ℓ i.1‖
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro Ω mΩ P hP 𝓕 W hW a b R q B D hab hR hq hB hD A hA hBound hLag G hG hg X hX hEq Q U
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : MeasurableSpace (E →L[ℝ] F) := borel _
  let : BorelSpace (E →L[ℝ] F) := ⟨rfl⟩
  let g (i : ι) (t : ℝ) := ℓ i.1 (G t (e i.2))
  let x (k : Fin (Module.finrank ℝ E)) (z : ℝ × Ω) := inner ℝ (e k) (X z)
  let Z (i : ι) (z : ℝ × Ω) := g i z.1 * x i.2 z
  let J (i : ι) (ω : Ω) := ∫ t in a..b, Z i (t, ω)
  have hgMeas (i : ι) : Measurable (g i) :=
    (ℓ i.1).continuous.measurable.comp
      ((ContinuousLinearMap.apply ℝ F (e i.2)).continuous.measurable.comp hG.measurable)
  have hx (k : Fin (Module.finrank ℝ E)) : Measurable (x k) :=
    (innerSL ℝ (e k)).continuous.measurable.comp hX.measurable
  have hLink (t : ℝ) (ht : t ∈ Ioc a b) (k : Fin (Module.finrank ℝ E)) :
      (fun ω => x k (t, ω)) =ᵐ[P] hW.cylindricalIntegration (A t k) := by
    filter_upwards [hEq t ht] with ω hω
    exact (congrArg (inner ℝ (e k)) hω).trans
      (hW.inner_basis_cylindricalVectorIntegral (A t) k ω)
  have hgNorm (i : ι) :
      eLpNorm (g i) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (‖ℓ i.1‖ * B) := by
    refine (eLpNorm_mono (g := ‖ℓ i.1‖ • G) (hgMeas i).aestronglyMeasurable
      (fun t => ?_)).trans ?_
    · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
      refine ((ℓ i.1).le_opNorm (G t (e i.2))).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      simpa only [e, (stdOrthonormalBasis ℝ E).orthonormal.norm_eq_one i.2, mul_one] using
        (G t).le_opNorm (e i.2)
    · rw [eLpNorm_const_smul (‖ℓ i.1‖ : ℝ) G, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _),
        ENNReal.ofReal_mul (norm_nonneg _)]
      exact mul_le_mul_right hg _
  have hMom (i : ι) := wiener_mul_interval_moments hW hab hR hq
    (mul_nonneg (norm_nonneg _) hB) hD (hA i.2) (fun t ht => hBound t ht i.2)
    (fun s hs t ht => hLag s hs t ht i.2) (hgMeas i) (hgNorm i) (hx i.2)
    (fun t ht => hLink t ht i.2)
  have hZ (i : ι) : Integrable (Z i) (μ.prod P) :=
    (integrable_and_ae_intervalIntegral_wiener_mul hW hab (hA i.2) (hgMeas i)
      ((show MemLp (g i) (ENNReal.ofReal q) μ from
        (hgNorm i).trans_lt ENNReal.ofReal_lt_top).integrable (ENNReal.one_le_ofReal.2 hq))
      (hx i.2) (fun t ht => hLink t ht i.2)).1
  let M (i : ι) : ℝ →L[ℝ] F := (ContinuousLinearMap.id ℝ ℝ).smulRight (c i.1)
  have hSum (z : ℝ × Ω) : Q z = ∑ i : ι, M i (Z i z) := by
    rw [Fintype.sum_prod_type]
    change G z.1 (X z) = ∑ i : Fin (Module.finrank ℝ F),
      ∑ k : Fin (Module.finrank ℝ E), (g (i, k) z.1 * x k z) • c i
    conv_lhs => rw [← c.sum_repr (G z.1 (X z))]
    apply Finset.sum_congr rfl
    intro i _
    simp only [← Finset.sum_smul]
    congr 1
    change ℓ i (G z.1 (X z)) = _
    conv_lhs => rw [← e.sum_repr (X z)]
    simp only [map_sum, map_smul, g, x, OrthonormalBasis.repr_apply_apply, smul_eq_mul, mul_comm]
  have hIZ (i : ι) : Integrable (fun z => M i (Z i z)) (μ.prod P) :=
    (M i).integrable_comp (hZ i)
  have hIQ : Integrable Q (μ.prod P) := by
    exact (integrable_finsetSum _ fun i _ => hIZ i).congr (ae_of_all _ fun z => (hSum z).symm)
  have hPath := hIQ.prod_left_ae.mono fun _ h =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 h
  have hIU : Integrable U P := by
    simp only [U, intervalIntegral.integral_of_le hab]
    exact hIQ.integral_prod_right
  refine ⟨hIQ, hPath, hIU, hIU.aestronglyMeasurable, fun p hp => ?_⟩
  have he : U =ᵐ[P] fun ω => ∑ i : ι, M i (J i ω) := by
    filter_upwards [ae_all_iff.2 (fun i => (hMom i).1)] with ω hω
    simp only [U, J, intervalIntegral.integral_of_le hab, hSum]
    rw [integral_finsetSum _ (fun i _ => (M i).integrable_comp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hω i)))]
    exact Finset.sum_congr rfl fun i _ => (M i).integral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hω i))
  let L := Real.sqrt (p + 2) * D * B *
    Real.sqrt ((b - a) ^ (1 - 1 / q) * (min (b - a) (2 * R)) ^ (1 - 1 / q))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hP₁ : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 (by linarith)
  have hOne (i : ι) :
      eLpNorm (fun ω => M i (J i ω)) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (‖c i.1‖ * ‖ℓ i.1‖ * L) :=
    calc
      _ ≤ ‖c i.1‖ₑ * eLpNorm (J i) (ENNReal.ofReal p) P := by
        refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
          ((M i).continuous.comp_aestronglyMeasurable ((hMom i).2.2.1)) ?_ _
        exact ae_of_all _ fun ω => by
          change ‖J i ω • c i.1‖ ≤ ‖c i.1‖ * ‖J i ω‖
          rw [norm_smul, mul_comm]
      _ ≤ _ := by
        have h := (hMom i).2.2.2 p hp
        rw [← ofReal_norm, mul_assoc, ENNReal.ofReal_mul (norm_nonneg _)]
        apply mul_le_mul_right
        refine h.trans_eq ?_
        congr 1
        dsimp only [L]
        ring
  rw [eLpNorm_congr_ae he]
  calc
    _ ≤ ∑ i : ι, eLpNorm (fun ω => M i (J i ω)) (ENNReal.ofReal p) P := by
      rw [show (fun ω => ∑ i : ι, M i (J i ω)) = ∑ i : ι, fun ω => M i (J i ω) from
        funext fun ω => (Finset.sum_apply ω Finset.univ (fun (i : ι) ω => M i (J i ω))).symm]
      exact eLpNorm_sum_le hP₁
    _ ≤ ∑ i : ι, ENNReal.ofReal (‖c i.1‖ * ‖ℓ i.1‖ * L) :=
      Finset.sum_le_sum fun i _ => hOne i
    _ ≤ ENNReal.ofReal (K * L) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.sum_mul]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hL)
    _ = _ := by simp only [L, mul_assoc]

/-- Internal. The undifferentiated linear block has continuous deterministic rows with
the loss-factor bound and orthogonality beyond the band's lag width. -/
theorem exists_cutoffLinear_orderZero_rows (S : YMHSetting n 𝔤 V) :
    ∃ D > (0 : ℝ), ∀ {χ : ℝ → ℝ}, χ ∈ dyadicCutoffClass →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ},
        2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → ∀ hI : I.Admissible C₀ ϰ T₀,
        letI : IsProbabilityMeasure I.P := hI.1
        ∀ (m j : ℕ) (x : Torus2),
          ∃ A : ℝ → ιY → Row,
            (∀ i, ContinuousOn (fun t => A t i) (Icc 0 I.T)) ∧
            (∀ t ∈ Ioc 0 I.T, (fun ω => (I.D ϰ ω m).ansatz.linear j t x) =ᵐ[I.P]
              hI.2.1.cylindricalVectorIntegral (A t)) ∧
            (∀ t ∈ Ioc 0 I.T, ∀ i, ‖A t i‖ ≤ D * I.T ^ (-deltaLossOf ϰ)) ∧
            ∀ s ∈ Ioc 0 I.T, ∀ t ∈ Ioc 0 I.T, ∀ i k,
              16 * ((((2 : ℝ) ^ j) ^ 2)⁻¹) < |t - s| →
              inner ℝ (A s i) (A t k) = 0 := by
  obtain ⟨C, _, hRows⟩ := exists_continuous_closedRows_lagLocalizedYKernel
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨D, hD, hMom⟩ := exists_cutoffLinear_orderZero_moments S
  refine ⟨Real.sqrt (4 * D), by positivity, ?_⟩
  intro χ hχ Ω _ I C₀ ϰ T₀ hC₀ hT₀ hκ hκ₁ hI m j x
  let : IsProbabilityMeasure I.P := hI.1
  have hT₁ : I.T ≤ 1 := hI.2.2.1.2.trans (hT₀.trans (by norm_num))
  have hρ := hI.2.2.2.1
  have hq := hI.2.2.2.2.2.2.1
  have hp := hI.2.2.2.2.2.2.2.2
  obtain ⟨A, hA, hRow⟩ := hRows hI.2.2.2.2.1 hκ₁ hT₁ hq hp hρ hχ.1 hχ.2.1 hχ.2.2.1
    (ε := ((2 : ℝ) ^ m)⁻¹) (N := (2 : ℝ) ^ j) (by positivity) (by positivity) x
  have hEq (t : ℝ) (ht : t ∈ Ioc 0 I.T) :
      (fun ω => (I.D ϰ ω m).ansatz.linear j t x) =ᵐ[I.P]
        hI.2.1.cylindricalVectorIntegral (A t) := by
    obtain ⟨J, hJ, hEq⟩ := exists_ae_cutoffLinearWord_rows I hχ hT₀ hκ hκ₁ hI m j [] ht x
    have he : J = A t := by
      funext i
      apply Subtype.ext
      apply Lp.ext
      exact (hJ i).trans ((hRow t ⟨ht.1.le, ht.2⟩ i).1.symm)
    simpa only [he, spaceTimeDerivativeWord] using hEq
  refine ⟨A, hA, hEq, ?_, ?_⟩
  · intro t ht i
    let e := stdOrthonormalBasis ℝ Y
    have hPoint := (hMom hχ I hC₀ hT₀ hκ hκ₁ hI m j x).1 t ⟨ht.1.le, ht.2⟩ 2 le_rfl
    rw [eLpNorm_congr_ae (hEq t ht)] at hPoint
    have hCoord : eLpNorm (hI.2.1.cylindricalIntegration (A t i) : Ω → ℝ) 2 I.P ≤
        eLpNorm (hI.2.1.cylindricalVectorIntegral (A t)) 2 I.P := by
      apply eLpNorm_mono_enorm (Lp.aestronglyMeasurable _)
      intro ω
      rw [← hI.2.1.inner_basis_cylindricalVectorIntegral (A t) i ω, ← ofReal_norm, ← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      simpa only [e, (stdOrthonormalBasis ℝ Y).orthonormal.norm_eq_one i, one_mul] using
        norm_inner_le_norm (𝕜 := ℝ) (e i) (hI.2.1.cylindricalVectorIntegral (A t) ω)
    have hLe := hCoord.trans (by simpa only [ENNReal.ofReal_ofNat] using hPoint)
    rw [← Lp.enorm_def, ← ofReal_norm, LinearIsometry.norm_map] at hLe
    have hT := hI.2.2.1.1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
      (by simpa only [show (2 : ℝ) + 2 = 4 by norm_num] using hLe)
  · intro s hs t ht i k hgap
    exact inner_eq_zero_of_lagLocalizedCovariantHeatKernel_rows (yKernel I.q I.p) hχ.2.2.1
      I.ρ (((2 : ℝ) ^ m)⁻¹) (by positivity) x
      (hRow s ⟨hs.1.le, hs.2⟩ i).1 (hRow t ⟨ht.1.le, ht.2⟩ k).1 hgap

private theorem exists_stronglyMeasurable_time_sections
    {E : Type*} [NormedAddCommGroup E] {η : Measure ℝ} [SFinite η] {q : ℝ≥0∞}
    {G : ℝ → Torus2 → E} (hG : AEStronglyMeasurable (Function.uncurry G)
      (η.prod (volume : Measure Torus2))) :
    let μ := η.prod (volume : Measure Torus2)
    let M := eLpNorm (fun t => eLpNorm (G t) ⊤ volume) q η
    M < ⊤ → ∃ L : ℝ × Torus2 → E, StronglyMeasurable L ∧
      L =ᵐ[μ] Function.uncurry G ∧ ∀ x, eLpNorm (fun t => L (t, x)) q η ≤ M := by
  classical
  intro μ M hM
  let ν : Measure Torus2 := volume
  let J := hG.mk (Function.uncurry G)
  have hJ : StronglyMeasurable J := hG.stronglyMeasurable_mk
  have hNorm : eLpNorm (fun t => eLpNorm (fun x => J (t, x)) ⊤ ν) q η = M := by
    apply eLpNorm_congr_ae
    filter_upwards [Measure.ae_ae_of_ae_prod hG.ae_eq_mk] with t ht
    exact eLpNorm_congr_ae (Filter.EventuallyEq.symm ht)
  have hJ' : AEStronglyMeasurable (Function.uncurry fun t x => J (t, x)) (η.prod ν) := by
    change AEStronglyMeasurable J μ
    exact hJ.aestronglyMeasurable
  have hSecs : ∀ᵐ x ∂ν, eLpNorm (fun t => J (t, x)) q η ≤ M :=
    ((ae_memLp_time_sections_of_mixed_eLpNorm (q := q) hJ')
      (hNorm.symm ▸ hM)).mono fun _ hx => hNorm ▸ hx.2
  let B := {x : Torus2 | ¬ eLpNorm (fun t => J (t, x)) q η ≤ M}
  let H := (toMeasurable ν B)ᶜ
  have hH : MeasurableSet H := (measurableSet_toMeasurable _ _).compl
  have hGood : ∀ᵐ x ∂ν, x ∈ H := by
    rw [ae_iff]
    change ν ((toMeasurable ν B)ᶜ)ᶜ = 0
    rw [compl_compl, measure_toMeasurable]
    exact ae_iff.mp hSecs
  have hBJ (x : Torus2) (hx : x ∈ H) :
      eLpNorm (fun t => J (t, x)) q η ≤ M := by
    by_contra h
    exact hx (subset_toMeasurable ν B h)
  let L : ℝ × Torus2 → E := (Prod.snd ⁻¹' H).piecewise J 0
  have hL : StronglyMeasurable L :=
    hJ.piecewise (hH.preimage measurable_snd) stronglyMeasurable_zero
  have hJL : L =ᵐ[μ] Function.uncurry G := by
    have hAe : ∀ᵐ z ∂μ, z.2 ∈ H :=
      (Measure.ae_prod_iff_ae_ae (hH.preimage measurable_snd)).2 (ae_of_all _ fun _ => hGood)
    filter_upwards [hAe, hG.ae_eq_mk] with z hz he
    exact (piecewise_eq_of_mem (Prod.snd ⁻¹' H) J 0 hz).trans he.symm
  refine ⟨L, hL, hJL, fun x => ?_⟩
  by_cases hx : x ∈ H
  · simpa only [L, piecewise, mem_preimage, hx, ite_true] using hBJ x hx
  · simp [L, hx]

private theorem exists_stronglyMeasurable_operator_sections
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {η : Measure ℝ} [SFinite η] {q : ℝ≥0∞}
    {G : ℝ → Torus2 → E →L[ℝ] F} (hG : AEStronglyMeasurable (Function.uncurry G)
      (η.prod (volume : Measure Torus2))) :
    let μ := η.prod (volume : Measure Torus2)
    let M := eLpNorm (fun t => eLpNorm (G t) ⊤ volume) q η
    M < ⊤ → ∃ L : ℝ × Torus2 → E →L[ℝ] F, StronglyMeasurable L ∧
      L =ᵐ[μ] Function.uncurry G ∧ ∀ x, eLpNorm (fun t => L (t, x)) q η ≤ M := by
  intro μ M hM
  have hG' : AEStronglyMeasurable (Function.uncurry G) (η.prod (volume : Measure Torus2)) := hG
  exact exists_stronglyMeasurable_time_sections (η := η) (q := q) (G := G) hG' hM

private theorem weighted_interval_moment_scale {K D L p W : ℝ} {M : ℝ≥0∞}
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hL : 0 ≤ L) (hW : 0 ≤ W) (hM : M ≠ ⊤) :
    ENNReal.ofReal (K * Real.sqrt (p + 2) * (D * L) * M.toReal * W) =
      ENNReal.ofReal (K * D * Real.sqrt (p + 2) * L * W) * M := by
  calc
    _ = ENNReal.ofReal ((K * D * Real.sqrt (p + 2) * L * W) * M.toReal) := by
      congr 1
      ring
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hM]

private theorem eLpNorm_lintegral_rpow
    {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] {μ : Measure A} {f : A → E}
    (hf : AEStronglyMeasurable f μ) {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ⊤) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp hf, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ (ENNReal.toReal_pos hp₀ hp).ne', ENNReal.rpow_one]

private theorem mixed_spatial_moment_le
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [SFinite P] {U : Torus2 × Ω → E} (hU : StronglyMeasurable U)
    {p r B : ℝ≥0∞} (hr₀ : r ≠ 0) (hrp : r ≤ p) (hp : p ≠ ⊤)
    (hNorm : ∀ x, eLpNorm (fun ω => U (x, ω)) p P ≤ B) :
    eLpNorm (fun ω => eLpNorm (fun x => U (x, ω)) r volume) p P ≤
      B * (volume (univ : Set Torus2)) ^ (1 / r.toReal) := by
  have hRight (ω : Ω) : StronglyMeasurable (fun x => U (x, ω)) :=
    hU.comp_measurable (measurable_id.prodMk measurable_const)
  have hLeft (x : Torus2) : StronglyMeasurable (fun ω => U (x, ω)) :=
    hU.comp_measurable (measurable_const.prodMk measurable_id)
  let ν : Measure Torus2 := volume
  let v := ν univ
  have hM := hU.measurable.comp measurable_swap
  have hp₀ : p ≠ 0 := ((bot_lt_iff_ne_bot.2 hr₀).trans_le hrp).ne'
  have hr : r ≠ ⊤ := ne_top_of_le_ne_top hp hrp
  have hq := ENNReal.toReal_pos hp₀ hp
  have hδ : 0 ≤ 1 / r.toReal - 1 / p.toReal :=
    sub_nonneg.2 (one_div_le_one_div_of_le (ENNReal.toReal_pos hr₀ hr)
      (ENNReal.toReal_mono hp hrp))
  let L (ω : Ω) := eLpNorm (fun x => U (x, ω)) r ν
  have hL : Measurable L := by
    have he : L = fun ω => (∫⁻ x, ‖U (x, ω)‖ₑ ^ r.toReal ∂ν) ^ (1 / r.toReal) := by
      funext ω
      exact eLpNorm_eq_lintegral_rpow_enorm_toReal hr₀ hr
        (hRight ω).aestronglyMeasurable
    rw [he]
    exact ((hM.enorm.pow_const _).lintegral_prod_right').pow_const _
  let H (ω : Ω) := eLpNorm (fun x => U (x, ω)) p ν
  have hH : Measurable H := by
    have he : H = fun ω => (∫⁻ x, ‖U (x, ω)‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) := by
      funext ω
      exact eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp
        (hRight ω).aestronglyMeasurable
    rw [he]
    exact ((hM.enorm.pow_const _).lintegral_prod_right').pow_const _
  have hHb : eLpNorm H p P ≤ B * v ^ (1 / p.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp hH.aestronglyMeasurable]
    simp only [enorm_eq_self]
    have hInt : (∫⁻ ω, H ω ^ p.toReal ∂P) ≤ B ^ p.toReal * v := by
      calc
        _ = ∫⁻ ω, ∫⁻ x, ‖U (x, ω)‖ₑ ^ p.toReal ∂ν ∂P :=
          lintegral_congr fun ω =>
            eLpNorm_lintegral_rpow (hRight ω).aestronglyMeasurable hp₀ hp
        _ = ∫⁻ x, ∫⁻ ω, ‖U (x, ω)‖ₑ ^ p.toReal ∂P ∂ν :=
          lintegral_lintegral_swap (hM.enorm.pow_const _).aemeasurable
        _ ≤ ∫⁻ _x : Torus2, B ^ p.toReal ∂ν := lintegral_mono fun x => by
          rw [← eLpNorm_lintegral_rpow (hLeft x).aestronglyMeasurable hp₀ hp]
          exact ENNReal.rpow_le_rpow (hNorm x) hq.le
        _ = _ := lintegral_const _
    refine (ENNReal.rpow_le_rpow hInt (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      show p.toReal * (1 / p.toReal) = 1 by field_simp, ENNReal.rpow_one]
  let A := v ^ (1 / r.toReal - 1 / p.toReal)
  have hPoint (ω : Ω) : L ω ≤ A * H ω := by
    rw [mul_comm]
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hrp
      (hRight ω).aestronglyMeasurable
  calc
    _ ≤ eLpNorm (fun ω => A * H ω) p P := by
      exact eLpNorm_mono_enorm hL.aestronglyMeasurable (by simpa only [enorm_eq_self] using hPoint)
    _ = A * eLpNorm H p P := eLpNorm_const_mul_ennreal hH.aestronglyMeasurable
    _ ≤ A * (B * v ^ (1 / p.toReal)) := mul_le_mul_right hHb _
    _ = _ := by
      rw [mul_comm A, mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hδ,
        show 1 / p.toReal + (1 / r.toReal - 1 / p.toReal) = 1 / r.toReal by ring]

/-- Internal. The actual multiplied order-zero bands admit joint representatives with
integrable interval primitives and a Gaussian moment bound on every spatial section. -/
theorem exists_cutoffLinearMultiplier_interval_moments
    (S : YMHSetting n 𝔤 V) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    ∃ C > (0 : ℝ), ∀ {χ : ℝ → ℝ}, χ ∈ dyadicCutoffClass →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ},
        2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → I.Admissible C₀ ϰ T₀ →
        ∀ {q : ℝ}, 1 ≤ q → ∀ G : ℝ → Torus2 → Y →L[ℝ] F,
        let η := volume.restrict (Icc 0 I.T)
        let μ := η.prod (volume : Measure Torus2)
        let M := eLpNorm (fun t => eLpNorm (G t) ⊤ volume) (ENNReal.ofReal q) η
        AEStronglyMeasurable (Function.uncurry G) μ → M < ⊤ →
        ∃ Q : ℕ → ℕ → ℝ → Torus2 → Ω → F,
          (∀ m j, StronglyMeasurable (fun z : (ℝ × Torus2) × Ω => Q m j z.1.1 z.1.2 z.2)) ∧
          (∀ᵐ ω ∂I.P, ∀ m j,
            (fun z : ℝ × Torus2 => Q m j z.1 z.2 ω) =ᵐ[μ]
              fun z => G z.1 z.2 ((I.D ϰ ω m).ansatz.linear j z.1 z.2)) ∧
          ∀ m j x {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ I.T →
            let R := 16 * ((((2 : ℝ) ^ j) ^ 2)⁻¹)
            let U (ω : Ω) := ∫ t in a..b, Q m j t x ω
            Integrable (fun z : ℝ × Ω => Q m j z.1 x z.2)
                ((volume.restrict (Ioc a b)).prod I.P) ∧
              (∀ᵐ ω ∂I.P, IntervalIntegrable (fun t => Q m j t x ω) volume a b) ∧
              Integrable U I.P ∧ AEStronglyMeasurable U I.P ∧
              ∀ p : ℝ, 2 ≤ p → eLpNorm U (ENNReal.ofReal p) I.P ≤
                ENNReal.ofReal (C * Real.sqrt (p + 2) * I.T ^ (-deltaLossOf ϰ) *
                  Real.sqrt ((b - a) ^ (1 - 1 / q) * (min (b - a) (2 * R)) ^ (1 - 1 / q))) * M :=
    by
  classical
  obtain ⟨D, hD, hRows⟩ := exists_cutoffLinear_orderZero_rows S
  obtain ⟨K, hK, hOp⟩ := exists_wiener_operator_interval_moments Y F
  refine ⟨K * D, by positivity, ?_⟩
  intro χ hχ Ω _ I C₀ ϰ T₀ hC₀ hT₀ hκ hκ₁ hI q hq G η μ M hG hM
  let : IsProbabilityMeasure I.P := hI.1
  obtain ⟨L, hL, hJL, hSec⟩ :=
    exists_stronglyMeasurable_operator_sections (E := Y) (F := F) (η := η)
      (q := ENNReal.ofReal q) (G := G) hG hM
  obtain ⟨X, hX, hXEq⟩ := ae_cutoffLinearRealizations I hχ hT₀ hκ hκ₁ hI
  let Q (m j : ℕ) (t : ℝ) (x : Torus2) (ω : Ω) := L (t, x) (X m j (ω, t, x))
  refine ⟨Q, fun m j => (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
    ((hL.comp_measurable measurable_fst).prodMk ((hX m j).comp_measurable measurable_swap)),
    ?_, ?_⟩
  · filter_upwards [hXEq] with ω hω m j
    have ht : ∀ᵐ z ∂μ, z.1 ∈ Icc 0 I.T :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)).2
        ((ae_restrict_mem measurableSet_Icc).mono fun _ h => ae_of_all _ fun _ => h)
    filter_upwards [hJL, ht] with z hz hzt
    change L z (X m j (ω, z)) = _
    rw [hz, (hω m j).2 z.1 hzt z.2]
    rfl
  · intro m j x a b ha hab hb R U
    obtain ⟨A, hA, hAe, hBound, hOrth⟩ := hRows hχ I hC₀ hT₀ hκ hκ₁ hI m j x
    have hsub : Ioc a b ⊆ Ioc 0 I.T := fun _ ht => ⟨ha.trans_lt ht.1, ht.2.trans hb⟩
    have hsub' : Icc a b ⊆ Icc 0 I.T := fun _ ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
    let Xx (z : ℝ × Ω) := X m j (z.2, z.1, x)
    have hXx : StronglyMeasurable Xx := (hX m j).comp_measurable
      (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))
    have hXxEq (t : ℝ) (ht : t ∈ Ioc a b) :
        (fun ω => Xx (t, ω)) =ᵐ[I.P] hI.2.1.cylindricalVectorIntegral (A t) := by
      filter_upwards [hXEq, hAe t (hsub ht)] with ω hω h
      exact ((hω m j).2 t (hsub' (Ioc_subset_Icc_self ht)) x).trans h
    have hLM : eLpNorm (fun t => L (t, x)) (ENNReal.ofReal q)
        (volume.restrict (Ioc a b)) ≤ ENNReal.ofReal M.toReal := by
      rw [ENNReal.ofReal_toReal hM.ne]
      exact (eLpNorm_mono_measure _ (Measure.restrict_mono (hsub.trans Ioc_subset_Icc_self)
        le_rfl)).trans (hSec x)
    have hT := hI.2.2.1.1
    have hEstimate := hOp hI.2.1 hab (show 0 ≤ R by dsimp only [R]; positivity) hq
      ENNReal.toReal_nonneg (show 0 ≤ D * I.T ^ (-deltaLossOf ϰ) from by positivity)
      A (fun i => (hA i).mono hsub') (fun t ht => hBound t (hsub ht))
      (fun s hs t ht i => hOrth s (hsub hs) t (hsub ht) i i)
      (fun t => L (t, x)) (hL.comp_measurable (measurable_id.prodMk measurable_const))
      hLM Xx hXx hXxEq
    refine ⟨hEstimate.1, hEstimate.2.1, hEstimate.2.2.1, hEstimate.2.2.2.1, fun p hp => ?_⟩
    exact (hEstimate.2.2.2.2 p hp).trans_eq
      (weighted_interval_moment_scale hK.le hD.le (by positivity) (Real.sqrt_nonneg _) hM.ne)

private theorem eLpNorm_timeRegLrENorm_of_spatial_interval_moments
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {P : Measure Ω} [IsProbabilityMeasure P] {T γ β p : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hγ : 0 < γ) (hγ₁ : γ < 1) (hp : 1 ≤ p)
    (hgap : p⁻¹ < β - γ) {r : ℝ≥0∞} (hr : 1 ≤ r) (hrp : r ≤ ENNReal.ofReal p)
    {Q : ℝ → Torus2 → Ω → F}
    (hQ : StronglyMeasurable (fun z : (ℝ × Torus2) × Ω => Q z.1.1 z.1.2 z.2))
    (hInt : ∀ x : Torus2, ∀ᵐ ω ∂P, IntervalIntegrable (fun t => Q t x ω) volume 0 T)
    {B : ℝ≥0∞}
    (hInc : ∀ x s t, 0 ≤ s → s ≤ t → t ≤ T →
      eLpNorm (fun ω => ∫ u in s..t, Q u x ω) (ENNReal.ofReal p) P ≤
        B * ENNReal.ofReal ((t - s) ^ β)) :
    let N (ω : Ω) := timeRegLrENorm T (γ - 1) r (fun t x => Q t x ω)
    AEStronglyMeasurable N P ∧ eLpNorm N (ENNReal.ofReal p) P ≤
      12 * (B * (volume (univ : Set Torus2)) ^ (1 / r.toReal)) *
        (1 - ((2 : ℝ≥0∞)⁻¹) ^ (β - γ - p⁻¹))⁻¹ := by
  intro N
  refine eLpNorm_timeRegLrENorm_le_of_interval_moments hT hT₁ hγ hγ₁ hp hgap hr
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrp) hQ.measurable hInt ?_
  intro s t hs hst ht
  let U (z : Torus2 × Ω) := ∫ u in s..t, Q u z.1 z.2
  let μ := volume.restrict (Ioc s t)
  have hU₀ : StronglyMeasurable (fun z : (Torus2 × Ω) × ℝ => Q z.2 z.1.1 z.1.2) :=
    hQ.comp_measurable
      ((measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst))
  have hU : StronglyMeasurable U := by
    simp only [U, intervalIntegral.integral_of_le hst]
    exact hU₀.integral_prod_right' (ν := μ)
  refine (mixed_spatial_moment_le hU (ne_of_gt (zero_lt_one.trans_le hr))
    hrp ENNReal.ofReal_ne_top (fun x => hInc x s t hs hst ht)).trans_eq ?_
  ac_rfl

/-- Internal. Exact negative temporal moments of one multiplied input band, with the
bandwidth power retained for cutoff summation. -/
theorem exists_cutoffLinearMultiplier_band_timeNorm
    (S : YMHSetting n 𝔤 V) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    ∃ C > (0 : ℝ), ∀ {χ : ℝ → ℝ}, χ ∈ dyadicCutoffClass →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ},
        2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → I.Admissible C₀ ϰ T₀ →
        ∀ {q : ℝ}, 1 < q → ∀ G : ℝ → Torus2 → Y →L[ℝ] F,
        let η := volume.restrict (Icc 0 I.T)
        let M := eLpNorm (fun t => eLpNorm (G t) ⊤ volume) (ENNReal.ofReal q) η
        AEStronglyMeasurable (Function.uncurry G) (η.prod (volume : Measure Torus2)) → M < ⊤ →
        ∀ {γ σ p : ℝ}, 0 < γ → γ < 1 → 0 ≤ σ → σ ≤ (1 - 1 / q) / 2 → 2 ≤ p →
          p⁻¹ < (1 - 1 / q - σ) - γ →
          ∀ {r : ℝ≥0∞}, 1 ≤ r → r ≤ ENNReal.ofReal p → ∀ m j : ℕ,
          let N (ω : Ω) := timeRegLrENorm I.T (γ - 1) r
            (fun t x => G t x ((I.D ϰ ω m).ansatz.linear j t x))
          AEMeasurable N I.P ∧ eLpNorm N (ENNReal.ofReal p) I.P ≤
            12 * (ENNReal.ofReal (C * Real.sqrt (p + 2) * I.T ^ (-deltaLossOf ϰ) *
                (32 * ((((2 : ℝ) ^ j) ^ 2)⁻¹)) ^ σ) *
                M * (volume (univ : Set Torus2)) ^ (1 / r.toReal)) *
              (1 - ((2 : ℝ≥0∞)⁻¹) ^ ((1 - 1 / q - σ) - γ - p⁻¹))⁻¹ := by
  obtain ⟨C, hC, hEst⟩ := exists_cutoffLinearMultiplier_interval_moments S F
  refine ⟨C, hC, ?_⟩
  intro χ hχ Ω _ I C₀ ϰ T₀ hC₀ hT₀ hκ hκ₁ hI q hq G η M hG hM γ σ p
    hγ hγ₁ hσ hσ₁ hp hgap r hr hrp m j N
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let : SecondCountableTopology F := (Module.finBasis ℝ F).equivFunL.toHomeomorph
    |>.secondCountableTopology
  obtain ⟨Q, hQ, hEq, hMom⟩ := hEst hχ I hC₀ hT₀ hκ hκ₁ hI hq.le G hG hM
  have hT := hI.2.2.1.1
  have hT₁ := hI.2.2.1.2.trans (hT₀.trans (by norm_num : (1 : ℝ) / 128 ≤ 1))
  let β := 1 - 1 / q - σ
  let W := 32 * ((((2 : ℝ) ^ j) ^ 2)⁻¹)
  let K := C * Real.sqrt (p + 2) * I.T ^ (-deltaLossOf ϰ)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hη : 0 < 1 - 1 / q := sub_pos.2 ((div_lt_iff₀ (zero_lt_one.trans hq)).2 (by linarith))
  have hInc (x : Torus2) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ I.T) :
      eLpNorm (fun ω => ∫ u in s..t, Q m j u x ω) (ENNReal.ofReal p) I.P ≤
        (ENNReal.ofReal (K * W ^ σ) * M) * ENNReal.ofReal ((t - s) ^ β) := by
    have hW : 0 < W := by dsimp only [W]; positivity
    have h := sqrt_lag_window_rpow_le (sub_nonneg.2 hst) hW hη hσ hσ₁
    have hh := (hMom m j x hs hst ht).2.2.2.2 p hp
    have hwidth : 2 * (16 * ((((2 : ℝ) ^ j) ^ 2)⁻¹)) = W := by dsimp only [W]; ring
    rw [hwidth] at hh
    refine hh.trans ((mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left h hK)) M).trans_eq ?_)
    change ENNReal.ofReal (K * ((t - s) ^ β * W ^ σ)) * M = _
    rw [show K * ((t - s) ^ β * W ^ σ) = K * W ^ σ * (t - s) ^ β by ring,
      ENNReal.ofReal_mul (by positivity)]
    ac_rfl
  have hB := eLpNorm_timeRegLrENorm_of_spatial_interval_moments hT hT₁ hγ hγ₁ (by linarith)
    hgap hr hrp (hQ m j) (fun x => (hMom m j x le_rfl hT.le le_rfl).2.1) hInc
  have hN : (fun ω => timeRegLrENorm I.T (γ - 1) r (fun t x => Q m j t x ω)) =ᵐ[I.P] N := by
    filter_upwards [hEq] with ω hω
    exact timeRegLrENorm_congr_slab_ae (sub_neg.2 hγ₁) r
      ((hω m j).filter_mono (ae_mono (Measure.prod_mono
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl)))
  exact ⟨(hB.1.congr hN).aemeasurable, (eLpNorm_congr_ae hN.symm).le.trans hB.2⟩

private theorem exists_joint_multiplied_linearSum
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hC₀ : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {q : ℝ} (hq : 1 ≤ q) (G : ℝ → Torus2 → Y →L[ℝ] F) :
    let η := volume.restrict (Icc 0 I.T)
    AEStronglyMeasurable (Function.uncurry G) (η.prod (volume : Measure Torus2)) →
    eLpNorm (fun t => eLpNorm (G t) ⊤ volume) (ENNReal.ofReal q) η < ⊤ →
    ∀ m : ℕ, ∃ Q : ℝ → Torus2 → Ω → F,
      StronglyMeasurable (fun z : (ℝ × Torus2) × Ω => Q z.1.1 z.1.2 z.2) ∧
      (∀ᵐ ω ∂I.P, (fun z : ℝ × Torus2 => Q z.1 z.2 ω) =ᵐ[
        (volume.restrict (Ioc 0 I.T)).prod (volume : Measure Torus2)]
          fun z => G z.1 z.2 (I.L ω m z.1 z.2)) ∧
      ∀ x, ∀ᵐ ω ∂I.P, IntervalIntegrable (fun t => Q t x ω) volume 0 I.T := by
  intro η hG hM m
  obtain ⟨_, _, hEst⟩ := exists_cutoffLinearMultiplier_interval_moments S F
  obtain ⟨Q, hQ, hEq, hMom⟩ := hEst hχ I hC₀ hT₀ hκ hκ₁ hI hq G hG hM
  let J := cappedScales I.T (m + 1)
  let P (t : ℝ) (x : Torus2) (ω : Ω) := ∑ j ∈ J, Q m j t x ω
  have hT := hI.2.2.1.1
  have hP : StronglyMeasurable (fun z : (ℝ × Torus2) × Ω => P z.1.1 z.1.2 z.2) := by
    have he : (fun z : (ℝ × Torus2) × Ω => P z.1.1 z.1.2 z.2) =
        ∑ j ∈ J, fun z => Q m j z.1.1 z.1.2 z.2 :=
      funext fun z => (Finset.sum_apply z J (fun j z => Q m j z.1.1 z.1.2 z.2)).symm
    rw [he]
    exact Finset.stronglyMeasurable_sum J (fun j _ => hQ m j)
  refine ⟨P, hP, ?_, ?_⟩
  · filter_upwards [hEq] with ω hω
    have he : ∀ᵐ z ∂(volume.restrict (Ioc 0 I.T)).prod (volume : Measure Torus2),
        ∀ j, Q m j z.1 z.2 ω = G z.1 z.2 ((I.D ϰ ω m).ansatz.linear j z.1 z.2) :=
      ae_all_iff.2 fun j => (hω m j).filter_mono
        (ae_mono (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl))
    filter_upwards [he] with z hz
    change ∑ j ∈ J, Q m j z.1 z.2 ω = _
    simp only [Inputs.L, cutoffLinearSum, linSum, map_sum]
    exact Finset.sum_congr rfl fun j _ =>
      (hz j).trans (congrArg (G z.1 z.2) (cutoffLinear_eq_raw I hχ hI.2.2.2.1 ϰ ω m j z.1 z.2))
  · intro x
    filter_upwards [ae_all_iff.2 fun j => (hMom m j x le_rfl hT.le le_rfl).2.1]
      with ω hω
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
    exact integrable_finsetSum J fun j _ =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1 (hω j)

/-- Internal. The exact negative temporal norm of a fixed pair is measurable even
when the multipliers differ. -/
theorem cutoffLinearMultiplier_timeRegLrENorm_sub_aemeasurable
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hC₀ : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {q a : ℝ} (hq : 1 ≤ q) (ha : -1 < a) (ha₀ : a < 0)
    {r : ℝ≥0∞} (hr : 1 ≤ r) (hrt : r ≠ ⊤)
    (G₁ G₂ : ℝ → Torus2 → Y →L[ℝ] F) :
    let η := volume.restrict (Icc 0 I.T)
    (∀ G ∈ ({G₁, G₂} : Set (ℝ → Torus2 → Y →L[ℝ] F)),
      AEStronglyMeasurable (Function.uncurry G) (η.prod (volume : Measure Torus2)) ∧
        eLpNorm (fun t => eLpNorm (G t) ⊤ volume) (ENNReal.ofReal q) η < ⊤) →
    ∀ m n : ℕ, AEMeasurable (fun ω => timeRegLrENorm I.T a r
      (fun t x => G₁ t x (I.L ω m t x) - G₂ t x (I.L ω n t x))) I.P := by
  intro η hG m n
  obtain ⟨hG₁, hM₁⟩ := hG G₁ (by simp)
  obtain ⟨hG₂, hM₂⟩ := hG G₂ (by simp)
  obtain ⟨Q₁, hQ₁, he₁, hInt₁⟩ :=
    exists_joint_multiplied_linearSum I hC₀ hχ hT₀ hκ hκ₁ hI hq G₁ hG₁ hM₁ m
  obtain ⟨Q₂, hQ₂, he₂, hInt₂⟩ :=
    exists_joint_multiplied_linearSum I hC₀ hχ hT₀ hκ hκ₁ hI hq G₂ hG₂ hM₂ n
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : SecondCountableTopology F := (Module.finBasis ℝ F).equivFunL.toHomeomorph
    |>.secondCountableTopology
  have hT := hI.2.2.1.1
  have hT₁ := hI.2.2.1.2.trans (hT₀.trans (by norm_num : (1 : ℝ) / 128 ≤ 1))
  have hQ : AEStronglyMeasurable
      (fun ω => timeRegLrENorm I.T a r (fun t x => Q₁ t x ω - Q₂ t x ω)) I.P :=
    aestronglyMeasurable_timeRegLrENorm_of_joint hT hT₁ ha ha₀ hr hrt
      (hQ₁.measurable.sub hQ₂.measurable) (fun x => (hInt₁ x).and (hInt₂ x) |>.mono
        fun _ h => h.1.sub h.2)
  apply hQ.aemeasurable.congr
  filter_upwards [he₁, he₂] with ω h₁ h₂
  exact timeRegLrENorm_congr_slab_ae ha₀ r (h₁.sub h₂)

private theorem timeRegLrENorm_zero'
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T a : ℝ} {r : ℝ≥0∞} :
    timeRegLrENorm T a r (0 : ℝ → Torus2 → F) = 0 := by
  have h := timeRegLrENorm_smul T a r (0 : ℝ) (0 : ℝ → Torus2 → F)
  simpa only [zero_smul, enorm_zero, zero_mul] using h

private theorem timeRegLrENorm_finset_sum_le'
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T a : ℝ} {r : ℝ≥0∞}
    (hr : 1 ≤ r) {ι : Type*} (s : Finset ι) (f : ι → ℝ → Torus2 → F) :
    timeRegLrENorm T a r (∑ i ∈ s, f i) ≤ ∑ i ∈ s, timeRegLrENorm T a r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, timeRegLrENorm_zero', le_refl]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (timeRegLrENorm_add_le T a hr _ _).trans (add_le_add_right ih _)

private theorem timeRegLrENorm_sub_le'
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T a : ℝ} {r : ℝ≥0∞}
    (hr : 1 ≤ r) (f g : ℝ → Torus2 → F) :
    timeRegLrENorm T a r (f - g) ≤ timeRegLrENorm T a r f + timeRegLrENorm T a r g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g]
  refine (timeRegLrENorm_add_le T a hr _ _).trans_eq ?_
  simp only [timeRegLrENorm_smul, enorm_neg, enorm_one, one_mul]

private theorem eLpNorm_geometric_tsum_le
    {P : Measure Ω} {p : ℝ} (hp : 1 ≤ p) {ζ B : ℝ≥0∞}
    (U : ℕ → Ω → ℝ≥0∞) (hU : ∀ j, AEMeasurable (U j) P)
    (hMom : ∀ j, eLpNorm (U j) (ENNReal.ofReal p) P ≤ B * ζ ^ j) :
    eLpNorm (fun ω => ∑' j, U j ω) (ENNReal.ofReal p) P ≤ B * (1 - ζ)⁻¹ := by
  let V (j : ℕ) := (hU j).mk (U j)
  have hV : ∀ j, eLpNorm (V j) (ENNReal.ofReal p) P ≤ B * ζ ^ j := fun j => by
    rw [← eLpNorm_congr_ae (hU j).ae_eq_mk]
    exact hMom j
  have hEq : (fun ω => ∑' j, U j ω) =ᵐ[P] fun ω => ∑' j, V j ω := by
    filter_upwards [ae_all_iff.2 fun j => (hU j).ae_eq_mk] with ω hω
    exact tsum_congr hω
  rw [eLpNorm_congr_ae hEq]
  have hsum := eLpNorm_tsum_weighted_iSup_ennreal_le (ι := fun _ => Unit)
    (D := fun j _ => V j) (fun j _ => (hU j).measurable_mk) hp (fun _ => 1) _
      (fun _ => ENNReal.one_ne_top) (fun j _ => hV j)
  simp only [iSup_unique, one_mul, Fintype.card_unit, Nat.cast_one, ENNReal.one_rpow] at hsum
  exact hsum.trans_eq (by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric ζ])

private theorem cutoffLinearMultiplier_sum_bands
    (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : ℝ → Torus2 → Y →L[ℝ] F) {ϰ a p : ℝ} {r ζ B : ℝ≥0∞}
    (hr : 1 ≤ r) (hp : 1 ≤ p) (hζ₀ : ζ ≠ 0) (hζ : ζ < 1) :
    let X (ω : Ω) (m : ℕ) := fun t x => G t x (I.L ω m t x)
    let A (ω : Ω) (m j : ℕ) := fun t x => G t x ((I.D ϰ ω m).ansatz.linear j t x)
    let N := timeRegLrENorm (E := F) I.T a r
    (∀ m, AEMeasurable (fun ω => N (X ω m)) I.P) →
    (∀ m n, AEMeasurable (fun ω => N (X ω m - X ω n)) I.P) →
    (∀ m j, AEMeasurable (fun ω => N (A ω m j)) I.P ∧
      eLpNorm (fun ω => N (A ω m j)) (ENNReal.ofReal p) I.P ≤ B * (ζ ^ 2) ^ j) →
    eLpNorm (fun ω => ⨆ m, N (X ω m)) (ENNReal.ofReal p) I.P ≤ (5 * B) * (1 - ζ)⁻¹ ∧
      ∀ m n : ℕ,
        eLpNorm (fun ω => N (X ω m - X ω n)) (ENNReal.ofReal p) I.P ≤
          (10 * B * ζ⁻¹ ^ 2 * ζ ^ min m n) * (1 - ζ)⁻¹ := by
  classical
  intro X A N hMeas hPair hBand
  let J (m : ℕ) := cappedScales I.T (m + 1)
  have hZero (ω : Ω) {m j : ℕ} (hj : m + 2 ≤ j) : A ω m j = 0 := by
    funext t x
    simp only [A, cutoffLinear_eq_raw I hχ hρ, cutoffLinearConn, cutoffLinearHiggs,
      cutoffLinearBlock_eq_zero_above_cap _ _ hχ hρ hj, map_zero, add_zero, Pi.zero_apply]
  have hPlateau (ω : Ω) {m j : ℕ} (hj : j + 3 ≤ m) : A ω m j = A ω (j + 3) j := by
    funext t x
    simp only [A, cutoffLinear_eq_raw I hχ hρ, cutoffLinearConn, cutoffLinearHiggs,
      cutoffLinearBlock_eq_unregulated _ _ hχ hρ hj,
      cutoffLinearBlock_eq_unregulated _ _ hχ hρ (le_refl (j + 3))]
  have hExpand (ω : Ω) (m : ℕ) : X ω m = ∑ j ∈ J m, A ω m j := by
    funext t x
    simp only [X, Inputs.L, cutoffLinearSum, linSum, map_sum]
    rw [Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (G t x) (cutoffLinear_eq_raw I hχ hρ ϰ ω m j t x).symm
  have hExpand' (ω : Ω) {m k : ℕ} (hm : m ≤ k) :
      X ω m = ∑ j ∈ J k, A ω m j := by
    rw [hExpand]
    apply Finset.sum_subset
    · intro j hj
      simp only [J, cappedScales, Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact ⟨by omega, hj.2⟩
    · intro j hj hn
      apply hZero
      simp only [J, cappedScales, Finset.mem_filter, Finset.mem_range] at hj hn
      exact Nat.le_of_not_gt (fun h => hn ⟨h, hj.2⟩)
  let U (j : ℕ) (ω : Ω) := ⨆ m, N (A ω m j)
  have hU (j : ℕ) : AEMeasurable (U j) I.P := AEMeasurable.iSup fun m => (hBand m j).1
  have hp₁ : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have hMom (j : ℕ) : eLpNorm (U j) (ENNReal.ofReal p) I.P ≤ 5 * (B * (ζ ^ 2) ^ j) :=
    (eLpNorm_iSup_le_of_dyadic_cutoff_plateau hp₁ j (fun m ω => N (A ω m j))
      (fun m => (hBand m j).1)
      (fun m hj => ae_of_all _ fun ω => by
        change N (A ω m j) = 0
        rw [hZero ω hj]
        exact timeRegLrENorm_zero')
      (fun _ hj => ae_of_all _ fun ω => congrArg N (hPlateau ω hj))
      (fun m => (hBand m j).2)).2
  have hζ₂ : ζ ^ 2 ≤ ζ := by
    rw [pow_two]
    exact mul_le_of_le_one_right bot_le hζ.le
  constructor
  · have hDom (ω : Ω) : (⨆ m, N (X ω m)) ≤ ∑' j, U j ω := by
      apply iSup_le
      intro m
      rw [hExpand]
      exact (timeRegLrENorm_finset_sum_le' hr _ _).trans
        ((Finset.sum_le_sum fun j _ => le_iSup (fun k => N (A ω k j)) m).trans
          (sum_le_tsum _))
    exact (eLpNorm_mono_enorm (AEMeasurable.iSup hMeas).aestronglyMeasurable
      (fun ω => by simpa only [enorm_eq_self] using hDom ω)).trans
      (eLpNorm_geometric_tsum_le hp U hU fun j => by
        refine (hMom j).trans ?_
        rw [mul_assoc]
        gcongr)
  · intro m n
    let k := min m n
    let L := k - 2
    let W (j : ℕ) (ω : Ω) := if L ≤ j then 2 * U j ω else 0
    have hW (j : ℕ) : AEMeasurable (W j) I.P := by
      by_cases hj : L ≤ j
      · simpa only [W, hj, ite_true] using (hU j).const_mul (2 : ℝ≥0∞)
      · simpa only [W, hj, ite_false] using (aemeasurable_const (b := (0 : ℝ≥0∞)))
    have hDom (ω : Ω) : N (X ω m - X ω n) ≤ ∑' j, W j ω := by
      rw [hExpand' ω (le_max_left m n), hExpand' ω (le_max_right m n), ← Finset.sum_sub_distrib]
      refine (timeRegLrENorm_finset_sum_le' hr _ _).trans
        ((Finset.sum_le_sum fun j _ => ?_).trans (sum_le_tsum _))
      by_cases hj : L ≤ j
      · rw [show W j ω = 2 * U j ω from ite_eq_left hj, two_mul]
        exact (timeRegLrENorm_sub_le' hr _ _).trans
          (add_le_add (le_iSup (fun k => N (A ω k j)) m) (le_iSup (fun k => N (A ω k j)) n))
      · have hl : j + 3 ≤ k := by dsimp only [L] at hj; omega
        rw [hPlateau ω (hl.trans (min_le_left _ _)), hPlateau ω (hl.trans (min_le_right _ _)),
          sub_self]
        exact timeRegLrENorm_zero'.le.trans zero_le
    have hWP (j : ℕ) :
        eLpNorm (W j) (ENNReal.ofReal p) I.P ≤ (10 * B * ζ⁻¹ ^ 2 * ζ ^ k) * ζ ^ j := by
      by_cases hj : L ≤ j
      · simp only [W, hj, ite_true, eLpNorm_const_mul_ennreal (hU j).aestronglyMeasurable]
        refine (mul_le_mul_right (hMom j) _).trans ?_
        have hk : k ≤ j + 2 := by dsimp only [L] at hj; omega
        have hPow : ζ ^ j ≤ ζ⁻¹ ^ 2 * ζ ^ k := by
          have hh : ζ ^ (j + 2) ≤ ζ ^ k := pow_le_pow_right_of_le_one' hζ.le hk
          rw [pow_add] at hh
          have hc : ζ⁻¹ ^ 2 * ζ ^ 2 = 1 := by
            rw [← mul_pow, ENNReal.inv_mul_cancel hζ₀ (ne_top_of_lt hζ), one_pow]
          calc
            _ = ζ⁻¹ ^ 2 * (ζ ^ j * ζ ^ 2) := by rw [mul_left_comm, hc, mul_one]
            _ ≤ _ := mul_le_mul_right hh _
        rw [← pow_mul, Nat.mul_comm, pow_mul, pow_two]
        calc
          _ = (10 * B) * (ζ ^ j * ζ ^ j) := by
            rw [show (10 : ℝ≥0∞) = 2 * 5 by norm_num]
            ac_rfl
          _ ≤ (10 * B) * ((ζ⁻¹ ^ 2 * ζ ^ k) * ζ ^ j) :=
            mul_le_mul_right (mul_le_mul_left hPow _) _
          _ = _ := by ac_rfl
      · simp only [W, hj, ite_false]
        change eLpNorm (0 : Ω → ℝ≥0∞) _ _ ≤ _
        simp
    exact (eLpNorm_mono_enorm (hPair m n).aestronglyMeasurable
      (fun ω => by simpa only [enorm_eq_self] using hDom ω)).trans
      (eLpNorm_geometric_tsum_le hp W hW hWP)

private theorem cutoffMultiplier_small_parameters {ϰ : ℝ} (hϰ : 0 < ϰ) (hϰ₁ : ϰ < 1 / 2) :
    0 < kappaOf ϰ ∧ kappaOf ϰ ≤ 1 / 2 ∧ 3 * kappaOf ϰ / 2 ≤ thetaOf ϰ ∧ thetaOf ϰ < 1 := by
  have hθ : 0 < thetaOf ϰ := pow_pos hϰ _
  have hθ' : thetaOf ϰ ≤ 1 / 2 :=
    ((pow_le_pow_of_le_one hϰ.le (by linarith) (by norm_num : 1 ≤ 16)).trans_eq
      (pow_one _)).trans hϰ₁.le
  have hk : kappaOf ϰ = (thetaOf ϰ) ^ 4 := by rw [kappaOf, thetaOf, ← pow_mul]
  have hθ₃ : thetaOf ϰ ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hθ.le hθ' _
  have hθk : kappaOf ϰ ≤ thetaOf ϰ / 8 := by
    rw [hk, show (4 : ℕ) = 3 + 1 by omega, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hθ₃ hθ.le]
  exact ⟨pow_pos hϰ _, by linarith, by linarith, by linarith⟩

private theorem cutoffMultiplier_pow_eq (j : ℕ) {σ : ℝ} :
    ENNReal.ofReal ((((2 : ℝ) ^ j)⁻¹) ^ σ) = ENNReal.ofReal (((2 : ℝ)⁻¹) ^ σ) ^ j := by
  rw [← inv_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm,
    Real.rpow_mul_natCast (by positivity), ENNReal.ofReal_pow (by positivity)]

private theorem cutoffMultiplier_width_eq (j : ℕ) {σ : ℝ} :
    ENNReal.ofReal ((32 * ((((2 : ℝ) ^ j) ^ 2)⁻¹)) ^ σ) =
      ENNReal.ofReal ((32 : ℝ) ^ σ) * ((ENNReal.ofReal (((2 : ℝ)⁻¹) ^ σ)) ^ 2) ^ j := by
  rw [Real.mul_rpow (by norm_num) (by positivity), ENNReal.ofReal_mul (by positivity),
    ← pow_mul, cutoffMultiplier_pow_eq, Nat.mul_comm j 2, pow_mul]

theorem cutoffLinearMultiplier_bounds (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (_hχ : χ ∈ dyadicCutoffClass) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    UniformBound S χ (fun I ϰ C =>
      ∃ b > (0 : ℝ), ∀ a ∈ ({-thetaOf ϰ, -3 * kappaOf ϰ / 2} : Set ℝ),
        ∀ G : ℝ → Torus2 → Y →L[ℝ] F,
          AEStronglyMeasurable (Function.uncurry G)
            ((volume.restrict (Icc 0 I.T)).prod (volume : Measure Torus2)) →
          let M := eLpNorm (fun t => eLpNorm (G t) ⊤ volume)
            (ENNReal.ofReal (8 / kappaOf ϰ)) (volume.restrict (Icc 0 I.T))
          let X := fun ω m t x => G t x (I.L ω m t x)
          M < ⊤ →
          AEMeasurable (fun ω => ⨆ m, timeNorm I ϰ a (X ω m)) I.P ∧
          (∀ p : ℝ, 2 ≤ p →
            eLpNorm (fun ω => ⨆ m, timeNorm I ϰ a (X ω m)) (ENNReal.ofReal p) I.P ≤
              ENNReal.ofReal (C * I.T ^ (-deltaLossOf ϰ) * Real.sqrt p) * M) ∧
          ∀ p : ℝ, 2 ≤ p → ∀ m n : ℕ,
            eLpNorm (fun ω => timeNorm I ϰ a (X ω m - X ω n)) (ENNReal.ofReal p) I.P ≤
              ENNReal.ofReal (C * I.T ^ (-deltaLossOf ϰ) * Real.sqrt p *
                (((2 : ℝ) ^ min m n)⁻¹) ^ b) * M) := by
  obtain ⟨A, hA, hBand⟩ := exists_cutoffLinearMultiplier_band_timeNorm S F
  unfold UniformBound
  filter_upwards [eventually_ge_atTop (2 * ‖S.bracket.toContinuousBilinearMap‖)]
    with C₀ hC₀
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with ϰ hϰ hϰ₁
  obtain ⟨hκ, hκ₂, hθκ, hθ₁⟩ := cutoffMultiplier_small_parameters hϰ hϰ₁
  let κ := kappaOf ϰ
  have hκ₁ : κ < 1 := hκ₂.trans_lt (by norm_num)
  let q := 8 / κ
  let σ := κ / 4
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hq : 1 < q := (lt_div_iff₀ hκ).2 (by linarith)
  have hqinv : 1 / q = κ / 8 := by dsimp only [q]; rw [one_div_div]
  have hση : σ ≤ (1 - 1 / q) / 2 := by rw [hqinv]; dsimp only [σ]; linarith
  let r := ENNReal.ofReal (rOf ϰ)
  have hr₁ : 1 ≤ rOf ϰ := one_le_rOf hϰ (hϰ₁.le.trans (by norm_num))
  have hr : 1 ≤ r := ENNReal.one_le_ofReal.2 hr₁
  let P₀ := 2 + rOf ϰ + 4 / κ
  have hq₀ : 0 ≤ 4 / κ := by positivity
  have hP₀ : 2 ≤ P₀ := by dsimp only [P₀]; linarith
  let ζ := ENNReal.ofReal (((2 : ℝ)⁻¹) ^ σ)
  have hζ₀ : ζ ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hζ : ζ < 1 := ENNReal.ofReal_lt_one.2 (Real.rpow_lt_one (by norm_num) (by norm_num) hσ)
  let D₀ : ℝ≥0∞ := (1 - ((2 : ℝ≥0∞)⁻¹) ^ (κ / 2))⁻¹
  have hD₀ : D₀ ≠ ⊤ := ENNReal.inv_ne_top.2
    (tsub_pos_of_lt (ENNReal.rpow_lt_one (by norm_num) (by positivity))).ne'
  let V₀ : ℝ≥0∞ := (volume (univ : Set Torus2)) ^ (1 / r.toReal)
  let K := 12 * ENNReal.ofReal (A * Real.sqrt (P₀ + 2) * (32 : ℝ) ^ σ) * V₀ * D₀
  let D := 10 * K * ζ⁻¹ ^ 2 * (1 - ζ)⁻¹
  have hV₀ : V₀ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  have hD : D ≠ ⊤ := by
    have hv := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hζ).ne'
    have hw := ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 hζ₀) (n := 2)
    dsimp only [D, K]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
          ENNReal.ofReal_ne_top) hV₀) hD₀)) hw) hv
  let C := D.toReal + 1
  have hC : D ≤ ENNReal.ofReal C :=
    (ENNReal.ofReal_toReal hD).ge.trans (ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith))
  refine ⟨1 / 128, by norm_num, C, by dsimp [C]; positivity, ?_⟩
  intro Ω _ I hI
  refine ⟨σ, hσ, ?_⟩
  intro a ha G hG M X hM
  let : IsProbabilityMeasure I.P := hI.1
  have hT := hI.2.2.1.1
  have hθ : 0 < thetaOf ϰ := pow_pos hϰ _
  have ha₁ : -1 < a := by
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using ha :
      a = -thetaOf ϰ ∨ a = -3 * κ / 2) with rfl | rfl <;> linarith
  have haa : a ≤ -3 * κ / 2 := by
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using ha :
      a = -thetaOf ϰ ∨ a = -3 * κ / 2) with rfl | rfl <;> linarith
  have ha₀ : a < 0 := haa.trans_lt (by linarith)
  let N := timeNorm (F := F) I ϰ a
  have hPair (m n : ℕ) : AEMeasurable (fun ω => N (X ω m - X ω n)) I.P :=
    cutoffLinearMultiplier_timeRegLrENorm_sub_aemeasurable I hC₀ _hχ (by norm_num) hκ hκ₁ hI
      hq.le ha₁ ha₀ hr ENNReal.ofReal_ne_top G G
      (fun g hg => (Set.mem_singleton_iff.mp (by simpa using hg) : g = G) ▸ ⟨hG, hM⟩) m n
  have hMeas (m : ℕ) : AEMeasurable (fun ω => N (X ω m)) I.P := by
    obtain ⟨U, hU, he, hi⟩ :=
      exists_joint_multiplied_linearSum I hC₀ _hχ (by norm_num) hκ hκ₁ hI hq.le G hG hM m
    let : MeasurableSpace F := borel F
    let : BorelSpace F := ⟨rfl⟩
    let : SecondCountableTopology F := (Module.finBasis ℝ F).equivFunL.toHomeomorph
      |>.secondCountableTopology
    have hT₁ := hI.2.2.1.2.trans (by norm_num : (1 : ℝ) / 128 ≤ 1)
    refine (aestronglyMeasurable_timeRegLrENorm_of_joint hT hT₁ ha₁ ha₀ hr
      ENNReal.ofReal_ne_top hU.measurable hi).aemeasurable.congr ?_
    exact he.mono fun _ h => timeRegLrENorm_congr_slab_ae ha₀ r h
  have hBounds (p : ℝ) (hp : 2 ≤ p) :
      let B := K * ENNReal.ofReal (I.T ^ (-deltaLossOf ϰ) * Real.sqrt p) * M
      eLpNorm (fun ω => ⨆ m, N (X ω m)) (ENNReal.ofReal p) I.P ≤ (5 * B) * (1 - ζ)⁻¹ ∧
        ∀ m n : ℕ,
          eLpNorm (fun ω => N (X ω m - X ω n)) (ENNReal.ofReal p) I.P ≤
            (10 * B * ζ⁻¹ ^ 2 * ζ ^ min m n) * (1 - ζ)⁻¹ := by
    intro B
    refine cutoffLinearMultiplier_sum_bands I _hχ hI.2.2.2.1 G (ϰ := ϰ) hr (by linarith) hζ₀ hζ
      hMeas hPair ?_
    intro m j
    let P := max p P₀
    have hP : 2 ≤ P := hp.trans (le_max_left _ _)
    have hPr : rOf ϰ ≤ P := (show rOf ϰ ≤ P₀ by
      dsimp only [P₀]; linarith).trans (le_max_right _ _)
    have hPq : 4 / κ ≤ P := (show 4 / κ ≤ P₀ by dsimp only [P₀]; linarith).trans
      (le_max_right _ _)
    have hPi : P⁻¹ ≤ κ / 4 := by
      simpa only [inv_div] using inv_anti₀ (by positivity : 0 < 4 / κ) hPq
    let γ := 1 + a
    have hg : κ / 2 ≤ (1 - 1 / q - σ) - γ - P⁻¹ := by
      rw [hqinv]
      dsimp only [γ, σ]
      linarith
    have hGap : P⁻¹ < (1 - 1 / q - σ) - γ := by linarith
    have hγa : γ - 1 = a := by dsimp only [γ]; ring
    have hb := hBand _hχ I hC₀ (by norm_num) hκ hκ₁ hI hq G hG hM
      (show 0 < γ by dsimp only [γ]; linarith) (show γ < 1 by dsimp only [γ]; linarith)
      hσ.le hση hP hGap hr (ENNReal.ofReal_le_ofReal hPr) m j
    simp only [hγa] at hb
    refine ⟨hb.1, (eLpNorm_le_eLpNorm_of_exponent_le
      (ENNReal.ofReal_le_ofReal (le_max_left p P₀))).trans (hb.2.trans ?_)⟩
    have hDP : (1 - ((2 : ℝ≥0∞)⁻¹) ^ ((1 - 1 / q - σ) - γ - P⁻¹))⁻¹ ≤ D₀ := by
      apply ENNReal.inv_le_inv.2
      exact tsub_le_tsub_left (ENNReal.rpow_le_rpow_of_exponent_ge (by norm_num) hg) _
    have hS : Real.sqrt (P + 2) ≤ Real.sqrt (P₀ + 2) * Real.sqrt p := by
      rw [← Real.sqrt_mul (by linarith)]
      apply Real.sqrt_le_sqrt
      have hPP : P ≤ P₀ * p :=
        max_le (le_mul_of_one_le_left (by linarith) (by linarith))
          (le_mul_of_one_le_right (by linarith) (by linarith))
      linarith
    let W := (32 * ((((2 : ℝ) ^ j) ^ 2)⁻¹)) ^ σ
    let L := I.T ^ (-deltaLossOf ϰ)
    have hCof : ENNReal.ofReal (A * Real.sqrt (P + 2) * L * W) ≤
        ENNReal.ofReal (A * (Real.sqrt (P₀ + 2) * Real.sqrt p) * L * W) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hA.le)
          (by dsimp only [L]; positivity)) (by dsimp only [W]; positivity))
    refine (mul_le_mul' (mul_le_mul_right (mul_le_mul_left (mul_le_mul_left hCof M) V₀) 12)
      hDP).trans_eq ?_
    dsimp only [B, K, V₀]
    rw [ENNReal.ofReal_mul (by positivity), show ENNReal.ofReal W =
      ENNReal.ofReal ((32 : ℝ) ^ σ) * (ζ ^ 2) ^ j from cutoffMultiplier_width_eq j]
    rw [ENNReal.ofReal_mul (show 0 ≤ A * (Real.sqrt (P₀ + 2) * Real.sqrt p) by positivity),
      ENNReal.ofReal_mul hA.le, ENNReal.ofReal_mul (Real.sqrt_nonneg (P₀ + 2)),
      ENNReal.ofReal_mul (show 0 ≤ A * Real.sqrt (P₀ + 2) by positivity),
      ENNReal.ofReal_mul hA.le, ENNReal.ofReal_mul (show 0 ≤ L by dsimp only [L]; positivity)]
    ac_rfl
  refine ⟨AEMeasurable.iSup hMeas, ?_, ?_⟩
  · intro p hp
    refine (hBounds p hp).1.trans ?_
    have h₁ : 5 * K * (1 - ζ)⁻¹ ≤ D := by
      have hζi : 1 ≤ ζ⁻¹ := ENNReal.one_le_inv.2 hζ.le
      dsimp only [D]
      apply mul_le_mul_left
      exact (mul_le_mul_left (by norm_num : (5 : ℝ≥0∞) ≤ 10) K).trans
        (le_mul_of_one_le_right bot_le (one_le_pow₀ hζi))
    rw [ENNReal.ofReal_mul (show 0 ≤ C * I.T ^ (-deltaLossOf ϰ) by positivity),
      ENNReal.ofReal_mul (show 0 ≤ C by positivity)]
    simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ I.T ^ (-deltaLossOf ϰ))]
    calc
      _ = (5 * K * (1 - ζ)⁻¹) *
          ENNReal.ofReal (I.T ^ (-deltaLossOf ϰ)) * ENNReal.ofReal (Real.sqrt p) * M := by
        ac_rfl
      _ ≤ _ := by gcongr; exact h₁.trans hC
  · intro p hp m n
    refine ((hBounds p hp).2 m n).trans ?_
    have hζp : ζ ^ min m n = ENNReal.ofReal ((((2 : ℝ) ^ min m n)⁻¹) ^ σ) :=
      (cutoffMultiplier_pow_eq (min m n)).symm
    rw [ENNReal.ofReal_mul (show 0 ≤ C * I.T ^ (-deltaLossOf ϰ) * Real.sqrt p by positivity),
      ENNReal.ofReal_mul (show 0 ≤ C * I.T ^ (-deltaLossOf ϰ) by positivity),
      ENNReal.ofReal_mul (show 0 ≤ C by positivity), ← hζp]
    simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ I.T ^ (-deltaLossOf ϰ))]
    calc
      _ = (D * ENNReal.ofReal (I.T ^ (-deltaLossOf ϰ)) *
          ENNReal.ofReal (Real.sqrt p) * ζ ^ min m n) * M := by dsimp only [D]; ac_rfl
      _ ≤ _ := by gcongr

/-- Internal. For varying multipliers, a fixed reference carries the stochastic
cutoff rate and the two deterministic deviations enter through their mixed norms. -/
theorem cutoffLinearMultiplier_varying_pair_bounds (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    UniformBound S χ (fun I ϰ C =>
      ∃ b > (0 : ℝ), ∀ a ∈ ({-thetaOf ϰ, -3 * kappaOf ϰ / 2} : Set ℝ),
      let η := volume.restrict (Icc 0 I.T)
      let μ := η.prod (volume : Measure Torus2)
      let q := 8 / kappaOf ϰ
      let M (H : ℝ → Torus2 → Y →L[ℝ] F) :=
        eLpNorm (fun t => eLpNorm (H t) ⊤ volume) (ENNReal.ofReal q) η
      ∀ (G₀ : ℝ → Torus2 → Y →L[ℝ] F) (G : ℕ → ℝ → Torus2 → Y →L[ℝ] F),
        AEStronglyMeasurable (Function.uncurry G₀) μ → M G₀ < ⊤ →
        (∀ m, AEStronglyMeasurable (Function.uncurry (G m)) μ ∧
          M (G m) < ⊤ ∧ M (G m - G₀) < ⊤) →
        ∀ m n : ℕ,
          let U (ω : _) := timeNorm I ϰ a
            (fun t x => G m t x (I.L ω m t x) - G n t x (I.L ω n t x))
          AEMeasurable U I.P ∧ ∀ p : ℝ, 2 ≤ p →
            eLpNorm U (ENNReal.ofReal p) I.P ≤
              ENNReal.ofReal (C * I.T ^ (-deltaLossOf ϰ) * Real.sqrt p) *
                (M (G m - G₀) + M G₀ * ENNReal.ofReal ((((2 : ℝ) ^ min m n)⁻¹) ^ b) +
                  M (G n - G₀))) := by
  have hFixed := cutoffLinearMultiplier_bounds S hχ F
  unfold UniformBound at hFixed ⊢
  filter_upwards [hFixed, eventually_ge_atTop (2 * ‖S.bracket.toContinuousBilinearMap‖)]
    with C₀ hFixed hC₀
  filter_upwards [hFixed, eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with ϰ hFixed hϰ hϰ₁
  obtain ⟨T₀, hT₀, C, hC, hFixed⟩ := hFixed
  refine ⟨T₀, hT₀, C, hC, ?_⟩
  intro Ω _ I hI
  obtain ⟨b, hb, hFixed⟩ := hFixed I hI
  refine ⟨b, hb, ?_⟩
  intro a ha η μ q M G₀ G hG₀ hM₀ hG m n U
  obtain ⟨hκ, hκ₂, hθκ, hθ₁⟩ := cutoffMultiplier_small_parameters hϰ hϰ₁
  have hκ₁ : kappaOf ϰ < 1 := hκ₂.trans_lt (by norm_num)
  have hq : 1 ≤ q := (le_div_iff₀ hκ).2 (by linarith)
  have ha' : a = -thetaOf ϰ ∨ a = -3 * kappaOf ϰ / 2 := by
    simpa only [mem_insert_iff, mem_singleton_iff] using ha
  have hθ : 0 < thetaOf ϰ := pow_pos hϰ _
  have ha₁ : -1 < a := by rcases ha' with rfl | rfl <;> linarith
  have ha₀ : a < 0 := by rcases ha' with rfl | rfl <;> linarith
  let r := ENNReal.ofReal (rOf ϰ)
  have hr : 1 ≤ r := ENNReal.one_le_ofReal.2 (one_le_rOf hϰ (by linarith))
  have hPair (H J : ℝ → Torus2 → Y →L[ℝ] F)
      (hH : AEStronglyMeasurable (Function.uncurry H) μ) (hHM : M H < ⊤)
      (hJ : AEStronglyMeasurable (Function.uncurry J) μ) (hJM : M J < ⊤) (k l : ℕ) :
      AEMeasurable (fun ω => timeNorm I ϰ a
        (fun t x => H t x (I.L ω k t x) - J t x (I.L ω l t x))) I.P := by
    refine cutoffLinearMultiplier_timeRegLrENorm_sub_aemeasurable I hC₀ hχ hT₀.2
      hκ hκ₁ hI hq ha₁ ha₀ hr ENNReal.ofReal_ne_top H J ?_ k l
    intro K hK
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hK : K = H ∨ K = J)
      with rfl | rfl
    · exact ⟨hH, hHM⟩
    · exact ⟨hJ, hJM⟩
  have hU : AEMeasurable U I.P :=
    hPair (G m) (G n) (hG m).1 (hG m).2.1 (hG n).1 (hG n).2.1 m n
  refine ⟨hU, ?_⟩
  intro p hp
  let Z (H : ℝ → Torus2 → Y →L[ℝ] F) (ω : Ω) (k : ℕ) := fun t x => H t x (I.L ω k t x)
  let L := timeNorm (F := F) I ϰ a
  let B := ENNReal.ofReal (C * I.T ^ (-deltaLossOf ϰ) * Real.sqrt p)
  let E (k : ℕ) (ω : Ω) := L (Z (G k - G₀) ω k)
  let V (ω : Ω) := L (Z G₀ ω m - Z G₀ ω n)
  have hE (k : ℕ) : eLpNorm (E k) (ENNReal.ofReal p) I.P ≤ B * M (G k - G₀) := by
    have hm := hFixed a ha (G k - G₀) ((hG k).1.sub hG₀) (hG k).2.2
    have he : AEMeasurable (E k) I.P := by
      simpa only [E, Z, Pi.sub_apply, sub_apply] using
        hPair (G k) G₀ (hG k).1 (hG k).2.1 hG₀ hM₀ k k
    exact (eLpNorm_mono_enorm he.aestronglyMeasurable (fun ω => by
      simp only [enorm_eq_self]
      exact le_iSup (fun j => L (Z (G k - G₀) ω j)) k)).trans (hm.2.1 p hp)
  have hV := (hFixed a ha G₀ hG₀ hM₀).2.2 p hp m n
  have hD (ω : Ω) : U ω ≤ (E m + V + E n) ω := by
    have hEq : Z (G m) ω m - Z (G n) ω n =
        Z (G m - G₀) ω m + (Z G₀ ω m - Z G₀ ω n) - Z (G n - G₀) ω n := by
      funext t x
      simp only [Z, Pi.add_apply, Pi.sub_apply, sub_apply]
      abel
    change L (Z (G m) ω m - Z (G n) ω n) ≤ E m ω + V ω + E n ω
    rw [hEq]
    let X := Z (G m - G₀) ω m
    let Y₀ := Z G₀ ω m - Z G₀ ω n
    let W := Z (G n - G₀) ω n
    change L (X + Y₀ - W) ≤ L X + L Y₀ + L W
    calc
      _ ≤ L (X + Y₀) + L W := timeRegLrENorm_sub_le' (T := I.T) (a := a) hr (X + Y₀) W
      _ ≤ _ := add_le_add (timeRegLrENorm_add_le I.T a hr X Y₀) le_rfl
  have hp₁ : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 (by linarith)
  calc
    _ ≤ eLpNorm (E m + V + E n) (ENNReal.ofReal p) I.P :=
      eLpNorm_mono_enorm hU.aestronglyMeasurable (fun ω => by
        simpa only [enorm_eq_self] using hD ω)
    _ ≤ (eLpNorm (E m) (ENNReal.ofReal p) I.P + eLpNorm V (ENNReal.ofReal p) I.P) +
        eLpNorm (E n) (ENNReal.ofReal p) I.P :=
      (eLpNorm_add_le hp₁).trans (add_le_add (eLpNorm_add_le hp₁) le_rfl)
    _ ≤ _ := by
      have hT := hI.2.2.1.1
      rw [mul_add, mul_add]
      refine add_le_add (add_le_add (hE m) ?_) (hE n)
      refine hV.trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity)]
      let R := ENNReal.ofReal ((((2 : ℝ) ^ min m n)⁻¹) ^ b)
      change B * R * M G₀ = B * (M G₀ * R)
      rw [mul_assoc, mul_comm R]

end YangMillsGlobal.Proofs.CutoffEnhancement

end
