/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalLagBandSlabVersion

import YangMillsGlobal.Stochastic.CylindricalKernelMovingTerminalTorus
import YangMillsGlobal.Stochastic.CylindricalKernelTerminalRegulator
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison

/-! # Extension of the physical lag-band version to terminal time zero -/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace YangMillsGlobal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
  {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- Clamp a continuous positive-slab version at a slice where its exact
pathwise kernel vanishes through the whole source-time interval. -/
theorem sampleContinuous_closedSlab_clamp_of_zero_initial
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y]
    {W : Ω → ℝ → TestDual Y}
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
    (hK : ∀ {t s : ℝ}, 0 ≤ s → s ≤ t → t ≤ a → ∀ x y, K t x s y = 0)
    {U : (Icc a b × Torus2) × Ω → Y}
    (hU : Measurable U) (hCont : ∀ ω, Continuous fun p => U (p, ω))
    (hLim : ∀ (p : Icc a b × Torus2), ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (K p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (U (p, ω)))) :
    let clamp (p : Icc (0 : ℝ) b × Torus2) : Icc a b × Torus2 :=
      (⟨max (p.1 : ℝ) a, le_max_right _ _, max_le p.1.2.2 hab⟩, p.2)
    let U' (p : (Icc (0 : ℝ) b × Torus2) × Ω) := U (clamp p.1, p.2)
    Measurable U' ∧ (∀ ω, Continuous fun p => U' (p, ω)) ∧
      (∀ᵐ ω ∂P, ∀ p : Icc (0 : ℝ) b × Torus2, (p.1 : ℝ) ≤ a → U' (p, ω) = 0) ∧
      ∀ p : Icc (0 : ℝ) b × Torus2, 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P,
        Tendsto (fun r => noisePathIntegral (W ω) (K p.1 p.2) r p.1)
          (𝓝[>] (0 : ℝ)) (𝓝 (U' (p, ω))) := by
  intro clamp
  have hClamp : Continuous clamp :=
    (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).max continuous_const)
      _).prodMk continuous_snd
  have hZeroRaw (t : ℝ) (ht : 0 < t) (hta : t ≤ a) (x : Torus2) (ω : Ω) :
      Tendsto (fun r => noisePathIntegral (W ω)
        (K t x) r t)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with r hr
    have hZero (s : ℝ) (hs : s ∈ Icc r t) (y : Torus2) : K t x s y = 0 :=
      hK (hr.1.le.trans hs.1) hs.2 hta x y
    rw [noisePathIntegral_eq_of_zero_upper_strip (W ω) _ le_rfl hr.2.le hZero]
    simp only [noisePathIntegral, sub_self, intervalIntegral.integral_same]
  let a' : Icc a b := ⟨a, le_rfl, hab⟩
  have hA (x : Torus2) : ∀ᵐ ω ∂P, U ((a', x), ω) = 0 := by
    filter_upwards [hLim (a', x)] with ω hω
    exact tendsto_nhds_unique hω (hZeroRaw a ha le_rfl x ω)
  have hAall : ∀ᵐ ω ∂P, ∀ x, U ((a', x), ω) = 0 := by
    have h := ae_forall_eq_of_continuous_of_forall_ae_eq (ι := Unit) (P := P)
      (fun _ x ω => U ((a', x), ω)) (fun _ _ _ => 0)
      (fun _ ω => (hCont ω).comp (continuous_const.prodMk continuous_id))
      (fun _ _ => continuous_const) (fun _ x => hA x)
    exact h.mono fun _ hf => hf ()
  have hBelow (p : Icc (0 : ℝ) b × Torus2) (hp : (p.1 : ℝ) ≤ a) :
      clamp p = (a', p.2) :=
    Prod.ext (Subtype.ext (max_eq_right hp)) rfl
  intro U'
  refine ⟨hU.comp ((hClamp.measurable.comp measurable_fst).prodMk measurable_snd),
    fun ω => (hCont ω).comp hClamp, ?_, ?_⟩
  · filter_upwards [hAall] with ω hω p hp
    change U (clamp p, ω) = 0
    rw [hBelow p hp]
    exact hω p.2
  · intro p hp
    by_cases hpa : a ≤ (p.1 : ℝ)
    · have heq : ((clamp p).1 : ℝ) = (p.1 : ℝ) := max_eq_left hpa
      simpa only [heq] using hLim (clamp p)
    · have hpa' := le_of_not_ge hpa
      filter_upwards [hAall] with ω hω
      have hEq : U' (p, ω) = 0 := by
        change U (clamp p, ω) = 0
        rw [hBelow p hpa']
        exact hω p.2
      rw [hEq]
      exact hZeroRaw p.1 hp hpa' p.2 ω

/-- Extend the actual regulated band by clamping the terminal time to a
positive slice on which the band vanishes. The slice depends on the lag
frequency and terminal endpoint alone. -/
theorem IsInitialClassFlow.exists_sampleContinuous_closedSlab_lagLocalizedCurvature
    {S : YMHSetting n 𝔤 V} {κ T b : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1) (hb : 0 < b) (hbT : b ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {ε N : ℝ} (hε : 0 < ε) (hN : 0 < N) (hW : IsCylindricalWiener 𝓕 P W) :
    let a := min b (1 / (32 * N ^ 2))
    let clamp (p : Icc (0 : ℝ) b × Torus2) : Icc a b × Torus2 :=
      (⟨max (p.1 : ℝ) a, le_max_right _ _, max_le p.1.2.2 (min_le_left _ _)⟩, p.2)
    ∃ U : (Icc a b × Torus2) × Ω → OneFormVal 𝔤, Measurable U ∧
      (∀ ω, Continuous fun p => U (p, ω)) ∧
      (∀ p : Icc a b × Torus2, ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω)
        (lagLocalizedCovariantHeatKernel q ρ χ ε N p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (U (p, ω)))) ∧
      let U' (p : (Icc (0 : ℝ) b × Torus2) × Ω) := U (clamp p.1, p.2)
      Measurable U' ∧ (∀ ω, Continuous fun p => U' (p, ω)) ∧
      (∀ᵐ ω ∂P, ∀ p : Icc (0 : ℝ) b × Torus2, (p.1 : ℝ) ≤ a → U' (p, ω) = 0) ∧
      ∀ p : Icc (0 : ℝ) b × Torus2, 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P,
        Tendsto (fun r => noisePathIntegral (W ω)
          (lagLocalizedCovariantHeatKernel q ρ χ ε N p.1 p.2) r p.1)
          (𝓝[>] (0 : ℝ)) (𝓝 (U' (p, ω))) := by
  intro a clamp
  have hN₂ : 0 < N ^ 2 := sq_pos_of_pos hN
  have ha : 0 < a := lt_min hb (by positivity)
  have hab : a ≤ b := min_le_left _ _
  have haN : N ^ 2 * a ≤ 1 / 32 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right b (1 / (32 * N ^ 2))) hN₂.le
    exact h.trans_eq (by field_simp)
  obtain ⟨U, hU, hCont, hLim⟩ := hI.exists_sampleContinuous_slab_lagLocalizedCurvature
    hκ hT ha hab hbT hq hρ hχsmooth hχ hSupp hε hN hW
  refine ⟨U, hU, hCont, hLim, ?_⟩
  refine sampleContinuous_closedSlab_clamp_of_zero_initial ha hab
    (K := fun t x => lagLocalizedCovariantHeatKernel q ρ χ ε N t x) ?_ hU hCont hLim
  intro t s hs _hst hta x y
  apply lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem q hSupp
  intro hm
  have hlag := (mul_le_mul_of_nonneg_left ((sub_le_self t hs).trans hta) hN₂.le).trans haN
  linarith only [hm.1, hlag]

/-- The actual cutoff response with weight `rhoEps ρ ε` has a continuous
version on the closed slab and vanishes on an initial interval. -/
theorem IsInitialClassFlow.exists_sampleContinuous_closedSlab_cutoffCurvatureResponse
    {S : YMHSetting n 𝔤 V} {κ T b : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hb : 0 < b) (hbT : b ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    (hW : IsCylindricalWiener 𝓕 P W) :
    ∃ U : (Icc (0 : ℝ) b × Torus2) × Ω → OneFormVal 𝔤, Measurable U ∧
      (∀ ω, Continuous fun p => U (p, ω)) ∧
      (∀ᵐ ω ∂P, ∀ p : Icc (0 : ℝ) b × Torus2, (p.1 : ℝ) ≤ min b (ε ^ 2) → U (p, ω) = 0) ∧
      ∀ p : Icc (0 : ℝ) b × Torus2, 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P, Tendsto
        (fun r => noisePathIntegral (W ω)
          (fun s y => rhoEps ρ ε ((p.1 : ℝ) - s) • q s y p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (U (p, ω))) := by
  let a := min b (ε ^ 2)
  have ha : 0 < a := lt_min hb (pow_pos hε 2)
  have hab : a ≤ b := min_le_left _ _
  obtain ⟨U, hU, hCont, hLim⟩ := hI.exists_sampleContinuous_slab_cutoffCurvatureResponse
    hκ ha hab hbT hq hρ hε hW
  let K (t : ℝ) (x : Torus2) (s : ℝ) (y : Torus2) :=
    rhoEps ρ ε (t - s) • q s y t x
  have hK (t s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (hta : t ≤ a) (x y : Torus2) :
      K t x s y = 0 := by
    have hm : t - s ∈ Icc (0 : ℝ) (ε ^ 2) :=
      ⟨sub_nonneg.mpr hst, ((sub_le_self t hs).trans hta).trans (min_le_right _ _)⟩
    simp only [K, rhoEps_eq_zero_of_mem_Icc_lag hρ hε hm, zero_smul]
  exact ⟨fun p => U ((⟨max (p.1.1 : ℝ) a, le_max_right _ _, max_le p.1.1.2.2 hab⟩, p.1.2), p.2),
    sampleContinuous_closedSlab_clamp_of_zero_initial ha hab
      (K := K) (fun {t s} => hK t s) hU hCont hLim⟩

end YangMillsGlobal

end
