/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelPowerEnvelope
public import YangMillsGlobal.Stochastic.CylindricalKernelVectorVersion

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Order.ProjIcc

/-!
# Continuous lower-cutoff versions through the initial time

The difference of two closed lower cutoffs is the actual row on the
intervening strip. The power-envelope rate yields continuous versions
through zero. On positive compact tails the frozen pathwise formula
is continuous, so dense agreement gives a single pathwise identity.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {K : ℝ → Torus2 → Y →L[ℝ] Y} {T : ℝ≥0}

/-- The distance between two closed lower cutoffs has the power-envelope
rate for their intervening strip. -/
theorem edist_cylindricalKernelTruncatedInputs_le_power
    {j : Fin (Module.finrank ℝ Y)} (hT : 0 < T) (hSmooth : KernelSmoothOnPositiveTails K T)
    (hF : MemLp (cylindricalKernelRowOn K j 0 T) 2 volume)
    {a b γ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2) (C : ℝ≥0)
    (hC : ∀ s ∈ Ioc a b, ∀ y, ‖K s y‖ ≤ (C : ℝ) * s ^ (-γ)) :
    edist (cylindricalKernelTruncatedInput hT hSmooth hF a)
      (cylindricalKernelTruncatedInput hT hSmooth hF b) ≤
      (C : ℝ≥0∞) * ((volume : Measure Torus2) univ / ENNReal.ofReal (1 - 2 * γ)) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (b - a) ^ (1 / 2 - γ : ℝ) := by
  let μ : Measure (ℝ × Torus2) := volume
  let f : Lp Y 2 μ := cylindricalKernelTruncatedInput hT hSmooth hF a
  let g : Lp Y 2 μ := cylindricalKernelTruncatedInput hT hSmooth hF b
  have hf : f =ᵐ[μ] cylindricalKernelRowOn K j a T := coe_cylindricalKernelTruncationLp hF ha
  have hg : g =ᵐ[μ] cylindricalKernelRowOn K j b T :=
    coe_cylindricalKernelTruncationLp hF (ha.trans hab)
  have hd : ((f - g : Lp Y 2 μ) : (ℝ × Torus2) → Y) =ᵐ[μ]
      cylindricalKernelRowOn K j a b := by
    filter_upwards [Lp.coeFn_sub f g, hf, hg] with z hz hzf hzg
    rw [hz, Pi.sub_apply, hzf, hzg]
    let A : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc a (T : ℝ)
    let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc b (T : ℝ)
    let B : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc a b
    let F := cylindricalKernelRow K j
    change A.indicator F z - D.indicator F z = B.indicator F z
    by_cases hD : z ∈ D
    · have hA : z ∈ A := ⟨hab.trans_lt hD.1, hD.2⟩
      have hB : z ∉ B := fun hB => hD.1.not_ge hB.2
      rw [indicator_of_mem hA, indicator_of_mem hD, indicator_of_notMem hB, sub_self]
    · by_cases hB : z ∈ B
      · have hA : z ∈ A := ⟨hB.1, hB.2.trans hb⟩
        rw [indicator_of_mem hA, indicator_of_notMem hD, indicator_of_mem hB, sub_zero]
      · have hA : z ∉ A := fun hA => hD ⟨lt_of_not_ge fun h => hB ⟨hA.1, h⟩, hA.2⟩
        rw [indicator_of_notMem hA, indicator_of_notMem hD, indicator_of_notMem hB, sub_zero]
  have hm := (Lp.aestronglyMeasurable (f - g)).congr hd
  change edist f g ≤ _
  rw [Lp.edist_def, eLpNorm_congr_ae ((Lp.coeFn_sub f g).symm.trans hd)]
  exact eLpNorm_cylindricalKernelRowOn_le_power K j ha hab hγ₀ hγ C hm hC

/-- The closed lower-cutoff rows are Hölder through the initial endpoint
with a common constant and exponent `1 / 2 - γ`. -/
theorem exists_holderWith_cylindricalKernelTruncatedInputs_of_power
    (hT : 0 < T) (hSmooth : KernelSmoothOnPositiveTails K T)
    (hF : ∀ j : Fin (Module.finrank ℝ Y), MemLp (cylindricalKernelRowOn K j 0 T) 2 volume)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2) (C : ℝ≥0)
    (hC : ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ y, ‖K s y‖ ≤ (C : ℝ) * s ^ (-γ)) :
    ∃ B : ℝ≥0, ∀ j, HolderWith B ((1 / 2 - γ : ℝ).toNNReal)
      (fun r : Icc (0 : ℝ) (T : ℝ) => cylindricalKernelTruncatedInput hT hSmooth (hF j) r) := by
  let B := (C : ℝ≥0∞) *
    ((volume : Measure Torus2) univ / ENNReal.ofReal (1 - 2 * γ)) ^ (1 / 2 : ℝ)
  have hν : (volume : Measure Torus2) univ ≠ ∞ := measure_ne_top _ _
  have hden : ENNReal.ofReal (1 - 2 * γ) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hB : B ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.div_ne_top hν hden)).ne
  have horder (j : Fin (Module.finrank ℝ Y)) (a b : Icc (0 : ℝ) (T : ℝ)) (hab : (a : ℝ) ≤ b) :
      edist (cylindricalKernelTruncatedInput hT hSmooth (hF j) a)
        (cylindricalKernelTruncatedInput hT hSmooth (hF j) b) ≤
        B * edist a b ^ (1 / 2 - γ : ℝ) := by
    rw [edist_dist a b, Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hab), neg_sub]
    exact edist_cylindricalKernelTruncatedInputs_le_power hT hSmooth (hF j) a.2.1 hab b.2.2
      hγ₀ hγ C (fun s hs => hC s ⟨a.2.1.trans_lt hs.1, hs.2.trans b.2.2⟩)
  refine ⟨B.toNNReal, fun j a b => ?_⟩
  rw [ENNReal.coe_toNNReal hB, Real.coe_toNNReal _ (by linarith : 0 ≤ 1 / 2 - γ)]
  rcases le_total (a : ℝ) (b : ℝ) with h | h
  · exact horder j a b h
  · simpa only [edist_comm] using horder j b a h

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {W : Ω → ℝ → TestDual Y}

private theorem continuousOn_noisePathIntegral_lower_of_continuous
    (w : ℝ → TestDual Y) {a t : ℝ} (hat : a ≤ t)
    (hPair : ContinuousOn (fun s : ℝ => pairKernel (w s) (K s)) (Icc a t))
    (hD : ContinuousOn (fun s : ℝ => pairKernel (w s) (torusTimeDeriv K s)) (Icc a t)) :
    ContinuousOn (fun s : ℝ => noisePathIntegral w K s t) (Icc a t) := by
  let d (s : ℝ) := pairKernel (w s) (torusTimeDeriv K s)
  have hI : IntervalIntegrable d volume a t := ContinuousOn.intervalIntegrable_of_Icc hat hD
  have hp : ContinuousOn (fun s => ∫ u in t..s, d u) (Icc a t) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hI right_mem_uIcc
    rwa [uIcc_of_le hat] at h
  have hp' : ContinuousOn (fun s => ∫ u in s..t, d u) (Icc a t) := by
    have hEq : (fun s => ∫ u in s..t, d u) = -(fun s => ∫ u in t..s, d u) := by
      funext s
      exact intervalIntegral.integral_symm t s
    rw [hEq]
    exact hp.neg
  change ContinuousOn (fun s : ℝ => pairKernel (w t) (K t) -
    pairKernel (w s) (K s) - ∫ u in s..t, d u) _
  exact (continuousOn_const.sub hPair).sub hp'

private theorem continuousOn_noisePathIntegral_lowerCutoff_slab
    (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω) {a : ℝ≥0} (haT : (a : ℝ) ≤ T)
    {U : Set ℝ} (hU : IsOpen U) (hS : Icc (a : ℝ) (T : ℝ) ⊆ U)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    ContinuousOn (fun s : ℝ => noisePathIntegral (W ω) K s T) (Icc (a : ℝ) (T : ℝ)) := by
  let S := Icc (a : ℝ) (T : ℝ)
  let f (p : ℝ × ℝ) := pairKernel (W ω p.1) (K p.2)
  have hPair : ContinuousOn f (S ×ˢ S) :=
    hW.continuousOn_pairKernel_varying ω K hU (r := a) (t := T) hS hK
  have hdiag : ContinuousOn (fun s : ℝ => f (s, s)) S :=
    hPair.comp (show Continuous (fun s : ℝ => (s, s)) from
      continuous_id.prodMk continuous_id).continuousOn (fun _ hs => ⟨hs, hs⟩)
  have hd : ContinuousOn (fun s : ℝ => pairKernel (W ω s) (torusTimeDeriv K s)) S :=
    hW.continuousOn_pairKernel_timeDerivative ω K hU (r := a) (t := T) hS hK
  exact continuousOn_noisePathIntegral_lower_of_continuous (W ω) haT hdiag hd

/-- For each frozen Wiener path, the raw lower-cutoff integral is
continuous on the positive tail. -/
theorem IsCylindricalWiener.continuousOn_noisePathIntegral_lowerCutoff
    (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω) (hSmooth : KernelSmoothOnPositiveTails K T) :
    ContinuousOn (fun r : ℝ => noisePathIntegral (W ω) K r T) (Ioc 0 (T : ℝ)) := by
  intro r hr
  let a : ℝ≥0 := ⟨r / 2, (half_pos hr.1).le⟩
  have ha : (a : ℝ) < r := half_lt_self hr.1
  have haT : (a : ℝ) ≤ T := ha.le.trans hr.2
  have ha0 : 0 < (a : ℝ) := half_pos hr.1
  obtain ⟨U, hU, hS, hK⟩ := hSmooth a ⟨ha0, haT⟩
  have hc := continuousOn_noisePathIntegral_lowerCutoff_slab hW ω haT hU hS hK
  refine (hc r ⟨ha.le, hr.2⟩).mono_of_mem_nhdsWithin ?_
  have hn₁ : Ioi (a : ℝ) ∈ 𝓝[Ioc (0 : ℝ) (T : ℝ)] r :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)
  have hn₂ : Ioc (0 : ℝ) (T : ℝ) ∈ 𝓝[Ioc (0 : ℝ) (T : ℝ)] r := self_mem_nhdsWithin
  filter_upwards [hn₁, hn₂] with s hsa hs
  exact ⟨hsa.le, hs.2⟩

variable [IsProbabilityMeasure P]

/-- The closed lower-cutoff integrals have a jointly measurable
continuous version. Its value at zero is the closed initial integral
almost everywhere. On one event of full measure the positive cutoffs
all agree with the raw pathwise integrals and converge to that value. -/
theorem IsCylindricalWiener.exists_continuous_lowerCutoff_noisePathIntegral_of_power
    [MeasurableSpace Y] [BorelSpace Y]
    (hW : IsCylindricalWiener 𝓕 P W) (hT : 0 < T) (hSmooth : KernelSmoothOnPositiveTails K T)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2) (C : ℝ≥0)
    (hC : ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ y, ‖K s y‖ ≤ (C : ℝ) * s ^ (-γ)) :
    let hF := fun j => memLp_cylindricalKernelInitialRow_of_power hT hSmooth j hγ₀ hγ C hC
    ∃ V : Icc (0 : ℝ) (T : ℝ) × Ω → Y, Measurable V ∧
      (∀ ω, Continuous (fun r => V (r, ω))) ∧
      (∀ r, (fun ω => V (r, ω)) =ᵐ[P] hW.cylindricalVectorIntegral
        (fun j => cylindricalKernelTruncatedInput hT hSmooth (hF j) r)) ∧
      ((fun ω => V (⟨0, le_rfl, T.coe_nonneg⟩, ω)) =ᵐ[P]
        hW.cylindricalKernelInitialVectorIntegral hT hSmooth hF) ∧
      ∀ᵐ ω ∂P,
        (∀ r : Ioc (0 : ℝ) (T : ℝ), V (inclusion Ioc_subset_Icc_self r, ω) =
          noisePathIntegral (W ω) K r T) ∧
        Tendsto (fun r => noisePathIntegral (W ω) K r T) (𝓝[>] (0 : ℝ))
          (𝓝 (hW.cylindricalKernelInitialVectorIntegral hT hSmooth hF ω)) := by
  intro hF
  let F (r : Icc (0 : ℝ) (T : ℝ)) (j : Fin (Module.finrank ℝ Y)) :=
    cylindricalKernelTruncatedInput hT hSmooth (hF j) r
  let i : Ioc (0 : ℝ) (T : ℝ) → Icc (0 : ℝ) (T : ℝ) := inclusion Ioc_subset_Icc_self
  let r₀ : Icc (0 : ℝ) (T : ℝ) := ⟨0, le_rfl, T.coe_nonneg⟩
  let α := (1 / 2 - γ : ℝ).toNNReal
  have hα : 0 < α := Real.toNNReal_pos.2 (by linarith)
  obtain ⟨B, hB⟩ :=
    exists_holderWith_cylindricalKernelTruncatedInputs_of_power hT hSmooth hF hγ₀ hγ C hC
  obtain ⟨V, hV, hCont, he⟩ := hW.exists_continuous_modification_cylindricalVectorIntegral
    T.coe_nonneg F (fun _ => B) (fun _ => α) (fun _ => hα) hB
  have hzero (j : Fin (Module.finrank ℝ Y)) :
      F r₀ j = cylindricalKernelInitialInput hT hSmooth (hF j) := by
    apply Subtype.ext
    apply Lp.ext
    exact (coe_cylindricalKernelTruncationLp (hF j) le_rfl).trans ((hF j).coeFn_toLp).symm
  have he₀ : (fun ω => V (r₀, ω)) =ᵐ[P]
      hW.cylindricalKernelInitialVectorIntegral hT hSmooth hF := by
    have h := he r₀
    rw [show F r₀ = _ from funext hzero] at h
    exact h
  have hpath (r : Ioc (0 : ℝ) (T : ℝ)) :
      (fun ω => noisePathIntegral (W ω) K r T) =ᵐ[P] hW.cylindricalVectorIntegral (F (i r)) := by
    let e := stdOrthonormalBasis ℝ Y
    have hj (j : Fin (Module.finrank ℝ Y)) :=
      hW.ae_inner_noisePathIntegral_eq_truncatedInput hT hSmooth (hF j) r.2
    filter_upwards [ae_all_iff.2 hj] with ω hω
    calc
      noisePathIntegral (W ω) K r T =
          ∑ j, inner ℝ (e j) (noisePathIntegral (W ω) K r T) • e j := (e.sum_repr' _).symm
      _ = hW.cylindricalVectorIntegral (F (i r)) ω :=
        Finset.sum_congr rfl fun j _ => congrArg (fun v : ℝ => v • e j) (hω j)
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  have : Nonempty (Ioc (0 : ℝ) (T : ℝ)) := ⟨⟨T, hT', le_rfl⟩⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Ioc (0 : ℝ) (T : ℝ))
  have hdAe : ∀ᵐ ω ∂P, ∀ n, V (i (d n), ω) = noisePathIntegral (W ω) K (d n) T :=
    ae_all_iff.2 (fun n => (he (i (d n))).trans (hpath (d n)).symm)
  have hSim : ∀ᵐ ω ∂P, ∀ r : Ioc (0 : ℝ) (T : ℝ),
      V (i r, ω) = noisePathIntegral (W ω) K r T := by
    filter_upwards [hdAe] with ω hω
    have hc₁ : Continuous (fun r => V (i r, ω)) := (hCont ω).comp (continuous_inclusion _)
    have hc₂ : Continuous (fun r : Ioc (0 : ℝ) (T : ℝ) => noisePathIntegral (W ω) K r T) :=
      continuousOn_iff_continuous_domRestrict.1
        (hW.continuousOn_noisePathIntegral_lowerCutoff ω hSmooth)
    exact congr_fun (hd.equalizer hc₁ hc₂ (funext hω))
  refine ⟨V, hV, hCont, he, he₀, ?_⟩
  filter_upwards [hSim, he₀] with ω hω hω₀
  refine ⟨hω, ?_⟩
  let π := projIcc 0 (T : ℝ) T.coe_nonneg
  have hπ : Continuous π := continuous_projIcc
  have hπ₀ : π 0 = r₀ := projIcc_of_mem T.coe_nonneg r₀.2
  have hc : Continuous (fun r : ℝ => V (π r, ω)) := (hCont ω).comp hπ
  have ht : Tendsto (fun r : ℝ => V (π r, ω)) (𝓝[>] (0 : ℝ))
      (𝓝 (hW.cylindricalKernelInitialVectorIntegral hT hSmooth hF ω)) := by
    rw [← hω₀, ← hπ₀]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [Ioc_mem_nhdsGT hT'] with r hr
  have hπr : π r = i ⟨r, hr⟩ := projIcc_of_mem T.coe_nonneg (Ioc_subset_Icc_self hr)
  rw [hπr]
  exact hω ⟨r, hr⟩

end YangMillsGlobal
