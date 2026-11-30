/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import YangMillsGlobal.Stochastic.CylindricalKernelLowerCutoffVersion
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-!
# Lower-cutoff convergence on a deterministic proper slab

Translate the deterministic integrand by the slab's starting time to obtain uniform
cutoff estimates. The continuous version is constructed on the original probability
space and uses the original cylindrical Wiener process on the slab.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {K : ℝ → Torus2 → Y →L[ℝ] Y} {T : ℝ≥0}

/-- The time-space `L²` norm of a row on `(b,c]`, `a ≤ b ≤ c`, under an operator
power envelope singular at `a`. Proved by deterministic time translation by `a`
from the unshifted bound; the constant retains the actual spatial volume. -/
theorem eLpNorm_cylindricalKernelRowOn_le_shiftedPower
    (K : ℝ → Torus2 → Y →L[ℝ] Y) (j : Fin (Module.finrank ℝ Y)) {a b c γ : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2) (C : ℝ≥0)
    (hm : AEStronglyMeasurable (cylindricalKernelRowOn K j b c) volume)
    (hC : ∀ s ∈ Ioc b c, ∀ y, ‖K s y‖ ≤ (C : ℝ) * (s - a) ^ (-γ)) :
    eLpNorm (cylindricalKernelRowOn K j b c) 2 (volume : Measure (ℝ × Torus2)) ≤
      (C : ℝ≥0∞) * ((volume : Measure Torus2) univ / ENNReal.ofReal (1 - 2 * γ)) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (c - b) ^ (1 / 2 - γ : ℝ) := by
  let K' : ℝ → Torus2 → Y →L[ℝ] Y := fun s => K (s + a)
  let σ : ℝ × Torus2 → ℝ × Torus2 := Prod.map (· + a) id
  have hσ : MeasurePreserving σ (volume : Measure (ℝ × Torus2)) volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_add_right (volume : Measure ℝ) a).prod (MeasurePreserving.id _)
  have hrow : cylindricalKernelRowOn K' j (b - a) (c - a) =
      cylindricalKernelRowOn K j b c ∘ σ := by
    funext z
    have hiff : z ∈ (Prod.fst ⁻¹' Ioc (b - a) (c - a) : Set (ℝ × Torus2)) ↔
        σ z ∈ (Prod.fst ⁻¹' Ioc b c : Set (ℝ × Torus2)) := by
      change (b - a < z.1 ∧ z.1 ≤ c - a) ↔ (b < z.1 + a ∧ z.1 + a ≤ c)
      rw [sub_lt_iff_lt_add, le_sub_iff_add_le]
    change (Prod.fst ⁻¹' Ioc (b - a) (c - a)).indicator (cylindricalKernelRow K' j) z =
      (Prod.fst ⁻¹' Ioc b c).indicator (cylindricalKernelRow K j) (σ z)
    by_cases hz : z ∈ (Prod.fst ⁻¹' Ioc (b - a) (c - a) : Set (ℝ × Torus2))
    · rw [indicator_of_mem hz, indicator_of_mem (hiff.1 hz)]
      rfl
    · rw [indicator_of_notMem hz, indicator_of_notMem fun h => hz (hiff.2 h)]
  have hm' : AEStronglyMeasurable (cylindricalKernelRowOn K' j (b - a) (c - a)) volume := by
    rw [hrow]
    exact hm.comp_measurePreserving hσ
  have hC' : ∀ s ∈ Ioc (b - a) (c - a), ∀ y, ‖K' s y‖ ≤ (C : ℝ) * s ^ (-γ) := by
    intro s hs y
    have hs' : s + a ∈ Ioc b c := ⟨sub_lt_iff_lt_add.1 hs.1, le_sub_iff_add_le.1 hs.2⟩
    simpa only [K', add_sub_cancel_right] using hC (s + a) hs' y
  have hbound := eLpNorm_cylindricalKernelRowOn_le_power K' j (sub_nonneg.2 hab)
    (sub_le_sub_right hbc a) hγ₀ hγ C hm' hC'
  rwa [hrow, eLpNorm_comp_measurePreserving hm hσ, sub_sub_sub_cancel_right] at hbound

/-- Smoothness on compact tails above `a` makes the actual row on `(a,T]`
a.e.-strongly measurable. -/
theorem aestronglyMeasurable_cylindricalKernelRowFrom
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ} {T : ℝ≥0} (ha : 0 ≤ a) (haT : a < (T : ℝ))
    (hSmooth : KernelSmoothOnTailsFrom K a T) (j : Fin (Module.finrank ℝ Y)) :
    AEStronglyMeasurable (cylindricalKernelRowOn K j a T) volume := by
  let r (n : ℕ) : ℝ := a + ((T : ℝ) - a) * (1 / 2 : ℝ) ^ n
  have hTa : 0 < (T : ℝ) - a := sub_pos.2 haT
  have hr (n : ℕ) : r n ∈ Ioc a (T : ℝ) := by
    have h₁ : 0 < ((T : ℝ) - a) * (1 / 2 : ℝ) ^ n := mul_pos hTa (pow_pos (by norm_num) n)
    have h₂ : ((T : ℝ) - a) * (1 / 2 : ℝ) ^ n ≤ (T : ℝ) - a :=
      mul_le_of_le_one_right hTa.le (pow_le_one₀ (by norm_num) (by norm_num))
    refine ⟨?_, ?_⟩
    · change a < a + ((T : ℝ) - a) * (1 / 2 : ℝ) ^ n
      linarith
    · change a + ((T : ℝ) - a) * (1 / 2 : ℝ) ^ n ≤ (T : ℝ)
      linarith
  have hlim : Tendsto r atTop (𝓝 a) := by
    simpa only [r, mul_zero, add_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul ((T : ℝ) - a)).const_add a
  have hm (n : ℕ) : AEStronglyMeasurable (cylindricalKernelRowOn K j (r n) T) volume := by
    obtain ⟨U, _, hS, hK⟩ := hSmooth (r n) (hr n)
    let v : ℝ≥0 := ⟨r n, ha.trans (hr n).1.le⟩
    have hvT : v ≤ T := NNReal.coe_le_coe.1 (hr n).2
    obtain ⟨F, hF⟩ := exists_cylindricalKernelSlabInput K j hvT hS hK
    exact (Lp.aestronglyMeasurable (F : Lp Y 2 _)).congr hF
  apply aestronglyMeasurable_of_tendsto_ae atTop hm
  refine ae_of_all _ fun z => ?_
  refine tendsto_const_nhds.congr' ?_
  by_cases hz : z ∈ (Prod.fst ⁻¹' Ioc a (T : ℝ) : Set (ℝ × Torus2))
  · have hz' : a < z.1 := hz.1
    filter_upwards [hlim.eventually (gt_mem_nhds hz')] with n hn
    have hn' : z ∈ (Prod.fst ⁻¹' Ioc (r n) (T : ℝ) : Set (ℝ × Torus2)) := ⟨hn, hz.2⟩
    simp only [cylindricalKernelRowOn, indicator_of_mem hz, indicator_of_mem hn']
  · refine Eventually.of_forall fun n => ?_
    have hn : z ∉ (Prod.fst ⁻¹' Ioc (r n) (T : ℝ) : Set (ℝ × Torus2)) :=
      fun hn => hz ⟨(hr n).1.trans hn.1, hn.2⟩
    simp only [cylindricalKernelRowOn, indicator_of_notMem hz, indicator_of_notMem hn]

/-- Tail smoothness above `a` and the shifted integrable power envelope imply
the actual row on `(a,T]` is in time-space `L²`. -/
theorem memLp_cylindricalKernelRowFrom_of_power
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ} {T : ℝ≥0} (ha : 0 ≤ a) (haT : a < (T : ℝ))
    (hSmooth : KernelSmoothOnTailsFrom K a T) (j : Fin (Module.finrank ℝ Y))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2) (C : ℝ≥0)
    (hC : ∀ s ∈ Ioc a (T : ℝ), ∀ y, ‖K s y‖ ≤ (C : ℝ) * (s - a) ^ (-γ)) :
    MemLp (cylindricalKernelRowOn K j a T) 2 volume := by
  have hm := aestronglyMeasurable_cylindricalKernelRowFrom ha haT hSmooth j
  refine (eLpNorm_cylindricalKernelRowOn_le_shiftedPower K j le_rfl haT.le hγ₀ hγ
    C hm hC).trans_lt ?_
  have hν : (volume : Measure Torus2) univ ≠ ∞ := measure_ne_top _ _
  have hden : ENNReal.ofReal (1 - 2 * γ) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.div_ne_top hν hden)))
    (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)

/-- The distance between two closed cutoffs `a ≤ b ≤ c ≤ T` of the row on `(a,T]`
has the shifted power-envelope rate for their intervening strip `(b,c]`. -/
theorem edist_cylindricalKernelTruncatedInputsFrom_le_shiftedPower
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ} {T : ℝ≥0} {j : Fin (Module.finrank ℝ Y)}
    (ha : 0 ≤ a) (haT : a < (T : ℝ)) (hSmooth : KernelSmoothOnTailsFrom K a T)
    (hF : MemLp (cylindricalKernelRowOn K j a T) 2 volume)
    {b c γ : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ T)
    (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2) (C : ℝ≥0)
    (hC : ∀ s ∈ Ioc b c, ∀ y, ‖K s y‖ ≤ (C : ℝ) * (s - a) ^ (-γ)) :
    edist (cylindricalKernelTruncatedInputFrom ha haT hSmooth hF b)
      (cylindricalKernelTruncatedInputFrom ha haT hSmooth hF c) ≤
      (C : ℝ≥0∞) * ((volume : Measure Torus2) univ / ENNReal.ofReal (1 - 2 * γ)) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (c - b) ^ (1 / 2 - γ : ℝ) := by
  let μ : Measure (ℝ × Torus2) := volume
  let f : Lp Y 2 μ := cylindricalKernelTruncatedInputFrom ha haT hSmooth hF b
  let g : Lp Y 2 μ := cylindricalKernelTruncatedInputFrom ha haT hSmooth hF c
  have hf : f =ᵐ[μ] cylindricalKernelRowOn K j b T := coe_cylindricalKernelTruncationLpFrom hF hab
  have hg : g =ᵐ[μ] cylindricalKernelRowOn K j c T :=
    coe_cylindricalKernelTruncationLpFrom hF (hab.trans hbc)
  have hd : ((f - g : Lp Y 2 μ) : (ℝ × Torus2) → Y) =ᵐ[μ]
      cylindricalKernelRowOn K j b c := by
    filter_upwards [Lp.coeFn_sub f g, hf, hg] with z hz hzf hzg
    rw [hz, Pi.sub_apply, hzf, hzg]
    let A : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc b (T : ℝ)
    let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc c (T : ℝ)
    let B : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc b c
    let F := cylindricalKernelRow K j
    change A.indicator F z - D.indicator F z = B.indicator F z
    by_cases hD : z ∈ D
    · have hA : z ∈ A := ⟨hbc.trans_lt hD.1, hD.2⟩
      have hB : z ∉ B := fun hB => hD.1.not_ge hB.2
      rw [indicator_of_mem hA, indicator_of_mem hD, indicator_of_notMem hB, sub_self]
    · by_cases hB : z ∈ B
      · have hA : z ∈ A := ⟨hB.1, hB.2.trans hc⟩
        rw [indicator_of_mem hA, indicator_of_notMem hD, indicator_of_mem hB, sub_zero]
      · have hA : z ∉ A := fun hA => hD ⟨lt_of_not_ge fun h => hB ⟨hA.1, h⟩, hA.2⟩
        rw [indicator_of_notMem hA, indicator_of_notMem hD, indicator_of_notMem hB, sub_zero]
  have hm := (Lp.aestronglyMeasurable (f - g)).congr hd
  change edist f g ≤ _
  rw [Lp.edist_def, eLpNorm_congr_ae ((Lp.coeFn_sub f g).symm.trans hd)]
  exact eLpNorm_cylindricalKernelRowOn_le_shiftedPower K j hab hbc hγ₀ hγ C hm hC

/-- The closed cutoffs of the row on `(a,T]` are Hölder on `[a,T]` with a common
constant and exponent `1 / 2 - γ` under the shifted power envelope. -/
theorem exists_holderWith_cylindricalKernelTruncatedInputsFrom_of_shiftedPower
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ} {T : ℝ≥0}
    (ha : 0 ≤ a) (haT : a < (T : ℝ)) (hSmooth : KernelSmoothOnTailsFrom K a T)
    (hF : ∀ j : Fin (Module.finrank ℝ Y), MemLp (cylindricalKernelRowOn K j a T) 2 volume)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2) (C : ℝ≥0)
    (hC : ∀ s ∈ Ioc a (T : ℝ), ∀ y, ‖K s y‖ ≤ (C : ℝ) * (s - a) ^ (-γ)) :
    ∃ B : ℝ≥0, ∀ j, HolderWith B ((1 / 2 - γ : ℝ).toNNReal)
      (fun r : Icc a (T : ℝ) => cylindricalKernelTruncatedInputFrom ha haT hSmooth (hF j) r) := by
  let B := (C : ℝ≥0∞) *
    ((volume : Measure Torus2) univ / ENNReal.ofReal (1 - 2 * γ)) ^ (1 / 2 : ℝ)
  have hν : (volume : Measure Torus2) univ ≠ ∞ := measure_ne_top _ _
  have hden : ENNReal.ofReal (1 - 2 * γ) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hB : B ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.div_ne_top hν hden)).ne
  have horder (j : Fin (Module.finrank ℝ Y)) (b c : Icc a (T : ℝ)) (hbc : (b : ℝ) ≤ c) :
      edist (cylindricalKernelTruncatedInputFrom ha haT hSmooth (hF j) b)
        (cylindricalKernelTruncatedInputFrom ha haT hSmooth (hF j) c) ≤
        B * edist b c ^ (1 / 2 - γ : ℝ) := by
    rw [edist_dist b c, Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hbc), neg_sub]
    exact edist_cylindricalKernelTruncatedInputsFrom_le_shiftedPower ha haT hSmooth (hF j)
      b.2.1 hbc c.2.2 hγ₀ hγ C (fun s hs => hC s ⟨b.2.1.trans_lt hs.1, hs.2.trans c.2.2⟩)
  refine ⟨B.toNNReal, fun j b c => ?_⟩
  rw [ENNReal.coe_toNNReal hB, Real.coe_toNNReal _ (by linarith : 0 ≤ 1 / 2 - γ)]
  rcases le_total (b : ℝ) (c : ℝ) with h | h
  · exact horder j b c h
  · simpa only [edist_comm] using horder j c b h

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

/-- Each actual Wiener path gives a continuous lower cutoff on any open-left smooth tail. -/
theorem IsCylindricalWiener.continuousOn_noisePathIntegral_lowerCutoffFrom
    (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω) {a : ℝ} (ha : 0 ≤ a)
    (hSmooth : KernelSmoothOnTailsFrom K a T) :
    ContinuousOn (fun r : ℝ => noisePathIntegral (W ω) K r T) (Ioc a (T : ℝ)) := by
  intro r hr
  let b : ℝ≥0 := ⟨(a + r) / 2, by linarith only [ha, hr.1]⟩
  have hab : a < (b : ℝ) := by
    change a < (a + r) / 2
    linarith only [hr.1]
  have hbr : (b : ℝ) < r := by
    change (a + r) / 2 < r
    linarith only [hr.1]
  have hbT : (b : ℝ) ≤ T := hbr.le.trans hr.2
  obtain ⟨U, hU, hS, hK⟩ := hSmooth b ⟨hab, hbT⟩
  have hCont := continuousOn_noisePathIntegral_lowerCutoff_slab hW ω hbT hU hS hK
  refine (hCont r ⟨hbr.le, hr.2⟩).mono_of_mem_nhdsWithin ?_
  have hn₁ : Ioi (b : ℝ) ∈ 𝓝[Ioc a (T : ℝ)] r :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hbr)
  have hn₂ : Ioc a (T : ℝ) ∈ 𝓝[Ioc a (T : ℝ)] r := self_mem_nhdsWithin
  filter_upwards [hn₁, hn₂] with s hsb hs
  exact ⟨hsb.le, hs.2⟩

variable [IsProbabilityMeasure P]

/-- Continuous lower-cutoff integrals converge to the actual closed vector integral
on `(a,T]`, on one full-measure event for the original Wiener process. -/
theorem IsCylindricalWiener.exists_continuous_lowerCutoffFrom_noisePathIntegral_of_power
    [MeasurableSpace Y] [BorelSpace Y]
    (hW : IsCylindricalWiener 𝓕 P W) {a : ℝ} (ha : 0 ≤ a) (haT : a < (T : ℝ))
    (hSmooth : KernelSmoothOnTailsFrom K a T)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2) (C : ℝ≥0)
    (hC : ∀ s ∈ Ioc a (T : ℝ), ∀ y, ‖K s y‖ ≤ (C : ℝ) * (s - a) ^ (-γ)) :
    let hF := fun j => memLp_cylindricalKernelRowFrom_of_power ha haT hSmooth j hγ₀ hγ C hC
    ∃ V : Icc a (T : ℝ) × Ω → Y, Measurable V ∧
      (∀ ω, Continuous (fun r => V (r, ω))) ∧
      (∀ r, (fun ω => V (r, ω)) =ᵐ[P] hW.cylindricalVectorIntegral
        (fun j => cylindricalKernelTruncatedInputFrom ha haT hSmooth (hF j) r)) ∧
      ((fun ω => V (⟨a, le_rfl, haT.le⟩, ω)) =ᵐ[P]
        hW.cylindricalKernelVectorIntegralFrom ha haT hSmooth hF) ∧
      ∀ᵐ ω ∂P,
        (∀ r : Ioc a (T : ℝ), V (inclusion Ioc_subset_Icc_self r, ω) =
          noisePathIntegral (W ω) K r T) ∧
        Tendsto (fun r => noisePathIntegral (W ω) K r T) (𝓝[>] a)
          (𝓝 (hW.cylindricalKernelVectorIntegralFrom ha haT hSmooth hF ω)) := by
  intro hF
  let F (r : Icc a (T : ℝ)) (j : Fin (Module.finrank ℝ Y)) :=
    cylindricalKernelTruncatedInputFrom ha haT hSmooth (hF j) r
  let i : Ioc a (T : ℝ) → Icc a (T : ℝ) := inclusion Ioc_subset_Icc_self
  let r₀ : Icc a (T : ℝ) := ⟨a, le_rfl, haT.le⟩
  let α := (1 / 2 - γ : ℝ).toNNReal
  have hα : 0 < α := Real.toNNReal_pos.2 (by linarith)
  obtain ⟨B, hB⟩ :=
    exists_holderWith_cylindricalKernelTruncatedInputsFrom_of_shiftedPower
      ha haT hSmooth hF hγ₀ hγ C hC
  obtain ⟨V, hV, hCont, he⟩ := hW.exists_continuous_modification_cylindricalVectorIntegral
    haT.le F (fun _ => B) (fun _ => α) (fun _ => hα) hB
  have hzero (j : Fin (Module.finrank ℝ Y)) :
      F r₀ j = cylindricalKernelInputFrom ha haT hSmooth (hF j) := by
    apply Subtype.ext
    apply Lp.ext
    exact (coe_cylindricalKernelTruncationLpFrom (hF j) le_rfl).trans ((hF j).coeFn_toLp).symm
  have he₀ : (fun ω => V (r₀, ω)) =ᵐ[P]
      hW.cylindricalKernelVectorIntegralFrom ha haT hSmooth hF := by
    have h := he r₀
    rw [show F r₀ = _ from funext hzero] at h
    exact h
  have hpath (r : Ioc a (T : ℝ)) :
      (fun ω => noisePathIntegral (W ω) K r T) =ᵐ[P] hW.cylindricalVectorIntegral (F (i r)) := by
    let e := stdOrthonormalBasis ℝ Y
    have hj (j : Fin (Module.finrank ℝ Y)) :=
      hW.ae_inner_noisePathIntegral_eq_truncatedInputFrom ha haT hSmooth (hF j) r.2
    filter_upwards [ae_all_iff.2 hj] with ω hω
    calc
      noisePathIntegral (W ω) K r T =
          ∑ j, inner ℝ (e j) (noisePathIntegral (W ω) K r T) • e j := (e.sum_repr' _).symm
      _ = hW.cylindricalVectorIntegral (F (i r)) ω :=
        Finset.sum_congr rfl fun j _ => congrArg (fun v : ℝ => v • e j) (hω j)
  have : Nonempty (Ioc a (T : ℝ)) := ⟨⟨T, haT, le_rfl⟩⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Ioc a (T : ℝ))
  have hdAe : ∀ᵐ ω ∂P, ∀ n, V (i (d n), ω) = noisePathIntegral (W ω) K (d n) T :=
    ae_all_iff.2 (fun n => (he (i (d n))).trans (hpath (d n)).symm)
  have hSim : ∀ᵐ ω ∂P, ∀ r : Ioc a (T : ℝ),
      V (i r, ω) = noisePathIntegral (W ω) K r T := by
    filter_upwards [hdAe] with ω hω
    have hc₁ : Continuous (fun r => V (i r, ω)) := (hCont ω).comp (continuous_inclusion _)
    have hc₂ : Continuous (fun r : Ioc a (T : ℝ) => noisePathIntegral (W ω) K r T) :=
      continuousOn_iff_continuous_domRestrict.1
        (hW.continuousOn_noisePathIntegral_lowerCutoffFrom ω ha hSmooth)
    exact congr_fun (hd.equalizer hc₁ hc₂ (funext hω))
  refine ⟨V, hV, hCont, he, he₀, ?_⟩
  filter_upwards [hSim, he₀] with ω hω hω₀
  refine ⟨hω, ?_⟩
  let π := projIcc a (T : ℝ) haT.le
  have hπ : Continuous π := continuous_projIcc
  have hπ₀ : π a = r₀ := projIcc_of_mem haT.le r₀.2
  have hc : Continuous (fun r : ℝ => V (π r, ω)) := (hCont ω).comp hπ
  have ht : Tendsto (fun r : ℝ => V (π r, ω)) (𝓝[>] a)
      (𝓝 (hW.cylindricalKernelVectorIntegralFrom ha haT hSmooth hF ω)) := by
    rw [← hω₀, ← hπ₀]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [Ioc_mem_nhdsGT haT] with r hr
  have hπr : π r = i ⟨r, hr⟩ := projIcc_of_mem haT.le (Ioc_subset_Icc_self hr)
  rw [hπr]
  exact hω ⟨r, hr⟩

end YangMillsGlobal

end
