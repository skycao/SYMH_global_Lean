/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelCovariance

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrable power envelopes at the initial time

On a left-open nonnegative time strip, an operator bound by
`C * s ^ (-γ)` with `0 ≤ γ < 1 / 2` yields square-integrable
kernel rows and a uniform bound with strip-length exponent `1 / 2 - γ`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

/-- The time integral of the squared power envelope on the actual
left-open strip. -/
theorem integral_Ioc_rpow_neg_two_mul_eq {a b γ : ℝ} (hab : a ≤ b)
    (hγ : γ < 1 / 2) :
    (∫ s in Ioc a b, s ^ (-2 * γ)) =
      (b ^ (1 - 2 * γ) - a ^ (1 - 2 * γ)) / (1 - 2 * γ) := by
  rw [← intervalIntegral.integral_of_le hab, integral_rpow (Or.inl (by linarith)),
    show -2 * γ + 1 = 1 - 2 * γ by ring]

/-- A nonnegative strip of a given length has its largest integral of
this power envelope when its lower endpoint is zero. -/
theorem integral_Ioc_rpow_neg_two_mul_le {a b γ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2) :
    (∫ s in Ioc a b, s ^ (-2 * γ)) ≤ (b - a) ^ (1 - 2 * γ) / (1 - 2 * γ) := by
  rw [integral_Ioc_rpow_neg_two_mul_eq hab hγ]
  have hp : 0 ≤ 1 - 2 * γ := by linarith
  apply div_le_div_of_nonneg_right _ hp
  have hs := Real.rpow_add_le_add_rpow ha (sub_nonneg.2 hab) hp (by linarith : 1 - 2 * γ ≤ 1)
  rw [show a + (b - a) = b by ring] at hs
  linarith only [hs]

private theorem lintegral_timeStrip_power_le {a b γ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2) :
    (∫⁻ z : ℝ × Torus2, (Ioc a b).indicator (fun s => ENNReal.ofReal (s ^ (-2 * γ))) z.1) ≤
      ((volume : Measure Torus2) univ / ENNReal.ofReal (1 - 2 * γ)) *
        ENNReal.ofReal (b - a) ^ (1 - 2 * γ) := by
  let e := (Ioc a b).indicator (fun s => ENNReal.ofReal (s ^ (-2 * γ)))
  have hm : Measurable e := (measurable_id.pow_const _).ennreal_ofReal.indicator measurableSet_Ioc
  let ν := (volume : Measure Torus2) univ
  have hprod : (∫⁻ z : ℝ × Torus2, e z.1) = (∫⁻ s, e s) * ν := by
    rw [Measure.volume_eq_prod]
    simpa only [mul_one, lintegral_const, one_mul] using
      (lintegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure Torus2))
        hm.aemeasurable (g := fun _ => (1 : ℝ≥0∞)) aemeasurable_const)
  have hInt : IntegrableOn (fun s : ℝ => s ^ (-2 * γ)) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hReal : (∫⁻ s, e s) = ENNReal.ofReal (∫ s in Ioc a b, s ^ (-2 * γ)) := by
    change (∫⁻ s, (Ioc a b).indicator (fun x => ENNReal.ofReal (x ^ (-2 * γ))) s) = _
    rw [lintegral_indicator measurableSet_Ioc]
    exact (ofReal_integral_eq_lintegral_ofReal hInt
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
        Real.rpow_nonneg (ha.trans hs.1.le) _)).symm
  rw [hprod, hReal]
  have hp : 0 < 1 - 2 * γ := by linarith
  calc
    _ ≤ ENNReal.ofReal ((b - a) ^ (1 - 2 * γ) / (1 - 2 * γ)) * ν :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal (integral_Ioc_rpow_neg_two_mul_le ha hab hγ₀ hγ)) _
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.2 hab) hp.le]
      simp only [ν, div_eq_mul_inv]
      ac_rfl

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The time-space `L²` norm of a row on `(a,b]` under a positive-time
operator power envelope. The constant retains the actual spatial volume. -/
theorem eLpNorm_cylindricalKernelRowOn_le_power
    (K : ℝ → Torus2 → Y →L[ℝ] Y) (j : Fin (Module.finrank ℝ Y)) {a b γ : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2) (C : ℝ≥0)
    (hm : AEStronglyMeasurable (cylindricalKernelRowOn K j a b) volume)
    (hC : ∀ s ∈ Ioc a b, ∀ y, ‖K s y‖ ≤ (C : ℝ) * s ^ (-γ)) :
    eLpNorm (cylindricalKernelRowOn K j a b) 2 (volume : Measure (ℝ × Torus2)) ≤
      (C : ℝ≥0∞) * ((volume : Measure Torus2) univ / ENNReal.ofReal (1 - 2 * γ)) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (b - a) ^ (1 / 2 - γ : ℝ) := by
  let μ : Measure (ℝ × Torus2) := volume
  let R := cylindricalKernelRowOn K j a b
  let e := (Ioc a b).indicator (fun s => ENNReal.ofReal (s ^ (-2 * γ)))
  let q := 1 - 2 * γ
  let v := (volume : Measure Torus2) univ / ENNReal.ofReal q
  let d := ENNReal.ofReal (b - a)
  have he : Measurable e := (measurable_id.pow_const _).ennreal_ofReal.indicator measurableSet_Ioc
  have hpt (z : ℝ × Torus2) : ‖R z‖ₑ ^ (2 : ℝ) ≤ (C : ℝ≥0∞) ^ (2 : ℕ) * e z.1 := by
    by_cases hz : z.1 ∈ Ioc a b
    · have hst : 0 ≤ z.1 := ha.trans hz.1.le
      have hrow : ‖cylindricalKernelRow K j z‖ ≤ (C : ℝ) * z.1 ^ (-γ) := by
        rw [cylindricalKernelRow_eq_adjoint]
        calc
          _ ≤ ‖(K z.1 z.2).adjoint‖ * ‖stdOrthonormalBasis ℝ Y j‖ :=
            (K z.1 z.2).adjoint.le_opNorm _
          _ = ‖K z.1 z.2‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map, (stdOrthonormalBasis ℝ Y).norm_eq_one j,
              mul_one]
          _ ≤ _ := hC z.1 hz z.2
      change ‖(Prod.fst ⁻¹' Ioc a b).indicator (cylindricalKernelRow K j) z‖ₑ ^ (2 : ℝ) ≤ _
      rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc a b from hz), ← ofReal_norm]
      change ENNReal.ofReal ‖cylindricalKernelRow K j z‖ ^ ((2 : ℕ) : ℝ) ≤ _
      rw [ENNReal.rpow_natCast]
      refine (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hrow) 2).trans_eq ?_
      have hmul (u : ℝ) : ENNReal.ofReal ((C : ℝ) * u) =
          (C : ℝ≥0∞) * ENNReal.ofReal u := by
        rw [ENNReal.ofReal_mul (p := (C : ℝ)) (show 0 ≤ (C : ℝ) from C.2),
          ENNReal.ofReal_coe_nnreal]
      rw [hmul, mul_pow,
        ← ENNReal.ofReal_pow (Real.rpow_nonneg hst _),
        ← Real.rpow_natCast (z.1 ^ (-γ)) 2, ← Real.rpow_mul hst,
        show -γ * ((2 : ℕ) : ℝ) = -2 * γ by push_cast; ring]
      have heq : e z.1 = ENNReal.ofReal (z.1 ^ (-2 * γ)) :=
        indicator_of_mem hz (fun s => ENNReal.ofReal (s ^ (-2 * γ)))
      rw [heq]
    · have hz' : z ∉ Prod.fst ⁻¹' Ioc a b := hz
      change ‖(Prod.fst ⁻¹' Ioc a b).indicator (cylindricalKernelRow K j) z‖ₑ ^ (2 : ℝ) ≤ _
      rw [indicator_of_notMem hz', enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
      exact zero_le
  have hInt : (∫⁻ z, ‖R z‖ₑ ^ (2 : ℝ) ∂μ) ≤ ((C : ℝ≥0∞) ^ (2 : ℕ) * v) * d ^ q := by
    calc
      _ ≤ ∫⁻ z, (C : ℝ≥0∞) ^ (2 : ℕ) * e z.1 ∂μ := lintegral_mono hpt
      _ ≤ _ := by
        have hmE : Measurable (fun z : ℝ × Torus2 => e z.1) := he.comp measurable_fst
        rw [lintegral_const_mul _ hmE, mul_assoc]
        exact mul_le_mul_right (lintegral_timeStrip_power_le ha hab hγ₀ hγ) _
  have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  calc
    _ = (∫⁻ z, ‖R z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hm, ENNReal.toReal_ofNat]
    _ ≤ (((C : ℝ≥0∞) ^ (2 : ℕ) * v) * d ^ q) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hInt hhalf
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hhalf, ENNReal.mul_rpow_of_nonneg _ _ hhalf,
        ← ENNReal.rpow_natCast (C : ℝ≥0∞) 2,
        ← ENNReal.rpow_mul (C : ℝ≥0∞), ← ENNReal.rpow_mul d,
        show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
      have hq : q * (1 / 2 : ℝ) = 1 / 2 - γ := by dsimp [q]; ring
      rw [hq]

private theorem aestronglyMeasurable_cylindricalKernelInitialRow
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {T : ℝ≥0} (hT : 0 < T)
    (hSmooth : KernelSmoothOnPositiveTails K T) (j : Fin (Module.finrank ℝ Y)) :
    AEStronglyMeasurable (cylindricalKernelRowOn K j 0 T) volume := by
  let r (n : ℕ) : ℝ := (T : ℝ) * (1 / 2 : ℝ) ^ n
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  have hr (n : ℕ) : r n ∈ Ioc (0 : ℝ) (T : ℝ) :=
    ⟨mul_pos hT' (pow_pos (by norm_num) n),
      mul_le_of_le_one_right hT'.le (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have hlim : Tendsto r atTop (𝓝 0) := by
    simpa only [r, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (T : ℝ)
  have hm (n : ℕ) : AEStronglyMeasurable (cylindricalKernelRowOn K j (r n) T) volume := by
    obtain ⟨U, _, hS, hK⟩ := hSmooth (r n) (hr n)
    let v : ℝ≥0 := ⟨r n, (hr n).1.le⟩
    have hvT : v ≤ T := NNReal.coe_le_coe.1 (hr n).2
    obtain ⟨F, hF⟩ := exists_cylindricalKernelSlabInput K j hvT hS hK
    exact (Lp.aestronglyMeasurable (F : Lp Y 2 _)).congr hF
  apply aestronglyMeasurable_of_tendsto_ae atTop hm
  refine ae_of_all _ fun z => ?_
  refine tendsto_const_nhds.congr' ?_
  by_cases hz : z ∈ (Prod.fst ⁻¹' Ioc (0 : ℝ) (T : ℝ) : Set (ℝ × Torus2))
  · have hz' : 0 < z.1 := hz.1
    filter_upwards [hlim.eventually (gt_mem_nhds hz')] with n hn
    have hn' : z ∈ (Prod.fst ⁻¹' Ioc (r n) (T : ℝ) : Set (ℝ × Torus2)) := ⟨hn, hz.2⟩
    simp only [cylindricalKernelRowOn, indicator_of_mem hz, indicator_of_mem hn']
  · refine Eventually.of_forall fun n => ?_
    have hn : z ∉ (Prod.fst ⁻¹' Ioc (r n) (T : ℝ) : Set (ℝ × Torus2)) :=
      fun hn => hz ⟨(hr n).1.trans hn.1, hn.2⟩
    simp only [cylindricalKernelRowOn, indicator_of_notMem hz, indicator_of_notMem hn]

/-- Positive-tail smoothness and the integrable power envelope imply
the actual initial-time row is in time-space `L²`. -/
theorem memLp_cylindricalKernelInitialRow_of_power
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {T : ℝ≥0} (hT : 0 < T)
    (hSmooth : KernelSmoothOnPositiveTails K T) (j : Fin (Module.finrank ℝ Y))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2) (C : ℝ≥0)
    (hC : ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ y, ‖K s y‖ ≤ (C : ℝ) * s ^ (-γ)) :
    MemLp (cylindricalKernelRowOn K j 0 T) 2 volume := by
  have hm := aestronglyMeasurable_cylindricalKernelInitialRow hT hSmooth j
  refine (eLpNorm_cylindricalKernelRowOn_le_power K j le_rfl T.coe_nonneg hγ₀ hγ
    C hm hC).trans_lt ?_
  have hν : (volume : Measure Torus2) univ ≠ ∞ := measure_ne_top _ _
  have hden : ENNReal.ofReal (1 - 2 * γ) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.div_ne_top hν hden)))
    (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)

/-- The difference from the closed initial input to its positive tail
is supported on the omitted strip, with the same power-law rate. -/
theorem edist_cylindricalKernelInitialInput_truncatedInput_le_power
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {T : ℝ≥0} {j : Fin (Module.finrank ℝ Y)}
    (hT : 0 < T) (hSmooth : KernelSmoothOnPositiveTails K T)
    (hF : MemLp (cylindricalKernelRowOn K j 0 T) 2 volume)
    {r γ : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2) (C : ℝ≥0)
    (hC : ∀ s ∈ Ioc (0 : ℝ) r, ∀ y, ‖K s y‖ ≤ (C : ℝ) * s ^ (-γ)) :
    edist (cylindricalKernelInitialInput hT hSmooth hF)
      (cylindricalKernelTruncatedInput hT hSmooth hF r) ≤
      (C : ℝ≥0∞) * ((volume : Measure Torus2) univ / ENNReal.ofReal (1 - 2 * γ)) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal r ^ (1 / 2 - γ : ℝ) := by
  let μ : Measure (ℝ × Torus2) := volume
  let f : Lp Y 2 μ := cylindricalKernelInitialInput hT hSmooth hF
  let g : Lp Y 2 μ := cylindricalKernelTruncatedInput hT hSmooth hF r
  have hf : f =ᵐ[μ] cylindricalKernelRowOn K j 0 T := hF.coeFn_toLp
  have hg : g =ᵐ[μ] cylindricalKernelRowOn K j r T := coe_cylindricalKernelTruncationLp hF hr
  have hd : ((f - g : Lp Y 2 μ) : (ℝ × Torus2) → Y) =ᵐ[μ]
      cylindricalKernelRowOn K j 0 r := by
    filter_upwards [Lp.coeFn_sub f g, hf, hg] with z hz hzf hzg
    rw [hz, Pi.sub_apply, hzf, hzg]
    let A : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc 0 (T : ℝ)
    let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc r (T : ℝ)
    let B : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc 0 r
    let F := cylindricalKernelRow K j
    change A.indicator F z - D.indicator F z = B.indicator F z
    by_cases hD : z ∈ D
    · have hA : z ∈ A := ⟨hr.trans_lt hD.1, hD.2⟩
      have hB : z ∉ B := fun hB => hD.1.not_ge hB.2
      rw [indicator_of_mem hA, indicator_of_mem hD, indicator_of_notMem hB, sub_self]
    · by_cases hB : z ∈ B
      · have hA : z ∈ A := ⟨hB.1, hB.2.trans hrT⟩
        rw [indicator_of_mem hA, indicator_of_notMem hD, indicator_of_mem hB, sub_zero]
      · have hA : z ∉ A := fun hA => hD ⟨lt_of_not_ge fun h => hB ⟨hA.1, h⟩, hA.2⟩
        rw [indicator_of_notMem hA, indicator_of_notMem hD, indicator_of_notMem hB, sub_zero]
  have hm := (Lp.aestronglyMeasurable (f - g)).congr hd
  change edist f g ≤ _
  rw [Lp.edist_def, eLpNorm_congr_ae ((Lp.coeFn_sub f g).symm.trans hd)]
  simpa only [sub_zero] using eLpNorm_cylindricalKernelRowOn_le_power K j le_rfl hr hγ₀ hγ C hm hC

/-- The cylindrical isometry transfers the omitted-strip rate to the
stochastic integrals in `L²(P)`. -/
theorem IsCylindricalWiener.edist_cylindricalIntegration_initial_truncated_le_power
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : Ω → ℝ → TestDual Y} [IsProbabilityMeasure P]
    (hW : IsCylindricalWiener 𝓕 P W)
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {T : ℝ≥0} {j : Fin (Module.finrank ℝ Y)}
    (hT : 0 < T) (hSmooth : KernelSmoothOnPositiveTails K T)
    (hF : MemLp (cylindricalKernelRowOn K j 0 T) 2 volume)
    {r γ : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2) (C : ℝ≥0)
    (hC : ∀ s ∈ Ioc (0 : ℝ) r, ∀ y, ‖K s y‖ ≤ (C : ℝ) * s ^ (-γ)) :
    edist (hW.cylindricalIntegration (cylindricalKernelInitialInput hT hSmooth hF))
      (hW.cylindricalIntegration (cylindricalKernelTruncatedInput hT hSmooth hF r)) ≤
      (C : ℝ≥0∞) * ((volume : Measure Torus2) univ / ENNReal.ofReal (1 - 2 * γ)) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal r ^ (1 / 2 - γ : ℝ) := by
  rw [LinearIsometry.edist_map]
  exact edist_cylindricalKernelInitialInput_truncatedInput_le_power
    hT hSmooth hF hr hrT hγ₀ hγ C hC

end YangMillsGlobal
