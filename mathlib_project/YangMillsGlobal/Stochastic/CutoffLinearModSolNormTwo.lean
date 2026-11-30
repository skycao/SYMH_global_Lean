/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffLinearJetMoments

import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.LocalAtTarget
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.SpaceTimeWordCalculus
import YangMillsGlobal.LocalTheory.WeightedSchauderAssembly
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.Stochastic.CylindricalLagBandSlabBoxes
import YangMillsGlobal.Stochastic.CylindricalKernelChaining
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.WickTimeHolder

/-! # Spatial and temporal moments of the covariant linear words -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

variable {n : ℕ} {𝔤 V Ω : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V

private theorem cutoffLinearWord_early_zero (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass)
    (hρ : I.ρ ∈ mollifierClass) (ϰ : ℝ) (ω : Ω) (m j : ℕ) (w : List (Option (Fin 2)))
    {t : ℝ} (ht : t ∈ Icc 0 I.T) (hEarly : t < (((2 : ℝ) ^ m)⁻¹) ^ 2) :
    spaceTimeDerivativeWord (yAct S) I.B I.T ((I.D ϰ ω m).ansatz.linear j) w t = 0 := by
  apply spaceTimeDerivativeWord_eq_zero_of_forall_Icc (a := (((2 : ℝ) ^ m)⁻¹) ^ 2) _ w
    t ht hEarly
  intro s _ hs
  funext x
  rw [cutoffLinear_eq_raw I hχ hρ]
  simp only [cutoffLinearConn, cutoffLinearHiggs,
    cutoffLinearBlock_eq_zero_of_early _ _ hρ m j hs.le, map_zero, add_zero, Pi.zero_apply]

/-- Internal. Every actual covariant word has a jointly measurable, sample-continuous
version on the closed cylinder, with equality on the whole cylinder almost surely. -/
theorem exists_joint_cutoffLinearWord (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m j : ℕ) (w : List (Option (Fin 2))) :
    ∃ X : Ω × (Icc 0 I.T × Torus2) → Y, StronglyMeasurable X ∧
      (∀ ω, Continuous fun z => X (ω, z)) ∧
      ∀ᵐ ω ∂I.P, ∀ z : Icc 0 I.T × Torus2,
        X (ω, z) = spaceTimeDerivativeWord (yAct S) I.B I.T
          ((I.D ϰ ω m).ansatz.linear j) w z.1 z.2 := by
  classical
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let Q := Icc (0 : ℝ) I.T × Torus2
  let f (ω : Ω) (z : Q) := spaceTimeDerivativeWord (yAct S) I.B I.T
    ((I.D ϰ ω m).ansatz.linear j) w z.1 z.2
  have hρ := hI.2.2.2.1
  have hB : LiftSmooth I.T I.B := hI.2.2.2.2.1.1.2.1.1
  have hf (z : Q) : AEStronglyMeasurable (fun ω => f ω z) I.P := by
    by_cases ht : 0 < (z.1 : ℝ)
    · obtain ⟨F, _, hF⟩ := exists_ae_cutoffLinearWord_rows I hχ hT₀ hκ hκ₁ hI m j w
        ⟨ht, z.1.2.2⟩ z.2
      exact (hI.2.1.stronglyMeasurable_cylindricalVectorIntegral F).aestronglyMeasurable.congr
        hF.symm
    · have hEarly : (z.1 : ℝ) < (((2 : ℝ) ^ m)⁻¹) ^ 2 :=
        (le_of_not_gt ht).trans_lt (by positivity)
      exact aestronglyMeasurable_const.congr (ae_of_all _ fun ω =>
        (congrFun (cutoffLinearWord_early_zero I hχ hρ ϰ ω m j w z.1.2 hEarly) z.2).symm)
  obtain ⟨_, _, hSamples⟩ := ae_cutoffLinearRealizations I hχ hT₀ hκ hκ₁ hI
  have hCont : ∀ᵐ ω ∂I.P, Continuous (f ω) := by
    filter_upwards [hSamples] with ω hω
    let g := spaceTimeDerivativeWord (yAct S) I.B I.T ((I.D ϰ ω m).ansatz.linear j) w
    let π : (ℝ × (Fin 2 → ℝ)) → (ℝ × Torus2) := Prod.map id torusProj
    have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
    let D := Icc (0 : ℝ) I.T ×ˢ (univ : Set Torus2)
    have hG : ContinuousOn (Function.uncurry g) D := by
      rw [continuousOn_iff_continuous_domRestrict]
      apply (hπ.restrictPreimage D).continuous_comp_iff.1
      let F (z : ℝ × (Fin 2 → ℝ)) := g z.1 (torusProj z.2)
      change Continuous ((π ⁻¹' D).domRestrict F)
      apply continuousOn_iff_continuous_domRestrict.1
      change ContinuousOn F (Icc 0 I.T ×ˢ univ)
      let δ := (((2 : ℝ) ^ m)⁻¹) ^ 2
      have hδ : 0 < δ := by dsimp [δ]; positivity
      have hPos := (contDiffOn_spaceTimeDerivativeWord (yAct S) hB (hω m j).1 w).continuousOn
      apply continuousOn_of_locally_continuousOn
      intro z hz
      by_cases h : 0 < z.1
      · refine ⟨Ioi 0 ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨h, mem_univ _⟩, ?_⟩
        exact hPos.mono fun v hv => ⟨⟨hv.2.1, hv.1.1.2⟩, hv.1.2⟩
      · refine ⟨Iio δ ×ˢ univ, isOpen_Iio.prod isOpen_univ,
          ⟨(le_of_not_gt h).trans_lt hδ, mem_univ _⟩, ?_⟩
        exact (continuousOn_const (c := (0 : Y))).congr fun v hv =>
          congrFun (cutoffLinearWord_early_zero I hχ hρ ϰ ω m j w hv.1.1 hv.2.1) (torusProj v.2)
    exact continuousOn_univ.mp (hG.comp
      (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd).continuousOn
      (fun z _ => ⟨z.1.2, mem_univ _⟩))
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense Q
  let : Countable D := hD.to_subtype
  let g (d : D) := (hf d).mk (fun ω => f ω d)
  have hgood : ∀ᵐ ω ∂I.P, Continuous (f ω) ∧ ∀ d : D, f ω d = g d ω :=
    hCont.and (ae_all_iff.2 fun d => (hf d).ae_eq_mk)
  obtain ⟨Z, hZ, hZm, hZ₀⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have hg {ω} (hω : ω ∉ Z) : Continuous (f ω) ∧ ∀ d : D, f ω d = g d ω :=
    not_not.mp (fun hn => hω (hZ hn))
  let F (ω : Ω) (z : Q) := if ω ∈ Z then 0 else f ω z
  have hFc (ω : Ω) : Continuous (F ω) := by
    by_cases hω : ω ∈ Z
    · simpa only [F, ite_eq_left hω] using (continuous_const (y := (0 : Y)))
    · simpa only [F, ite_eq_right hω] using (hg hω).1
  have hFd (d : D) : Measurable (fun ω => F ω d) := by
    have he : (fun ω => F ω d) = fun ω => if ω ∈ Z then 0 else g d ω := by
      funext ω
      dsimp only [F]
      by_cases hω : ω ∈ Z
      · simp only [ite_eq_left hω]
      · simp only [ite_eq_right hω, (hg hω).2 d]
    rw [he]
    exact Measurable.ite hZm measurable_const (hf d).measurable_mk
  have hFm (z : Q) : Measurable (fun ω => F ω z) := by
    obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1 (hd z)
    exact measurable_of_tendsto_metrizable (fun i => hFd ⟨v i, hv i⟩)
      (tendsto_pi_nhds.2 fun ω => ((hFc ω).tendsto z).comp hlim)
  have hX : Measurable (fun p : Ω × Q => F p.1 p.2) :=
    (measurable_uncurry_of_continuous_of_measurable hFc hFm).comp measurable_swap
  refine ⟨fun p => F p.1 p.2, hX.stronglyMeasurable, hFc, ?_⟩
  have hZae : ∀ᵐ ω ∂I.P, ω ∉ Z := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hZ₀
  exact hZae.mono fun _ hω _ => ite_eq_right hω

private theorem sqrt_word_moment_le {C d G V L p : ℝ}
    (hC : 0 ≤ C) (hd : 0 ≤ d) (hG : 0 ≤ G) (hV : 0 ≤ V) (hL : 0 ≤ L)
    (hVL : V ≤ 32 * L) (hp : 2 ≤ p) :
    Real.sqrt ((p + 2) * d * (V * (C * G ^ 2))) ≤
      (Real.sqrt (64 * d * C) + 1) * G * Real.sqrt p * Real.sqrt L := by
  have hp₀ : 0 ≤ p := by linarith
  have hpp : p + 2 ≤ 2 * p := by linarith
  calc
    _ ≤ Real.sqrt ((64 * d * C) * p * L * G ^ 2) := by
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ (2 * p) * d * ((32 * L) * (C * G ^ 2)) := by gcongr
        _ = _ := by ring
    _ = Real.sqrt (64 * d * C) * G * Real.sqrt p * Real.sqrt L := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hG,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      ring
    _ ≤ _ := by gcongr; linarith

/-- Internal. Uniform Gaussian moments of actual covariant words through order
thirteen, at fixed terminal points and on fixed terminal intervals. -/
theorem cutoffLinearWord_moments (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ C =>
      ∀ (m j : ℕ) (w : List (Option (Fin 2))), parabolicOrder w ≤ 13 →
        let U := fun ω t x => spaceTimeDerivativeWord (yAct S) I.B I.T
          ((I.D ϰ ω m).ansatz.linear j) w t x
        let N := (2 : ℝ) ^ j
        let K := C * I.T ^ (-deltaLossOf ϰ) * N ^ parabolicOrder w
        (∀ x, ∀ t ∈ Icc 0 I.T, ∀ p : ℝ, 2 ≤ p →
          eLpNorm (fun ω => U ω t x) (ENNReal.ofReal p) I.P ≤
            ENNReal.ofReal (K * Real.sqrt p)) ∧
        ∀ x a b, 0 ≤ a → a ≤ b → b ≤ I.T →
          (∀ᵐ ω ∂I.P, IntervalIntegrable (fun t => U ω t x) volume a b) ∧
          Integrable (fun ω => ∫ t in a..b, U ω t x) I.P ∧
          AEStronglyMeasurable (fun ω => ∫ t in a..b, U ω t x) I.P ∧
          ∀ p : ℝ, 2 ≤ p →
            eLpNorm (fun ω => ∫ t in a..b, U ω t x) (ENNReal.ofReal p) I.P ≤
              ENNReal.ofReal (K * Real.sqrt p * Real.sqrt ((b - a) * min (b - a) (N ^ 2)⁻¹))) := by
  unfold UniformBound
  filter_upwards [eventually_exists_cutoffLinearWord_rows_bound S hχ] with C₀ hRows
  obtain ⟨C, hC, hRows⟩ := hRows
  have hsmall : ∀ᶠ p : ℝ in 𝓝[>] (0 : ℝ), p ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
      with p hp hp'
    exact ⟨hp, hp'⟩
  filter_upwards [hsmall] with ϰ hϰ
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ₁ : kappaOf ϰ < 1 := pow_lt_one₀ hϰ.1.le hϰ.2 (by decide)
  let dimY : ℝ := Module.finrank ℝ Y
  have hdim : 0 ≤ dimY := by dsimp [dimY]; positivity
  let D := Real.sqrt (64 * dimY * C) + 1
  refine ⟨1 / 128, by norm_num, D, by dsimp [D]; positivity, ?_⟩
  intro Ω _ I hI m j w hw U N K
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let G := I.T ^ (-deltaLossOf ϰ) * N ^ parabolicOrder w
  let δ := (N ^ 2)⁻¹
  have hT : 0 < I.T := hI.2.2.1.1
  have hG : 0 ≤ G := by dsimp [G, N]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ, N]; positivity
  have hKG : K = D * G := by dsimp [K, G]; ring
  refine ⟨?_, ?_⟩
  · intro x t ht p hp
    by_cases h : 0 < t
    · obtain ⟨F, _, hSq, _, hMatch⟩ := hRows I le_rfl hκ hκ₁ hI m j w hw x
      rw [eLpNorm_congr_ae (hMatch t ⟨h, ht.2⟩)]
      refine (hI.2.1.eLpNorm_cylindricalVectorIntegral_le_of_cutoffRows (F t) hp
        (hSq t ht)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      rw [hKG]
      simpa only [one_mul, Real.sqrt_one, mul_one] using
        (sqrt_word_moment_le hC.le hdim hG (V := 1) (L := 1)
          zero_le_one zero_le_one (by norm_num) hp)
    · have hEarly : t < (((2 : ℝ) ^ m)⁻¹) ^ 2 :=
        (le_of_not_gt h).trans_lt (by positivity)
      have he : (fun ω => U ω t x) = 0 :=
        funext fun ω => congrFun (cutoffLinearWord_early_zero I hχ hI.2.2.2.1 ϰ ω m j w ht hEarly) x
      rw [he, eLpNorm_zero]
      exact zero_le
  · intro x a b ha hab hb
    obtain ⟨F, hCont, hSq, hSupport, hMatch⟩ := hRows I le_rfl hκ hκ₁ hI m j w hw x
    obtain ⟨X, hX, hFix, hXI⟩ := exists_wiener_lagRow_interval_moments hI.2.1 hT.le
      (R := 16 * δ) (M := C * G ^ 2) (by positivity) (by positivity) F hCont hSq hSupport
    obtain ⟨Z, hZ, _, hRep⟩ := exists_joint_cutoffLinearWord I hχ le_rfl hκ hκ₁ hI m j w
    let t₀ := projIcc (0 : ℝ) I.T hT.le
    let Z₀ (z : ℝ × Ω) := Z (z.2, (t₀ z.1, x))
    have hZ₀ : Measurable Z₀ := hZ.measurable.comp
      (measurable_snd.prodMk ((continuous_projIcc.measurable.comp measurable_fst).prodMk
        measurable_const))
    have hEq (t : ℝ) (ht : t ∈ Icc 0 I.T) : (fun ω => Z₀ (t, ω)) =ᵐ[I.P] fun ω => U ω t x := by
      have he : (t₀ t : ℝ) = t := by
        change (projIcc (0 : ℝ) I.T hT.le t : ℝ) = t
        rw [coe_projIcc, min_eq_right ht.2, max_eq_right ht.1]
      filter_upwards [hRep] with ω hω
      simpa only [U, Z₀, he] using hω (t₀ t, x)
    let η := volume.restrict (Ioc a b)
    have hPairs : ∀ᵐ t ∂η, ∀ᵐ ω ∂I.P, Z₀ (t, ω) = X (t, ω) := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
        with t ht
      have ht' : t ∈ Ioc 0 I.T := ⟨ha.trans_lt ht.1, ht.2.trans hb⟩
      have ht'' : t ∈ Icc 0 I.T := ⟨ht'.1.le, ht'.2⟩
      filter_upwards [hEq t ht'', hMatch t ht', hFix t ht''] with ω h1 h2 h3
      exact h1.trans (h2.trans h3.symm)
    have hFib : ∀ᵐ ω ∂I.P, (fun t => U ω t x) =ᵐ[η] fun t => X (t, ω) := by
      have hSwap :=
        (Measure.ae_ae_comm (μ := η) (ν := I.P) (measurableSet_eq_fun hZ₀ hX)).1 hPairs
      filter_upwards [hSwap, hRep] with ω hω he
      filter_upwards [hω, ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
        with t htx ht
      have htc : (t₀ t : ℝ) = t := by
        change (projIcc (0 : ℝ) I.T hT.le t : ℝ) = t
        rw [coe_projIcc, min_eq_right (ht.2.trans hb), max_eq_right (ha.trans ht.1.le)]
      have hZeq : Z₀ (t, ω) = U ω t x := by
        simpa only [Z₀, U, htc] using he (t₀ t, x)
      exact hZeq.symm.trans htx
    obtain ⟨hPaths, hInt, _, hMom⟩ := hXI ha hab hb
    have hAe : (fun ω => ∫ t in a..b, U ω t x) =ᵐ[I.P] fun ω => ∫ t in a..b, X (t, ω) := by
      filter_upwards [hFib] with ω hω
      simp only [intervalIntegral.integral_of_le hab]
      exact integral_congr_ae hω
    have hInt' := hInt.congr hAe.symm
    refine ⟨?_, hInt', hInt'.aestronglyMeasurable, fun p hp => ?_⟩
    · filter_upwards [hFib, hPaths] with ω he hw'
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hw' ⊢
      exact hw'.1.congr he.symm
    · rw [eLpNorm_congr_ae hAe]
      refine (hMom p hp).trans ?_
      apply ENNReal.ofReal_le_ofReal
      rw [hKG]
      have hlen := sub_nonneg.mpr hab
      have hmin : min (b - a) (2 * (16 * δ)) ≤ 32 * min (b - a) δ := by
        rw [mul_min_of_nonneg _ _ (by norm_num : 0 ≤ (32 : ℝ))]
        exact le_min ((min_le_left _ _).trans (le_mul_of_one_le_left hlen (by norm_num)))
          ((min_le_right _ _).trans_eq (by ring))
      exact sqrt_word_moment_le hC.le hdim hG
        (mul_nonneg hlen (le_min hlen (by positivity))) (mul_nonneg hlen (le_min hlen hδ))
        ((mul_le_mul_of_nonneg_left hmin hlen).trans_eq (by ring)) hp

private theorem eLpNorm_rpow_eq_lintegral {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] {ν : Measure A} {f : A → E} {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp : p ≠ ⊤) (hf : AEStronglyMeasurable f ν) :
    eLpNorm f p ν ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂ν := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp hf, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ (ENNReal.toReal_pos hp₀ hp).ne', ENNReal.rpow_one]

private theorem eLpNorm_spatial_integral_le
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Torus2 × Ω → E} (hX : Measurable X) {p r : ℝ≥0∞} (hr : 0 < r) (hrp : r ≤ p)
    (hp : p ≠ ⊤) {C : ℝ≥0∞} (hC : ∀ x, eLpNorm (fun ω => X (x, ω)) p P ≤ C) :
    eLpNorm (fun ω => eLpNorm (fun x => X (x, ω)) r volume) p P ≤
      C * (volume (univ : Set Torus2)) ^ (1 / r.toReal) := by
  let G (ω : Ω) := eLpNorm (fun x => X (x, ω)) r volume
  let H (ω : Ω) := eLpNorm (fun x => X (x, ω)) p volume
  let v := volume (univ : Set Torus2)
  let q := p.toReal
  let δ := 1 / r.toReal - 1 / q
  have hp₀ : p ≠ 0 := (hr.trans_le hrp).ne'
  have hq : 0 < q := ENNReal.toReal_pos hp₀ hp
  have hrt : r ≠ ⊤ := ne_top_of_le_ne_top hp hrp
  have hv : v ≠ ⊤ := measure_ne_top _ _
  have hv₀ : v ≠ 0 := by
    dsimp only [v]
    rw [torus_volume_univ]
    positivity
  have hδ : 0 ≤ δ := sub_nonneg.mpr
    (one_div_le_one_div_of_le (ENNReal.toReal_pos hr.ne' hrt) (ENNReal.toReal_mono hp hrp))
  have hXSpace (ω : Ω) : Measurable (fun x => X (x, ω)) :=
    hX.comp (measurable_id.prodMk measurable_const)
  have hXProb (x : Torus2) : Measurable (fun ω => X (x, ω)) :=
    hX.comp (measurable_const.prodMk measurable_id)
  have hNorm {s : ℝ≥0∞} (hs₀ : s ≠ 0) (hs : s ≠ ⊤) : Measurable
      (fun ω => eLpNorm (fun x => X (x, ω)) s volume) := by
    have he : (fun ω => eLpNorm (fun x => X (x, ω)) s volume) =
        fun ω => (∫⁻ x : Torus2, ‖X (x, ω)‖ₑ ^ s.toReal) ^ (1 / s.toReal) := by
      funext ω
      exact eLpNorm_eq_lintegral_rpow_enorm_toReal hs₀ hs (hXSpace ω).aestronglyMeasurable
    rw [he]
    exact (((hX.comp measurable_swap).enorm.pow_const _).lintegral_prod_right').pow_const _
  have hH : eLpNorm H p P ≤ C * v ^ (1 / q) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp (hNorm hp₀ hp).aestronglyMeasurable]
    change (∫⁻ ω, H ω ^ q ∂P) ^ (1 / q) ≤ _
    have hInt : (∫⁻ ω, H ω ^ q ∂P) ≤ C ^ q * v := by
      calc
        _ = ∫⁻ ω, ∫⁻ x : Torus2, ‖X (x, ω)‖ₑ ^ q ∂volume ∂P :=
          lintegral_congr fun ω => eLpNorm_rpow_eq_lintegral hp₀ hp (hXSpace ω).aestronglyMeasurable
        _ = ∫⁻ x : Torus2, ∫⁻ ω, ‖X (x, ω)‖ₑ ^ q ∂P ∂volume :=
          lintegral_lintegral_swap ((hX.comp measurable_swap).enorm.pow_const q).aemeasurable
        _ ≤ ∫⁻ _ : Torus2, C ^ q := lintegral_mono fun x =>
          (eLpNorm_rpow_eq_lintegral hp₀ hp (hXProb x).aestronglyMeasurable).symm.le.trans
            (ENNReal.rpow_le_rpow (hC x) hq.le)
        _ = _ := lintegral_const _
    refine (ENNReal.rpow_le_rpow hInt (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      one_div, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one]
  have hGH (ω : Ω) : G ω ≤ v ^ δ * H ω := by
    rw [mul_comm]
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hrp (hXSpace ω).aestronglyMeasurable
  calc
    _ ≤ eLpNorm (fun ω => v ^ δ * H ω) p P :=
      eLpNorm_mono_enorm_ae (g := fun ω => v ^ δ * H ω) (hNorm hr.ne' hrt).aestronglyMeasurable
        (ae_of_all _ fun ω => by simpa only [enorm_eq_self] using hGH ω)
    _ = v ^ δ * eLpNorm H p P := eLpNorm_const_mul_ennreal (hNorm hp₀ hp).aestronglyMeasurable
    _ ≤ v ^ δ * (C * v ^ (1 / q)) := mul_le_mul' le_rfl hH
    _ = _ := by
      rw [mul_left_comm, ← ENNReal.rpow_add _ _ hv₀ hv, sub_add_cancel]

private theorem sqrt_lag_width_le {d R β : ℝ} (hd : 0 ≤ d) (hR : 0 < R)
    (hβ : 1 / 2 ≤ β) (hβ' : β ≤ 1) :
    Real.sqrt (d * min d R) ≤ d ^ β * R ^ (1 - β) := by
  rcases hd.eq_or_lt with h | hd
  · subst d
    have hβ₀ : β ≠ 0 := by linarith
    simp [Real.zero_rpow hβ₀]
  have hm := lt_min hd hR
  have hm' : min d R ≤ d ^ (2 * β - 1) * R ^ (2 * (1 - β)) := by
    calc
      _ = (min d R) ^ ((2 * β - 1) + 2 * (1 - β)) := by
        rw [show (2 * β - 1) + 2 * (1 - β) = 1 by ring, Real.rpow_one]
      _ = _ := Real.rpow_add hm _ _
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hm.le (min_le_left _ _) (by linarith))
        (Real.rpow_le_rpow hm.le (min_le_right _ _) (by linarith)) (by positivity) (by positivity)
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hm' hd.le)).trans_eq ?_
  rw [show d * (d ^ (2 * β - 1) * R ^ (2 * (1 - β))) =
    (d ^ (1 : ℝ) * d ^ (2 * β - 1)) * R ^ (2 * (1 - β)) by rw [Real.rpow_one]; ring,
    ← Real.rpow_add hd, Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hd.le, ← Real.rpow_mul hR.le]
  congr 2 <;> ring

/-- Internal. A covariant word has measurable negative temporal norms. The
moment bound retains the lag-width power for any pair of admissible primitive exponents. -/
theorem cutoffLinearWord_timeReg_moments (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ C =>
      ∀ (m j : ℕ) (w : List (Option (Fin 2))), parabolicOrder w ≤ 13 →
      ∀ (γ β p : ℝ) (r : ℝ≥0∞), 0 < γ → γ < 1 → 1 / 2 ≤ β → β ≤ 1 →
        p⁻¹ < β - γ → 2 ≤ p → 1 ≤ r → r ≤ ENNReal.ofReal p →
        let U := fun ω => timeRegLrENorm I.T (γ - 1) r
          (spaceTimeDerivativeWord (yAct S) I.B I.T ((I.D ϰ ω m).ansatz.linear j) w)
        let N := (2 : ℝ) ^ j
        let K := C * I.T ^ (-deltaLossOf ϰ) * N ^ parabolicOrder w * Real.sqrt p *
          ((N ^ 2)⁻¹) ^ (1 - β)
        AEMeasurable U I.P ∧
          eLpNorm U (ENNReal.ofReal p) I.P ≤
            12 * (ENNReal.ofReal K * (volume (univ : Set Torus2)) ^ (1 / r.toReal)) *
              (1 - ((2 : ℝ≥0∞)⁻¹) ^ (β - γ - p⁻¹))⁻¹) := by
  unfold UniformBound at *
  filter_upwards [cutoffLinearWord_moments S hχ] with C₀ hMom
  have hsmall : ∀ᶠ p : ℝ in 𝓝[>] (0 : ℝ), p ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
      with p hp hp'
    exact ⟨hp, hp'⟩
  filter_upwards [hMom, hsmall] with ϰ h hϰ
  obtain ⟨T₀, hT₀, C, hC, hWord⟩ := h
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ₁ : kappaOf ϰ < 1 := pow_lt_one₀ hϰ.1.le hϰ.2 (by decide)
  refine ⟨T₀, hT₀, C, hC, ?_⟩
  intro Ω _ I hI m j w hw γ β p r hγ hγ' hβ hβ' hgap hp hr hrp U N K
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have hT : 0 < I.T := hI.2.2.1.1
  have hT' : I.T ≤ 1 := hI.2.2.1.2.trans (hT₀.2.trans (by norm_num))
  let P (ω : Ω) := spaceTimeDerivativeWord (yAct S) I.B I.T
    ((I.D ϰ ω m).ansatz.linear j) w
  let z := projIcc (0 : ℝ) I.T hT.le
  obtain ⟨X, hX, hc, he⟩ := exists_joint_cutoffLinearWord I hχ hT₀.2 hκ hκ₁ hI m j w
  let Q (t : ℝ) (x : Torus2) (ω : Ω) := X (ω, (z t, x))
  have hQ : Measurable (fun u : (ℝ × Torus2) × Ω => Q u.1.1 u.1.2 u.2) :=
    hX.measurable.comp (measurable_snd.prodMk
      ((continuous_projIcc.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)))
  have hEq : ∀ᵐ ω ∂I.P, ∀ t ∈ Ioc 0 I.T, (fun x => Q t x ω) = P ω t := by
    filter_upwards [he] with ω hω t ht
    have hz : (z t : ℝ) = t := by
      change (projIcc (0 : ℝ) I.T hT.le t : ℝ) = t
      rw [coe_projIcc, min_eq_right ht.2, max_eq_right ht.1.le]
    funext x
    simpa only [Q, P, hz] using hω (z t, x)
  have hCont (ω : Ω) (x : Torus2) : Continuous (fun t => Q t x ω) :=
    (hc ω).comp (continuous_projIcc.prodMk continuous_const)
  have hInt (x : Torus2) : ∀ᵐ ω ∂I.P, IntervalIntegrable (fun t => Q t x ω) volume 0 I.T :=
    ae_of_all _ fun ω => (hCont ω x).intervalIntegrable _ _
  let M := ENNReal.ofReal K * (volume (univ : Set Torus2)) ^ (1 / r.toReal)
  have hInc (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ I.T) :
      eLpNorm (fun ω => eLpNorm (fun x => ∫ u in s..t, Q u x ω) r volume)
        (ENNReal.ofReal p) I.P ≤ M * ENNReal.ofReal ((t - s) ^ β) := by
    let Z (v : Torus2 × Ω) := ∫ u in s..t, Q u v.1 v.2
    have hZ : Measurable Z := by
      have hM : Measurable (fun v : (Torus2 × Ω) × ℝ => Q v.2 v.1.1 v.1.2) :=
        hQ.comp ((measurable_snd.prodMk
          (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst))
      simpa only [Z, intervalIntegral.integral_of_le hst] using
        (hM.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc s t))).measurable
    have hZv (x : Torus2) : (fun ω => Z (x, ω)) =ᵐ[I.P]
        fun ω => ∫ u in s..t, P ω u x := by
      filter_upwards [hEq] with ω hω
      rw [show Z (x, ω) = ∫ u in s..t, Q u x ω from rfl,
        intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu =>
        congrFun (hω u ⟨hs.trans_lt hu.1, hu.2.trans ht⟩) x
    have hP (x : Torus2) : eLpNorm (fun ω => Z (x, ω)) (ENNReal.ofReal p) I.P ≤
        ENNReal.ofReal K * ENNReal.ofReal ((t - s) ^ β) := by
      rw [eLpNorm_congr_ae (hZv x), ← ENNReal.ofReal_mul (by dsimp [K, N]; positivity)]
      refine ((hWord I hI m j w hw).2 x s t hs hst ht).2.2.2 p hp |>.trans ?_
      apply ENNReal.ofReal_le_ofReal
      have hS := sqrt_lag_width_le (R := (N ^ 2)⁻¹) (sub_nonneg.mpr hst)
        (by dsimp [N]; positivity) hβ hβ'
      have hFactor : 0 ≤ C * I.T ^ (-deltaLossOf ϰ) * N ^ parabolicOrder w * Real.sqrt p := by
        dsimp [N]
        positivity
      exact (mul_le_mul_of_nonneg_left hS hFactor).trans_eq (by dsimp [K]; ring)
    exact (eLpNorm_spatial_integral_le hZ (zero_lt_one.trans_le hr) hrp ENNReal.ofReal_ne_top
      hP).trans_eq (by dsimp [M]; ac_rfl)
  have hAe : (fun ω => timeRegLrENorm I.T (γ - 1) r (fun t x => Q t x ω)) =ᵐ[I.P] U := by
    filter_upwards [hEq] with ω hω
    exact timeRegLrENorm_congr_of_neg r (by linarith) hω
  obtain ⟨hm, hN⟩ := eLpNorm_timeRegLrENorm_le_of_interval_moments hT hT' hγ hγ'
    (by linarith) hgap hr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrp) hQ hInt hInc
  exact ⟨hm.aemeasurable.congr hAe, (eLpNorm_congr_ae hAe.symm).le.trans hN⟩

private theorem abs_norm_sub_norm_le_integral_of_skew_path
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f f' A : ℝ → E} {g : ℝ → ℝ} (hg : Continuous g)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hA : ∀ t, inner ℝ (f t) (A t) = 0)
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1, ‖f' t + A t‖ ≤ g t) :
    |‖f 1‖ - ‖f 0‖| ≤ ∫ t in (0 : ℝ)..1, g t := by
  let F (ε t : ℝ) := Real.sqrt (inner ℝ (f t) (f t) + ε)
  have hlim : Tendsto (fun ε => ‖F ε 1 - F ε 0‖) (𝓝[>] (0 : ℝ))
      (𝓝 |‖f 1‖ - ‖f 0‖|) := by
    have hc : Continuous (fun ε => ‖F ε 1 - F ε 0‖) :=
      ((Real.continuous_sqrt.comp (continuous_const.add continuous_id)).sub
        (Real.continuous_sqrt.comp (continuous_const.add continuous_id))).norm
    have ht : Tendsto (fun ε => ‖F ε 1 - F ε 0‖) (𝓝[>] (0 : ℝ))
        (𝓝 ‖F 0 1 - F 0 0‖) := hc.continuousWithinAt
    simpa [F, real_inner_self_eq_norm_sq] using ht
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  let H (t : ℝ) := F ε t - F ε 0
  let D (t : ℝ) := inner ℝ (f t) (f' t + A t) / F ε t
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt H (D t) (Icc 0 1) t := by
    have hs : 0 < inner ℝ (f t) (f t) + ε := by rw [real_inner_self_eq_norm_sq]; positivity
    refine ((((hf t ht).inner ℝ (hf t ht)).add_const ε).sqrt hs.ne' |>.sub_const
      (F ε 0)).congr_deriv ?_
    dsimp only [D, F]
    have he : inner ℝ (f' t) (f t) = inner ℝ (f t) (f' t) := real_inner_comm _ _
    simp only [inner_add_right, hA, add_zero, he]
    ring
  have hBound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖D t‖ ≤ g t := by
    have hs : 0 < F ε t := by
      dsimp only [F]
      rw [real_inner_self_eq_norm_sq]
      positivity
    have hfs : ‖f t‖ ≤ F ε t := by
      dsimp only [F]
      rw [real_inner_self_eq_norm_sq, ← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (by rw [Real.sq_sqrt (sq_nonneg _)]; linarith)
    dsimp only [D]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hfs (hgrad t (Ico_subset_Icc_self ht)) (norm_nonneg _) hs.le).trans_eq
        (mul_comm _ _))
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := H) (f' := D) (B := fun t => ∫ u in (0 : ℝ)..t, g u) (B' := g)
    (a := 0) (b := 1) ?_ ?_ ?_ ?_ hBound ⟨zero_le_one, le_rfl⟩
  · exact fun t ht => (hD t ht).continuousWithinAt
  · exact fun t ht =>
      (hD t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  · simp [H]
  · exact fun t => (hg.integral_hasStrictDerivAt 0 t).hasDerivAt

private theorem eLpNorm_intervalIntegral_unit_le_of_point {P : Measure Ω} [SFinite P]
    {G : Ω × ℝ → ℝ} (hG : Measurable G) {p L : ℝ} (hp : 1 ≤ p)
    (hPoint : ∀ t ∈ Ioc (0 : ℝ) 1, eLpNorm (fun ω => G (ω, t)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal L) :
    eLpNorm (fun ω => ∫ t in (0 : ℝ)..1, G (ω, t)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal L := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  let q := ENNReal.ofReal p
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hq : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀).ne'
  have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hs (ω : Ω) : Measurable (fun t => G (ω, t)) :=
    hG.comp (measurable_const.prodMk measurable_id)
  have hJ (ω : Ω) :
      ‖∫ t, G (ω, t) ∂μ‖ₑ ≤ eLpNorm (fun t => G (ω, t)) q μ := by
    exact (enorm_integral_le_lintegral_enorm _).trans
      (lintegral_enorm_le_eLpNorm_one.trans
        (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.one_le_ofReal.mpr hp)))
  have hM : StronglyMeasurable (fun ω => ∫ t, G (ω, t) ∂μ) :=
    hG.stronglyMeasurable.integral_prod_right'
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq hqt hM.aestronglyMeasurable]
  have hin : (∫⁻ ω, ‖∫ t, G (ω, t) ∂μ‖ₑ ^ q.toReal ∂P) ≤ (ENNReal.ofReal L) ^ q.toReal := by
    calc
      _ ≤ ∫⁻ ω, eLpNorm (fun t => G (ω, t)) q μ ^ q.toReal ∂P :=
        lintegral_mono fun ω => ENNReal.rpow_le_rpow (hJ ω) ENNReal.toReal_nonneg
      _ = ∫⁻ ω, ∫⁻ t, ‖G (ω, t)‖ₑ ^ q.toReal ∂μ ∂P := lintegral_congr fun ω =>
        eLpNorm_rpow_eq_lintegral hq hqt (hs ω).aestronglyMeasurable
      _ = ∫⁻ t, ∫⁻ ω, ‖G (ω, t)‖ₑ ^ q.toReal ∂P ∂μ :=
        lintegral_lintegral_swap (hG.enorm.pow_const _).aemeasurable
      _ ≤ ∫⁻ _, (ENNReal.ofReal L) ^ q.toReal ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
        have htM : Measurable (fun ω => G (ω, t)) :=
          hG.comp (measurable_id.prodMk measurable_const)
        rw [← eLpNorm_rpow_eq_lintegral hq hqt htM.aestronglyMeasurable]
        exact ENNReal.rpow_le_rpow (hPoint t ht) ENNReal.toReal_nonneg
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.rpow_le_rpow hin (by positivity)).trans_eq (by
    rw [← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ (ENNReal.toReal_pos hq hqt).ne',
      ENNReal.rpow_one])

private theorem hasDerivWithinAt_cutoffLinearWord_time (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    {ϰ : ℝ} {ω : Ω} {m j : ℕ} (w : List (Option (Fin 2)))
    (hB : LiftSmooth I.T I.B) (hφ : LiftSmooth I.T ((I.D ϰ ω m).ansatz.linear j))
    (y : Fin 2 → ℝ) {t : ℝ} (ht : t ∈ Icc 0 I.T) :
    let W := spaceTimeDerivativeWord (yAct S) I.B I.T ((I.D ϰ ω m).ansatz.linear j)
    HasDerivWithinAt (fun s => W w s (torusProj y)) (W (none :: w) t (torusProj y))
      (Icc 0 I.T) t := by
  intro W
  let δ := (((2 : ℝ) ^ m)⁻¹) ^ 2
  by_cases h : 0 < t
  · have hU := (contDiffOn_spaceTimeDerivativeWord (yAct S) hB hφ w).differentiableOn (by simp)
    have hLine : HasDerivAt (fun s => (s, y)) (1, 0) t := by
      simpa using (hasFDerivAt_prodMk_left (𝕜 := ℝ) t y).hasDerivAt
    have hMaps : MapsTo (fun s => (s, y)) (Ioc 0 I.T) (Ioc 0 I.T ×ˢ univ) :=
      fun s hs => ⟨hs, mem_univ _⟩
    have hD := (hU (t, y) ⟨⟨h, ht.2⟩, mem_univ _⟩).hasFDerivWithinAt.comp_hasDerivWithinAt
      t hLine.hasDerivWithinAt hMaps
    change HasDerivWithinAt (fun s => W w s (torusProj y)) _ (Ioc 0 I.T) t at hD
    change HasDerivWithinAt (fun s => W w s (torusProj y))
      (derivWithin (fun s => W w s (torusProj y)) (Ioc 0 I.T) t) (Icc 0 I.T) t
    rw [hD.derivWithin (uniqueDiffOn_Ioc 0 I.T t ⟨h, ht.2⟩)]
    apply hD.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)]
      with s hs hs'
    exact ⟨hs', hs.2⟩
  · have hδ : t < δ := (le_of_not_gt h).trans_lt (by dsimp [δ]; positivity)
    rw [show W (none :: w) t (torusProj y) = 0 from congrFun
      (cutoffLinearWord_early_zero I hχ hρ ϰ ω m j (none :: w) ht hδ) _]
    refine (hasDerivWithinAt_const t (Icc 0 I.T) (0 : Y)).congr_of_eventuallyEq_of_mem ?_ ht
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
      with s hs hs'
    exact congrFun (cutoffLinearWord_early_zero I hχ hρ ϰ ω m j w hs hs') _

private theorem hasDerivAt_cutoffLinearWord_spatial (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    {ϰ : ℝ} {ω : Ω} {m j : ℕ} (w : List (Option (Fin 2)))
    (hB : LiftSmooth I.T I.B) (hφ : LiftSmooth I.T ((I.D ϰ ω m).ansatz.linear j))
    {t : ℝ} (ht : t ∈ Icc 0 I.T) (x δ : Fin 2 → ℝ) (r : ℝ) :
    let W := spaceTimeDerivativeWord (yAct S) I.B I.T ((I.D ϰ ω m).ansatz.linear j)
    HasDerivAt (fun u => W w t (torusProj (x + u • δ)))
      (∑ i : Fin 2, δ i • torusPartial i (W w t) (torusProj (x + r • δ))) r := by
  intro W
  by_cases h : 0 < t
  · let F := W w t ∘ torusProj
    have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
      (contDiffOn_spaceTimeDerivativeWord (yAct S) hB hφ w).comp_contDiff
        (contDiff_const.prodMk contDiff_id) (fun _ => ⟨⟨h, ht.2⟩, mem_univ _⟩)
    have h₁ := hF.differentiable (by simp) (x + r • δ)
    have hLine : HasDerivAt (fun u : ℝ => x + u • δ) δ r := by
      simpa using ((hasDerivAt_id r).smul_const δ).const_add x
    refine (h₁.hasFDerivAt.comp_hasDerivAt r hLine).congr_deriv ?_
    have hδ : (∑ i, δ i • (Pi.single i (1 : ℝ) : Fin 2 → ℝ)) = δ := by
      funext i
      fin_cases i <;> simp [Pi.single_apply]
    simp_rw [torusPartial_torusProj h₁, ← map_smul]
    rw [← map_sum, hδ]
  · have hδ : t < (((2 : ℝ) ^ m)⁻¹) ^ 2 := (le_of_not_gt h).trans_lt (by positivity)
    change HasDerivAt (fun u => W w t (torusProj (x + u • δ)))
      (∑ i, δ i • torusPartial i (W w t) (torusProj (x + r • δ))) r
    rw [show W w t = 0 from cutoffLinearWord_early_zero I hχ hρ ϰ ω m j w ht hδ]
    simpa [torusPartial] using hasDerivAt_const r (0 : Y)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem eLpNorm_real_mul_norm_le {P : Measure Ω} {f : Ω → Y} {p : ℝ≥0∞}
    (hf : AEStronglyMeasurable f P) {a C : ℝ} (ha : 0 ≤ a)
    (hC : eLpNorm f p P ≤ ENNReal.ofReal C) :
    eLpNorm (fun ω => a * ‖f ω‖) p P ≤ ENNReal.ofReal (a * C) := by
  rw [show (fun ω => a * ‖f ω‖) = a • (fun ω => ‖f ω‖) from rfl, eLpNorm_const_smul,
    Real.enorm_of_nonneg ha, eLpNorm_norm _ hf, ENNReal.ofReal_mul ha]
  exact mul_le_mul_right hC _

/-- Internal. Weight the parabolic box supremum and bound the numerical chaining factors. -/
private theorem exists_terminal_box_constant :
    ∃ K > (0 : ℝ), ∀ {κ N T A p : ℝ}, 0 < κ → κ ≤ 1 → 1 ≤ N → 0 < T → T ≤ 1 →
      0 ≤ A → 8 / κ ≤ p →
      let r := (N ^ 2)⁻¹
      ENNReal.ofReal (N ^ (-κ)) *
        (ENNReal.ofReal ((T / r + 1) * ((2 * Real.pi + 1) ^ 2 / r))) ^ p⁻¹ *
        (ENNReal.ofReal (2 * (A + A)) * (2 : ℝ≥0∞) ^ (4 / p) *
          (1 - (2 : ℝ≥0∞) ^ (4 / p - 1))⁻¹ + ENNReal.ofReal A) ≤
        ENNReal.ofReal (K * A * N ^ (-κ / 2)) := by
  let H : ℝ := 2 * (2 * Real.pi + 1) ^ 2
  have hH : 1 ≤ H := by
    have hπ : 1 ≤ 2 * Real.pi + 1 := by linarith [Real.pi_pos]
    exact (one_le_pow₀ hπ).trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
  let D : ℝ≥0∞ := (1 - (2 : ℝ≥0∞) ^ (-(1 / 2) : ℝ))⁻¹
  have hD : D ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt
    (ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))).ne'
  let K := H * (8 * D.toReal + 1)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro κ N T A p hκ hκ₁ hN hT hT₁ hA hp r
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hp₈ : 8 ≤ p := ((le_div_iff₀ hκ).2 (by nlinarith)).trans hp
  have hp₀ : 0 < p := (by norm_num : (0 : ℝ) < 8).trans_le hp₈
  have hdiv : 4 / p ≤ κ / 2 := (div_le_iff₀ hp₀).2 (by
    have h := (div_le_iff₀ hκ).1 hp
    nlinarith)
  have hdiv' : 4 / p ≤ 1 / 2 := hdiv.trans (by linarith)
  have hPow : (2 : ℝ≥0∞) ^ (4 / p) ≤ 2 := by
    simpa only [ENNReal.rpow_one] using
      ENNReal.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
        (hdiv'.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hInv : (1 - (2 : ℝ≥0∞) ^ (4 / p - 1))⁻¹ ≤ D :=
    ENNReal.inv_le_inv' (tsub_le_tsub_left
      (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith only [hdiv'] : 4 / p - 1 ≤ -(1 / 2 : ℝ))) 1)
  have hLocal : ENNReal.ofReal (2 * (A + A)) * (2 : ℝ≥0∞) ^ (4 / p) *
      (1 - (2 : ℝ≥0∞) ^ (4 / p - 1))⁻¹ + ENNReal.ofReal A ≤
        ENNReal.ofReal ((8 * D.toReal + 1) * A) := by
    refine (add_le_add (mul_le_mul' (mul_le_mul' le_rfl hPow) hInv) le_rfl).trans_eq ?_
    rw [← ENNReal.ofReal_toReal hD, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) hA]
    congr 1
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    ring
  have hCount : (T / r + 1) * ((2 * Real.pi + 1) ^ 2 / r) ≤ H * N ^ 4 := by
    have hN₂ : 1 ≤ N ^ 2 := one_le_pow₀ hN
    simp only [r, div_inv_eq_mul]
    exact (mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_of_le_one_left (sq_nonneg N) hT₁) hN₂) (by positivity)).trans_eq
      (by dsimp [H]; ring)
  have hBox : (ENNReal.ofReal ((T / r + 1) * ((2 * Real.pi + 1) ^ 2 / r))) ^ p⁻¹ ≤
      ENNReal.ofReal (H * N ^ (4 / p)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by dsimp [r]; positivity) (inv_nonneg.mpr hp₀.le)]
    apply ENNReal.ofReal_le_ofReal
    refine (Real.rpow_le_rpow (by dsimp [r]; positivity) hCount (inv_nonneg.mpr hp₀.le)).trans ?_
    rw [Real.mul_rpow (zero_le_one.trans hH) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hNp.le, show (↑(4 : ℕ) : ℝ) * p⁻¹ = 4 / p by norm_num [div_eq_mul_inv]]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hH
      (inv_le_one_of_one_le₀ ((by norm_num : (1 : ℝ) ≤ 8).trans hp₈))
  refine (mul_le_mul' (mul_le_mul' le_rfl hBox) hLocal).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : N ^ (-κ) * (H * N ^ (4 / p)) * ((8 * D.toReal + 1) * A) =
      K * A * N ^ (-κ + 4 / p) := by rw [Real.rpow_add hNp]; dsimp [K]; ring
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hN (by linarith)) (by dsimp [K]; positivity)

/-- Internal. The spatial word supremum obtained by chaining in parabolic boxes has
the dyadic gain (N^{-kappa/2}) after weighting by (N^{-kappa}). -/
theorem cutoffLinearWord_spatial_moments (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ C =>
      ∀ (m j : ℕ) (w : List (Option (Fin 2))), parabolicOrder w ≤ 11 →
        let N := (2 : ℝ) ^ j
        let U := fun ω => ENNReal.ofReal (N ^ (-kappaOf ϰ)) *
          weightedWordSup (yAct S) I.B I.T 0 ((I.D ϰ ω m).ansatz.linear j) w
        AEMeasurable U I.P ∧ ∀ p : ℝ, 8 / kappaOf ϰ ≤ p →
          eLpNorm U (ENNReal.ofReal p) I.P ≤ ENNReal.ofReal
            (C * I.T ^ (-deltaLossOf ϰ) * N ^ parabolicOrder w * Real.sqrt p *
              N ^ (-kappaOf ϰ / 2))) := by
  unfold UniformBound
  filter_upwards [cutoffLinearWord_moments S hχ] with C₀ hWord
  have hsmall : ∀ᶠ p : ℝ in 𝓝[>] (0 : ℝ), p ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
      with p hp hp'
    exact ⟨hp, hp'⟩
  filter_upwards [hWord, hsmall] with ϰ h hϰ
  obtain ⟨T₀, hT₀, C, hC, hMom⟩ := h
  obtain ⟨K, hK, hChain⟩ := exists_terminal_box_constant
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ₁ : kappaOf ϰ < 1 := pow_lt_one₀ hϰ.1.le hϰ.2 (by decide)
  refine ⟨T₀, hT₀, K * C, mul_pos hK hC, ?_⟩
  intro Ω _ I hI m j w hw N U
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have hT : 0 < I.T := hI.2.2.1.1
  have hT₁ : I.T ≤ 1 := hI.2.2.1.2.trans (hT₀.2.trans (by norm_num))
  have hB : LiftSmooth I.T I.B := hI.2.2.2.2.1.1.2.1.1
  have hρ := hI.2.2.2.1
  have hN : 1 ≤ N := by dsimp [N]; exact one_le_pow₀ (by norm_num)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  let r := (N ^ 2)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN)
  have hSqrt : Real.sqrt r = N⁻¹ := by
    rw [show r = (N⁻¹) ^ 2 by simp [r], Real.sqrt_sq (by positivity)]
  let D := Icc (0 : ℝ) I.T
  let W (ω : Ω) := spaceTimeDerivativeWord (yAct S) I.B I.T ((I.D ϰ ω m).ansatz.linear j)
  choose X hX hXCont hXEq using fun v : List (Option (Fin 2)) =>
    exists_joint_cutoffLinearWord I hχ hT₀.2 hκ hκ₁ hI m j v
  obtain ⟨_, _, hsamples⟩ := ae_cutoffLinearRealizations I hχ hT₀.2 hκ hκ₁ hI
  have hae : ∀ᵐ ω ∂I.P,
      (∀ v z, X v (ω, z) = W ω v z.1 z.2) ∧ LiftSmooth I.T ((I.D ϰ ω m).ansatz.linear j) :=
    (ae_all_iff.2 hXEq).and (hsamples.mono fun _ hω => (hω m j).1)
  let Z (u : (D × Torus2) × Ω) := ‖X w (u.2, u.1)‖
  have hZ : Measurable Z := ((hX w).measurable.comp measurable_swap).norm
  have hZc (ω : Ω) : Continuous (fun z => Z (z, ω)) := (hXCont w ω).norm
  have hU : (fun ω => ENNReal.ofReal (N ^ (-kappaOf ϰ)) *
      (⨆ z : D × Torus2, ‖Z (z, ω)‖ₑ)) =ᵐ[I.P] U := by
    filter_upwards [hae] with ω hω
    simp only [U, weightedWordSup, neg_zero, zero_div, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul]
    congr 1
    apply le_antisymm
    · refine iSup_le fun z => ?_
      have he : ‖Z (z, ω)‖ₑ = ‖W ω w z.1 z.2‖ₑ := by
        simp only [Z, hω.1, enorm_norm]
      rw [he]
      by_cases ht : 0 < (z.1 : ℝ)
      · exact le_iSup_of_le (z.1 : ℝ) (le_iSup_of_le ⟨ht, z.1.2.2⟩
          (le_iSup (fun x => ‖W ω w z.1 x‖ₑ) z.2))
      · have hh : W ω w z.1 z.2 = 0 := congrFun
          (cutoffLinearWord_early_zero I hχ hρ ϰ ω m j w z.1.2
            ((le_of_not_gt ht).trans_lt (by positivity))) z.2
        rw [hh, enorm_zero]
        exact bot_le
    · refine iSup₂_le fun t ht => iSup_le fun x => ?_
      let z : D × Torus2 := (⟨t, ht.1.le, ht.2⟩, x)
      have he : ‖W ω w t x‖ₑ = ‖Z (z, ω)‖ₑ := by
        simp only [Z, hω.1, enorm_norm]
        rfl
      exact he.le.trans (le_iSup (fun z => ‖Z (z, ω)‖ₑ) z)
  have hEst (p : ℝ) (hp : 8 / kappaOf ϰ ≤ p) :
      AEMeasurable U I.P ∧ eLpNorm U (ENNReal.ofReal p) I.P ≤ ENNReal.ofReal
        (K * C * I.T ^ (-deltaLossOf ϰ) * N ^ parabolicOrder w * Real.sqrt p *
          N ^ (-kappaOf ϰ / 2)) := by
    have hp₂ : 2 ≤ p := ((le_div_iff₀ hκ).2 (by linarith only [hκ₁])).trans hp
    have hp₁ : 1 ≤ p := by linarith
    have hq : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp₁
    let A := C * I.T ^ (-deltaLossOf ϰ) * N ^ parabolicOrder w * Real.sqrt p
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hSlice (v : List (Option (Fin 2))) (z : D × Torus2) :
        Measurable (fun ω => X v (ω, z)) :=
      (hX v).measurable.comp (measurable_id.prodMk measurable_const)
    have hPt (v : List (Option (Fin 2))) (hv : parabolicOrder v ≤ 13) (z : D × Torus2) :
        eLpNorm (fun ω => X v (ω, z)) (ENNReal.ofReal p) I.P ≤ ENNReal.ofReal
          (C * I.T ^ (-deltaLossOf ϰ) * N ^ parabolicOrder v * Real.sqrt p) := by
      rw [eLpNorm_congr_ae (hae.mono fun _ hω => hω.1 v z)]
      exact (hMom I hI m j v hv).1 z.2 z.1 z.1.2 p hp₂
    have hTime (s t : D) (x : Fin 2 → ℝ) :
        eLpNorm (fun ω => Z ((t, torusProj x), ω) - Z ((s, torusProj x), ω))
          (ENNReal.ofReal p) I.P ≤ ENNReal.ofReal (A * (N ^ 2 * |(t : ℝ) - s|)) := by
      let d := (t : ℝ) - s
      let l (v : ℝ) := (s : ℝ) + v * d
      let z (v : ℝ) : D × Torus2 := (projIcc 0 I.T hT.le (l v), torusProj x)
      let G (q : Ω × ℝ) := |d| * ‖X (none :: w) (q.1, z q.2)‖
      have hl : MapsTo l (Icc 0 1) D := by
        intro v hv
        have ha : l v = (1 - v) * (s : ℝ) + v * (t : ℝ) := by dsimp [l, d]; ring
        rw [ha]
        exact (convex_Icc 0 I.T) s.2 t.2 (sub_nonneg.mpr hv.2) hv.1 (by ring)
      have hz (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : (z v).1.1 = l v := by
        change (projIcc (0 : ℝ) I.T hT.le (l v) : ℝ) = l v
        rw [coe_projIcc, min_eq_right (hl hv).2, max_eq_right (hl hv).1]
      have hLc : Continuous l := continuous_const.add (continuous_id.mul continuous_const)
      have hzc : Continuous z := (continuous_projIcc.comp hLc).prodMk continuous_const
      have hG : Measurable G := measurable_const.mul
        (((hX (none :: w)).measurable.comp
          (measurable_fst.prodMk (hzc.measurable.comp measurable_snd))).norm)
      have hDeriv (v : ℝ) : HasDerivAt l d v := by
        simpa [l] using ((hasDerivAt_id v).mul_const d).const_add (s : ℝ)
      have hdom : ∀ᵐ ω ∂I.P,
          |Z ((t, torusProj x), ω) - Z ((s, torusProj x), ω)| ≤ ∫ v in (0 : ℝ)..1, G (ω, v) := by
        filter_upwards [hae] with ω hω
        let f (v : ℝ) := W ω w (l v) (torusProj x)
        let f' (v : ℝ) := d • W ω (none :: w) (l v) (torusProj x)
        have hg : Continuous (fun v => G (ω, v)) :=
          continuous_const.mul (((hXCont (none :: w) ω).comp hzc).norm)
        have hd (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
            HasDerivWithinAt f (f' v) (Icc 0 1) v :=
          (hasDerivWithinAt_cutoffLinearWord_time I hχ hρ w hB hω.2 x (hl hv))
            |>.scomp v (hDeriv v).hasDerivWithinAt hl
        have hb (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : ‖f' v + (0 : Y)‖ ≤ G (ω, v) := by
          simp only [G, f', hω.1, hz v hv, add_zero, norm_smul, Real.norm_eq_abs]
          rfl
        have hh := abs_norm_sub_norm_le_integral_of_skew_path hg hd (A := fun _ => 0)
          (fun _ => inner_zero_right _) hb
        simpa [Z, hω.1, f, l, d] using hh
      have hbound := eLpNorm_intervalIntegral_unit_le_of_point (P := I.P) hG hp₁
        (L := A * (N ^ 2 * |d|)) (fun v _ => by
          have hv : parabolicOrder (none :: w) ≤ 13 := by
            simp only [parabolicOrder_cons, Option.elim_none]
            omega
          refine (eLpNorm_real_mul_norm_le ((hSlice _ _).aestronglyMeasurable)
            (abs_nonneg d) (hPt _ hv (z v))).trans_eq ?_
          simp only [A, parabolicOrder_cons, Option.elim_none, pow_add]
          congr 1
          ring)
      refine (eLpNorm_mono_enorm_ae (g := fun ω => ∫ v in (0 : ℝ)..1, G (ω, v))
        (((hSlice _ _).norm.sub (hSlice _ _).norm).aestronglyMeasurable) ?_).trans hbound
      filter_upwards [hdom] with ω hω
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hω.trans (le_abs_self _))
    have hSpace (t : D) (x y : Fin 2 → ℝ) :
        eLpNorm (fun ω => Z ((t, torusProj x), ω) - Z ((t, torusProj y), ω))
          (ENNReal.ofReal p) I.P ≤ ENNReal.ofReal
            (A * ((|x 0 - y 0| + |x 1 - y 1|) / Real.sqrt r)) := by
      let δ := x - y
      let z (v : ℝ) : D × Torus2 := (t, torusProj (y + v • δ))
      let B (i : Fin 2) (q : Ω × ℝ) := |δ i| * ‖X (some i :: w) (q.1, z q.2)‖
      let G (q : Ω × ℝ) := B 0 q + B 1 q
      have hzc : Continuous z := continuous_const.prodMk
        (torusProj_isOpenQuotientMap.continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const)))
      have hBc (i : Fin 2) : Measurable (B i) := measurable_const.mul
        (((hX (some i :: w)).measurable.comp
          (measurable_fst.prodMk (hzc.measurable.comp measurable_snd))).norm)
      have hG : Measurable G := (hBc 0).add (hBc 1)
      have hdom : ∀ᵐ ω ∂I.P,
          |Z ((t, torusProj x), ω) - Z ((t, torusProj y), ω)| ≤ ∫ v in (0 : ℝ)..1, G (ω, v) := by
        filter_upwards [hae] with ω hω
        let f (v : ℝ) := W ω w t (z v).2
        let f' (v : ℝ) := ∑ i : Fin 2, δ i • torusPartial i (W ω w t) (z v).2
        let L (v : ℝ) := ∑ i : Fin 2, δ i • yAct S (I.B t (z v).2 i) (f v)
        have hg : Continuous (fun v => G (ω, v)) := by
          exact (continuous_const.mul (((hXCont (some 0 :: w) ω).comp hzc).norm)).add
            (continuous_const.mul (((hXCont (some 1 :: w) ω).comp hzc).norm))
        have hd (v : ℝ) (_ : v ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt f (f' v) (Icc 0 1) v :=
          (hasDerivAt_cutoffLinearWord_spatial I hχ hρ w hB hω.2 t.2 y δ v).hasDerivWithinAt
        have hskew (v : ℝ) : inner ℝ (f v) (L v) = 0 := by
          dsimp only [L]
          rw [inner_sum]
          apply Finset.sum_eq_zero
          intro i _
          rw [real_inner_smul_right]
          suffices inner ℝ (f v) (yAct S (I.B t (z v).2 i) (f v)) = 0 by simp [this]
          have he := (yAct_bracket_and_skew S).2 (I.B t (z v).2 i) (f v) (f v)
          rw [real_inner_comm] at he
          linarith
        have hb (v : ℝ) (_ : v ∈ Icc (0 : ℝ) 1) : ‖f' v + L v‖ ≤ G (ω, v) := by
          have hEq : f' v + L v = ∑ i : Fin 2, δ i • W ω (some i :: w) t (z v).2 := by
            simp only [W, spaceTimeDerivativeWord, covD, smul_add, Finset.sum_add_distrib, f, f', L]
          rw [hEq]
          refine (norm_sum_le _ _).trans_eq ?_
          simp only [Fin.sum_univ_two, norm_smul, Real.norm_eq_abs, G, B, hω.1, z]
        have hh := abs_norm_sub_norm_le_integral_of_skew_path hg hd hskew hb
        simpa [Z, hω.1, f, z, δ] using hh
      have hbound := eLpNorm_intervalIntegral_unit_le_of_point (P := I.P) hG hp₁
        (L := A * ((|x 0 - y 0| + |x 1 - y 1|) / Real.sqrt r)) (fun v _ => by
          have hi (i : Fin 2) :
              eLpNorm (fun ω => B i (ω, v)) (ENNReal.ofReal p) I.P ≤
                ENNReal.ofReal (|δ i| * (A * N)) := by
            have hv : parabolicOrder (some i :: w) ≤ 13 := by
              simp only [parabolicOrder_cons, Option.elim_some]
              omega
            refine (eLpNorm_real_mul_norm_le ((hSlice _ _).aestronglyMeasurable)
              (abs_nonneg (δ i)) (hPt _ hv (z v))).trans_eq ?_
            simp only [A, parabolicOrder_cons, Option.elim_some, pow_add, pow_one]
            congr 1
            ring
          refine (eLpNorm_add_le (f := fun ω => B 0 (ω, v)) (g := fun ω => B 1 (ω, v)) hq).trans
            ((add_le_add (hi 0) (hi 1)).trans_eq ?_)
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), hSqrt, div_inv_eq_mul]
          congr 1
          simp only [δ, Pi.sub_apply]
          ring)
      refine (eLpNorm_mono_enorm_ae (g := fun ω => ∫ v in (0 : ℝ)..1, G (ω, v))
        (((hSlice _ _).norm.sub (hSlice _ _).norm).aestronglyMeasurable) ?_).trans hbound
      filter_upwards [hdom] with ω hω
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hω.trans (le_abs_self _))
    obtain ⟨hmeas, hbound⟩ := eLpNorm_iSup_terminalSlab_torus_le hr hr hr₁ hT
      le_rfl hT.le le_rfl hp₁ hA hA Z hZ hZc
      (by
        intro t x
        exact (eLpNorm_norm _ (hSlice w (t, x)).aestronglyMeasurable).le.trans
          (hPt w (hw.trans (by decide)) (t, x)))
      (by
        intro s t x y
        let F (t : D) (x : Fin 2 → ℝ) (ω : Ω) := Z ((t, torusProj x), ω)
        change eLpNorm (fun ω => F s x ω - F t y ω) _ _ ≤ _
        rw [show (fun ω => F s x ω - F t y ω) =
          (fun ω => F s x ω - F t x ω) + (fun ω => F t x ω - F t y ω) by
          funext ω; dsimp; ring]
        refine (eLpNorm_add_le hq).trans ?_
        refine (add_le_add (hTime t s x) (hSpace t x y)).trans_eq ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        simp only [r, div_inv_eq_mul, mul_comm |(s : ℝ) - t|])
    refine ⟨(aemeasurable_const.mul hmeas.aemeasurable).congr hU, ?_⟩
    rw [eLpNorm_congr_ae hU.symm, eLpNorm_const_mul_ennreal hmeas]
    refine (mul_le_mul_right hbound _).trans ?_
    rw [← mul_assoc]
    exact (hChain hκ hκ₁.le hN hT hT₁ hA hp).trans_eq (by congr 1; dsimp [A]; ring)
  exact ⟨(hEst (8 / kappaOf ϰ) le_rfl).1, fun p hp => (hEst p hp).2⟩


end YangMillsGlobal.Proofs.CutoffEnhancement

end
