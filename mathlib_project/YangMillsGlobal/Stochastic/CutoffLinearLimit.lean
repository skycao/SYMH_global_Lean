/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section8.CutoffLinearSum
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Analysis.TendstoNegHolderUniformlyOn
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Section5.HiggsAct

import YangMillsGlobal.Stochastic.CutoffLinearEquations
import YangMillsGlobal.Stochastic.CylindricalLagBandCutoffConvergence
import YangMillsGlobal.Stochastic.CylindricalHiggsLagBandCutoffConvergence
import YangMillsGlobal.Stochastic.CutoffPathwiseRegularityFour
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.CylindricalDyadicReconstruction
import YangMillsGlobal.Stochastic.CylindricalKernelCutoffScale
import YangMillsGlobal.Stochastic.CylindricalKernelTerminalRegulator
import YangMillsGlobal.Stochastic.CylindricalScalarTimeIntegral
import YangMillsGlobal.Stochastic.NoiseProjectionWick
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.LocalTheory.SolutionNormSeries
import YangMillsGlobal.Gauge.FourierDensity
import YangMillsGlobal.Gauge.GaugeActionApproximation

/-!
# Identification and closed negative Hölder convergence of the linear cutoffs

The capped block sums give the pathwise weighted responses. A countable dense subset
of the positive cylinder identifies those responses with the continuous versions used
for convergence on the closed cylinder.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

private abbrev Terminal := ℝ × (Fin 2 → ℝ)

section Reconstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def weightedCutoff (K : Kernel E) (a : ℝ → ℝ) (w : ℝ → TestDual E)
    (r : ℝ) (z : Terminal) : E :=
  noisePathIntegral w (fun s y => a (z.1 - s) • K s y z.1 (torusProj z.2)) r z.1

private theorem weightedCutoff_eq_zero (K : Kernel E) (a : ℝ → ℝ) (w : ℝ → TestDual E)
    {δ r : ℝ} (ha : ∀ u ∈ Icc 0 δ, a u = 0) {z : Terminal}
    (hr : r ≤ z.1) (hz : z.1 - r ≤ δ) :
    weightedCutoff K a w r z = 0 := by
  unfold weightedCutoff
  rw [noisePathIntegral_eq_of_zero_upper_strip w _ le_rfl hr]
  · simp [noisePathIntegral]
  · intro s hs y
    rw [ha _ ⟨sub_nonneg.mpr hs.2, (sub_le_sub_left hs.1 _).trans hz⟩, zero_smul]


variable {Ω : Type*}
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}

private theorem ae_cappedBlocks_eq_weightedResponse
    (hW : IsCylindricalWiener 𝓕 P W) {T : ℝ} (hT : 0 < T) (hShort : T ≤ 1 / 128)
    {A : ℝ → (Torus2 → E) → Torus2 → E} {K : Kernel E} (hK : IsFundamentalSolOn A T K)
    (hComp : ∀ {s r t : ℝ}, 0 < s → s < r → r < t → t ≤ T → ∀ y x,
      K s y t x = ∫ z, (K r z t x).comp (K s y r z))
    (hBound : ∀ b ∈ Ioc (0 : ℝ) T, ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b T → δ ≤ t - s →
        ∀ x y : Torus2, ‖K s y t x‖ ≤ M)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass) (m : ℕ) :
    ∀ᵐ ω ∂P, ∀ t ∈ Ioc 0 T, ∀ x,
      ∑ j ∈ cappedScales T (m + 1), cutoffLinearBlock K χ ρ (W ω) m j t x =
        pathwiseResponse (W ω) (fun s y => rhoEps ρ ((2 : ℝ) ^ m)⁻¹ (t - s) • K s y t x) t := by
  classical
  let ε : ℝ := ((2 : ℝ) ^ m)⁻¹
  let a (j : ℕ) (u : ℝ) := rhoEps ρ ε u * dyadicCutoffN χ ((2 : ℝ) ^ j) u
  have hε : 0 < ε := by dsimp [ε]; positivity
  have ha (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a j) :=
    (hρ.1.comp (contDiff_const.mul contDiff_id)).mul
      (hχ.1.comp (contDiff_const.mul contDiff_id))
  have ha₀ (j : ℕ) (u : ℝ) (hu : u ∈ Icc 0 (ε ^ 2)) : a j u = 0 := by
    simp only [a, rhoEps_eq_zero_of_mem_Icc_lag hρ hε hu, zero_mul]
  have hBand (j : ℕ) := ae_exists_smooth_limit_weightedNoisePathIntegral
    hW hT hK hComp hBound (a j) (ha j) (sq_pos_of_pos hε) (ha₀ j)
  filter_upwards [ae_all_iff.2 hBand] with ω hω
  intro t ht x
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let z : Terminal := (t, ξ)
  let I (j : ℕ) (r : ℝ) := weightedCutoff K (a j) (W ω) r z
  have hlim (j : ℕ) : Tendsto (I j) (𝓝[>] 0)
      (𝓝 (cutoffLinearBlock K χ ρ (W ω) m j t (torusProj ξ))) := by
    obtain ⟨U, _, hU⟩ := hω j
    have h := (hU t ht 0).tendsto_at (x := z) ⟨⟨le_rfl, ht.2⟩, mem_univ ξ⟩
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Terminal) E
      (fun _ => (0 : Terminal))
    have h' : Tendsto (I j) (𝓝[>] (0 : ℝ)) (𝓝 (U z)) := by
      simpa only [L, Function.comp_def, ContinuousMultilinearMap.apply_apply,
        iteratedFDerivWithin_zero_apply, I, weightedCutoff, z] using
        L.continuous.continuousAt.tendsto.comp h
    have he : cutoffLinearBlock K χ ρ (W ω) m j t (torusProj ξ) = U z := by
      unfold cutoffLinearBlock pathwiseResponse
      rw [ite_eq_left ht.1]
      simpa only [I, a, ε, z, weightedCutoff, dyadicKernel, smul_smul] using h'.limUnder_eq
    rw [he]
    exact h'
  have hzero (j : ℕ) (hj : (2 : ℝ) ^ j < lowDyadicScale T) :
      cutoffLinearBlock K χ ρ (W ω) m j t (torusProj ξ) = 0 := by
    have hsmall : ∀ u ∈ Icc 0 T, a j u = 0 := fun u hu => by
      simp only [a, dyadicCutoffN_eq_zero_of_lt_lowDyadicScale hχ hT hShort hu.2 hj, mul_zero]
    apply tendsto_nhds_unique (hlim j)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT ht.1] with r hr
    exact (weightedCutoff_eq_zero K (a j) (W ω) hsmall hr.2
      ((sub_le_self _ hr.1.le).trans ht.2)).symm
  have hsums :
      (∑ j ∈ cappedScales T (m + 1), cutoffLinearBlock K χ ρ (W ω) m j t (torusProj ξ)) =
      ∑ j ∈ Finset.range (m + 2), cutoffLinearBlock K χ ρ (W ω) m j t (torusProj ξ) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    exact fun j hj hj' => hzero j (lt_of_not_ge fun h => hj' (Finset.mem_filter.mpr ⟨hj, h⟩))
  have hLim := tendsto_finsetSum (Finset.range (m + 2)) (fun j _ => hlim j)
  have hLag : Tendsto (fun r => weightedCutoff K (rhoEps ρ ε) (W ω) r z)
      (𝓝[>] 0) (𝓝 (∑ j ∈ Finset.range (m + 2),
        cutoffLinearBlock K χ ρ (W ω) m j t (torusProj ξ))) := by
    refine hLim.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT ht.1] with r hr
    have hT₁ : T ≤ 1 := hShort.trans (by norm_num)
    have heps : ε = (1 / 2 : ℝ) ^ m := by dsimp [ε]; rw [one_div, inv_pow]
    have h := hW.noisePathIntegral_dyadic_reconstruction hT₁ hK hρ hχ.1 hχ.2.2.1 hχ.2.2.2
      m hr.1 hr.2 ht.2 (torusProj ξ) ω
    rw [show weightedCutoff K (rhoEps ρ ε) (W ω) r z =
      noisePathIntegral (W ω) (fun s y => rhoEps ρ ((1 / 2 : ℝ) ^ m) (t - s) • K s y t
        (torusProj ξ)) r t by simp only [weightedCutoff, heps, z], h]
    apply Finset.sum_congr rfl
    intro j _
    simp only [I, weightedCutoff, a, z, heps, dyadicCutoffN]
    rfl
  rw [hsums, pathwiseResponse, ite_eq_left ht.1]
  exact hLag.limUnder_eq.symm


end Reconstruction

private theorem positiveGapBound_of_heatEnvelope
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (hT : T ≤ 1)
    {K : Kernel E} {G : ℝ} (hG : 0 ≤ G)
    (hK : ∀ {s t : ℝ}, 0 < s → s < t → t ≤ T → ∀ y x : Torus2,
      ‖K s y t x‖ ≤ G * torusHeatKernel (t - s) (x - y)) :
    ∀ b ∈ Ioc (0 : ℝ) T, ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b T → δ ≤ t - s →
        ∀ x y : Torus2, ‖K s y t x‖ ≤ M := by
  obtain ⟨C, _, hC⟩ := exists_torusHeatKernel_le_div_of_le_one
  intro b _ δ hδ
  refine ⟨G * (C / δ), ?_⟩
  intro s t hs ht hgap x y
  have hlag : 0 < t - s := hδ.trans_le hgap
  exact (hK hs (sub_pos.mp hlag) ht.2 y x).trans
    (mul_le_mul_of_nonneg_left
      ((hC hlag ((sub_le_self _ hs.le).trans (ht.2.trans hT)) (x - y)).trans
        (div_le_div_of_nonneg_left (by positivity) hδ hgap)) hG)

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Y" => NoiseSpace 𝔤 V

/-- Internal. The capped linear sums agree with the weighted pathwise responses. -/
theorem ae_cutoffLinearSum_eq_pathwiseResponse (S : YMHSetting n 𝔤 V) :
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y}, IsCylindricalWiener 𝓕 P W →
    ∀ {κ T : ℝ} {A₀ : TestDual Conn} {B : ℝ → Torus2 → Conn}
      {q : Kernel Conn} {p : Kernel V} {χ ρ : ℝ → ℝ},
      κ < 1 → 0 < T → T ≤ 1 / 128 → IsInitialClassFlow S κ T A₀ B →
      IsCovHeatKernelCurv S S.bracket T B q → IsCovHeatKernel (higgsAct S) T B p →
      χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass →
      ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
        let ε := ((2 : ℝ) ^ m)⁻¹
        let L := cutoffLinearSum T χ ρ q p (W ω) m t x
        L.fst = pathwiseResponse (fun s => noiseConn (W ω s))
          (fun s y => rhoEps ρ ε (t - s) • q s y t x) t ∧
        L.snd = pathwiseResponse (fun s => noiseHiggs (W ω s))
          (fun s y => rhoEps ρ ε (t - s) • p s y t x) t := by
  intro Ω mΩ P hProb 𝓕 W hW κ T A₀ B q p χ ρ hκ hT hShort hB hq hp hχ hρ
  have hQ : IsFundamentalSolOn (fun t => covLapCurv S S.bracket (B t)) T q := hq
  have hP : IsFundamentalSolOn (fun t => covLap (higgsAct S) (B t)) T p := hp
  have hflow := hB.1.2.1
  have hCQ {s r t : ℝ} (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T) (y x : Torus2) :
      q s y t x = ∫ z, (q r z t x).comp (q s y r z) :=
    isCovHeatKernelCurv_bracket_comp S hflow hq hs hsr hrt ht y x
  have hCP {s r t : ℝ} (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T) (y x : Torus2) :
      p s y t x = ∫ z, (p r z t x).comp (p s y r z) := by
    refine isCovHeatKernel_comp (higgsAct S) S.inner_rhoStar_left hp hs hsr hrt ht ?_ y x
    exact hflow.1.mono (fun _ hz => ⟨⟨(hs.trans hsr).trans_le hz.1.1, hz.1.2⟩, hz.2⟩)
  have hT₁ : T ≤ 1 := hShort.trans (by norm_num)
  obtain ⟨G, hG⟩ := hB.exists_norm_isCovHeatKernelCurv_le_uniform hκ hq
  have hBQ := positiveGapBound_of_heatEnvelope hT₁ G.coe_nonneg
    (fun {s t} hs hst ht y x => hG s t hs hst ht y x)
  have hBP := positiveGapBound_of_heatEnvelope (K := p) hT₁ (G := 1) zero_le_one
    (fun {s t} hs hst ht y x => by
      simpa only [one_mul] using
        norm_isCovHeatKernel_le_torusHeatKernel_of_skew (higgsAct S) S.inner_rhoStar_left hp
          hs hst ht (fun r hr => contDiff_torusLift_slice (f := B) (hflow.1.of_le (by simp))
            ⟨hs.trans hr.1, hr.2.le.trans ht⟩) y x)
  apply ae_all_iff.2
  intro m
  filter_upwards [ae_cappedBlocks_eq_weightedResponse hW.noiseConn hT hShort hQ hCQ hBQ hχ hρ m,
    ae_cappedBlocks_eq_weightedResponse hW.noiseHiggs hT hShort hP hCP hBP hχ hρ m] with ω hA hH
  intro t ht x ε L
  let F := pathwiseResponse (fun s => noiseConn (W ω s))
    (fun s y => rhoEps ρ ε (t - s) • q s y t x) t
  let G := pathwiseResponse (fun s => noiseHiggs (W ω s))
    (fun s y => rhoEps ρ ε (t - s) • p s y t x) t
  have hL : L = yInl F + yInr G := by
    dsimp only [L, cutoffLinearSum, linSum]
    rw [Finset.sum_add_distrib, ← map_sum, ← map_sum]
    exact congrArg₂ (fun c h => yInl c + yInr h) (hA t ht x) (hH t ht x)
  rw [hL]
  exact ⟨add_zero _, zero_add _⟩

private theorem closedCutoffTrace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α T : ℝ} (hα : α < 0) (hT : 0 < T)
    (U : ℕ → C(Icc (0 : ℝ) T × Torus2, E)) (u : ℝ → TestDual E)
    (hZero : ∀ m (z : Icc (0 : ℝ) T × Torus2), (z.1 : ℝ) = 0 → U m z = 0)
    (hConv : TendstoNegHolderUniformlyOn α (Icc 0 T)
      (fun m t => if ht : t ∈ Icc 0 T then torusContinuousTestDual ((U m).curry ⟨t, ht⟩)
        else 0) u atTop) :
    ∃ a : ℕ → ℝ → TestDual E,
      (∀ m, IsContNegHolderOn α (Icc 0 T) (a m) ∧ a m 0 = 0) ∧
      (∀ m t (ht : t ∈ Icc 0 T), a m t = torusContinuousTestDual ((U m).curry ⟨t, ht⟩)) ∧
      u 0 = 0 ∧ TendstoNegHolderUniformlyOn α (Icc 0 T) a u atTop := by
  let slice (m : ℕ) := IccExtend hT.le (U m).curry
  let a (m : ℕ) (t : ℝ) := torusContinuousTestDual (slice m t)
  have ha (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      a m t = torusContinuousTestDual ((U m).curry ⟨t, ht⟩) :=
    congrArg torusContinuousTestDual (IccExtend_of_mem hT.le (U m).curry ht)
  have h₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have ha₀ (m : ℕ) : a m 0 = 0 := by
    have hs : (U m).curry ⟨0, h₀⟩ = 0 :=
      ContinuousMap.ext fun x => hZero m (⟨0, h₀⟩, x) rfl
    rw [ha m 0 h₀, hs, map_zero]
  have hConv' : TendstoNegHolderUniformlyOn α (Icc 0 T) a u atTop := by
    refine hConv.congr fun m => ?_
    exact iSup_congr fun t => iSup_congr fun ht => by simp only [dite_eq_left ht, ha m t ht]
  have hu₀ : u 0 = 0 := by
    have hn : Tendsto (fun _ : ℕ => negHolderNorm α (-u 0)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hConv'
        (fun _ => bot_le) (fun m => le_iSup₂_of_le (0 : ℝ) h₀ (by rw [ha₀ m, zero_sub]))
    exact neg_eq_zero.mp ((negHolderNorm_eq_zero_iff hα).mp
      (tendsto_nhds_unique tendsto_const_nhds hn))
  refine ⟨a, fun m => ⟨?_, ha₀ m⟩, ha, hu₀, hConv'⟩
  refine ⟨fun t _ => torusContinuousTestDual_mem_negHolderSpace hα (slice m t), fun t _ => ?_⟩
  have hc : Continuous (slice m) := (U m).curry.continuous.Icc_extend'
  exact tendsto_negHolderNorm_sub_of_isRepresentedBy hα hc.continuousWithinAt
    (fun s => isRepresentedBy_torusContinuousTestDual (slice m s))
    (isRepresentedBy_torusContinuousTestDual (slice m t))

/-- Internal. The exact linear cutoffs converge in the closed negative Hölder space. -/
theorem ae_cutoffLinearSum_closed_negHolderLimit (S : YMHSetting n 𝔤 V) :
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y}, IsCylindricalWiener 𝓕 P W →
    ∀ {κ T : ℝ} {A₀ : TestDual Conn} {B : ℝ → Torus2 → Conn}
      {q : Kernel Conn} {p : Kernel V} {χ ρ : ℝ → ℝ},
      0 < κ → κ < 1 → 0 < T → T ≤ 1 / 128 → IsInitialClassFlow S κ T A₀ B →
      IsCovHeatKernelCurv S S.bracket T B q → IsCovHeatKernel (higgsAct S) T B p →
      χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass →
      ∀ᵐ ω ∂P,
        ∃ (a : ℕ → ℝ → TestDual Conn) (b : ℕ → ℝ → TestDual V)
          (A : ℝ → TestDual Conn) (H : ℝ → TestDual V),
          (∀ m, IsContNegHolderOn (-κ) (Icc 0 T) (a m) ∧ a m 0 = 0 ∧
            IsContNegHolderOn (-κ) (Icc 0 T) (b m) ∧ b m 0 = 0) ∧
          (∀ m t, t ∈ Ioc 0 T →
            IsRepresentedBy (a m t) (fun x => (cutoffLinearSum T χ ρ q p (W ω) m t x).fst) ∧
            IsRepresentedBy (b m t) (fun x => (cutoffLinearSum T χ ρ q p (W ω) m t x).snd)) ∧
          IsContNegHolderOn (-κ) (Icc 0 T) A ∧ A 0 = 0 ∧
          IsContNegHolderOn (-κ) (Icc 0 T) H ∧ H 0 = 0 ∧
          TendstoNegHolderUniformlyOn (-κ) (Icc 0 T) a A atTop ∧
          TendstoNegHolderUniformlyOn (-κ) (Icc 0 T) b H atTop := by
  classical
  intro Ω mΩ P hProb 𝓕 W hW κ T A₀ B q p χ ρ hκ hκ₁ hT hShort hI hq hp hχ hρ
  let : MeasurableSpace Conn := borel Conn
  let : BorelSpace Conn := ⟨rfl⟩
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : CompleteSpace Conn := FiniteDimensional.complete ℝ Conn
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hT₁ : T ≤ 1 := hShort.trans (by norm_num)
  obtain ⟨U, A, hUc, _, hUL, hAU⟩ :=
    hI.exists_ae_dyadicCutoffCurvatureResponse_negHolderUniformLimit
      hκ hκ₁ hT hT₁ hq hρ hχ hW.noiseConn
  obtain ⟨Z, _, H, hZc, _, _, hZL, _, hHZ⟩ :=
    hI.exists_ae_dyadicCutoffHiggsResponse_negHolderUniformLimit
      hκ hκ₁ hT hT₁ hp hρ hχ hW
  let Q := Ioc (0 : ℝ) T × Torus2
  let embed (z : Q) : Icc (0 : ℝ) T × Torus2 := (⟨z.1, Ioc_subset_Icc_self z.1.2⟩, z.2)
  have hEmbed : Continuous embed :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  obtain ⟨d, hdCount, hdDense⟩ := TopologicalSpace.exists_countable_dense Q
  have hDense (m : ℕ) := (ae_ball_iff hdCount).2 fun z (_ : z ∈ d) =>
    (hUL m (embed z) z.1.2.1).and (hZL m (embed z) z.1.2.1)
  have hResponse := ae_cutoffLinearSum_eq_pathwiseResponse S hW hκ₁ hT hShort hI hq hp hχ hρ
  have hClassical := ae_cutoffLinearSum_classical_internal S hW hκ hκ₁ hI hq hp hχ hρ hT hShort
  filter_upwards [hAU, hHZ, ae_all_iff.2 hDense, hResponse, hClassical] with
    ω hAU hHZ hDense hResponse hClassical
  let L := cutoffLinearSum T χ ρ q p (W ω)
  let UA (m : ℕ) : C(Icc (0 : ℝ) T × Torus2, Conn) := ⟨fun z => U m (z, ω), hUc m ω⟩
  let UH (m : ℕ) : C(Icc (0 : ℝ) T × Torus2, V) := ⟨fun z => Z m (z, ω), hZc m ω⟩
  have hEq (m : ℕ) (z : Q) :
      UA m (embed z) = (L m z.1 z.2).fst ∧ UH m (embed z) = (L m z.1 z.2).snd := by
    obtain ⟨_, _, _, _, hLA, hLH, _, _⟩ := hClassical m
    have hTime : Continuous (fun z : Q => ((z.1 : ℝ), z.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hMap (z : Q) : ((z.1 : ℝ), z.2) ∈ Ioc 0 T ×ˢ (univ : Set Torus2) :=
      ⟨z.1.2, mem_univ _⟩
    have hCA := continuousOn_torus_slab_of_lift
      (f := fun z : ℝ × Torus2 => (L m z.1 z.2).fst) hLA.1.continuousOn
    have hCH := continuousOn_torus_slab_of_lift
      (f := fun z : ℝ × Torus2 => (L m z.1 z.2).snd) hLH.1.continuousOn
    have hOn (z : Q) (hz : z ∈ d) :
        UA m (embed z) = (L m z.1 z.2).fst ∧ UH m (embed z) = (L m z.1 z.2).snd := by
      have heps : (1 / 2 : ℝ) ^ m = ((2 : ℝ) ^ m)⁻¹ := by rw [one_div, inv_pow]
      obtain ⟨hA, hH⟩ := hDense m z hz
      obtain ⟨hRA, hRH⟩ := hResponse m z.1 z.1.2 z.2
      constructor
      · refine (Eq.trans hRA ?_).symm
        simpa only [pathwiseResponse, ite_eq_left z.1.2.1, embed, heps, UA,
          ContinuousMap.coe_mk] using hA.limUnder_eq
      · refine (Eq.trans hRH ?_).symm
        simpa only [pathwiseResponse, ite_eq_left z.1.2.1, embed, heps, UH,
          ContinuousMap.coe_mk] using hH.limUnder_eq
    exact ⟨congrFun (Continuous.ext_on hdDense ((UA m).continuous.comp hEmbed)
      (hCA.comp_continuous hTime hMap) (fun p hp => (hOn p hp).1)) z,
      congrFun (Continuous.ext_on hdDense ((UH m).continuous.comp hEmbed)
        (hCH.comp_continuous hTime hMap) (fun p hp => (hOn p hp).2)) z⟩
  have hα : -κ < 0 := neg_lt_zero.mpr hκ
  obtain ⟨a, ha, haRep, hA₀, hAConv⟩ := closedCutoffTrace hα hT UA (A ω) hAU.1 hAU.2.2.2
  obtain ⟨b, hb, hbRep, hH₀, hHConv⟩ := closedCutoffTrace hα hT UH (H ω) hHZ.1 hHZ.2.2.2.2
  refine ⟨a, b, A ω, H ω, fun m => ⟨(ha m).1, (ha m).2, (hb m).1, (hb m).2⟩, ?_,
    hAU.2.2.1, hA₀, hHZ.2.2.2.1, hH₀, hAConv, hHConv⟩
  intro m t ht
  have hAeq : ⇑((UA m).curry ⟨t, Ioc_subset_Icc_self ht⟩) = fun x => (L m t x).fst :=
    funext fun x => (hEq m (⟨t, ht⟩, x)).1
  have hHeq : ⇑((UH m).curry ⟨t, Ioc_subset_Icc_self ht⟩) = fun x => (L m t x).snd :=
    funext fun x => (hEq m (⟨t, ht⟩, x)).2
  exact ⟨by rw [haRep m t (Ioc_subset_Icc_self ht), ← hAeq]
            exact isRepresentedBy_torusContinuousTestDual _,
    by rw [hbRep m t (Ioc_subset_Icc_self ht), ← hHeq]
       exact isRepresentedBy_torusContinuousTestDual _⟩

end YangMillsGlobal.Proofs

end
