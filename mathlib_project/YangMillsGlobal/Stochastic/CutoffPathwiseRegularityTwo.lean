/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffPathwiseRegularity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.UniformSpace.UniformApproximation
import YangMillsGlobal.Stochastic.CylindricalDyadicReconstruction
import YangMillsGlobal.Stochastic.CylindricalKernelLowerCutoffVersion
import YangMillsGlobal.Stochastic.CylindricalRestartRawWindowContinuity

/-! # Initial-cutoff convergence at fixed terminal points -/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace YangMillsGlobal.Proofs

section UniformJets

variable {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : Set X} {l : Filter I} [l.NeBot]

private theorem hasFDerivWithinAt_of_uniform_limits_on_convex
    (hS : Convex ℝ S) {f : I → X → Y} {f' : I → X → X →L[ℝ] Y}
    {g : X → Y} {g' : X → X →L[ℝ] Y}
    (hDiff : ∀ᶠ i in l, ∀ x ∈ S, HasFDerivWithinAt (f i) (f' i x) S x)
    (h₀ : ∀ x ∈ S, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (h₁ : TendstoUniformlyOn f' g' l S) (hC : ContinuousOn g' S)
    {x : X} (hx : x ∈ S) : HasFDerivWithinAt g (g' x) S x := by
  rw [hasFDerivWithinAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun e he => ?_
  have hn : ∀ᶠ z in 𝓝[S] x, g' z ∈ Metric.ball (g' x) (e / 2) :=
    (hC x hx).tendsto (Metric.ball_mem_nhds _ (half_pos he))
  obtain ⟨d, hd, hnear⟩ := Metric.mem_nhdsWithin_iff.mp hn
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hd))
    self_mem_nhdsWithin] with z hz
  let B := S ∩ Metric.ball x d
  have hxB : x ∈ B := ⟨hx, Metric.mem_ball_self hd⟩
  have hzB : z ∈ B := ⟨hz.2, hz.1⟩
  have happrox := Metric.tendstoUniformlyOn_iff.mp h₁ (e / 2) (half_pos he)
  have hb : ∀ᶠ i in l, ‖f i z - f i x - g' x (z - x)‖ ≤ e * ‖z - x‖ := by
    filter_upwards [hDiff, happrox] with i hi hi'
    have hbound (u : X) (hu : u ∈ B) : ‖f' i u - g' x‖ ≤ e := by
      have h₁u : ‖f' i u - g' u‖ < e / 2 := by
        simpa only [dist_comm, dist_eq_norm] using hi' u hu.1
      have h₂u : ‖g' u - g' x‖ < e / 2 := by
        have hm : g' u ∈ Metric.ball (g' x) (e / 2) := hnear ⟨hu.2, hu.1⟩
        rwa [Metric.mem_ball, dist_eq_norm] at hm
      calc
        _ = ‖(f' i u - g' u) + (g' u - g' x)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖f' i u - g' u‖ + ‖g' u - g' x‖ := norm_add_le _ _
        _ ≤ e := by linarith
    have h := (hS.inter (convex_ball x d)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun u => f i u - g' x (u - x))
      (s := B) (fun u hu => ((hi u hu.1).sub
        (((g' x).hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const x)).hasFDerivWithinAt)).mono
          inter_subset_left)
      hbound hxB hzB
    simpa [sub_right_comm] using h
  exact le_of_tendsto ((((h₀ z hz.2).sub (h₀ x hx)).sub_const (g' x (z - x))).norm) hb

/-- Internal. On a convex uniquely differentiable set, uniform limits of all the within-set
jets of smooth functions are the jets of a smooth limit. -/
theorem exists_contDiffOn_of_tendstoUniformlyOn_jets
    (hS : Convex ℝ S) (hU : UniqueDiffOn ℝ S) {f : I → X → Y}
    (hDiff : ∀ᶠ i in l, ContDiffOn ℝ (⊤ : ℕ∞) (f i) S)
    {g : (k : ℕ) → X → X [×k]→L[ℝ] Y}
    (hg : ∀ k, TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ k (f i) S)
      (g k) l S) :
    ∃ u : X → Y, ContDiffOn ℝ (⊤ : ℕ∞) u S ∧
      ∀ k, EqOn (iteratedFDerivWithin ℝ k u S) (g k) S := by
  have hC (k : ℕ) : ContinuousOn (g k) S := (hg k).continuousOn
    (hDiff.mono fun _ hi => hi.continuousOn_iteratedFDerivWithin (by simp) hU).frequently
  let u (z : X) := (g 0 z).curry0
  have hTay : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) u (fun z k => g k z) S := by
    refine ⟨fun _ _ => rfl, fun k hk z hz => ?_, fun k _ => hC k⟩
    let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => X) Y
    have hc : UniformContinuous C := C.isometry.uniformContinuous
    have hl := hc.comp_tendstoUniformlyOn (hg (k + 1))
    refine hasFDerivWithinAt_of_uniform_limits_on_convex hS ?_
      (fun x hx => (hg k).tendsto_at hx) hl (C.continuous.comp_continuousOn (hC (k + 1))) hz
    filter_upwards [hDiff] with i hi x hx
    exact (hi.ftaylorSeriesWithin hU).fderivWithin k hk x hx
  exact ⟨u, hTay.contDiffOn, fun k _ hz =>
    (hTay.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) hU hz).symm⟩

end UniformJets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E} {T : ℝ}
  {A : ℝ → (Torus2 → E) → Torus2 → E} {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}

/-- Internal. The full positive lower-cutoff limit exists almost surely at each fixed terminal
point under the positive-gap bound. -/
theorem ae_exists_tendsto_weightedNoisePathIntegral_at
    (hW : IsCylindricalWiener 𝓕 P W) (hK : IsFundamentalSolOn A T K)
    (hBound : ∀ b ∈ Ioc (0 : ℝ) T, ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b T → δ ≤ t - s →
        ∀ x y : Torus2, ‖K s y t x‖ ≤ M)
    {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
    ∀ᵐ ω ∂P, ∃ v : E, Tendsto
      (fun r => noisePathIntegral (W ω) (fun s y => a (t - s) • K s y t x) r t)
      (𝓝[>] (0 : ℝ)) (𝓝 v) := by
  let t₀ : ℝ≥0 := ⟨t, ht.1.le⟩
  let J := zeroExtendedLagKernel K a t x
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hSmooth : KernelSmoothOnPositiveTails J t₀ := by
    intro r hr
    refine ⟨Ioi 0, isOpen_Ioi, fun _ hs => hr.1.trans_le hs.1, ?_⟩
    let ins (p : ℝ × (Fin 2 → ℝ)) := ((p.1, (t, ξ)), p.2)
    have hi : ContDiff ℝ (⊤ : ℕ∞) ins := by fun_prop
    exact (contDiffOn_zeroExtendedLagKernel hK ha hδ ha₀).comp hi.contDiffOn
      (fun p hp => ⟨⟨hp.1, ⟨ht.2, mem_univ _⟩⟩, hp.2⟩)
  obtain ⟨M, hM⟩ := hBound t ht δ hδ
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) t)
    ha.continuous.continuousOn
  let C : ℝ≥0 := ⟨max N 0 * max M 0, mul_nonneg (le_max_right _ _) (le_max_right _ _)⟩
  have hC : ∀ s ∈ Ioc (0 : ℝ) t, ∀ y, ‖J s y‖ ≤ (C : ℝ) * s ^ (-(0 : ℝ)) := by
    intro s hs y
    rw [neg_zero, Real.rpow_zero, mul_one]
    by_cases hlag : t - s ≤ δ
    · by_cases hst : s < t
      · simp [J, zeroExtendedLagKernel, hst, ha₀ (t - s) ⟨sub_nonneg.2 hs.2, hlag⟩]
      · simp [J, zeroExtendedLagKernel, hst]
    · have hst : s < t := sub_pos.1 (hδ.trans (lt_of_not_ge hlag))
      have hNa : ‖a (t - s)‖ ≤ max N 0 :=
        (hN (t - s) ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1.le⟩).trans (le_max_left _ _)
      have hMa : ‖K s y t (torusProj ξ)‖ ≤ max M 0 :=
        (hM hs.1 ⟨le_rfl, ht.2⟩ (le_of_not_ge hlag) _ _).trans (le_max_left _ _)
      change ‖zeroExtendedLagKernel K a t (torusProj ξ) s y‖ ≤ _
      rw [zeroExtendedLagKernel, ite_eq_left hst, norm_smul]
      exact mul_le_mul hNa hMa (norm_nonneg _) (le_max_right _ _)
  let measurableE : MeasurableSpace E := borel E
  let borelE : BorelSpace E := ⟨rfl⟩
  obtain ⟨_, _, _, _, _, hlim⟩ := hW.exists_continuous_lowerCutoff_noisePathIntegral_of_power
    (K := J) (T := t₀) ht.1 hSmooth (γ := 0) le_rfl (by norm_num) C hC
  filter_upwards [hlim] with ω hω
  refine ⟨_, hω.2.congr' ?_⟩
  filter_upwards [Ioc_mem_nhdsGT ht.1] with r hr
  symm
  refine noisePathIntegral_congr_of_eqOn_Icc (W ω) hr.2 ?_
  intro s hs
  funext y
  rcases hs.2.lt_or_eq with h | rfl
  · exact (ite_eq_left h).symm
  · simp [J, zeroExtendedLagKernel, ha₀ 0 ⟨le_rfl, hδ.le⟩]

/-- Internal. Any countable collection of terminal points has a common full-measure event for
the full positive lower-cutoff limits. -/
theorem ae_exists_tendsto_weightedNoisePathIntegral_countable
    (hW : IsCylindricalWiener 𝓕 P W) (hK : IsFundamentalSolOn A T K)
    (hBound : ∀ b ∈ Ioc (0 : ℝ) T, ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b T → δ ≤ t - s →
        ∀ x y : Torus2, ‖K s y t x‖ ≤ M)
    {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {I : Type*} [Countable I] (p : I → Ioc (0 : ℝ) T × Torus2) :
    ∀ᵐ ω ∂P, ∃ v : I → E, ∀ i, Tendsto
      (fun r => noisePathIntegral (W ω) (fun s y => a ((p i).1 - s) • K s y (p i).1 (p i).2)
        r (p i).1) (𝓝[>] (0 : ℝ)) (𝓝 (v i)) := by
  have hAt (i : I) := ae_exists_tendsto_weightedNoisePathIntegral_at hW hK hBound ha hδ ha₀
    (p i).1.property (p i).2
  filter_upwards [ae_all_iff.mpr hAt] with ω hω
  choose v hv using hω
  exact ⟨v, hv⟩

private theorem continuous_intervalIntegral_affine_parameter {X F : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {r : X → ℝ} {t : ℝ} {d : X → ℝ → F} (hr : Continuous r)
    (hd : Continuous (fun p : X × Icc (0 : ℝ) 1 => d p.1 (r p.1 + (t - r p.1) * p.2))) :
    Continuous (fun p => ∫ s in r p..t, d p s) := by
  let L := Icc (0 : ℝ) 1
  let ν := (volume : Measure ℝ).comap ((↑) : L → ℝ)
  let finiteν : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [show ν = (volume : Measure ℝ).comap ((↑) : L → ℝ) from rfl,
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, Set.image_univ,
      Subtype.range_coe]
    exact isCompact_Icc.measure_lt_top
  have hL : IsCompact (univ : Set L) := by
    let compactL : CompactSpace L := isCompact_iff_compactSpace.mp isCompact_Icc
    exact isCompact_univ
  have hI : Continuous (fun p : X => ∫ u : L, d p (r p + (t - r p) * u) ∂ν) := by
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := ν) (s := univ) hd hL
  refine (((continuous_const (y := t)).sub hr).smul hI).congr fun p => ?_
  change (t - r p) • (∫ u : L, d p (r p + (t - r p) * u) ∂ν) = _
  have he := integral_subtype_comap (μ := (volume : Measure ℝ))
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (fun u => d p (r p + (t - r p) * u))
  rw [he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simpa only [mul_zero, add_zero, mul_one, add_sub_cancel] using
    intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) (d p) (t - r p) (r p)

omit [IsProbabilityMeasure P] in
/-- Internal. On each compact terminal slab, the raw weighted path integral is jointly
continuous in the terminal parameters and in every positive lower cutoff below the slab. -/
theorem continuous_weightedNoisePathIntegral_positive_cutoffs
    (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω) (hK : IsFundamentalSolOn A T K)
    {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {r₀ b : ℝ} (hr₀ : 0 < r₀) (hr₀b : r₀ ≤ b) (hb : b ≤ T)
    {C : Set (Fin 2 → ℝ)} (hC : IsCompact C) :
    Continuous (fun p : Icc r₀ b × (Icc b T × C) =>
      noisePathIntegral (W ω)
        (fun s y => a (p.2.1 - s) • K s y p.2.1 (torusProj p.2.2)) p.1 p.2.1) := by
  let V := Fin 2 → ℝ
  let H := ℝ × (ℝ × V)
  let X := Icc r₀ b × (Icc b T × C)
  let D : Set H := Ioi (0 : ℝ) ×ˢ (Iic T ×ˢ univ)
  let B : Set H := Icc r₀ T ×ˢ (Icc b T ×ˢ C)
  let F (p : H) := zeroExtendedLagKernel K a p.2.1 (torusProj p.2.2) p.1
  let G (p : H) := torusTimeDeriv (zeroExtendedLagKernel K a p.2.1 (torusProj p.2.2)) p.1
  have hD : UniqueDiffOn ℝ D :=
    isOpen_Ioi.uniqueDiffOn.prod ((uniqueDiffOn_Iic T).prod uniqueDiffOn_univ)
  have hB : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod hC)
  have hBD : B ⊆ D := fun _ p => ⟨hr₀.trans_le p.1.1, ⟨p.2.1.2, mem_univ _⟩⟩
  let r : ℝ≥0 := ⟨r₀, hr₀.le⟩
  let t : ℝ≥0 := ⟨T, hr₀.le.trans (hr₀b.trans hb)⟩
  have hf : ContinuousOn (fun p : ℝ × H => pairKernel (W ω p.1) (F p.2)) (Icc r₀ T ×ˢ B) :=
    hW.continuousOn_pairKernel_varying_general_param ω F hD
    (r := r) (t := t) hB hBD (contDiffOn_zeroExtendedLagKernel hK ha hδ ha₀)
  have hg : ContinuousOn (fun p : ℝ × H => pairKernel (W ω p.1) (G p.2)) (Icc r₀ T ×ˢ B) :=
    hW.continuousOn_pairKernel_varying_general_param ω G hD
    (r := r) (t := t) hB hBD (contDiffOn_sourceDeriv_zeroExtendedLagKernel hK ha hδ ha₀)
  have hr_cont : Continuous (fun p : X => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hb_cont : Continuous (fun p : X => (p.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hx_cont : Continuous (fun p : X => (p.2.2 : V)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  let emb (p : X) : H := (p.1, (p.2.1, p.2.2))
  have hemb : Continuous emb := hr_cont.prodMk (hb_cont.prodMk hx_cont)
  let diag (p : X) : ℝ × H := (p.1, emb p)
  have hdiag : Continuous diag := hr_cont.prodMk hemb
  have hdiag_mem (p : X) : diag p ∈ Icc r₀ T ×ˢ B := by
    have hp : (p.1 : ℝ) ∈ Icc r₀ T := ⟨p.1.property.1, p.1.property.2.trans hb⟩
    change (p.1 : ℝ) ∈ Icc r₀ T ∧ (p.1 : ℝ) ∈ Icc r₀ T ∧
      (p.2.1 : ℝ) ∈ Icc b T ∧ (p.2.2 : V) ∈ C
    exact ⟨hp, hp, p.2.1.property, p.2.2.property⟩
  have hF := hf.comp_continuous hdiag hdiag_mem
  let L := Icc (0 : ℝ) 1
  let step (p : X × L) : ℝ := p.1.1 + (T - p.1.1) * p.2
  let arg (p : X × L) : H := (step p, (p.1.2.1, p.1.2.2))
  have hr' : Continuous (fun p : X × L => (p.1.1 : ℝ)) := hr_cont.comp continuous_fst
  have hstep : Continuous step := hr'.add ((continuous_const.sub hr').mul
    (continuous_subtype_val.comp continuous_snd))
  have harg : Continuous arg := hstep.prodMk
    ((hb_cont.comp continuous_fst).prodMk (hx_cont.comp continuous_fst))
  have hstep_mem (p : X × L) : step p ∈ Icc r₀ T := by
    have hrT : (p.1.1 : ℝ) ≤ T := p.1.1.property.2.trans hb
    have hh : 0 ≤ T - (p.1.1 : ℝ) := sub_nonneg.2 hrT
    refine ⟨p.1.1.property.1.trans (le_add_of_nonneg_right (mul_nonneg hh p.2.property.1)), ?_⟩
    calc
      step p = (p.1.1 : ℝ) + (T - p.1.1) * p.2 := rfl
      _ ≤ (p.1.1 : ℝ) + (T - p.1.1) * 1 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left p.2.property.2 hh)
      _ = T := by rw [mul_one, add_sub_cancel]
  let input (p : X × L) : ℝ × H := (step p, arg p)
  have hinput : Continuous input := hstep.prodMk harg
  have hinput_mem (p : X × L) : input p ∈ Icc r₀ T ×ˢ B := by
    change step p ∈ Icc r₀ T ∧ step p ∈ Icc r₀ T ∧
      (p.1.2.1 : ℝ) ∈ Icc b T ∧ (p.1.2.2 : V) ∈ C
    exact ⟨hstep_mem p, hstep_mem p, p.1.2.1.property, p.1.2.2.property⟩
  have hG := hg.comp_continuous hinput hinput_mem
  let compactCutoffs : CompactSpace (Icc r₀ b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let compactTimes : CompactSpace (Icc b T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let compactSpatial : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let hCX : CompactSpace X := by dsimp [X]; infer_instance
  let d (p : X) (s : ℝ) := pairKernel (W ω s) (G (s, (p.2.1, p.2.2)))
  have hI := continuous_intervalIntegral_affine_parameter (t := T) (d := d) hr_cont hG
  refine (hF.neg.sub hI).congr fun p => ?_
  exact (noisePathIntegral_eq_fixedUpper_zeroExtendedLagKernel (T := T) (W ω) K hδ ha₀
    (p.1.property.2.trans p.2.1.property.1) p.2.1.property.2 _).symm

end YangMillsGlobal.Proofs

end
