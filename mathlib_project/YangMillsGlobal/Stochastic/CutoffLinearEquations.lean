/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.SYMHEps.IsNoiseApprox
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section8.CutoffLinearSum

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import YangMillsGlobal.Heat.CurvatureGradientLocalization
import YangMillsGlobal.Heat.HigherCovariantKernelGradients
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.LocalTheory.SolutionNormSeries
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.Stochastic.CutoffPathwiseRegularityFour
import YangMillsGlobal.Stochastic.CylindricalDyadicReconstruction
import YangMillsGlobal.Stochastic.CylindricalKernelCovariance
import YangMillsGlobal.Stochastic.CylindricalKernelCutoffScale
import YangMillsGlobal.Stochastic.CylindricalScalarTimeIntegral
import YangMillsGlobal.Stochastic.CylindricalTimeLocalization
import YangMillsGlobal.Stochastic.NoiseProjectionWick
import YangMillsGlobal.YMFlow.Bracket

/-!
# Classical equations for the cutoff linear fields

The positive-cutoff terminal jets obey the kernel equation by linearity of the Wiener integral.
Uniform convergence of these jets gives the two classical equations. The finite dyadic sums
recover the same pathwise limits on one event for all dyadic cutoffs.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

private abbrev Cover := Fin 2 → ℝ
private abbrev Terminal := ℝ × Cover
private abbrev Kernel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E

private def slab (T : ℝ) : Set Terminal := Ioc 0 T ×ˢ univ

private theorem uniqueDiffOn_slab (T : ℝ) : UniqueDiffOn ℝ (slab T) :=
  (uniqueDiffOn_Ioc 0 T).prod uniqueDiffOn_univ

private noncomputable def spatialDirection (j : Fin 2) : Terminal := (0, Pi.single j 1)

private noncomputable def jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ) {k : ℕ} (v : Fin k → Terminal) (f : Terminal → F) (z : Terminal) : F :=
  iteratedFDerivWithin ℝ k f (slab T) z v

private theorem jet_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ) (v : Fin 0 → Terminal) (f : Terminal → F) (z : Terminal) :
    jet T v f z = f z := iteratedFDerivWithin_zero_apply v

private theorem jet_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {z : Terminal} (hz : z ∈ slab T) (v : Terminal) (f : Terminal → F) :
    jet T (fun _ : Fin 1 => v) f z = fderivWithin ℝ f (slab T) z v :=
  iteratedFDerivWithin_one_apply (uniqueDiffOn_slab T z hz) _

private theorem continuousOn_jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {f : Terminal → F} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (slab T))
    {k : ℕ} (v : Fin k → Terminal) :
    ContinuousOn (jet T v f) (slab T) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Terminal) F v).continuous.comp_continuousOn
    (hf.continuousOn_iteratedFDerivWithin (by simp) (uniqueDiffOn_slab T))

section Spatial

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {T : ℝ} {t : ℝ}

private theorem spatialJet_eq_partial {f : Terminal → F} {u : Torus2 → F} {x : Cover}
    (hf : DifferentiableOn ℝ f (slab T)) (ht : t ∈ Ioc 0 T)
    (hu : ∀ y, f (t, y) = u (torusProj y)) (j : Fin 2) :
    jet T (fun _ : Fin 1 => spatialDirection j) f (t, x) = torusPartial j u (torusProj x) := by
  have hz : (t, x) ∈ slab T := ⟨ht, mem_univ _⟩
  let P : Cover →L[ℝ] Terminal :=
    (0 : Cover →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Cover)
  have hline : HasFDerivAt (fun y : Cover => (t, y)) P x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have h := (hf (t, x) hz).hasFDerivWithinAt.comp_hasFDerivAt x hline
    (Eventually.of_forall fun y : Cover => (show (t, y) ∈ slab T from ⟨ht, mem_univ _⟩))
  have hu' : HasFDerivAt (u ∘ torusProj)
      ((fderivWithin ℝ f (slab T) (t, x)).comp P) x := by
    simpa only [Function.comp_def, hu] using h
  rw [jet_one hz, torusPartial_torusProj hu'.differentiableAt, hu'.fderiv]
  rfl

private theorem spatialJet_two_eq_partial {f : Terminal → F} {u : Torus2 → F} {x : Cover}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (slab T)) (ht : t ∈ Ioc 0 T)
    (hu : ∀ y, f (t, y) = u (torusProj y)) (j : Fin 2) :
    jet T (fun _ : Fin 2 => spatialDirection j) f (t, x) =
      torusPartial j (torusPartial j u) (torusProj x) := by
  let v : Fin 1 → Terminal := fun _ => spatialDirection j
  have hz : (t, x) ∈ slab T := ⟨ht, mem_univ _⟩
  have hd := hf.differentiableOn_iteratedFDerivWithin (m := 1)
    (by simp) (uniqueDiffOn_slab T)
  have he : DifferentiableOn ℝ (jet T v f) (slab T) :=
    hd.continuousMultilinear_apply_const v
  rw [← spatialJet_eq_partial he ht
    (fun y => spatialJet_eq_partial (x := y) (hf.differentiableOn (by simp)) ht hu j) j,
    jet_one hz]
  unfold jet
  rw [iteratedFDerivWithin_succ_apply_left,
    fderivWithin_continuousMultilinear_apply_const_apply (uniqueDiffOn_slab T _ hz) (hd _ hz)]
  rfl

private theorem timeJet_hasDerivAt {f : Terminal → F} {u : ℝ → F} {x : Cover}
    (hf : DifferentiableOn ℝ f (slab T)) (ht : t ∈ Ioo 0 T)
    (hu : (fun r => f (r, x)) =ᶠ[𝓝 t] u) :
    HasDerivAt u (jet T (fun _ : Fin 1 => ((1 : ℝ), 0)) f (t, x)) t := by
  have hz : (t, x) ∈ slab T := ⟨Ioo_subset_Ioc_self ht, mem_univ _⟩
  rw [jet_one hz]
  have hline : HasDerivAt (fun r : ℝ => (r, x)) ((1 : ℝ), 0) t :=
    HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)
  have hN : ∀ᶠ r in 𝓝 t, r ∈ Ioo (0 : ℝ) T := Ioo_mem_nhds ht.1 ht.2
  have h := (hf (t, x) hz).hasFDerivWithinAt.comp_hasDerivAt t hline
    (hN.mono fun r hr =>
      (show (r, x) ∈ slab T from ⟨Ioo_subset_Ioc_self hr, mem_univ _⟩))
  exact h.congr_of_eventuallyEq hu.symm

end Spatial

section Rows

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}

private theorem ae_sum_comp_kernelRows_eq_zero
    (hW : IsCylindricalWiener 𝓕 P W) {ι : Type*} [Fintype ι]
    (D : ι → E →L[ℝ] E) (K : ι → ℝ → Torus2 → E →L[ℝ] E)
    (F : ι → Fin (Module.finrank ℝ E) → cylindricalIntervalClosure E) {r H : ℝ}
    (hF : ∀ i j, (F i j : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (K i) j r H)
    (hK : ∀ s ∈ Ioc r H, ∀ y, ∑ i, (D i).comp (K i s y) = 0) :
    ∀ᵐ ω ∂P, ∑ i, D i (hW.cylindricalVectorIntegral (F i) ω) = 0 := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let e := stdOrthonormalBasis ℝ E
  have htest (j : Fin (Module.finrank ℝ E)) :
      ∀ᵐ ω ∂P, ∑ i, inner ℝ ((D i).adjoint (e j))
        (hW.cylindricalVectorIntegral (F i) ω) = 0 := by
    let f (i : ι) := cylindricalVectorTest (F i) (innerSL ℝ ((D i).adjoint (e j)))
    let μ : Measure (ℝ × Torus2) := volume
    have hf : ∑ i, f i = 0 := by
      apply Subtype.ext
      apply Lp.ext
      rw [Submodule.coe_zero, ← Submodule.subtype_apply, map_sum]
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => (f i : Lp E 2 μ)),
        ae_all_iff.2 (fun i => ae_cylindricalVectorTest_eq_adjoint (K i) r H (F i)
          ((D i).adjoint (e j)) (hF i)), Lp.coeFn_zero E 2 μ] with z hsum hz hzero
      change (∑ i, (f i : Lp E 2 μ)) z = (0 : Lp E 2 μ) z
      rw [hsum, hzero]
      have hrep (i : ι) : (f i : Lp E 2 μ) z =
          (Prod.fst ⁻¹' Ioc r H).indicator
            (fun z => (K i z.1 z.2).adjoint ((D i).adjoint (e j))) z := hz i
      simp only [hrep, Pi.zero_apply]
      by_cases hs : z.1 ∈ Ioc r H
      · have hmem : z ∈ Prod.fst ⁻¹' Ioc r H := hs
        simp only [indicator_of_mem hmem]
        have had := congrArg (fun M : E →L[ℝ] E => M.adjoint (e j)) (hK z.1 hs z.2)
        simpa only [map_sum, sum_apply, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.comp_apply, map_zero, zero_apply] using had
      · simp only [indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc r H from hs),
          Finset.sum_const_zero]
    have hI : ∑ i, hW.cylindricalIntegration (f i) = 0 := by
      rw [← map_sum, hf, map_zero]
    filter_upwards [ae_all_iff.2 fun i => hW.ae_apply_cylindricalVectorIntegral (F i)
        (innerSL ℝ ((D i).adjoint (e j))),
      Lp.coeFn_fun_finsetSum Finset.univ (fun i => hW.cylindricalIntegration (f i)),
      Lp.coeFn_zero ℝ 2 P] with ω hω hsum hzero
    have hcoord (i : ι) : inner ℝ ((D i).adjoint (e j))
        (hW.cylindricalVectorIntegral (F i) ω) = hW.cylindricalIntegration (f i) ω := hω i
    simp only [hcoord, ← hsum, hI, hzero, Pi.zero_apply]
  filter_upwards [ae_all_iff.2 htest] with ω hω
  apply e.repr.injective
  ext j
  rw [OrthonormalBasis.repr_apply_apply, map_zero, PiLp.zero_apply, inner_sum]
  simpa only [ContinuousLinearMap.adjoint_inner_left] using hω j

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

private theorem jet_weightedCutoff_eq_zero
    (K : Kernel E) (a : ℝ → ℝ) (w : ℝ → TestDual E) {T δ H : ℝ}
    (ha : ∀ u ∈ Icc 0 δ, a u = 0) {z : Terminal} (hz : z.1 ∈ Ioo H (H + δ))
    {k : ℕ} (v : Fin k → Terminal) :
    jet T v (weightedCutoff K a w H) z = 0 := by
  have hN : ∀ᶠ u : Terminal in 𝓝 z, u.1 ∈ Ioo H (H + δ) :=
    continuous_fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hz.1 hz.2)
  have hEq : weightedCutoff K a w H =ᶠ[𝓝 z] (fun _ => (0 : E)) :=
    hN.mono fun _ hu => weightedCutoff_eq_zero K a w ha hu.1.le (by linarith [hu.2])
  unfold jet
  rw [hEq.filter_mono nhdsWithin_le_nhds |>.iteratedFDerivWithin_eq
    (hEq.eq_of_nhds) k]
  simp

private theorem ae_positiveCutoff_jet_relation
    (hW : IsCylindricalWiener 𝓕 P W) {T : ℝ}
    {A : ℝ → (Torus2 → E) → Torus2 → E} {K : Kernel E}
    (hK : IsFundamentalSolOn A T K) {δ : ℝ} (hδ : 0 < δ)
    {a : Bool → ℝ → ℝ} (ha : ∀ b, ContDiff ℝ (⊤ : ℕ∞) (a b))
    (ha₀ : ∀ b u, u ∈ Icc 0 δ → a b u = 0) {ι : Type*} [Fintype ι]
    (b : ι → Bool) (k : ι → ℕ) (v : ∀ i, Fin (k i) → Terminal)
    (D : ι → E →L[ℝ] E) {z : Terminal}
    {r H : ℝ≥0} (hr : 0 < r) (hrH : r ≤ H) (hz : z.1 ∈ Ioo (H : ℝ) T)
    (hgap : z.1 < H + δ)
    (hJ : ∀ s ∈ Ioc (r : ℝ) (H : ℝ), ∀ y,
      ∑ i, (D i).comp (jet T (v i)
        (fun u => zeroExtendedLagKernel K (a (b i)) u.1 (torusProj u.2) s y) z) = 0) :
    ∀ᵐ ω ∂P, ∑ i, D i (jet T (v i) (weightedCutoff K (a (b i)) (W ω) r) z) = 0 := by
  have hrows (i : ι) := exists_ae_terminalJet_sub_eq_cylindricalVectorIntegral
    hW hK (ha (b i)) hδ (ha₀ (b i)) hr hrH hz (k i) (v i)
  choose F hF hEq using hrows
  let J (i : ι) (s : ℝ) (y : Torus2) :=
    jet T (v i) (fun u => zeroExtendedLagKernel K (a (b i)) u.1 (torusProj u.2) s y) z
  have hsum := ae_sum_comp_kernelRows_eq_zero hW D J F hF hJ
  filter_upwards [hsum, ae_all_iff.2 hEq] with ω hsum hEq
  have he (i : ι) : jet T (v i) (weightedCutoff K (a (b i)) (W ω) r) z =
      hW.cylindricalVectorIntegral (F i) ω := by
    have hzero := jet_weightedCutoff_eq_zero K (a (b i)) (W ω) (T := T)
      (ha₀ (b i)) ⟨hz.1, hgap⟩ (v i)
    have h := hEq i
    change jet T (v i) (weightedCutoff K (a (b i)) (W ω) r) z -
      jet T (v i) (weightedCutoff K (a (b i)) (W ω) H) z = _ at h
    simpa only [hzero, sub_zero] using h
  simpa only [he] using hsum

private theorem ae_limit_weightedJet_relation
    (hW : IsCylindricalWiener 𝓕 P W) {T : ℝ} (hT : 0 < T)
    {A : ℝ → (Torus2 → E) → Torus2 → E} {K : Kernel E} (hK : IsFundamentalSolOn A T K)
    (hComp : ∀ {s r t : ℝ}, 0 < s → s < r → r < t → t ≤ T → ∀ y x,
      K s y t x = ∫ z, (K r z t x).comp (K s y r z))
    (hBound : ∀ b ∈ Ioc (0 : ℝ) T, ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b T → δ ≤ t - s →
        ∀ x y : Torus2, ‖K s y t x‖ ≤ M)
    {δ : ℝ} (hδ : 0 < δ) {a : Bool → ℝ → ℝ} (ha : ∀ b, ContDiff ℝ (⊤ : ℕ∞) (a b))
    (ha₀ : ∀ b u, u ∈ Icc 0 δ → a b u = 0) {ι : Type*} [Fintype ι]
    (b : ι → Bool) (k : ι → ℕ) (v : ∀ i, Fin (k i) → Terminal)
    (D : ι → Terminal → E →L[ℝ] E) (hD : ∀ i, ContinuousOn (D i) (slab T))
    (hJ : ∀ z : Terminal, z.1 ∈ Ioo 0 T → ∀ s ∈ Ioo 0 z.1, ∀ y,
      ∑ i, (D i z).comp (jet T (v i)
        (fun u => zeroExtendedLagKernel K (a (b i)) u.1 (torusProj u.2) s y) z) = 0) :
    ∀ᵐ ω ∂P, ∃ U : Bool → Terminal → E,
      (∀ c, ContDiffOn ℝ (⊤ : ℕ∞) (U c) (slab T)) ∧
      (∀ c z, z ∈ slab T →
        Tendsto (fun r => weightedCutoff K (a c) (W ω) r z) (𝓝[>] 0) (𝓝 (U c z))) ∧
      ∀ z : Terminal, z.1 ∈ Ioo 0 T → ∑ i, D i z (jet T (v i) (U (b i)) z) = 0 := by
  classical
  let O : Set Terminal := Ioo 0 T ×ˢ univ
  have hO : O ⊆ slab T := fun _ hz => ⟨Ioo_subset_Ioc_self hz.1, hz.2⟩
  obtain ⟨d, hd, hdense⟩ := TopologicalSpace.exists_countable_dense O
  -- Leave the upper end of the source window inside the region where both weights vanish.
  let H (z : O) : ℝ≥0 :=
    ⟨max ((z : Terminal).1 / 2) ((z : Terminal).1 - δ / 2),
      (half_pos z.property.1.1).le.trans (le_max_left _ _)⟩
  have hH (z : O) : 0 < (H z : ℝ) := (half_pos z.property.1.1).trans_le (le_max_left _ _)
  let r (z : O) (n : ℕ) : ℝ≥0 := ⟨(H z : ℝ) / ((n : ℝ) + 1), by positivity⟩
  have hr (z : O) (n : ℕ) : 0 < r z n :=
    NNReal.coe_pos.mp (div_pos (hH z) (by positivity))
  have hrH (z : O) (n : ℕ) : r z n ≤ H z :=
    NNReal.coe_le_coe.mp (div_le_self (H z).coe_nonneg (by simp))
  have hzH (z : O) : (z : Terminal).1 ∈ Ioo (H z : ℝ) T :=
    ⟨max_lt (half_lt_self z.property.1.1) (sub_lt_self _ (half_pos hδ)), z.property.1.2⟩
  have hzδ (z : O) : (z : Terminal).1 < H z + δ := by
    have hh : (z : Terminal).1 - δ / 2 ≤ (H z : ℝ) := le_max_right _ _
    linarith
  have hFinite (z : O) (n : ℕ) :
      ∀ᵐ ω ∂P, ∑ i, D i z (jet T (v i) (weightedCutoff K (a (b i)) (W ω) (r z n)) z) = 0 :=
    ae_positiveCutoff_jet_relation hW hK hδ ha ha₀ b k v (fun i => D i z)
      (hr z n) (hrH z n) (hzH z) (hzδ z)
      (fun s hs y => hJ z z.property.1 s
        ⟨(NNReal.coe_pos.mpr (hr z n)).trans hs.1, hs.2.trans_lt (hzH z).1⟩ y)
  have hSmooth (c : Bool) := ae_exists_smooth_limit_weightedNoisePathIntegral
    hW hT hK hComp hBound (a c) (ha c) hδ (ha₀ c)
  have hdenseAE := (ae_ball_iff hd).2 (fun z _ => ae_all_iff.2 (hFinite z))
  filter_upwards [ae_all_iff.2 hSmooth, hdenseAE] with ω hω hωd
  choose U hU hConv using hω
  have hJet {l : ℕ} (w : Fin l → Terminal) (c : Bool) (z : Terminal) (hz : z ∈ slab T) :
      Tendsto (fun r => jet T w (weightedCutoff K (a c) (W ω) r) z)
        (𝓝[>] 0) (𝓝 (jet T w (U c) z)) := by
    have h := (hConv c z.1 hz.1 l).tendsto_at
      (x := z) ⟨⟨le_rfl, hz.1.2⟩, mem_univ _⟩
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin l => Terminal) E w
    exact L.continuous.continuousAt.tendsto.comp h
  refine ⟨U, hU, fun c z hz => ?_, fun z hz => ?_⟩
  · simpa only [jet_zero] using hJet (fun _ : Fin 0 => (0 : Terminal)) c z hz
  · let R (z : O) := ∑ i, D i z (jet T (v i) (U (b i)) z)
    have hR : Continuous R := by
      apply continuous_finsetSum
      intro i _
      exact ((hD i).clm_apply (continuousOn_jet (hU (b i)) (v i))).comp_continuous
        continuous_subtype_val (fun z => hO z.property)
    have hRd : EqOn R (fun _ => 0) d := by
      intro z hz
      have hrLim : Tendsto (fun n => (r z n : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
        simp only [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n => NNReal.coe_pos.mpr (hr z n)⟩
        change Tendsto (fun n : ℕ => (H z : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)
        simpa only [div_eq_mul_inv, one_mul, mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (H z : ℝ)
      have hlim (i : ι) :=
        (D i z).continuous.continuousAt.tendsto.comp
          ((hJet (v i) (b i) z (hO z.property)).comp hrLim)
      have h := tendsto_finsetSum Finset.univ (fun i _ => hlim i)
      exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun n => (hωd z hz n).symm)
    exact hRd.closure hR continuous_const (hdense (⟨z, hz, mem_univ _⟩ : O))

end Rows

section Equation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : ℝ}

private abbrev EquationTerm := Fin 3 ⊕ (Fin 2 ⊕ Fin 2)

private def equationOrder : EquationTerm → ℕ
  | .inl i => if i = 0 then 1 else 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

private noncomputable def equationDirection (i : EquationTerm) : Fin (equationOrder i) → Terminal :=
  fun _ => match i with
    | .inl _ => (1, 0)
    | .inr (.inl j) | .inr (.inr j) => spatialDirection j

private def equationUsesDerivative : EquationTerm → Bool
  | .inl i => decide (i = 2)
  | .inr _ => false

private noncomputable def equationCoefficient
    (D : Fin 2 → Terminal → E →L[ℝ] E) (Z : Terminal → E →L[ℝ] E) :
    EquationTerm → Terminal → E →L[ℝ] E
  | .inl i => fun z => if i = 0 then ContinuousLinearMap.id ℝ E
    else if i = 1 then -Z z else -(ContinuousLinearMap.id ℝ E)
  | .inr (.inl j) => fun z => -D j z
  | .inr (.inr _) => fun _ => -(ContinuousLinearMap.id ℝ E)

omit [FiniteDimensional ℝ E] in
private theorem equation_sum_apply (D : Fin 2 → Terminal → E →L[ℝ] E)
    (Z : Terminal → E →L[ℝ] E) (U : Bool → Terminal → E) (z : Terminal) :
    (∑ i : EquationTerm, equationCoefficient D Z i z
      (jet T (equationDirection i) (U (equationUsesDerivative i)) z)) =
      jet T (fun _ : Fin 1 => ((1 : ℝ), 0)) (U false) z -
        ((∑ j : Fin 2, (jet T (fun _ : Fin 2 => spatialDirection j) (U false) z +
          D j z (jet T (fun _ : Fin 1 => spatialDirection j) (U false) z))) +
          Z z (U false z)) - U true z := by
  have htime : jet T (equationDirection (.inl 0)) (U false) z =
      jet T (fun _ : Fin 1 => ((1 : ℝ), 0)) (U false) z := rfl
  have hpotential : jet T (equationDirection (.inl 1)) (U false) z = U false z :=
    jet_zero T _ _ _
  have hforce : jet T (equationDirection (.inl 2)) (U true) z = U true z :=
    jet_zero T _ _ _
  have hfirst (j : Fin 2) : jet T (equationDirection (.inr (.inl j))) (U false) z =
      jet T (fun _ : Fin 1 => spatialDirection j) (U false) z := rfl
  have hsecond (j : Fin 2) : jet T (equationDirection (.inr (.inr j))) (U false) z =
      jet T (fun _ : Fin 2 => spatialDirection j) (U false) z := rfl
  simp only [Fintype.sum_sum_type, Fin.sum_univ_three, equationCoefficient,
    equationUsesDerivative, ContinuousLinearMap.id_apply, neg_apply, Fin.isValue]
  norm_num [htime, hpotential, hforce, hfirst, hsecond, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  abel

private noncomputable def lagWeight (a : ℝ → ℝ) (b : Bool) : ℝ → ℝ :=
  if b then deriv a else a

private theorem smooth_zeroExtended_column {A : ℝ → (Torus2 → E) → Torus2 → E}
    {K : Kernel E} (hK : IsFundamentalSolOn A T K) {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) {δ : ℝ} (hδ : 0 < δ)
    (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0) {s : ℝ} (hs : 0 < s) (y : Torus2) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Terminal => zeroExtendedLagKernel K a z.1 (torusProj z.2) s y) (slab T) := by
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  let g (z : Terminal) : (ℝ × Terminal) × Cover := ((s, z), η)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
  exact (contDiffOn_zeroExtendedLagKernel hK ha hδ ha₀).comp hg.contDiffOn
    (fun z hz => ⟨⟨hs, ⟨hz.1.2, hz.2⟩⟩, mem_univ _⟩)

omit [FiniteDimensional ℝ E] in
private theorem torusPartial_const_smul_smooth {u : Torus2 → E}
    (hu : Differentiable ℝ (u ∘ torusProj)) (c : ℝ) (j : Fin 2) :
    torusPartial j (fun x => c • u x) = fun x => c • torusPartial j u x := by
  ext x
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hd := (hu ξ).hasFDerivAt.const_smul c
  change HasFDerivAt ((fun x => c • u x) ∘ torusProj) _ ξ at hd
  rw [torusPartial_torusProj hd.differentiableAt, hd.fderiv, torusPartial_torusProj (hu ξ)]
  rfl

private theorem weighted_kernel_equation {A : ℝ → (Torus2 → E) → Torus2 → E} {K : Kernel E}
    (hK : IsFundamentalSolOn A T K) {δ : ℝ} (hδ : 0 < δ)
    {a : ℝ → ℝ} (ha : ∀ b, ContDiff ℝ (⊤ : ℕ∞) (lagWeight a b))
    (ha₀ : ∀ b u, u ∈ Icc 0 δ → lagWeight a b u = 0)
    (D : Fin 2 → Terminal → E →L[ℝ] E) (Z : Terminal → E →L[ℝ] E)
    (hExpand : ∀ z : Terminal, z ∈ slab T → ∀ u : Torus2 → E,
      ContDiff ℝ 2 (u ∘ torusProj) →
      A z.1 u (torusProj z.2) =
        (∑ j : Fin 2, (torusPartial j (torusPartial j u) (torusProj z.2) +
          D j z (torusPartial j u (torusProj z.2)))) + Z z (u (torusProj z.2)))
    (hColumn : ∀ {s t : ℝ}, 0 < s → s < t → t < T → ∀ y x : Torus2, ∀ e : E,
      HasDerivAt (fun r => K s y r x e) (A t (fun z => K s y t z e) x) t)
    (z : Terminal) (hz : z.1 ∈ Ioo 0 T) (s : ℝ) (hs : s ∈ Ioo 0 z.1) (y : Torus2) :
    ∑ i : EquationTerm, (equationCoefficient D Z i z).comp (jet T (equationDirection i)
      (fun u => zeroExtendedLagKernel K (lagWeight a (equationUsesDerivative i))
        u.1 (torusProj u.2) s y) z) = 0 := by
  ext e
  simp only [sum_apply, ContinuousLinearMap.comp_apply, zero_apply]
  let J (b : Bool) (u : Terminal) :=
    zeroExtendedLagKernel K (lagWeight a b) u.1 (torusProj u.2) s y
  let V (b : Bool) (u : Terminal) := J b u e
  have hz' : z ∈ slab T := ⟨Ioo_subset_Ioc_self hz, mem_univ _⟩
  have hJ (b : Bool) := smooth_zeroExtended_column hK (ha b) hδ (ha₀ b) hs.1 y
  have hV (b : Bool) : ContDiffOn ℝ (⊤ : ℕ∞) (V b) (slab T) :=
    (hJ b).clm_apply contDiffOn_const
  have he (i : EquationTerm) : jet T (equationDirection i) (J (equationUsesDerivative i)) z e =
      jet T (equationDirection i) (V (equationUsesDerivative i)) z :=
    (iteratedFDerivWithin_clm_apply_const_apply (uniqueDiffOn_slab T)
      (hJ (equationUsesDerivative i)) (by simp) hz').symm
  change (∑ i, equationCoefficient D Z i z
    (jet T (equationDirection i) (J (equationUsesDerivative i)) z e)) = 0
  rw [show (∑ i, equationCoefficient D Z i z
      (jet T (equationDirection i) (J (equationUsesDerivative i)) z e)) =
      ∑ i, equationCoefficient D Z i z
        (jet T (equationDirection i) (V (equationUsesDerivative i)) z) by simp only [he],
    equation_sum_apply]
  let t := z.1
  let x := torusProj z.2
  let u (w : Torus2) := K s y t w e
  let c := a (t - s)
  have hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    have h := hK.1.comp_contDiff
      (contDiff_const.prodMk ((contDiff_const (c := η)).prodMk
        (contDiff_const.prodMk contDiff_id))) (fun _ => ⟨hs.1, hs.2, hz.2.le⟩)
    exact (ContinuousLinearMap.apply ℝ E e).contDiff.comp h
  have hFirst (j : Fin 2) : jet T (fun _ : Fin 1 => spatialDirection j) (V false) z =
      c • torusPartial j u x := by
    rw [spatialJet_eq_partial ((hV false).differentiableOn (by simp)) hz'.1
      (u := fun y => c • u y)
      (fun y => by simp [V, J, zeroExtendedLagKernel, lagWeight, hs.2, c, u, t]) j,
      torusPartial_const_smul_smooth (hu.differentiable (by simp))]
  have hSecond (j : Fin 2) : jet T (fun _ : Fin 2 => spatialDirection j) (V false) z =
      c • torusPartial j (torusPartial j u) x := by
    rw [spatialJet_two_eq_partial (hV false) hz'.1 (u := fun y => c • u y)
      (fun y => by simp [V, J, zeroExtendedLagKernel, lagWeight, hs.2, c, u, t]) j,
      torusPartial_const_smul_smooth (hu.differentiable (by simp)),
      torusPartial_const_smul_smooth]
    exact differentiable_torusPartial_lift (hu.of_le (by simp)) j
  have hBase : V false z = c • u x := by
    simp [V, J, zeroExtendedLagKernel, lagWeight, hs.2, c, u, t, x]
  have hForce : V true z = deriv a (t - s) • u x := by
    simp [V, J, zeroExtendedLagKernel, lagWeight, hs.2, u, t, x]
  have hLag : HasDerivAt (fun r => a (r - s)) (deriv a (t - s)) t := by
    have hh : ContDiff ℝ (⊤ : ℕ∞) a := ha false
    simpa only [Function.comp_def, id_eq, mul_one] using
      ((hh.differentiable (by simp) _).hasDerivAt.comp t ((hasDerivAt_id t).sub_const s))
  have hTime : jet T (fun _ : Fin 1 => ((1 : ℝ), 0)) (V false) z =
      deriv a (t - s) • u x + c • A t u x := by
    have h1 := timeJet_hasDerivAt ((hV false).differentiableOn (by simp)) hz
      (x := z.2) (u := fun r => V false (r, z.2)) EventuallyEq.rfl
    have h2 := hLag.smul (hColumn hs.1 hs.2 hz.2 y x e)
    have hN : ∀ᶠ r in 𝓝 t, s < r := Ioi_mem_nhds hs.2
    have hEq : (fun r => a (r - s) • K s y r x e) =ᶠ[𝓝 t] (fun r => V false (r, z.2)) :=
      hN.mono fun r hr => by simp [V, J, zeroExtendedLagKernel, lagWeight, hr, x]
    exact h1.unique ((h2.congr_of_eventuallyEq hEq.symm).congr_deriv (add_comm _ _))
  rw [hTime, hForce, hBase, hExpand z hz' u (hu.of_le (by simp))]
  simp only [hFirst, hSecond, map_smul, ← smul_add, ← Finset.smul_sum, t, x]
  abel

private noncomputable def weightedResponse (K : Kernel E) (a : ℝ → ℝ)
    (w : ℝ → TestDual E) (t : ℝ) (x : Torus2) : E :=
  pathwiseResponse w (fun s y => a (t - s) • K s y t x) t

private theorem ae_classical_weightedResponse
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}
    (hW : IsCylindricalWiener 𝓕 P W) (hT : 0 < T)
    {A : ℝ → (Torus2 → E) → Torus2 → E} {K : Kernel E} (hK : IsFundamentalSolOn A T K)
    (hComp : ∀ {s r t : ℝ}, 0 < s → s < r → r < t → t ≤ T → ∀ y x,
      K s y t x = ∫ z, (K r z t x).comp (K s y r z))
    (hBound : ∀ b ∈ Ioc (0 : ℝ) T, ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b T → δ ≤ t - s →
        ∀ x y : Torus2, ‖K s y t x‖ ≤ M)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    (D : Fin 2 → Terminal → E →L[ℝ] E) (Z : Terminal → E →L[ℝ] E)
    (hD : ∀ j, ContinuousOn (D j) (slab T)) (hZ : ContinuousOn Z (slab T))
    (hExpand : ∀ z : Terminal, z ∈ slab T → ∀ u : Torus2 → E,
      ContDiff ℝ 2 (u ∘ torusProj) →
      A z.1 u (torusProj z.2) =
        (∑ j : Fin 2, (torusPartial j (torusPartial j u) (torusProj z.2) +
          D j z (torusPartial j u (torusProj z.2)))) + Z z (u (torusProj z.2)))
    (hColumn : ∀ {s t : ℝ}, 0 < s → s < t → t < T → ∀ y x : Torus2, ∀ e : E,
      HasDerivAt (fun r => K s y r x e) (A t (fun z => K s y t z e) x) t) :
    ∀ᵐ ω ∂P, ∃ F : ℝ → Torus2 → E,
      IsNoiseApprox ρ ε T K (W ω) F ∧
      IsClassicalSolOn (fun t l x => A t l x + F t x) (Ioc 0 T)
        (weightedResponse K (rhoEps ρ ε) (W ω)) := by
  let a := rhoEps ρ ε
  have ha : ContDiff ℝ (⊤ : ℕ∞) a := hρ.1.comp (contDiff_const.mul contDiff_id)
  have ha' (b : Bool) : ContDiff ℝ (⊤ : ℕ∞) (lagWeight a b) := by
    cases b
    · exact ha
    · exact (ha.of_le (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).deriv'
  have hδ : 0 < ε ^ 2 := sq_pos_of_pos hε
  have ha₀ (b : Bool) (u : ℝ) (hu : u ∈ Icc 0 (ε ^ 2)) : lagWeight a b u = 0 := by
    cases b
    · exact rhoEps_eq_zero_of_mem_Icc_lag hρ hε hu
    · exact deriv_rhoEps_eq_zero_of_mem_Icc hρ hε hu
  have hc (i : EquationTerm) : ContinuousOn (equationCoefficient D Z i) (slab T) := by
    rcases i with i | j | j
    · by_cases hi : i = 0
      · simpa [equationCoefficient, hi] using
          (continuousOn_const (c := ContinuousLinearMap.id ℝ E) (s := slab T))
      · by_cases hi' : i = 1
        · simpa [equationCoefficient, hi, hi'] using hZ.neg
        · simpa [equationCoefficient, hi, hi'] using
            (continuousOn_const (c := -(ContinuousLinearMap.id ℝ E)) (s := slab T))
    · exact (hD j).neg
    · exact continuousOn_const
  have hEvent := ae_limit_weightedJet_relation hW hT hK hComp hBound hδ ha' ha₀
    equationUsesDerivative equationOrder equationDirection (equationCoefficient D Z) hc
    (weighted_kernel_equation hK hδ ha' ha₀ D Z hExpand hColumn)
  filter_upwards [hEvent] with ω hω
  obtain ⟨U, hU, hLim, hEq⟩ := hω
  let R (b : Bool) := weightedResponse K (lagWeight a b) (W ω)
  have hR (b : Bool) (z : Terminal) (hz : z ∈ slab T) :
      R b z.1 (torusProj z.2) = U b z := by
    unfold R weightedResponse pathwiseResponse
    rw [ite_eq_left hz.1.1]
    exact (hLim b z hz).limUnder_eq
  refine ⟨R true, ?_, ?_⟩
  · intro t ht x
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have hz : (t, ξ) ∈ slab T := ⟨ht, mem_univ _⟩
    rw [hR true (t, ξ) hz]
    exact hLim true (t, ξ) hz
  · refine ⟨(hU false).congr (hR false), fun t ht x => ?_⟩
    rw [interior_Ioc] at ht
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    let z : Terminal := (t, ξ)
    have hz : z ∈ slab T := ⟨Ioo_subset_Ioc_self ht, mem_univ _⟩
    have hs : ∀ y, U false (t, y) = R false t (torusProj y) :=
      fun y => (hR false (t, y) ⟨hz.1, mem_univ _⟩).symm
    have hu : ContDiff ℝ 2 (R false t ∘ torusProj) := by
      rw [← contDiffOn_univ]
      exact (((hU false).of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun y _ => ⟨hz.1, mem_univ y⟩)).congr (fun y _ => (hs y).symm)
    have hd := timeJet_hasDerivAt ((hU false).differentiableOn (by simp)) ht (x := ξ)
      (u := fun r => R false r (torusProj ξ)) (by
        have hn : ∀ᶠ r in 𝓝 t, r ∈ Ioo (0 : ℝ) T := Ioo_mem_nhds ht.1 ht.2
        exact hn.mono fun r hr => (hR false (r, ξ) ⟨Ioo_subset_Ioc_self hr, mem_univ _⟩).symm)
    have hE := hEq z ht
    rw [equation_sum_apply] at hE
    have hFirst (j : Fin 2) : jet T (fun _ : Fin 1 => spatialDirection j) (U false) z =
        torusPartial j (R false t) (torusProj z.2) :=
      spatialJet_eq_partial (x := ξ) ((hU false).differentiableOn (by simp)) hz.1 hs j
    have hSecond (j : Fin 2) : jet T (fun _ : Fin 2 => spatialDirection j) (U false) z =
        torusPartial j (torusPartial j (R false t)) (torusProj z.2) :=
      spatialJet_two_eq_partial (x := ξ) (hU false) hz.1 hs j
    change HasDerivAt (fun r => R false r (torusProj ξ))
      (A t (R false t) (torusProj ξ) + R true t (torusProj ξ)) t
    rw [hExpand z hz (R false t) hu, hR true z hz]
    rw [sub_sub] at hE
    have hbase : U false z = R false t (torusProj ξ) := hs ξ
    simp only [hFirst, hSecond, hbase] at hE
    exact hd.congr_deriv (sub_eq_zero.mp hE)

end Equation

section Reconstruction

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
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
        weightedResponse K (rhoEps ρ ((2 : ℝ) ^ m)⁻¹) (W ω) t x := by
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
  rw [hsums, weightedResponse, pathwiseResponse, ite_eq_left ht.1]
  exact hLag.limUnder_eq.symm

private theorem weightedResponse_eq_zero_of_short (K : Kernel E) (w : ℝ → TestDual E)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε t : ℝ} (hε : 0 < ε)
    (ht : 0 < t) (htε : t ≤ ε ^ 2) (x : Torus2) :
    weightedResponse K (rhoEps ρ ε) w t x = 0 := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  unfold weightedResponse pathwiseResponse
  rw [ite_eq_left ht]
  have h : Tendsto (fun r => weightedCutoff K (rhoEps ρ ε) w r (t, ξ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT ht] with r hr
    exact (weightedCutoff_eq_zero K (rhoEps ρ ε) w
      (fun _ hu => rhoEps_eq_zero_of_mem_Icc_lag hρ hε hu) hr.2
      ((sub_le_self _ hr.1.le).trans htε)).symm
  exact h.limUnder_eq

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

private theorem continuousOn_slab_of_closed {E : Type*} [TopologicalSpace E] {T : ℝ}
    {f : Terminal → E} (hf : ∀ a, 0 < a → a < T → ContinuousOn f (Icc a T ×ˢ univ)) :
    ContinuousOn f (slab T) := by
  intro z hz
  have ha : z.1 / 2 < z.1 := half_lt_self hz.1.1
  refine (hf (z.1 / 2) (half_pos hz.1.1) (ha.trans_le hz.1.2) z
    ⟨⟨ha.le, hz.1.2⟩, hz.2⟩).mono_of_mem_nhdsWithin ?_
  have hn : ∀ᶠ u : Terminal in 𝓝 z, z.1 / 2 < u.1 :=
    continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds ha)
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hu'
  exact ⟨⟨hu.le, hu'.1.2⟩, hu'.2⟩

private theorem classical_congr_on_positive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {A : ℝ → (Torus2 → E) → Torus2 → E} {u v : ℝ → Torus2 → E}
    (hu : IsClassicalSolOn A (Ioc 0 T) u) (h : EqOn v u (Ioc 0 T)) :
    IsClassicalSolOn A (Ioc 0 T) v := by
  refine ⟨hu.1.congr (fun z hz => congrFun (h hz.1) _), fun t ht x => ?_⟩
  have hd := hu.2 t ht x
  rw [h (interior_subset ht)]
  have ht' : t ∈ Ioo 0 T := by rwa [interior_Ioc] at ht
  have hn : ∀ᶠ r in 𝓝 t, r ∈ Ioo (0 : ℝ) T := Ioo_mem_nhds ht'.1 ht'.2
  exact hd.congr_of_eventuallyEq (hn.mono fun _ hr => congrFun (h (Ioo_subset_Ioc_self hr)) x)

private theorem continuousOn_field_firstPartials {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {u : ℝ → Torus2 → E}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Terminal => u z.1 (torusProj z.2)) (slab T)) :
    ContinuousOn (fun z : ℝ × Torus2 => (u z.1 z.2, fun j : Fin 2 => torusPartial j (u z.1) z.2))
      (Ioc 0 T ×ˢ univ) := by
  apply continuousOn_torus_slab_of_lift
  apply hu.continuousOn.prodMk
  apply continuousOn_pi.2
  intro j
  exact (continuousOn_jet hu (fun _ : Fin 1 => spatialDirection j)).congr
    (fun z hz => (spatialJet_eq_partial (hu.differentiableOn (by simp)) hz.1 (fun _ => rfl) j).symm)

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Y" => NoiseSpace 𝔤 V

/-- Internal (L7744–7759, L7848–7873). On one event, every dyadic cutoff linear field solves
the two classical forced heat equations with the prescribed pathwise noise approximations.
It vanishes near the initial time and is jointly continuous with its first spatial derivatives
on the closed slab required by the quadratic cutoff identity. -/
theorem ae_cutoffLinearSum_classical_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y}
    (hW : IsCylindricalWiener 𝓕 P W) {κ T : ℝ} (_hκ : 0 < κ) (hκ₁ : κ < 1)
    {A₀ : TestDual Conn} {B : ℝ → Torus2 → Conn} (hB : IsInitialClassFlow S κ T A₀ B)
    {q : ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn}
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hp : IsCovHeatKernel (higgsAct S) T B p)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (hT : 0 < T) (hShort : T ≤ 1 / 128) :
    ∀ᵐ ω ∂P, ∀ m : ℕ,
      let ε := ((2 : ℝ) ^ m)⁻¹
      let L := cutoffLinearSum T χ ρ q p (W ω) m
      ∃ (ξ : ℝ → Torus2 → Conn) (ζ : ℝ → Torus2 → V),
        IsNoiseApprox ρ ε T q (fun s => noiseConn (W ω s)) ξ ∧
        IsNoiseApprox ρ ε T p (fun s => noiseHiggs (W ω s)) ζ ∧
        IsClassicalSolOn (fun t l x => covLapCurv S S.bracket (B t) l x + ξ t x)
          (Ioc 0 T) (fun t x => (L t x).fst) ∧
        IsClassicalSolOn (fun t l x => covLap (higgsAct S) (B t) l x + ζ t x)
          (Ioc 0 T) (fun t x => (L t x).snd) ∧
        (∃ δ > 0, ∀ t ∈ Ioc 0 T, t < δ → L t = 0) ∧
        ContinuousOn
          (fun z : ℝ × Torus2 => (L z.1 z.2, fun i : Fin 2 => torusPartial i (L z.1) z.2))
          (Icc (ε ^ 2) T ×ˢ univ) := by
  let br := S.bracket.toContinuousBilinearMap
  let act := S.ρStar.toContinuousLinearMap
  let A := fun t => covLapCurv S S.bracket (B t)
  let H := fun t => covLap (higgsAct S) (B t)
  have hQ : IsFundamentalSolOn A T q := hq
  have hP : IsFundamentalSolOn H T p := hp
  have hflow : IsYMFlowOn S (Ioc 0 T) B := hB.1.2.1
  have hBS {b : ℝ} (hb : 0 < b) :
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : Terminal => B z.1 (torusProj z.2)) (Icc b T ×ˢ univ) :=
    hflow.1.mono (fun _ hz => ⟨⟨hb.trans_le hz.1.1, hz.1.2⟩, hz.2⟩)
  have hCQ {s r t : ℝ} (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T) (y x : Torus2) :
      q s y t x = ∫ z, (q r z t x).comp (q s y r z) :=
    isCovHeatKernelCurv_bracket_comp S hflow hq hs hsr hrt ht y x
  have hCP {s r t : ℝ} (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T) (y x : Torus2) :
      p s y t x = ∫ z, (p r z t x).comp (p s y r z) :=
    isCovHeatKernel_comp (higgsAct S) S.inner_rhoStar_left hp hs hsr hrt ht
      (hBS (hs.trans hsr)) y x
  have hT₁ : T ≤ 1 := hShort.trans (by norm_num)
  obtain ⟨G, hG⟩ := hB.exists_norm_isCovHeatKernelCurv_le_uniform hκ₁ hq
  have hBQ := positiveGapBound_of_heatEnvelope hT₁ G.coe_nonneg
    (fun {s t} hs hst ht y x => hG s t hs hst ht y x)
  have hBP := positiveGapBound_of_heatEnvelope (K := p) hT₁ (G := 1) zero_le_one
    (fun {s t} hs hst ht y x => by
      simpa only [one_mul] using
        norm_isCovHeatKernel_le_torusHeatKernel_of_skew (higgsAct S) S.inner_rhoStar_left hp
          hs hst ht (fun r hr => contDiff_torusLift_slice (f := B) (hflow.1.of_le (by simp))
            ⟨hs.trans hr.1, hr.2.le.trans ht⟩) y x)
  let DQ (j : Fin 2) (z : Terminal) := covLapCurvFirstOrder br (B z.1) j (torusProj z.2)
  let ZQ (z : Terminal) := covLapCurvZerothOrder S br (B z.1) (torusProj z.2)
  let DP (j : Fin 2) (z : Terminal) := covLapFirstOrder act (B z.1) j (torusProj z.2)
  let ZP (z : Terminal) := covLapZerothOrder act (B z.1) (torusProj z.2)
  have hDQ (j : Fin 2) : ContinuousOn (DQ j) (slab T) :=
    (contDiffOn_covLapCurvFirstOrder_lift br hflow.1 j).continuousOn
  have hDP (j : Fin 2) : ContinuousOn (DP j) (slab T) :=
    (contDiffOn_covLapFirstOrder_lift act hflow.1 j).continuousOn
  have hZQ : ContinuousOn ZQ (slab T) := continuousOn_slab_of_closed fun b hb hbT =>
    (contDiffOn_covLapCurvZerothOrder_lift S br hbT (m := 0)
      ((hBS hb).of_le (by simp))).continuousOn
  have hZP : ContinuousOn ZP (slab T) := continuousOn_slab_of_closed fun b hb hbT =>
    (contDiffOn_covLapZerothOrder_lift act hbT (m := 0) ((hBS hb).of_le (by simp))).continuousOn
  have hExpandQ (z : Terminal) (hz : z ∈ slab T) (u : Torus2 → Conn)
      (hu : ContDiff ℝ 2 (u ∘ torusProj)) :
      A z.1 u (torusProj z.2) =
        (∑ j : Fin 2, (torusPartial j (torusPartial j u) (torusProj z.2) +
          DQ j z (torusPartial j u (torusProj z.2)))) + ZQ z (u (torusProj z.2)) := by
    have hb : (ContinuousLinearMap.coeLM ℝ).comp br.toLinearMap = S.bracket := by
      ext X v
      exact S.bracket.toContinuousBilinearMap_apply X v
    have h := covLapCurv_eq_sum_torusPartial_add S br
      (contDiff_torusLift_slice (f := B) (hflow.1.of_le (by simp)) hz.1) hu (torusProj z.2)
    simpa only [hb, A, DQ, ZQ] using h
  have hExpandP (z : Terminal) (hz : z ∈ slab T) (u : Torus2 → V)
      (hu : ContDiff ℝ 2 (u ∘ torusProj)) :
      H z.1 u (torusProj z.2) =
        (∑ j : Fin 2, (torusPartial j (torusPartial j u) (torusProj z.2) +
          DP j z (torusPartial j u (torusProj z.2)))) + ZP z (u (torusProj z.2)) :=
    covLap_eq_sum_torusPartial_add act
      (contDiff_torusLift_slice (f := B) (hflow.1.of_le (by simp)) hz.1) hu (torusProj z.2)
  have hColumnQ {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < T) (y x : Torus2) (e : Conn) :
      HasDerivAt (fun r => q s y r x e) (A t (fun z => q s y t z e) x) t := by
    let a := (s + t) / 2
    have hsa : s < a := by dsimp [a]; linarith
    have hat : a < t := by dsimp [a]; linarith
    have h := isClassicalSolOn_isCovHeatKernelCurv_column S S.bracket S.inner_bracket_left
      hs hsa (hat.trans ht) le_rfl (hBS (hs.trans hsa)) hq y e
    exact h.2 t (by rw [interior_Icc]; exact ⟨hat, ht⟩) x
  have hColumnP {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < T) (y x : Torus2) (e : V) :
      HasDerivAt (fun r => p s y r x e) (H t (fun z => p s y t z e) x) t := by
    let a := (s + t) / 2
    have hsa : s < a := by dsimp [a]; linarith
    have hat : a < t := by dsimp [a]; linarith
    have h := isClassicalSolOn_isCovHeatKernel_column (higgsAct S) S.inner_rhoStar_left
      hs hsa (hat.trans ht) le_rfl (hBS (hs.trans hsa)) hp y e
    exact h.2 t (by rw [interior_Icc]; exact ⟨hat, ht⟩) x
  apply ae_all_iff.2
  intro m
  let ε : ℝ := ((2 : ℝ) ^ m)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hLinearQ := ae_classical_weightedResponse hW.noiseConn hT hQ hCQ hBQ
    hρ hε DQ ZQ hDQ hZQ hExpandQ hColumnQ
  have hLinearP := ae_classical_weightedResponse hW.noiseHiggs hT hP hCP hBP
    hρ hε DP ZP hDP hZP hExpandP hColumnP
  have hBandsQ := ae_cappedBlocks_eq_weightedResponse hW.noiseConn hT hShort hQ hCQ hBQ hχ hρ m
  have hBandsP := ae_cappedBlocks_eq_weightedResponse hW.noiseHiggs hT hShort hP hCP hBP hχ hρ m
  filter_upwards [hLinearQ, hLinearP, hBandsQ, hBandsP] with ω hωQ hωP hωBQ hωBP
  obtain ⟨ξ, hξ, hqSol⟩ := hωQ
  obtain ⟨ζ, hζ, hpSol⟩ := hωP
  let L := cutoffLinearSum T χ ρ q p (W ω) m
  let F := weightedResponse q (rhoEps ρ ε) (fun s => noiseConn (W ω s))
  let G := weightedResponse p (rhoEps ρ ε) (fun s => noiseHiggs (W ω s))
  have hL (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      L t x = yInl (F t x) + yInr (G t x) := by
    unfold L cutoffLinearSum linSum
    rw [Finset.sum_add_distrib, ← map_sum, ← map_sum]
    rw [show (∑ j ∈ cappedScales T (m + 1), cutoffLinearConn q χ ρ (W ω) m j t x) =
      F t x from hωBQ t ht x]
    rw [show (∑ j ∈ cappedScales T (m + 1), cutoffLinearHiggs p χ ρ (W ω) m j t x) =
      G t x from hωBP t ht x]
  have hF : EqOn (fun t x => (L t x).fst) F (Ioc 0 T) := by
    intro t ht
    funext x
    change (L t x).fst = F t x
    rw [hL t ht x]
    change F t x + 0 = F t x
    exact add_zero _
  have hG' : EqOn (fun t x => (L t x).snd) G (Ioc 0 T) := by
    intro t ht
    funext x
    change (L t x).snd = G t x
    rw [hL t ht x]
    change 0 + G t x = G t x
    exact zero_add _
  refine ⟨ξ, ζ, hξ, hζ, classical_congr_on_positive hqSol hF,
    classical_congr_on_positive hpSol hG', ⟨ε ^ 2, sq_pos_of_pos hε, ?_⟩, ?_⟩
  · intro t ht htε
    funext x
    have hF₀ : F t x = 0 := weightedResponse_eq_zero_of_short q _ hρ hε ht.1 htε.le x
    have hG₀ : G t x = 0 := weightedResponse_eq_zero_of_short p _ hρ hε ht.1 htε.le x
    change L t x = 0
    rw [hL t ht x, hF₀, hG₀, map_zero, map_zero, zero_add]
  · let e : Conn →L[ℝ] Y := yInl
    let i : V →L[ℝ] Y := yInr
    have hLc : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Terminal => L z.1 (torusProj z.2)) (slab T) :=
      ((e.contDiff.comp_contDiffOn hqSol.1).add (i.contDiff.comp_contDiffOn hpSol.1)).congr
        (fun z hz => hL z.1 hz.1 (torusProj z.2))
    exact (continuousOn_field_firstPartials hLc).mono
      (fun _ hz => ⟨⟨(sq_pos_of_pos hε).trans_le hz.1.1, hz.1.2⟩, hz.2⟩)

end YangMillsGlobal.Proofs

end
