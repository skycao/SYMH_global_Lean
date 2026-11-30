/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs
public import YangMillsGlobal.Stochastic.CutoffPathwiseRegularity
public import YangMillsGlobal.Stochastic.NoiseProjectionWick

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.UniformSpace.UniformApproximation
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.LocalTheory.SolutionNormSeries
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.Stochastic.CutoffPathwiseRegularityFour
import YangMillsGlobal.Stochastic.CylindricalDyadicIntegralConvergence
import YangMillsGlobal.Stochastic.CylindricalDyadicReconstruction
import YangMillsGlobal.Stochastic.CylindricalKernelCutoffScale
import YangMillsGlobal.Stochastic.CylindricalLagBandInitialSupport

/-! Joint versions of the actual cutoff linear blocks and their terminal derivatives. -/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

private abbrev Cover := Fin 2 → ℝ
private abbrev Terminal := ℝ × Cover
private abbrev slab (T : ℝ) : Set Terminal := Ioc 0 T ×ˢ univ

section Weighted

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E} {T : ℝ}
  {A : ℝ → (Torus2 → E) → Torus2 → E}
  {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} {a : ℝ → ℝ}

private noncomputable abbrev response (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
    (a : ℝ → ℝ) (w : ℝ → TestDual E) (t : ℝ) (x : Torus2) : E :=
  pathwiseResponse w (fun s y => a (t - s) • K s y t x) t

private noncomputable abbrev cutoff (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
    (a : ℝ → ℝ) (w : ℝ → TestDual E) (r : ℝ) (z : Terminal) : E :=
  noisePathIntegral w (fun s y => a (z.1 - s) • K s y z.1 (torusProj z.2)) r z.1

private abbrev GapBound (T : ℝ) (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) :=
  ∀ b ∈ Ioc (0 : ℝ) T, ∀ δ > 0, ∃ M : ℝ,
    ∀ {s t : ℝ}, 0 < s → t ∈ Icc b T → δ ≤ t - s → ∀ x y : Torus2, ‖K s y t x‖ ≤ M

private abbrev Composes (T : ℝ) (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) :=
  ∀ {s r t : ℝ}, 0 < s → s < r → r < t → t ≤ T → ∀ y x,
    K s y t x = ∫ z, (K r z t x).comp (K s y r z)

omit [FiniteDimensional ℝ E] in
private theorem tendsto_jet_eval {U : ℝ → Terminal → E} {f : Terminal → E}
    {z : Terminal} (hz : z ∈ slab T) (k : ℕ) (v : Fin k → Terminal)
    (h : ∀ b ∈ Ioc (0 : ℝ) T, ∀ k : ℕ,
      TendstoUniformlyOn (fun r => iteratedFDerivWithin ℝ k (U r) (slab T))
        (iteratedFDerivWithin ℝ k f (slab T)) (𝓝[>] (0 : ℝ)) (Icc b T ×ˢ univ)) :
    Tendsto (fun r => iteratedFDerivWithin ℝ k (U r) (slab T) z v) (𝓝[>] (0 : ℝ))
      (𝓝 (iteratedFDerivWithin ℝ k f (slab T) z v)) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Terminal) E v).continuous.continuousAt
    |>.tendsto.comp ((h z.1 hz.1 k).tendsto_at (x := z) ⟨⟨le_rfl, hz.1.2⟩, hz.2⟩)

private theorem ae_weightedResponse_smooth
    (hW : IsCylindricalWiener 𝓕 P W) (hT : 0 < T) (hK : IsFundamentalSolOn A T K)
    (hComp : Composes T K) (hBound : GapBound T K) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0) :
    ∀ᵐ ω ∂P, SmoothResponse T K a (W ω) := by
  filter_upwards [ae_exists_smooth_limit_weightedNoisePathIntegral
    hW hT hK hComp hBound a ha hδ ha₀] with ω hω
  obtain ⟨U, hU, hLim⟩ := hω
  have he : EqOn (fun z : Terminal => response K a (W ω) z.1 (torusProj z.2)) U (slab T) := by
    intro z hz
    have h := tendsto_jet_eval hz 0 (fun _ => 0) hLim
    simp only [iteratedFDerivWithin_zero_apply] at h
    exact (ite_eq_left hz.1.1).trans h.limUnder_eq
  refine ⟨hU.congr he, fun b hb k => (hLim b hb k).congr_right ?_⟩
  intro z hz
  exact (iteratedFDerivWithin_congr he ⟨⟨hb.1.trans_le hz.1.1, hz.1.2⟩, hz.2⟩ k).symm

private theorem response_eq_zero_of_kernel (w : ℝ → TestDual E) {t : ℝ}
    {J : ℝ → Torus2 → E →L[ℝ] E} (hJ : ∀ s ∈ Icc 0 t, ∀ y, J s y = 0) :
    pathwiseResponse w J t = 0 := by
  by_cases ht : 0 < t
  · rw [pathwiseResponse, ite_eq_left ht]
    apply Tendsto.limUnder_eq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT ht] with r hr
    rw [noisePathIntegral_eq_of_zero_upper_strip w J le_rfl hr.2
      (fun s hs y => hJ s ⟨hr.1.le.trans hs.1, hs.2⟩ y)]
    simp only [noisePathIntegral, sub_self, intervalIntegral.integral_same]
  · exact ite_eq_right ht

private theorem response_eq_zero_of_weight (w : ℝ → TestDual E) {t : ℝ} (x : Torus2)
    (ha : ∀ u ∈ Icc 0 t, a u = 0) : response K a w t x = 0 := by
  apply response_eq_zero_of_kernel w
  intro s hs y
  rw [ha _ ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩, zero_smul]

private theorem exists_ae_weightedResponse_rows
    (hW : IsCylindricalWiener 𝓕 P W) (hK : IsFundamentalSolOn A T K)
    (hBound : GapBound T K) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
    ∃ F : Fin (Module.finrank ℝ E) → cylindricalIntervalClosure E,
      (∀ j, (F j : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (zeroExtendedLagKernel K a t x) j 0 t) ∧
      (fun ω => response K a (W ω) t x) =ᵐ[P] hW.cylindricalVectorIntegral F := by
  let t₀ : ℝ≥0 := ⟨t, ht.1.le⟩
  let J := zeroExtendedLagKernel K a t x
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hSmooth : KernelSmoothOnPositiveTails J t₀ := by
    intro r hr
    refine ⟨Ioi 0, isOpen_Ioi, fun _ hs => hr.1.trans_le hs.1, ?_⟩
    let ins (p : Terminal) := ((p.1, (t, ξ)), p.2)
    have hi : ContDiff ℝ (⊤ : ℕ∞) ins := by fun_prop
    exact (contDiffOn_zeroExtendedLagKernel hK ha hδ ha₀).comp hi.contDiffOn
      (fun _ hp => ⟨⟨hp.1, ⟨ht.2, mem_univ _⟩⟩, hp.2⟩)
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
      have hNa := (hN (t - s) ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1.le⟩).trans
        (le_max_left N 0)
      have hMa := (hM hs.1 ⟨le_rfl, ht.2⟩ (le_of_not_ge hlag) (torusProj ξ) y).trans
        (le_max_left M 0)
      change ‖zeroExtendedLagKernel K a t (torusProj ξ) s y‖ ≤ _
      rw [zeroExtendedLagKernel, ite_eq_left hst, norm_smul]
      exact mul_le_mul hNa hMa (norm_nonneg _) (le_max_right _ _)
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨_, _, _, _, _, hlim⟩ := hW.exists_continuous_lowerCutoff_noisePathIntegral_of_power
    (K := J) (T := t₀) ht.1 hSmooth (γ := 0) le_rfl (by norm_num) C hC
  let hMem j := memLp_cylindricalKernelInitialRow_of_power (K := J) (T := t₀)
    ht.1 hSmooth j (γ := 0) le_rfl (by norm_num) C hC
  refine ⟨fun j => cylindricalKernelInitialInput ht.1 hSmooth (hMem j),
    fun j => (hMem j).coeFn_toLp, ?_⟩
  filter_upwards [hlim] with ω hω
  have h := hω.2.congr' (f₂ := fun r => cutoff K a (W ω) r (t, ξ)) (by
    filter_upwards [Ioc_mem_nhdsGT ht.1] with r hr
    refine noisePathIntegral_congr_of_eqOn_Icc (W ω) hr.2 ?_
    intro s hs
    funext y
    rcases hs.2.lt_or_eq with h | rfl
    · exact ite_eq_left h
    · simp [J, zeroExtendedLagKernel, ha₀ 0 ⟨le_rfl, hδ.le⟩])
  exact (ite_eq_left ht.1).trans h.limUnder_eq

omit [FiniteDimensional ℝ E] in
private theorem gapBound_of_heatEnvelope (hT : T ≤ 1) {G : ℝ} (hG : 0 ≤ G)
    (hK : ∀ {s t : ℝ}, 0 < s → s < t → t ≤ T → ∀ y x : Torus2,
      ‖K s y t x‖ ≤ G * torusHeatKernel (t - s) (x - y)) : GapBound T K := by
  obtain ⟨C, _, hC⟩ := exists_torusHeatKernel_le_div_of_le_one
  intro b _ δ hδ
  refine ⟨G * (C / δ), ?_⟩
  intro s t hs ht hgap x y
  have hlag : 0 < t - s := hδ.trans_le hgap
  exact (hK hs (sub_pos.mp hlag) ht.2 y x).trans
    (mul_le_mul_of_nonneg_left
      ((hC hlag ((sub_le_self _ hs.le).trans (ht.2.trans hT)) (x - y)).trans
        (div_le_div_of_nonneg_left (by positivity) hδ hgap)) hG)

private theorem periodCube_rep (y : Torus2) :
    ∃ ξ : Cover, ξ ∈ Icc 0 (fun _ => 2 * Real.pi) ∧ torusProj ξ = y := by
  have h (i : Fin 2) : ∃ u ∈ Icc (0 : ℝ) (2 * Real.pi),
      (u : AddCircle (2 * Real.pi)) = y i := by
    have hmem : y i ∈ ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Icc 0 (0 + 2 * Real.pi) := by
      rw [AddCircle.coe_image_Icc_eq]
      exact mem_univ _
    simpa only [zero_add, mem_image] using hmem
  choose ξ hξ hξ' using h
  exact ⟨ξ, ⟨fun i => (hξ i).1, fun i => (hξ i).2⟩, funext hξ'⟩

private theorem jet_eq_of_periodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → Torus2 → F} {x y : Cover}
    (hxy : torusProj x = torusProj y) (k : ℕ) (t : ℝ) :
    iteratedFDerivWithin ℝ k (fun z : Terminal => f z.1 (torusProj z.2)) (slab T) (t, x) =
      iteratedFDerivWithin ℝ k (fun z : Terminal => f z.1 (torusProj z.2)) (slab T) (t, y) := by
  let d : Terminal := (0, y - x)
  let g (z : Terminal) := f z.1 (torusProj z.2)
  have he : (fun z => g (z + d)) = g := by
    funext z
    have hp : torusProj (z.2 + (y - x)) = torusProj z.2 := by
      funext i
      change ((z.2 i + (y i - x i) : ℝ) : AddCircle (2 * Real.pi)) = _
      rw [AddCircle.coe_add, AddCircle.coe_sub]
      change (z.2 i : AddCircle _) + (torusProj y i - torusProj x i) = torusProj z.2 i
      rw [← hxy, sub_self, add_zero]
      rfl
    change f (z.1 + 0) (torusProj (z.2 + (y - x))) = f z.1 (torusProj z.2)
    rw [add_zero, hp]
  have hQ : d +ᵥ slab T = slab T := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨by simpa [d, vadd_eq_add] using hw.1, mem_univ _⟩
    · intro hz
      refine ⟨z - d, ⟨by simpa [d] using hz.1, mem_univ _⟩, ?_⟩
      simp [vadd_eq_add]
  have hpos : (t, x) + d = (t, y) := by simp [d]
  have h := iteratedFDerivWithin_comp_add_right (𝕜 := ℝ) (f := g) (s := slab T) k d (t, x)
  rw [he, hQ, hpos] at h
  exact h

private noncomputable abbrev kernelJet (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
    (a : ℝ → ℝ) (T : ℝ) (k : ℕ) (v : Fin k → Terminal) (z : Terminal)
    (s : ℝ) (y : Torus2) : E →L[ℝ] E :=
  iteratedFDerivWithin ℝ k
    (fun w : Terminal => zeroExtendedLagKernel K a w.1 (torusProj w.2) s y) (slab T) z v

private theorem continuousOn_kernelJet (hK : IsFundamentalSolOn A T K)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) {δ : ℝ} (hδ : 0 < δ)
    (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0) (k : ℕ) (v : Fin k → Terminal) :
    ContinuousOn (fun p : Terminal × Terminal => kernelJet K a T k v p.2 p.1.1 (torusProj p.1.2))
      ((Ioi 0 ×ˢ univ) ×ˢ slab T) := by
  let S : Set Terminal := Ioi 0 ×ˢ univ
  let D := S ×ˢ slab T
  let L := ContinuousLinearMap.inr ℝ Terminal Terminal
  let F (p : Terminal × Terminal) :=
    zeroExtendedLagKernel K a p.2.1 (torusProj p.2.2) p.1.1 (torusProj p.1.2)
  let g (p : Terminal × Terminal) : (ℝ × Terminal) × Cover := ((p.1.1, p.2), p.1.2)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := by dsimp [g]; fun_prop
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F D :=
    (contDiffOn_zeroExtendedLagKernel hK ha hδ ha₀).comp hg.contDiffOn
      (fun _ h => ⟨⟨h.1.1, ⟨h.2.1.2, mem_univ _⟩⟩, mem_univ _⟩)
  have hQ : UniqueDiffOn ℝ (slab T) := (uniqueDiffOn_Ioc _ _).prod uniqueDiffOn_univ
  have hD : UniqueDiffOn ℝ D :=
    (isOpen_Ioi.uniqueDiffOn.prod uniqueDiffOn_univ).prod hQ
  let eval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Terminal × Terminal)
    (E →L[ℝ] E) (fun i => L (v i))
  refine (eval.continuous.comp_continuousOn
    (hF.continuousOn_iteratedFDerivWithin (by simp) hD)).congr fun p hp => ?_
  let d : Terminal × Terminal := (p.1, 0)
  let J (u : Terminal × Terminal) := F (u + d)
  let U := (fun u : Terminal × Terminal => u + d) ⁻¹' D
  have hUeq : U = (fun u : Terminal × Terminal => u + -d) '' D := by
    ext z
    constructor
    · intro hz
      exact ⟨z + d, hz, add_neg_cancel_right z d⟩
    · rintro ⟨y, hy, rfl⟩
      change y + -d + d ∈ D
      simpa only [neg_add_cancel_right] using hy
  have hU : UniqueDiffOn ℝ U := by
    rw [hUeq]
    exact hD.image (f' := fun _ => ContinuousLinearMap.id ℝ _)
      (fun z _ => ((hasFDerivAt_id z).add_const (-d)).hasFDerivWithinAt)
      (fun _ _ => denseRange_id)
  have hJ : ContDiffOn ℝ (⊤ : ℕ∞) J U :=
    hF.comp (contDiff_id.add contDiff_const).contDiffOn fun _ hz => hz
  have hp₁ : p.1 ∈ S := hp.1
  have hpre : L ⁻¹' U = slab T := by ext z; simp [U, D, L, d, hp₁, slab]
  have hx : L p.2 ∈ U := by change p.2 ∈ L ⁻¹' U; rw [hpre]; exact hp.2
  have h := L.iteratedFDerivWithin_comp_right hJ hU (hpre ▸ hQ) hx (i := k) (by simp)
  rw [hpre] at h
  have hJU : d +ᵥ U = D := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      change y + d ∈ D at hy
      simpa only [vadd_eq_add, add_comm] using hy
    · intro hz
      refine ⟨z - d, ?_, by simp [vadd_eq_add]⟩
      change z - d + d ∈ D
      simpa only [sub_add_cancel] using hz
  have he : iteratedFDerivWithin ℝ k J U (L p.2) =
      iteratedFDerivWithin ℝ k F D p := by
    change iteratedFDerivWithin ℝ k (fun u => F (u + d)) U (L p.2) = _
    rw [iteratedFDerivWithin_comp_add_right, hJU, show L p.2 + d = p by simp [L, d]]
  have hJL : J ∘ ⇑L = fun w : Terminal => F (p.1, w) := by
    funext w
    simp [J, L, d]
  rw [he, hJL] at h
  simpa only [kernelJet, F, eval, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    Function.comp_apply, ContinuousMultilinearMap.apply_apply] using
    congrArg (fun φ : Terminal [×k]→L[ℝ] (E →L[ℝ] E) => φ v) h

private theorem bound_kernelJet (hK : IsFundamentalSolOn A T K)
    (hComp : Composes T K) (hBound : GapBound T K) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {b : ℝ} (hb : b ∈ Ioc 0 T) (k : ℕ) (v : Fin k → Terminal) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Terminal, z.1 ∈ Icc b T →
      ∀ s ∈ Ioc 0 T, ∀ y, ‖kernelJet K a T k v z s y‖ ≤ C := by
  obtain ⟨M, hM₀, hM⟩ := exists_bound_earlyWeightedKernel_terminalJets
    hK hComp hBound ha (half_pos hb.1) (half_lt_self hb.1) hb.2 k
  let c := b / 2 / 2
  let box : Set Cover := Icc 0 (fun _ => 2 * Real.pi)
  let D := (Icc c T ×ˢ box) ×ˢ (Icc b T ×ˢ box)
  have hc : 0 < c := half_pos (half_pos hb.1)
  have hD : IsCompact D := (isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨N, hN⟩ := hD.exists_bound_of_continuousOn
    ((continuousOn_kernelJet hK ha hδ ha₀ k v).mono
      (fun _ hp => ⟨⟨hc.trans_le hp.1.1.1, mem_univ _⟩,
        ⟨⟨hb.1.trans_le hp.2.1.1, hp.2.1.2⟩, mem_univ _⟩⟩))
  refine ⟨max (M * ∏ i, ‖v i‖) N, (mul_nonneg hM₀ (by positivity)).trans (le_max_left _ _), ?_⟩
  intro z hz s hs y
  obtain ⟨ξ, hξ, hξeq⟩ := periodCube_rep (torusProj z.2)
  have he : kernelJet K a T k v z s y = kernelJet K a T k v (z.1, ξ) s y := by
    exact congrArg (fun f : Terminal [×k]→L[ℝ] (E →L[ℝ] E) => f v)
      (jet_eq_of_periodic (f := fun t x => zeroExtendedLagKernel K a t x s y)
        hξeq.symm k z.1)
  rw [he]
  by_cases hsc : s ≤ c
  · have hQ : slab T =ᶠ[𝓝 (z.1, ξ)] Ioc (b / 2) T ×ˢ (univ : Set Cover) := by
      have hl : b / 2 < z.1 := (half_lt_self hb.1).trans_le hz.1
      filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds hl)] with w hw
      change (w.1 ∈ Ioc 0 T ∧ w.2 ∈ univ) =
        (w.1 ∈ Ioc (b / 2) T ∧ w.2 ∈ univ)
      simp [hw, (half_pos hb.1).trans hw]
    dsimp only [kernelJet]
    rw [iteratedFDerivWithin_congr_set hQ k]
    exact ((ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hM s ⟨hs.1, hsc⟩ y (z.1, ξ) ⟨hz, hξ⟩)
        (by positivity))).trans
      (le_max_left _ _)
  · obtain ⟨η, hη, rfl⟩ := periodCube_rep y
    exact (hN ((s, η), (z.1, ξ)) ⟨⟨⟨le_of_not_ge hsc, hs.2⟩, hη⟩, hz, hξ⟩).trans
      (le_max_right _ _)

omit [FiniteDimensional ℝ E] in
private theorem bounded_rows_limit {D : Set (ℝ × Torus2)} (hD : MeasurableSet D)
    (hμ : (volume : Measure (ℝ × Torus2)) D ≠ ∞)
    {C : ℝ} (hC : 0 ≤ C) {R : ℕ → (ℝ × Torus2) → E} {L : (ℝ × Torus2) → E}
    (F : ℕ → cylindricalIntervalClosure E)
    (hF : ∀ i, (F i : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume] R i)
    (hR : ∀ i z, ‖R i z‖ ≤ D.indicator (fun _ => C) z)
    (hlim : ∀ z, Tendsto (fun i => R i z) atTop (𝓝 (L z))) :
    ∃ G : cylindricalIntervalClosure E,
      (G : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume] L ∧
      Tendsto F atTop (𝓝 G) := by
  let μ : Measure (ℝ × Torus2) := volume
  have hm i : MemLp (R i) 2 μ := (Lp.memLp (F i : Lp E 2 μ)).ae_eq (hF i)
  have hmL := aestronglyMeasurable_of_tendsto_ae atTop
    (fun i => (hm i).aestronglyMeasurable) (Eventually.of_forall hlim)
  have hL z : ‖L z‖ ≤ D.indicator (fun _ => C) z :=
    le_of_tendsto ((continuous_norm.tendsto _).comp (hlim z)) (Eventually.of_forall (hR · z))
  have hML : MemLp L 2 μ :=
    (memLp_indicator_const 2 hD.nullMeasurableSet C (.inr hμ)).of_le hmL (ae_of_all _ fun z => by
      by_cases hz : z ∈ D <;> simpa [hz, Real.norm_of_nonneg hC] using hL z)
  have hInt : Tendsto (fun i => ∫⁻ z, ‖(R i - L) z‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := μ)]
    let c := ENNReal.ofReal (2 * C) ^ (2 : ℝ)
    apply tendsto_lintegral_of_dominated_convergence' (D.indicator (fun _ => c))
    · exact fun i => ((hm i).aestronglyMeasurable.sub hmL).enorm.pow_const _
    · intro i
      refine ae_of_all _ fun z => ?_
      by_cases hz : z ∈ D
      · rw [indicator_of_mem hz]
        exact ENNReal.rpow_le_rpow (by
          rw [← ofReal_norm]
          apply ENNReal.ofReal_le_ofReal
          simpa only [Pi.sub_apply, indicator_of_mem hz, two_mul] using
            (norm_sub_le (R i z) (L z)).trans (add_le_add (hR i z) (hL z))) (by norm_num)
      · have hR₀ : R i z = 0 := norm_le_zero_iff.1 (by simpa [indicator_of_notMem hz] using hR i z)
        have hL₀ : L z = 0 := norm_le_zero_iff.1 (by simpa [indicator_of_notMem hz] using hL z)
        simp [hR₀, hL₀, indicator_of_notMem hz,
          ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    · dsimp only [c]
      rw [lintegral_indicator_const hD]
      exact ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        ENNReal.ofReal_ne_top).ne hμ
    · refine ae_of_all _ fun z => ?_
      have h := ((hlim z).sub (tendsto_const_nhds (x := L z))).enorm
      simpa only [Function.comp_def, Pi.sub_apply, sub_self, enorm_zero,
        ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using
        ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto _).comp h
  have hNorm i := eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ∞)
    ((hm i).aestronglyMeasurable.sub hmL)
  have hLp : Tendsto (fun i => (F i : Lp E 2 μ)) atTop (𝓝 (hML.toLp L)) := by
    have he i : (F i : Lp E 2 μ) = (hm i).toLp (R i) :=
      Lp.ext ((hF i).trans (hm i).coeFn_toLp.symm)
    simp only [he]
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' R hm L hML).2
    simp_rw [hNorm, ENNReal.toReal_ofNat]
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
      ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hInt
  have hclosed : IsClosed (cylindricalIntervalClosure E : Set (Lp E 2 μ)) :=
    (cylindricalIntervalSteps E).isClosed_topologicalClosure
  refine ⟨⟨hML.toLp L, hclosed.mem_of_tendsto hLp (Eventually.of_forall fun i => (F i).2)⟩,
    hML.coeFn_toLp, ?_⟩
  exact tendsto_subtype_rng.2 hLp

private theorem noisePathIntegral_eq_zero_of_weight (w : ℝ → TestDual E)
    {r t δ : ℝ} (hr : r ≤ t) (ht : t - r ≤ δ)
    (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0) (x : Torus2) :
    noisePathIntegral w (fun s y => a (t - s) • K s y t x) r t = 0 := by
  rw [noisePathIntegral_eq_of_zero_upper_strip w _ le_rfl hr]
  · simp only [noisePathIntegral, sub_self, intervalIntegral.integral_same]
  · intro s hs y
    rw [ha₀ _ ⟨sub_nonneg.mpr hs.2, (sub_le_sub_left hs.1 _).trans ht⟩, zero_smul]

private theorem exists_ae_weightedResponse_jet_rows
    (hW : IsCylindricalWiener 𝓕 P W) (hT : 0 < T) (hK : IsFundamentalSolOn A T K)
    (hComp : Composes T K) (hBound : GapBound T K) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    (k : ℕ) (v : Fin k → Terminal) (z : Terminal) (hz : z ∈ slab T) :
    ∃ G : Fin (Module.finrank ℝ E) → cylindricalIntervalClosure E,
      (∀ j, (G j : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (kernelJet K a T k v z) j 0 z.1) ∧
      (fun ω => iteratedFDerivWithin ℝ k
        (fun w : Terminal => response K a (W ω) w.1 (torusProj w.2)) (slab T) z v) =ᵐ[P]
        hW.cylindricalVectorIntegral G := by
  let t := z.1
  let H : ℝ≥0 := ⟨max (t / 2) (t - δ / 2), (half_pos hz.1.1).le.trans (le_max_left _ _)⟩
  have hH₀ : 0 < (H : ℝ) := (half_pos hz.1.1).trans_le (le_max_left _ _)
  have hHt : (H : ℝ) < t := max_lt (half_lt_self hz.1.1) (sub_lt_self t (half_pos hδ))
  have htδ : t < (H : ℝ) + δ := by
    have hh : t - δ / 2 ≤ (H : ℝ) := le_max_right _ _
    linarith
  let u (i : ℕ) := (1 : ℝ) / ((i : ℝ) + 1)
  have hu₀ i : 0 < u i := by dsimp [u]; positivity
  have hu₁ i : u i ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let d := (t - (H : ℝ)) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr hHt)
  let z' (i : ℕ) : Terminal := (t - d * u i, z.2)
  have hz'₁ i : (z' i).1 ∈ Ioo (H : ℝ) T := by
    have hdu := mul_le_of_le_one_right hd.le (hu₁ i)
    exact ⟨by dsimp [z', d] at *; linarith,
      (sub_lt_self t (mul_pos hd (hu₀ i))).trans_le hz.1.2⟩
  have hz'₂ i : (z' i).1 ≤ t := sub_le_self _ (mul_pos hd (hu₀ i)).le
  have hb : (H : ℝ) ∈ Ioc 0 T := ⟨hH₀, hHt.le.trans hz.1.2⟩
  have hz'S i : z' i ∈ Icc (H : ℝ) T ×ˢ univ :=
    ⟨⟨(hz'₁ i).1.le, (hz'₁ i).2.le⟩, mem_univ _⟩
  have hz'Q i : z' i ∈ slab T := ⟨⟨hH₀.trans (hz'₁ i).1, (hz'₁ i).2.le⟩, mem_univ _⟩
  have hzlim : Tendsto z' atTop (𝓝 z) := by
    simpa only [z', mul_zero, sub_zero, Prod.mk.eta] using
      ((tendsto_const_nhds.sub (hu.const_mul d)).prodMk_nhds
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => z.2) atTop (𝓝 z.2)))
  let r (i : ℕ) : ℝ≥0 := ⟨(H : ℝ) * u i, mul_nonneg H.coe_nonneg (hu₀ i).le⟩
  have hr₀ i : 0 < r i := NNReal.coe_pos.mp (mul_pos hH₀ (hu₀ i))
  have hrH i : r i ≤ H := NNReal.coe_le_coe.mp (mul_le_of_le_one_right hH₀.le (hu₁ i))
  have hrlim₀ : Tendsto (fun i => (r i : ℝ)) atTop (𝓝 0) := by
    change Tendsto (fun i => (H : ℝ) * u i) atTop (𝓝 0)
    simpa only [mul_zero] using hu.const_mul (H : ℝ)
  have hrlim : Tendsto (fun i => (r i : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hrlim₀, Eventually.of_forall
      fun i => NNReal.coe_pos.mpr (hr₀ i)⟩
  let J := kernelJet K a T k v
  let U (r : ℝ) (ω : Ω) := cutoff K a (W ω) r
  let V (ω : Ω) (w : Terminal) := response K a (W ω) w.1 (torusProj w.2)
  let jet (f : Terminal → E) (w : Terminal) := iteratedFDerivWithin ℝ k f (slab T) w v
  have hCut (i : ℕ) (ω : Ω) : jet (U H ω) (z' i) = 0 := by
    have ht' : (z' i).1 ∈ Ioo (H : ℝ) ((H : ℝ) + δ) :=
      ⟨(hz'₁ i).1, (hz'₂ i).trans_lt htδ⟩
    have he : U H ω =ᶠ[𝓝 (z' i)] fun _ => 0 := by
      filter_upwards [continuous_fst.continuousAt.eventually
        (Ioo_mem_nhds ht'.1 ht'.2)] with w hw
      exact noisePathIntegral_eq_zero_of_weight (W ω) hw.1.le
        (sub_le_iff_le_add.mpr (by linarith [hw.2])) ha₀ (torusProj w.2)
    have he' := (he.filter_mono (nhdsWithin_le_nhds (s := slab T))).iteratedFDerivWithin_eq
      (𝕜 := ℝ) (he.eq_of_nhds) k
    simp only [jet, he', iteratedFDerivWithin_fun_zero, Pi.zero_apply, zero_apply]
  have hPos (i : ℕ) := exists_ae_terminalJet_sub_eq_cylindricalVectorIntegral
    hW hK ha hδ ha₀ (hr₀ i) (hrH i) (hz'₁ i) k v
  choose F hF he using hPos
  have hE i : (fun ω => jet (U (r i) ω) (z' i)) =ᵐ[P] hW.cylindricalVectorIntegral (F i) := by
    filter_upwards [he i] with ω hω
    change jet (U (r i) ω) (z' i) - jet (U H ω) (z' i) = _ at hω
    rwa [hCut, sub_zero] at hω
  have hJlim {s : ℝ} (hs : 0 < s) (y : Torus2) :
      Tendsto (fun i => J (z' i) s y) atTop (𝓝 (J z s y)) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    have h := (continuousOn_kernelJet hK ha hδ ha₀ k v).continuousWithinAt
      (x := ((s, ξ), z)) ⟨⟨hs, mem_univ _⟩, hz⟩
    refine h.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds hzlim, ?_⟩)
    exact Eventually.of_forall fun i => ⟨⟨hs, mem_univ _⟩, hz'Q i⟩
  have hJzero {s : ℝ} (hs : (H : ℝ) ≤ s) (y : Torus2) : J z s y = 0 := by
    have hls : t < s + δ := htδ.trans_le (by linarith)
    have he : (fun w : Terminal => zeroExtendedLagKernel K a w.1 (torusProj w.2) s y)
        =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [continuous_fst.continuousAt.eventually (Iio_mem_nhds hls)] with w hw
      by_cases h : s < w.1
      · simp only [zeroExtendedLagKernel, ite_eq_left h,
          ha₀ _ ⟨sub_nonneg.mpr h.le, by linarith⟩, zero_smul]
      · exact ite_eq_right h
    have h := (he.filter_mono (nhdsWithin_le_nhds (s := slab T))).iteratedFDerivWithin_eq
      (𝕜 := ℝ) (he.eq_of_nhds) k
    simp only [J, kernelJet, h, iteratedFDerivWithin_fun_zero, Pi.zero_apply, zero_apply]
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ)
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  have hvol : (volume : Measure (ℝ × Torus2)) D ≠ ∞ := by
    rw [show D = Ioc (0 : ℝ) (H : ℝ) ×ˢ univ by ext; simp [D],
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  obtain ⟨C, hC, hB⟩ := bound_kernelJet hK hComp hBound ha hδ ha₀ hb k v
  have hPointwise (j : Fin (Module.finrank ℝ E)) (i : ℕ) (p : ℝ × Torus2) :
      ‖cylindricalKernelRowOn (J (z' i)) j (r i) H p‖ ≤ D.indicator (fun _ => C) p := by
    by_cases hp : p ∈ Prod.fst ⁻¹' Ioc (r i : ℝ) (H : ℝ)
    · have hp' : p ∈ D := ⟨(r i).coe_nonneg.trans_lt hp.1, hp.2⟩
      rw [indicator_of_mem hp', cylindricalKernelRowOn, indicator_of_mem hp,
        cylindricalKernelRow_eq_adjoint]
      refine ((J (z' i) p.1 p.2).adjoint.le_opNorm _).trans ?_
      rw [ContinuousLinearMap.adjoint.norm_map, (stdOrthonormalBasis ℝ E).norm_eq_one j, mul_one]
      exact hB (z' i) (hz'S i).1 p.1 ⟨hp'.1, hp'.2.trans hb.2⟩ p.2
    · rw [cylindricalKernelRowOn, indicator_of_notMem hp, norm_zero]
      exact indicator_nonneg (fun _ _ => hC) _
  have hPointwiseLim (j : Fin (Module.finrank ℝ E)) (p : ℝ × Torus2) :
      Tendsto (fun i => cylindricalKernelRowOn (J (z' i)) j (r i) H p) atTop
        (𝓝 (cylindricalKernelRowOn (J z) j 0 H p)) := by
    unfold cylindricalKernelRowOn
    by_cases hp : p ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ)
    · rw [indicator_of_mem hp, cylindricalKernelRow_eq_adjoint]
      let L := (ContinuousLinearMap.apply ℝ E (stdOrthonormalBasis ℝ E j)).comp
        (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
      refine ((L.continuous.tendsto _).comp (hJlim hp.1 p.2)).congr' ?_
      filter_upwards [hrlim₀.eventually_lt_const hp.1] with i hi
      rw [indicator_of_mem (show p ∈ Prod.fst ⁻¹' Ioc (r i : ℝ) (H : ℝ) from ⟨hi, hp.2⟩),
        cylindricalKernelRow_eq_adjoint]
      rfl
    · rw [indicator_of_notMem hp]
      refine tendsto_const_nhds.congr fun i => ?_
      exact (indicator_of_notMem (show p ∉ Prod.fst ⁻¹' Ioc (r i : ℝ) (H : ℝ) from
        fun hi => hp ⟨(r i).coe_nonneg.trans_lt hi.1, hi.2⟩) _).symm
  have hRows (j : Fin (Module.finrank ℝ E)) :=
    bounded_rows_limit hD hvol hC (fun i => F i j) (fun i => hF i j)
      (hPointwise j) (hPointwiseLim j)
  choose G hG hFG using hRows
  refine ⟨G, fun j => (hG j).trans (Eventually.of_forall fun p => ?_), ?_⟩
  · change cylindricalKernelRowOn (J z) j 0 H p = cylindricalKernelRowOn (J z) j 0 t p
    by_cases hp : p ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ)
    · have hpt : p ∈ Prod.fst ⁻¹' Ioc 0 t := ⟨hp.1, hp.2.trans hHt.le⟩
      simp only [cylindricalKernelRowOn, indicator_of_mem hp, indicator_of_mem hpt]
    · rw [cylindricalKernelRowOn, indicator_of_notMem hp]
      by_cases hpt : p.1 ∈ Ioc 0 t
      · rw [cylindricalKernelRowOn, indicator_of_mem (show p ∈ Prod.fst ⁻¹' Ioc 0 t from hpt),
          cylindricalKernelRow_eq_adjoint, hJzero (le_of_not_ge fun h => hp ⟨hpt.1, h⟩) p.2]
        simp
      · exact (indicator_of_notMem (show p ∉ Prod.fst ⁻¹' Ioc 0 t from hpt) _).symm
  · have hlim : ∀ᵐ ω ∂P, Tendsto (fun i => jet (U (r i) ω) (z' i)) atTop (𝓝 (jet (V ω) z)) := by
      filter_upwards [ae_weightedResponse_smooth hW hT hK hComp hBound ha hδ ha₀] with ω hω
      have h : TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ k (U (r i) ω) (slab T))
          (iteratedFDerivWithin ℝ k (V ω) (slab T)) atTop (Icc (H : ℝ) T ×ˢ univ) :=
        fun u hu => hrlim.eventually (hω.2 H hb k u hu)
      have hc := hω.1.continuousOn_iteratedFDerivWithin (m := k) (by simp)
        ((uniqueDiffOn_Ioc _ _).prod uniqueDiffOn_univ)
      have hS : (Icc (H : ℝ) T ×ˢ (univ : Set Cover)) ⊆ slab T :=
        fun _ hw => ⟨⟨hH₀.trans_le hw.1.1, hw.1.2⟩, hw.2⟩
      have h' := h.tendsto_comp ((hc.mono hS).continuousWithinAt ⟨⟨hHt.le, hz.1.2⟩, hz.2⟩)
        (tendsto_nhdsWithin_iff.2 ⟨hzlim, Eventually.of_forall hz'S⟩)
      let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Terminal) E v
      exact (L.continuous.tendsto _).comp h'
    have hcoord (j : Fin (Module.finrank ℝ E)) :
        (fun ω => inner ℝ (stdOrthonormalBasis ℝ E j) (jet (V ω) z)) =ᵐ[P]
          hW.cylindricalIntegration (G j) := by
      let e := stdOrthonormalBasis ℝ E j
      have h := tendstoInMeasure_of_tendsto_Lp
        ((hW.cylindricalIntegration.continuous.tendsto (G j)).comp (hFG j))
      obtain ⟨ns, hns, hω⟩ := h.exists_seq_tendsto_ae
      filter_upwards [hlim, hω, ae_all_iff.2 hE] with ω hl hω he
      apply tendsto_nhds_unique (((innerSL ℝ e).continuous.tendsto _).comp (hl.comp
        hns.tendsto_atTop))
      refine hω.congr fun i => ?_
      change hW.cylindricalIntegration (F (ns i) j) ω =
        inner ℝ e (jet (U (r (ns i)) ω) (z' (ns i)))
      rw [he (ns i)]
      exact (hW.inner_basis_cylindricalVectorIntegral (F (ns i)) j ω).symm
    filter_upwards [ae_all_iff.2 hcoord] with ω hω
    calc
      jet (V ω) z = ∑ j, inner ℝ (stdOrthonormalBasis ℝ E j) (jet (V ω) z) •
          stdOrthonormalBasis ℝ E j := ((stdOrthonormalBasis ℝ E).sum_repr' _).symm
      _ = _ := Finset.sum_congr rfl fun j _ => congrArg
        (fun w : ℝ => w • stdOrthonormalBasis ℝ E j) (hω j)

end Weighted

section JointVersion

variable {E Ω B : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [MeasurableSpace Ω] {P : Measure Ω}
  [TopologicalSpace B] [MetrizableSpace B] [SecondCountableTopology B]
  [MeasurableSpace B] [OpensMeasurableSpace B]

private theorem exists_joint_version {f : Ω → B → E}
    (hc : ∀ᵐ ω ∂P, Continuous (f ω))
    (hm : ∀ b, AEStronglyMeasurable (fun ω => f ω b) P) :
    ∃ X : Ω × B → E, StronglyMeasurable X ∧ (∀ ω, Continuous fun b => X (ω, b)) ∧
      ∀ᵐ ω ∂P, ∀ b, X (ω, b) = f ω b := by
  classical
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense B
  let : Countable D := hD.to_subtype
  let g (d : D) := (hm d).mk (fun ω => f ω d)
  have hgood : ∀ᵐ ω ∂P, Continuous (f ω) ∧ ∀ d : D, f ω d = g d ω :=
    hc.and (ae_all_iff.2 fun d => (hm d).ae_eq_mk)
  obtain ⟨N, hN, hNm, hN₀⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have hgood' {ω} (hω : ω ∉ N) : Continuous (f ω) ∧ ∀ d : D, f ω d = g d ω :=
    not_not.mp (fun hn => hω (hN hn))
  let F (b : B) (ω : Ω) := if ω ∈ N then 0 else f ω b
  have hFc (ω : Ω) : Continuous fun b => F b ω := by
    by_cases hω : ω ∈ N
    · simpa only [F, ite_eq_left hω] using (continuous_const (y := (0 : E)))
    · simpa only [F, ite_eq_right hω] using (hgood' hω).1
  have hFd (d : D) : Measurable (F d) := by
    have hg : Measurable (g d) := (hm d).measurable_mk
    have he : F d = fun ω => if ω ∈ N then 0 else g d ω := by
      funext ω
      by_cases hω : ω ∈ N
      · simp only [F, ite_eq_left hω]
      · simp only [F, ite_eq_right hω, (hgood' hω).2 d]
    rw [he]
    exact Measurable.ite hNm measurable_const hg
  have hFm (b : B) : Measurable (F b) := by
    obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1 (hd b)
    exact measurable_of_tendsto_metrizable (fun i => hFd ⟨v i, hv i⟩)
      (tendsto_pi_nhds.2 fun ω => ((hFc ω).tendsto b).comp hlim)
  have hX : Measurable (fun p : Ω × B => F p.2 p.1) :=
    (measurable_uncurry_of_continuous_of_measurable hFc hFm).comp measurable_swap
  refine ⟨fun p => F p.2 p.1, hX.stronglyMeasurable, hFc, ?_⟩
  have hNae : ∀ᵐ ω ∂P, ω ∉ N := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hN₀
  filter_upwards [hNae] with ω hω b
  exact ite_eq_right hω

private theorem exists_joint_jetEval [NormedSpace ℝ E] {T : ℝ} {f : Ω → Terminal → E}
    {X : Ω × Terminal → E} (hX : Measurable X)
    (hf : ∀ᵐ ω ∂P, ContDiffOn ℝ (⊤ : ℕ∞) (f ω) (slab T) ∧
      ∀ z ∈ slab T, X (ω, z) = f ω z) (k : ℕ) (v : Fin k → Terminal) :
    ∃ F : Ω × Terminal → E, Measurable F ∧ ∀ᵐ ω ∂P, ∀ z ∈ slab T,
      F (ω, z) = iteratedFDerivWithin ℝ k (f ω) (slab T) z v := by
  classical
  induction k with
  | zero =>
    exact ⟨X, hX, hf.mono fun ω hω z hz => by
      simpa only [iteratedFDerivWithin_zero_apply] using hω.2 z hz⟩
  | succ k ih =>
    obtain ⟨G, hGm, hG⟩ := ih (Fin.tail v)
    let jet (ω : Ω) (z : Terminal) := iteratedFDerivWithin ℝ (k + 1) (f ω) (slab T) z v
    have hgood := hf.and hG
    obtain ⟨N, hN, hNm, hN₀⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
    let D : Set (Ω × Terminal) := Nᶜ ×ˢ slab T
    have hDm : MeasurableSet D := hNm.compl.prod (measurableSet_Ioc.prod MeasurableSet.univ)
    let c : ℝ := if 0 < (v 0).1 then -1 else 1
    have hc : c ≠ 0 := by dsimp [c]; split_ifs <;> norm_num
    have hc' : c * (v 0).1 ≤ 0 := by
      dsimp [c]
      split_ifs with h <;> linarith
    let r (i : ℕ) := c / ((i : ℝ) + 1)
    have hr i : r i ≠ 0 := div_ne_zero hc (by positivity)
    have hlim : Tendsto r atTop (𝓝 0) := by
      simpa only [r, div_eq_mul_inv, one_mul, mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c
    let A (i : ℕ) (p : Ω × Terminal) :=
      D.indicator (fun p => (r i)⁻¹ • (G (p.1, p.2 + r i • v 0) - G p)) p
    have hA i : Measurable (A i) := by
      apply Measurable.indicator _ hDm
      apply Measurable.const_smul _ _
      have hstep : Continuous (fun z : Terminal => z + r i • v 0) :=
        continuous_id.add continuous_const
      exact (hGm.comp (measurable_fst.prodMk (hstep.measurable.comp measurable_snd))).sub hGm
    let F := D.indicator (fun p : Ω × Terminal => jet p.1 p.2)
    refine ⟨F, measurable_of_tendsto_metrizable hA (tendsto_pi_nhds.2 fun p => ?_), ?_⟩
    · by_cases hp : p ∈ D
      · obtain ⟨ω, z⟩ := p
        have hω := not_not.mp (fun hn => hp.1 (hN hn))
        have hz : z ∈ slab T := hp.2
        let line (u : ℝ) := z + u • v 0
        let Q := line ⁻¹' slab T
        have hl : HasDerivAt line (v 0) 0 := by
          simpa only [line, id_eq, one_smul] using
            ((hasDerivAt_id (0 : ℝ)).smul_const (v 0)).const_add z
        have hQ : UniqueDiffOn ℝ (slab T) := (uniqueDiffOn_Ioc _ _).prod uniqueDiffOn_univ
        have hk : (k : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) :=
          WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)
        have hd := (hω.1.1.differentiableOn_iteratedFDerivWithin hk hQ z hz).hasFDerivWithinAt
        have h' := hd.comp_hasDerivWithinAt_of_eq 0 hl.hasDerivWithinAt (t := slab T)
          (s := Q) (fun _ h => h) (by simp [line])
        let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Terminal) E (Fin.tail v)
        have hderiv : HasDerivWithinAt (fun u =>
            iteratedFDerivWithin ℝ k (f ω) (slab T) (line u) (Fin.tail v)) (jet ω z) Q 0 := by
          simpa only [Function.comp_def, jet, iteratedFDerivWithin_succ_apply_left, L,
            ContinuousMultilinearMap.apply_apply] using
            L.hasFDerivAt.comp_hasDerivWithinAt 0 h'
        have hrQ : ∀ᶠ i in atTop, line (r i) ∈ slab T := by
          have hpos : Tendsto (fun i => (line (r i)).1) atTop (𝓝 z.1) := by
            simpa only [Function.comp_def, line, zero_smul, add_zero] using
              continuous_fst.continuousAt.tendsto.comp
              (hl.continuousAt.tendsto.comp hlim)
          filter_upwards [hpos.eventually_const_lt hz.1.1] with i hi
          refine ⟨⟨hi, ?_⟩, mem_univ _⟩
          have hm : r i * (v 0).1 ≤ 0 := by
            rw [show r i * (v 0).1 = (c * (v 0).1) / ((i : ℝ) + 1) by
              simp only [r, div_eq_mul_inv]; ring]
            exact div_nonpos_of_nonpos_of_nonneg hc' (by positivity)
          change z.1 + r i * (v 0).1 ≤ T
          linarith [hz.1.2]
        have hrQ' : Tendsto r atTop (𝓝[Q \ {0}] (0 : ℝ)) :=
          tendsto_nhdsWithin_iff.2 ⟨hlim, hrQ.mono fun i hi => ⟨hi, hr i⟩⟩
        rw [show F (ω, z) = jet ω z from indicator_of_mem hp _]
        refine ((hasDerivWithinAt_iff_tendsto_slope.1 hderiv).comp hrQ').congr' ?_
        filter_upwards [hrQ] with i hi
        rw [show A i (ω, z) = _ from indicator_of_mem hp _,
          hω.2 (line (r i)) hi, hω.2 z hz]
        simp [slope_def_module, line]
      · refine tendsto_const_nhds.congr fun i => ?_
        rw [show F p = 0 from indicator_of_notMem hp _,
          show A i p = 0 from indicator_of_notMem hp _]
    · have hNae : ∀ᵐ ω ∂P, ω ∉ N := by
        rw [ae_iff]
        simpa only [not_not, ofPred_mem_eq] using hN₀
      filter_upwards [hNae] with ω hω z hz
      exact indicator_of_mem (show (ω, z) ∈ D from ⟨hω, hz⟩) _

end JointVersion

section Blocks

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type u} [MeasurableSpace Ω]

local notation "Y" => NoiseSpace 𝔤 V

private noncomputable abbrev eps (m : ℕ) : ℝ := ((2 : ℝ) ^ m)⁻¹

private noncomputable abbrev bandWeight (χ ρ : ℝ → ℝ) (m j : ℕ) (u : ℝ) : ℝ :=
  rhoEps ρ (eps m) u * dyadicCutoffN χ ((2 : ℝ) ^ j) u

private theorem bandWeight_smooth {ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hρ : ρ ∈ mollifierClass) (m j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (bandWeight χ ρ m j) :=
  (hρ.1.comp (contDiff_const.mul contDiff_id)).mul
    (hχ.1.comp (contDiff_const.mul contDiff_id))

private theorem bandWeight_zero {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (m j : ℕ)
    (u : ℝ) (hu : u ∈ Icc 0 ((eps m) ^ 2)) : bandWeight χ ρ m j u = 0 := by
  simp only [bandWeight, rhoEps_eq_zero_of_mem_Icc_lag hρ (by positivity) hu, zero_mul]

private theorem cutoffLinearBlock_eq_response
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ ρ : ℝ → ℝ) (w : ℝ → TestDual E)
    (m j : ℕ) (t : ℝ) (x : Torus2) :
    cutoffLinearBlock K χ ρ w m j t x = response K (bandWeight χ ρ m j) w t x := by
  simp only [cutoffLinearBlock, dyadicKernel, smul_smul]

private theorem cutoffLinearBlock_eq_lagLocalized
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ ρ : ℝ → ℝ) (w : ℝ → TestDual E)
    (m j : ℕ) (t : ℝ) (x : Torus2) :
    cutoffLinearBlock K χ ρ w m j t x = pathwiseResponse w
      (lagLocalizedCovariantHeatKernel K ρ χ ((1 / 2 : ℝ) ^ m) ((2 : ℝ) ^ j) t x) t := by
  have he : ((1 / 2 : ℝ) ^ m) = eps m := by rw [eps, one_div, inv_pow]
  rw [he, cutoffLinearBlock]
  congr 1
  funext s y
  exact (lagLocalizedCovariantHeatKernel_eq_rhoEps_smul_dyadicKernel
    K ρ χ (eps m) ((2 : ℝ) ^ j) t x s y).symm

section Raw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (w : ℝ → TestDual E)
  {ρ : ℝ → ℝ}

/-- Internal (#106). The temporal cutoff makes every raw band vanish through time `ε²`. -/
theorem cutoffLinearBlock_eq_zero_of_early (hρ : ρ ∈ mollifierClass)
    (m j : ℕ) {t : ℝ} (ht : t ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2) (x : Torus2) :
    cutoffLinearBlock K χ ρ w m j t x = 0 := by
  rw [cutoffLinearBlock_eq_response]
  exact response_eq_zero_of_weight w x fun u hu =>
    bandWeight_zero hρ m j u ⟨hu.1, hu.2.trans ht⟩

/-- Internal (#106). The raw bands above the cap vanish identically. -/
theorem cutoffLinearBlock_eq_zero_above_cap (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    {m j : ℕ} (hj : m + 2 ≤ j) (t : ℝ) (x : Torus2) :
    cutoffLinearBlock K χ ρ w m j t x = 0 := by
  rw [cutoffLinearBlock_eq_lagLocalized,
    lagLocalizedCovariantHeatKernel_dyadic_eq_zero K hρ hχ.2.2.1 hj]
  exact response_eq_zero_of_kernel w (fun _ _ _ => rfl)

/-- Internal (#106). Each raw band vanishes before its first admissible dyadic lag. -/
theorem cutoffLinearBlock_eq_zero_before_band (hχ : χ ∈ dyadicCutoffClass)
    (m j : ℕ) {t : ℝ} (ht : t < (((2 : ℝ) ^ j) ^ 2)⁻¹ / 16) (x : Torus2) :
    cutoffLinearBlock K χ ρ w m j t x = 0 := by
  rw [cutoffLinearBlock_eq_lagLocalized]
  exact response_eq_zero_of_kernel w fun s hs y =>
    lagLocalizedCovariantHeatKernel_eq_zero_of_terminal_lt K hχ.2.2.1 ρ _
      (by positivity) ht hs.1 x y

/-- Internal (#106). Sub-admissible raw bands vanish on the short observation interval. -/
theorem cutoffLinearBlock_eq_zero_below_scale (hχ : χ ∈ dyadicCutoffClass)
    {T : ℝ} (hT : 0 < T) (hShort : T ≤ 1 / 128)
    (m j : ℕ) (hj : (2 : ℝ) ^ j < lowDyadicScale T) {t : ℝ} (ht : t ≤ T) (x : Torus2) :
    cutoffLinearBlock K χ ρ w m j t x = 0 := by
  rw [cutoffLinearBlock_eq_response]
  apply response_eq_zero_of_weight w x
  intro u hu
  simp only [bandWeight, dyadicCutoffN_eq_zero_of_lt_lowDyadicScale hχ hT hShort
    (hu.2.trans ht) hj, mul_zero]

/-- Internal (#106). On the fine-cutoff plateau the raw band is the unregularized response. -/
theorem cutoffLinearBlock_eq_unregulated (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    {m j : ℕ} (hj : j + 3 ≤ m) (t : ℝ) (x : Torus2) :
    cutoffLinearBlock K χ ρ w m j t x =
      pathwiseResponse w (dyadicKernel K χ ((2 : ℝ) ^ j) t x) t := by
  rw [cutoffLinearBlock_eq_lagLocalized,
    lagLocalizedCovariantHeatKernel_dyadic_eq_unregulated K hρ hχ.2.2.1 hj]
  rfl

end Raw

omit [MeasurableSpace Ω] in
private theorem ae_cappedBlocks_eq_weightedResponse
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}
    (hW : IsCylindricalWiener 𝓕 P W) {T : ℝ} (hT : 0 < T) (hShort : T ≤ 1 / 128)
    {A : ℝ → (Torus2 → E) → Torus2 → E}
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hK : IsFundamentalSolOn A T K)
    (hComp : Composes T K) (hBound : GapBound T K)
    {ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass) (m : ℕ) :
    ∀ᵐ ω ∂P, ∀ t ∈ Ioc 0 T, ∀ x,
      ∑ j ∈ cappedScales T (m + 1), cutoffLinearBlock K χ ρ (W ω) m j t x =
        response K (rhoEps ρ (eps m)) (W ω) t x := by
  classical
  have hBand (j : ℕ) := ae_weightedResponse_smooth hW hT hK hComp hBound
    (bandWeight_smooth hχ hρ m j) (sq_pos_of_pos (by positivity)) (bandWeight_zero hρ m j)
  filter_upwards [ae_all_iff.2 hBand] with ω hω
  intro t ht x
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let z : Terminal := (t, ξ)
  have hz : z ∈ slab T := ⟨ht, mem_univ _⟩
  have hlim (j : ℕ) : Tendsto (fun r => cutoff K (bandWeight χ ρ m j) (W ω) r z) (𝓝[>] 0)
      (𝓝 (cutoffLinearBlock K χ ρ (W ω) m j t (torusProj ξ))) := by
    simpa only [z, iteratedFDerivWithin_zero_apply, cutoffLinearBlock_eq_response] using
      tendsto_jet_eval hz 0 (fun _ => 0) (hω j).2
  have he : (∑ j ∈ cappedScales T (m + 1), cutoffLinearBlock K χ ρ (W ω) m j t (torusProj ξ)) =
      ∑ j ∈ Finset.range (m + 2), cutoffLinearBlock K χ ρ (W ω) m j t (torusProj ξ) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hcap
    exact cutoffLinearBlock_eq_zero_below_scale K _ hχ hT hShort m j
      (lt_of_not_ge fun h => hcap (Finset.mem_filter.mpr ⟨hj, h⟩)) ht.2 (torusProj ξ)
  rw [he, response, pathwiseResponse, ite_eq_left ht.1]
  apply Eq.symm
  apply Tendsto.limUnder_eq
  refine (tendsto_finsetSum (Finset.range (m + 2)) (fun j _ => hlim j)).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT ht.1] with r hr
  have heps : eps m = (1 / 2 : ℝ) ^ m := by rw [eps, one_div, inv_pow]
  have hs := hW.noisePathIntegral_dyadic_reconstruction (hShort.trans (by norm_num)) hK hρ
    hχ.1 hχ.2.2.1 hχ.2.2.2 m hr.1 hr.2 ht.2 (torusProj ξ) ω
  rw [← heps] at hs
  exact hs.symm

private theorem input_gap_and_comp (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hT₀ : T₀ ≤ 1 / 128) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀) :
    Composes I.T I.q ∧ Composes I.T I.p ∧ GapBound I.T I.q ∧ GapBound I.T I.p := by
  obtain ⟨_, _, ⟨_, hTT₀⟩, _, hB, _, hq, _, hp⟩ := hI
  change IsInitialClassFlow S (kappaOf ϰ) I.T I.A₀ I.B at hB
  have hflow := hB.1.2.1
  have hT₁ : I.T ≤ 1 := hTT₀.trans (hT₀.trans (by norm_num))
  obtain ⟨G, hG⟩ := hB.exists_norm_isCovHeatKernelCurv_le_uniform hκ₁ hq
  refine ⟨fun hs hsr hrt ht => isCovHeatKernelCurv_bracket_comp S hflow hq hs hsr hrt ht,
    ?_, gapBound_of_heatEnvelope hT₁ G.coe_nonneg
      (fun hs hst ht y x => hG _ _ hs hst ht y x), ?_⟩
  · intro s r t hs hsr hrt ht
    exact isCovHeatKernel_comp (higgsAct S) S.inner_rhoStar_left hp hs hsr hrt ht
      (hflow.1.mono (fun _ hz => ⟨⟨(hs.trans hsr).trans_le hz.1.1, hz.1.2⟩, hz.2⟩))
  · apply gapBound_of_heatEnvelope hT₁ (G := 1) zero_le_one
    intro s t hs hst ht y x
    simpa only [one_mul] using
      norm_isCovHeatKernel_le_torusHeatKernel_of_skew (higgsAct S) S.inner_rhoStar_left hp
        hs hst ht (fun r hr => contDiff_torusLift_slice (f := I.B) (hflow.1.of_le (by simp))
          ⟨hs.trans hr.1, hr.2.le.trans ht⟩) y x

private theorem ansatz_linear_eq (I : Inputs S χ Ω) (ϰ : ℝ) (ω : Ω) (m j : ℕ)
    (t : ℝ) (x : Torus2) :
    (I.D ϰ ω m).ansatz.linear j t x = if j ≤ m + 1 then
      yInl (response I.q (bandWeight χ I.ρ m j) (fun s => noiseConn (I.W ω s)) t x) +
      yInr (response I.p (bandWeight χ I.ρ m j) (fun s => noiseHiggs (I.W ω s)) t x)
      else 0 := by
  by_cases hj : j ≤ m + 1 <;> simp [Inputs.D, makeEnhancedData, EnhancedAnsatz.linear,
    cutoffEnhancedAnsatz, cutoffLinearConn, cutoffLinearHiggs, hj, cutoffLinearBlock_eq_response]

/-- Internal (#106). The definition-level cap leaves the joint raw linear band unchanged. -/
theorem cutoffLinear_eq_raw (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass)
    (hρ : I.ρ ∈ mollifierClass) (ϰ : ℝ) (ω : Ω) (m j : ℕ) (t : ℝ) (x : Torus2) :
    (I.D ϰ ω m).ansatz.linear j t x =
      yInl (cutoffLinearConn I.q χ I.ρ (I.W ω) m j t x) +
      yInr (cutoffLinearHiggs I.p χ I.ρ (I.W ω) m j t x) := by
  rw [ansatz_linear_eq]
  by_cases hj : j ≤ m + 1
  · simp only [ite_eq_left hj, cutoffLinearConn, cutoffLinearHiggs, cutoffLinearBlock_eq_response]
  · have h := Nat.succ_le_of_lt (Nat.lt_of_not_ge hj)
    simp only [ite_eq_right hj, cutoffLinearConn, cutoffLinearHiggs,
      cutoffLinearBlock_eq_zero_above_cap _ _ hχ hρ h, map_zero, add_zero]

/-- Internal (#106). At every positive terminal point the capped sum reconstructs
the two time-regularized heat responses on the same full-measure event. -/
theorem ae_cutoffLinearSum_eq_weightedResponses (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) :
    ∀ᵐ ω ∂I.P, ∀ m t, t ∈ Ioc 0 I.T → ∀ x,
      I.L ω m t x =
        yInl (pathwiseResponse (fun s => noiseConn (I.W ω s))
          (fun s y => rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (t - s) • I.q s y t x) t) +
        yInr (pathwiseResponse (fun s => noiseHiggs (I.W ω s))
          (fun s y => rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (t - s) • I.p s y t x) t) := by
  obtain ⟨hCQ, hCP, hBQ, hBP⟩ := input_gap_and_comp I hT₀ hκ₁ hI
  obtain ⟨hProb, hW, ⟨hT, hTT₀⟩, hρ, _, _, hq, _, hp⟩ := hI
  let := hProb
  apply ae_all_iff.2
  intro m
  have hQ := ae_cappedBlocks_eq_weightedResponse hW.noiseConn hT (hTT₀.trans hT₀)
    hq hCQ hBQ hχ hρ m
  have hP := ae_cappedBlocks_eq_weightedResponse hW.noiseHiggs hT (hTT₀.trans hT₀)
    hp hCP hBP hχ hρ m
  filter_upwards [hQ, hP] with ω hQ hP t ht x
  unfold Inputs.L cutoffLinearSum linSum
  rw [Finset.sum_add_distrib, ← map_sum, ← map_sum]
  exact congrArg₂ (fun q p => yInl q + yInr p) (hQ t ht x) (hP t ht x)

private theorem ansatz_linear_eq_zero_of_early (I : Inputs S χ Ω) (hρ : I.ρ ∈ mollifierClass)
    (ϰ : ℝ) (ω : Ω) (m j : ℕ) {t : ℝ} (ht : t ≤ eps m ^ 2) (x : Torus2) :
    (I.D ϰ ω m).ansatz.linear j t x = 0 := by
  rw [ansatz_linear_eq]
  have ha : ∀ u ∈ Icc 0 t, bandWeight χ I.ρ m j u = 0 := fun u hu =>
    bandWeight_zero hρ m j u ⟨hu.1, hu.2.trans ht⟩
  simp [response_eq_zero_of_weight (K := I.q) _ x ha,
    response_eq_zero_of_weight (K := I.p) _ x ha]

private theorem ae_ansatz_linear_smooth (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) :
    ∀ᵐ ω ∂I.P, ∀ m j, LiftSmooth I.T ((I.D ϰ ω m).ansatz.linear j) := by
  obtain ⟨hCQ, hCP, hBQ, hBP⟩ := input_gap_and_comp I hT₀ hκ₁ hI
  obtain ⟨hProb, hW, ⟨hT, _⟩, hρ, _, _, hq, _, hp⟩ := hI
  let := hProb
  apply ae_all_iff.2
  intro m
  apply ae_all_iff.2
  intro j
  have hQ := ae_weightedResponse_smooth hW.noiseConn hT hq hCQ hBQ
    (bandWeight_smooth hχ hρ m j) (sq_pos_of_pos (by positivity)) (bandWeight_zero hρ m j)
  have hP := ae_weightedResponse_smooth hW.noiseHiggs hT hp hCP hBP
    (bandWeight_smooth hχ hρ m j) (sq_pos_of_pos (by positivity)) (bandWeight_zero hρ m j)
  filter_upwards [hQ, hP] with ω hQ hP
  by_cases hj : j ≤ m + 1
  · let R : V →L[ℝ] Y := yInr
    let L : OneFormVal 𝔤 →L[ℝ] Y := yInl
    have h := (L.contDiff.comp_contDiffOn hQ.1).add (R.contDiff.comp_contDiffOn hP.1)
    exact h.congr (fun z _ => (ansatz_linear_eq I ϰ ω m j z.1 (torusProj z.2)).trans
      (ite_eq_left hj))
  · exact contDiffOn_const.congr (fun z _ =>
      (ansatz_linear_eq I ϰ ω m j z.1 (torusProj z.2)).trans (ite_eq_right hj))

private theorem memLp_ansatz_linear (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 I.T) (x : Torus2) :
    MemLp (fun ω => (I.D ϰ ω m).ansatz.linear j t x) 2 I.P := by
  obtain ⟨_, _, hBQ, hBP⟩ := input_gap_and_comp I hT₀ hκ₁ hI
  obtain ⟨hProb, hW, _, hρ, _, _, hq, _, hp⟩ := hI
  let := hProb
  by_cases ht₀ : t ≤ eps m ^ 2
  · simpa only [ansatz_linear_eq_zero_of_early I hρ ϰ _ m j ht₀ x] using
      (MemLp.zero' : MemLp (fun _ : Ω => (0 : Y)) 2 I.P)
  have ht' : t ∈ Ioc 0 I.T := ⟨(by positivity : 0 ≤ eps m ^ 2).trans_lt (lt_of_not_ge ht₀), ht.2⟩
  by_cases hj : j ≤ m + 1
  · obtain ⟨F, _, hF⟩ := exists_ae_weightedResponse_rows hW.noiseConn hq hBQ
      (bandWeight_smooth hχ hρ m j) (sq_pos_of_pos (by positivity)) (bandWeight_zero hρ m j) ht' x
    obtain ⟨G, _, hG⟩ := exists_ae_weightedResponse_rows hW.noiseHiggs hp hBP
      (bandWeight_smooth hχ hρ m j) (sq_pos_of_pos (by positivity)) (bandWeight_zero hρ m j) ht' x
    let R : V →L[ℝ] Y := yInr
    let L : OneFormVal 𝔤 →L[ℝ] Y := yInl
    have hMem := (L.comp_memLp' (hW.noiseConn.memLp_cylindricalVectorIntegral F)).add
      (R.comp_memLp' (hW.noiseHiggs.memLp_cylindricalVectorIntegral G))
    apply hMem.ae_eq
    filter_upwards [hF, hG] with ω hF hG
    simp only [ansatz_linear_eq, ite_eq_left hj, hF, hG, L, R, Pi.add_apply, Function.comp_apply]
  · simp only [ansatz_linear_eq, ite_eq_right hj]
    exact MemLp.zero'

/-- Internal (#106). At each point of the closed slab the actual linear block is integrable. -/
theorem integrable_cutoffLinear (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 I.T) (x : Torus2) :
    Integrable (fun ω => (I.D ϰ ω m).ansatz.linear j t x) I.P := by
  let : IsProbabilityMeasure I.P := hI.1
  exact (memLp_ansatz_linear I hχ hT₀ hκ₁ hI m j ht x).integrable (by norm_num)

/-- Internal (#106). A fixed evaluation of an actual linear block is a.e. strongly measurable. -/
theorem aestronglyMeasurable_cutoffLinear (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 I.T) (x : Torus2) :
    AEStronglyMeasurable (fun ω => (I.D ϰ ω m).ansatz.linear j t x) I.P :=
  (integrable_cutoffLinear I hχ hT₀ hκ₁ hI m j ht x).aestronglyMeasurable

/-- Internal (#106). At each point of the closed slab the full linear response is integrable. -/
theorem integrable_cutoffLinearSum (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 I.T) (x : Torus2) :
    Integrable (fun ω => I.L ω m t x) I.P := by
  have he (ω : Ω) : I.L ω m t x =
      ∑ j ∈ cappedScales I.T (m + 1), (I.D ϰ ω m).ansatz.linear j t x := by
    unfold Inputs.L cutoffLinearSum linSum
    exact Finset.sum_congr rfl fun j _ => (cutoffLinear_eq_raw I hχ hI.2.2.2.1 ϰ ω m j t x).symm
  simp only [he]
  exact integrable_finsetSum _ fun j _ => integrable_cutoffLinear I hχ hT₀ hκ₁ hI m j ht x

/-- Internal (#106). Fixed evaluations of the full linear response are a.e. strongly measurable. -/
theorem aestronglyMeasurable_cutoffLinearSum (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 I.T) (x : Torus2) :
    AEStronglyMeasurable (fun ω => I.L ω m t x) I.P :=
  (integrable_cutoffLinearSum I hχ hT₀ hκ₁ hI m ht x).aestronglyMeasurable

private theorem continuousOn_linear_closed (I : Inputs S χ Ω) (hρ : I.ρ ∈ mollifierClass)
    (ϰ : ℝ) (ω : Ω) (m j : ℕ) (hs : LiftSmooth I.T ((I.D ϰ ω m).ansatz.linear j)) :
    ContinuousOn (Function.uncurry ((I.D ϰ ω m).ansatz.linear j)) (Icc 0 I.T ×ˢ univ) := by
  let π : Terminal → ℝ × Torus2 := Prod.map id torusProj
  let C : Set (ℝ × Torus2) := Icc 0 I.T ×ˢ univ
  have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  apply continuousOn_iff_continuous_domRestrict.2
  apply (hπ.restrictPreimage C).continuous_comp_iff.1
  change Continuous ((π ⁻¹' C).domRestrict (fun z : Terminal =>
    (I.D ϰ ω m).ansatz.linear j z.1 (torusProj z.2)))
  apply continuousOn_iff_continuous_domRestrict.1
  intro z hz
  change z ∈ Icc 0 I.T ×ˢ (univ : Set Cover) at hz
  by_cases hpos : 0 < z.1
  · apply (hs.continuousOn z ⟨⟨hpos, hz.1.2⟩, hz.2⟩).mono_of_mem_nhdsWithin
    have hn := continuous_fst.continuousAt.eventually (Ioi_mem_nhds hpos)
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hwC
    exact ⟨⟨hw, hwC.1.2⟩, mem_univ _⟩
  · have hδ : z.1 < eps m ^ 2 := (le_of_not_gt hpos).trans_lt (by positivity)
    have hs₀ : ContinuousOn (fun z : Terminal =>
        (I.D ϰ ω m).ansatz.linear j z.1 (torusProj z.2))
        (Iio (eps m ^ 2) ×ˢ univ) :=
      continuousOn_const.congr fun w hw =>
        ansatz_linear_eq_zero_of_early I hρ ϰ ω m j hw.1.le (torusProj w.2)
    apply (hs₀ z ⟨hδ, mem_univ _⟩).mono_of_mem_nhdsWithin
    exact nhdsWithin_le_nhds
      ((isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hδ, mem_univ _⟩)

private theorem exists_cutoffLinearRealizations (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (_hχ : χ ∈ dyadicCutoffClass) (_hT₀ : T₀ ≤ 1 / 128)
    (_hκ₁ : kappaOf ϰ < 1)
    (_hI : I.Admissible C₀ ϰ T₀) :
    ∃ X : ℕ → ℕ → Ω × (ℝ × Torus2) → Y,
      (∀ m j, StronglyMeasurable (X m j)) ∧
      ∀ᵐ ω ∂I.P, ∀ m j,
        LiftSmooth I.T ((I.D ϰ ω m).ansatz.linear j) ∧
        ∀ t ∈ Icc 0 I.T, ∀ x,
          X m j (ω, t, x) = (I.D ϰ ω m).ansatz.linear j t x := by
  classical
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let C : Set (ℝ × Torus2) := Icc 0 I.T ×ˢ univ
  let f (m j : ℕ) (ω : Ω) (z : C) := (I.D ϰ ω m).ansatz.linear j z.1.1 z.1.2
  have hρ := _hI.2.2.2.1
  have hs := ae_ansatz_linear_smooth I _hχ _hT₀ _hκ₁ _hI
  have hv (m j : ℕ) := exists_joint_version (f := f m j)
    (hs.mono fun ω hω => continuousOn_iff_continuous_domRestrict.1
      (continuousOn_linear_closed I hρ ϰ ω m j (hω m j)))
    (fun z => aestronglyMeasurable_cutoffLinear I _hχ _hT₀ _hκ₁ _hI m j z.2.1 z.1.2)
  choose U hU _ hEq using hv
  let U₀ (m j : ℕ) (p : Ω × (ℝ × Torus2)) :=
    if h : p.2 ∈ C then U m j (p.1, ⟨p.2, h⟩) else 0
  have hU₀ (m j : ℕ) : Measurable (U₀ m j) := by
    have hCm : MeasurableSet C := measurableSet_Icc.prod MeasurableSet.univ
    let D : Set (Ω × (ℝ × Torus2)) := Prod.snd ⁻¹' C
    let f (p : D) := U m j (p.1.1, ⟨p.1.2, p.2⟩)
    have hf : Measurable f := (hU m j).measurable.comp
      ((measurable_fst.comp measurable_subtype_coe).prodMk
        ((measurable_snd.comp measurable_subtype_coe).subtype_mk))
    apply measurable_of_restrict_of_restrict_compl (s := D) (hCm.preimage measurable_snd)
    · have he : D.domRestrict (U₀ m j) = f := by
        funext p
        exact dite_eq_left p.2
      rw [he]
      exact hf
    · have he : Dᶜ.domRestrict (U₀ m j) = fun _ => 0 := by
        funext p
        exact dite_eq_right p.2
      rw [he]
      exact measurable_const
  let X (m j : ℕ) (p : Ω × (ℝ × Torus2)) :=
    if p.2.1 ≤ eps m ^ 2 then 0 else U₀ m j p
  have hX (m j : ℕ) : StronglyMeasurable (X m j) :=
    (Measurable.ite (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const)
      measurable_const (hU₀ m j)).stronglyMeasurable
  refine ⟨X, hX, ?_⟩
  filter_upwards [hs, ae_all_iff.2 fun m => ae_all_iff.2 (hEq m)] with ω hω he m j
  refine ⟨hω m j, fun t ht x => ?_⟩
  have hz : (t, x) ∈ C := ⟨ht, mem_univ _⟩
  by_cases h : t ≤ eps m ^ 2
  · exact (ite_eq_left h).trans (ansatz_linear_eq_zero_of_early I hρ ϰ ω m j h x).symm
  · exact (ite_eq_right h).trans ((dite_eq_left hz).trans (he m j ⟨(t, x), hz⟩))

/-- Internal (#106; L7848–7873, L11554). Jointly strongly measurable versions of every actual
linear block of the enhanced data, agreeing with the blocks on the closed slab for every cutoff
on one full-measure event. -/
theorem ae_cutoffLinearRealizations (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (_hχ : χ ∈ dyadicCutoffClass) (_hT₀ : T₀ ≤ 1 / 128)
    (_hκ : 0 < kappaOf ϰ) (_hκ₁ : kappaOf ϰ < 1)
    (_hI : I.Admissible C₀ ϰ T₀) :
    ∃ X : ℕ → ℕ → Ω × (ℝ × Torus2) → Y,
      (∀ m j, StronglyMeasurable (X m j)) ∧
      ∀ᵐ ω ∂I.P, ∀ m j,
        LiftSmooth I.T ((I.D ϰ ω m).ansatz.linear j) ∧
        ∀ t ∈ Icc 0 I.T, ∀ x,
          X m j (ω, t, x) = (I.D ϰ ω m).ansatz.linear j t x :=
  exists_cutoffLinearRealizations I _hχ _hT₀ _hκ₁ _hI

/-- Internal (#106). An ordered list of terminal directions evaluated on the actual linear
block, using the within-slab derivative at the right face. -/
@[expose] noncomputable def cutoffLinearJet (I : Inputs S χ Ω) (ϰ : ℝ) (m j : ℕ)
    {k : ℕ} (v : Fin k → ℝ × (Fin 2 → ℝ)) (ω : Ω) (z : ℝ × (Fin 2 → ℝ)) : Y :=
  iteratedFDerivWithin ℝ k (fun w : ℝ × (Fin 2 → ℝ) =>
    (I.D ϰ ω m).ansatz.linear j w.1 (torusProj w.2)) (Ioc 0 I.T ×ˢ univ) z v

/-- Internal (#106). The corresponding terminal jet of the lag-localized kernel,
with its zero extension across the moving diagonal. -/
@[expose] noncomputable def cutoffBandKernelJet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ ρ : ℝ → ℝ) (T : ℝ) (m j : ℕ)
    {k : ℕ} (v : Fin k → ℝ × (Fin 2 → ℝ)) (z : ℝ × (Fin 2 → ℝ))
    (s : ℝ) (y : Torus2) : E →L[ℝ] E :=
  iteratedFDerivWithin ℝ k (fun w : ℝ × (Fin 2 → ℝ) =>
    zeroExtendedLagKernel K (fun u => rhoEps ρ (((2 : ℝ) ^ m)⁻¹) u *
      dyadicCutoffN χ ((2 : ℝ) ^ j) u) w.1 (torusProj w.2) s y) (Ioc 0 T ×ˢ univ) z v

/-- Internal (#106). The actual joint jet at any fixed positive terminal point is the sum of
the closed Wiener integrals of the two projected rows. This includes the right face. -/
theorem exists_ae_cutoffLinearJet_rows (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m j k : ℕ) (v : Fin k → ℝ × (Fin 2 → ℝ))
    (z : ℝ × (Fin 2 → ℝ)) (hz : z.1 ∈ Ioc 0 I.T) :
    letI : IsProbabilityMeasure I.P := hI.1
    ∃ (F : Fin (Module.finrank ℝ (OneFormVal 𝔤)) → cylindricalIntervalClosure (OneFormVal 𝔤))
      (G : Fin (Module.finrank ℝ V) → cylindricalIntervalClosure V),
      (∀ l, (F l : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (cutoffBandKernelJet I.q χ I.ρ I.T m j v z) l 0 z.1) ∧
      (∀ l, (G l : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (cutoffBandKernelJet I.p χ I.ρ I.T m j v z) l 0 z.1) ∧
      (fun ω => cutoffLinearJet I ϰ m j v ω z) =ᵐ[I.P] fun ω =>
        yInl (hI.2.1.noiseConn.cylindricalVectorIntegral F ω) +
        yInr (hI.2.1.noiseHiggs.cylindricalVectorIntegral G ω) := by
  let : IsProbabilityMeasure I.P := hI.1
  obtain ⟨hCQ, hCP, hBQ, hBP⟩ := input_gap_and_comp I hT₀ hκ₁ hI
  let hW := hI.2.1
  let hT := hI.2.2.1.1
  let hρ := hI.2.2.2.1
  let hq := hI.2.2.2.2.2.2.1
  let hp := hI.2.2.2.2.2.2.2.2
  let a := bandWeight χ I.ρ m j
  have ha := bandWeight_smooth hχ hρ m j
  have hδ : 0 < eps m ^ 2 := by positivity
  have hq' : IsFundamentalSolOn _ I.T I.q := hq
  have hp' : IsFundamentalSolOn _ I.T I.p := hp
  have hz' : z ∈ slab I.T := ⟨hz, mem_univ _⟩
  obtain ⟨F, hF, heF⟩ := exists_ae_weightedResponse_jet_rows
    hW.noiseConn hT hq' hCQ hBQ ha hδ (bandWeight_zero hρ m j) k v z hz'
  obtain ⟨G, hG, heG⟩ := exists_ae_weightedResponse_jet_rows
    hW.noiseHiggs hT hp' hCP hBP ha hδ (bandWeight_zero hρ m j) k v z hz'
  refine ⟨F, G, hF, hG, ?_⟩
  have hQ := ae_weightedResponse_smooth hW.noiseConn hT hq' hCQ hBQ ha hδ
    (bandWeight_zero hρ m j)
  have hP := ae_weightedResponse_smooth hW.noiseHiggs hT hp' hCP hBP ha hδ
    (bandWeight_zero hρ m j)
  filter_upwards [hQ, hP, heF, heG] with ω hQ hP heF heG
  let f (w : Terminal) := response I.q a (fun s => noiseConn (I.W ω s)) w.1 (torusProj w.2)
  let g (w : Terminal) := response I.p a (fun s => noiseHiggs (I.W ω s)) w.1 (torusProj w.2)
  let L : OneFormVal 𝔤 →L[ℝ] Y := yInl
  let R : V →L[ℝ] Y := yInr
  have hE : EqOn (fun w : Terminal =>
      (I.D ϰ ω m).ansatz.linear j w.1 (torusProj w.2)) (L ∘ f + R ∘ g) (slab I.T) := by
    intro w _
    simpa only [Pi.add_apply, Function.comp_apply, L, R, f, g, cutoffLinearConn, cutoffLinearHiggs,
      cutoffLinearBlock_eq_response] using cutoffLinear_eq_raw I hχ hρ ϰ ω m j w.1 (torusProj w.2)
  have hf : ContDiffWithinAt ℝ k f (slab I.T) z := (hQ.1 z hz').of_le (by simp)
  have hg : ContDiffWithinAt ℝ k g (slab I.T) z := (hP.1 z hz').of_le (by simp)
  have hD : UniqueDiffOn ℝ (slab I.T) := (uniqueDiffOn_Ioc _ _).prod uniqueDiffOn_univ
  change iteratedFDerivWithin ℝ k _ (slab I.T) z v = _
  rw [iteratedFDerivWithin_congr hE hz' k, iteratedFDerivWithin_add_apply
    (L.contDiff.contDiffAt.comp_contDiffWithinAt z hf)
    (R.contDiff.contDiffAt.comp_contDiffWithinAt z hg) hD hz',
    L.iteratedFDerivWithin_comp_left hf hD hz' le_rfl,
    R.iteratedFDerivWithin_comp_left hg hD hz' le_rfl]
  exact congrArg₂ (fun x y => L x + R y) heF heG

private theorem memLp_cutoffLinearJet (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m j k : ℕ) (v : Fin k → Terminal)
    (z : Terminal) (hz : z.1 ∈ Ioc 0 I.T) :
    MemLp (fun ω => cutoffLinearJet I ϰ m j v ω z) 2 I.P := by
  let : IsProbabilityMeasure I.P := hI.1
  obtain ⟨F, G, _, _, he⟩ := exists_ae_cutoffLinearJet_rows I hχ hT₀ hκ₁ hI m j k v z hz
  let L : OneFormVal 𝔤 →L[ℝ] Y := yInl
  let R : V →L[ℝ] Y := yInr
  have h := (L.comp_memLp' (hI.2.1.noiseConn.memLp_cylindricalVectorIntegral F)).add
    (R.comp_memLp' (hI.2.1.noiseHiggs.memLp_cylindricalVectorIntegral G))
  exact h.ae_eq he.symm

/-- Internal (#106). Each actual terminal jet is integrable at a fixed positive time and point. -/
theorem integrable_cutoffLinearJet (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m j k : ℕ) (v : Fin k → ℝ × (Fin 2 → ℝ))
    (z : ℝ × (Fin 2 → ℝ)) (hz : z.1 ∈ Ioc 0 I.T) :
    Integrable (fun ω => cutoffLinearJet I ϰ m j v ω z) I.P := by
  let : IsProbabilityMeasure I.P := hI.1
  exact (memLp_cutoffLinearJet I hχ hT₀ hκ₁ hI m j k v z hz).integrable (by norm_num)

/-- Internal (#106). Each fixed actual terminal jet is a.e. strongly measurable. -/
theorem aestronglyMeasurable_cutoffLinearJet (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m j k : ℕ) (v : Fin k → ℝ × (Fin 2 → ℝ))
    (z : ℝ × (Fin 2 → ℝ)) (hz : z.1 ∈ Ioc 0 I.T) :
    AEStronglyMeasurable (fun ω => cutoffLinearJet I ϰ m j v ω z) I.P :=
  (integrable_cutoffLinearJet I hχ hT₀ hκ₁ hI m j k v z hz).aestronglyMeasurable

/-- Internal (#106). A terminal word has a jointly strongly measurable version on the
positive lifted slab, agreeing simultaneously at every point on a full-measure event. -/
theorem exists_joint_cutoffLinearJet (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m j k : ℕ) (v : Fin k → ℝ × (Fin 2 → ℝ)) :
    let Q := Ioc 0 I.T ×ˢ (univ : Set (Fin 2 → ℝ))
    ∃ X : Ω × Q → Y, StronglyMeasurable X ∧
      ∀ᵐ ω ∂I.P, ∀ z : Q, X (ω, z) = cutoffLinearJet I ϰ m j v ω z := by
  intro Q
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨X, hXm, hX⟩ := exists_cutoffLinearRealizations I hχ hT₀ hκ₁ hI
  let Z (p : Ω × Terminal) := X m j (p.1, p.2.1, torusProj p.2.2)
  have hZm : Measurable Z := (hXm m j).measurable.comp (measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      (torusProj_isOpenQuotientMap.continuous.measurable.comp
        (measurable_snd.comp measurable_snd))))
  have he : ∀ᵐ ω ∂I.P, LiftSmooth I.T ((I.D ϰ ω m).ansatz.linear j) ∧
      ∀ z ∈ slab I.T, Z (ω, z) = (I.D ϰ ω m).ansatz.linear j z.1 (torusProj z.2) :=
    hX.mono fun ω hω => ⟨(hω m j).1, fun z hz => (hω m j).2 z.1
      ⟨hz.1.1.le, hz.1.2⟩ (torusProj z.2)⟩
  obtain ⟨F, hF, hFe⟩ := exists_joint_jetEval hZm he k v
  exact ⟨fun p => F (p.1, p.2), (hF.comp (measurable_fst.prodMk
    (measurable_subtype_coe.comp measurable_snd))).stronglyMeasurable,
    hFe.mono fun ω hω z => hω z z.2⟩

end Blocks

end YangMillsGlobal.Proofs.CutoffEnhancement

end
