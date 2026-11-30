/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryCloseAndSelectFour

import Mathlib.Analysis.Calculus.MeanValue
import YangMillsGlobal.Global.OrdinaryLifetimeAt
import YangMillsGlobal.Global.OrdinaryLifetimeAtTwo
import YangMillsGlobal.Global.OrdinaryPathwiseFacts
import YangMillsGlobal.LocalTheory.CutoffAnsatzQuadratic
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.Stochastic.CutoffEnhancementRealizations
import YangMillsGlobal.Stochastic.CutoffPathwiseRegularityFour
import YangMillsGlobal.Stochastic.CylindricalDyadicReconstruction
import YangMillsGlobal.Stochastic.NoiseProjectionWick
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # The pathwise linear facts of an ordinary restart -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal

open Proofs Proofs.CutoffEnhancement

universe uLaw uConn uHiggs

section JetBounds

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Internal (#100; C5 interface). A directional derivative of a terminal jet is
the next jet evaluated in the direction at the head of the argument tuple. -/
private theorem ordinaryDirectionalJet_internal {s : Set X} {f : X → Y}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {k : ℕ} (v : Fin (k + 1) → X)
    (x : X) {t : ℝ} (ht : x + t • v 0 ∈ s) :
    HasDerivAt (fun r => iteratedFDeriv ℝ k f (x + r • v 0) (Fin.tail v))
      (iteratedFDeriv ℝ (k + 1) f (x + t • v 0) v) t := by
  have hD := (hf.contDiffAt (hs.mem_nhds ht)).differentiableAt_iteratedFDeriv
    (m := k) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
  have hE := (hD.continuousMultilinear_apply_const (Fin.tail v)).hasFDerivAt
  have hline : HasDerivAt (fun r : ℝ => x + r • v 0) (v 0) t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (v 0)).const_add x
  rw [hD.iteratedFDeriv_succ_apply_left']
  exact hE.comp_hasDerivAt t hline

/-- Internal (#100; C5 interface). Uniform bounds on a directional jet pass to
pointwise limits of smooth functions on an open convex set. -/
private theorem ordinaryClosedJetBound_internal {I : Type*} {l : Filter I} [l.NeBot]
    {f : I → X → Y} {g : X → Y} {C : ℝ}
    {s : Set X} (ho : IsOpen s) (hc : Convex ℝ s)
    (hf : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) s) (hg : ContDiffOn ℝ ∞ g s)
    (hlim : ∀ x ∈ s, Tendsto (fun i => f i x) l (𝓝 (g x)))
    {k : ℕ} (v : Fin k → X)
    (hb : ∀ᶠ i in l, ∀ x ∈ s, ‖iteratedFDeriv ℝ k (f i) x v‖ ≤ C)
    (x : X) (hx : x ∈ s) : ‖iteratedFDeriv ℝ k g x v‖ ≤ C := by
  induction k generalizing f g s with
  | zero =>
    rw [iteratedFDeriv_zero_apply]
    exact le_of_tendsto (hlim x hx).norm (hb.mono fun i hi => by
      simpa only [iteratedFDeriv_zero_apply] using hi x hx)
  | succ k ih =>
    let V := v 0
    let L (y : X → Y) (r : ℝ) (z : X) := r⁻¹ • (y (z + r • V) - y z)
    have hline : Tendsto (fun r : ℝ => x + r • V) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have h : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds.add (h.smul_const V))
    have hdiff := ordinaryDirectionalJet_internal ho hg v x
      (t := 0) (by simpa only [zero_smul, add_zero] using hx)
    have hlimit : Tendsto (fun r : ℝ => ‖r⁻¹ •
        (iteratedFDeriv ℝ k g (x + r • V) (Fin.tail v) -
          iteratedFDeriv ℝ k g x (Fin.tail v))‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖iteratedFDeriv ℝ (k + 1) g x v‖) := by
      simpa only [V, zero_add, zero_smul, add_zero] using
        (hdiff.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)).norm
    apply le_of_tendsto hlimit
    filter_upwards [hline.eventually (ho.mem_nhds hx), self_mem_nhdsWithin] with r hr hr'
    have hr₀ : 0 < r := hr'
    let e (z : X) := z + r • V
    let q := s ∩ e ⁻¹' s
    have he : ContDiff ℝ ∞ e := contDiff_id.add contDiff_const
    have hq : IsOpen q := ho.inter (ho.preimage he.continuous)
    have hq' : Convex ℝ q := hc.inter (hc.translate_preimage_left (r • V))
    have hqsub : q ⊆ s := inter_subset_left
    have hqe : MapsTo e q s := fun _ hz => hz.2
    have hLdiff {y : X → Y} (hy : ContDiffOn ℝ ∞ y s) : ContDiffOn ℝ ∞ (L y r) q :=
      ((hy.comp he.contDiffOn hqe).sub (hy.mono hqsub)).const_smul _
    have hLjet {y : X → Y} (hy : ContDiffOn ℝ ∞ y s) (z : X) (hz : z ∈ q) :
        iteratedFDeriv ℝ k (L y r) z (Fin.tail v) =
          r⁻¹ • (iteratedFDeriv ℝ k y (e z) (Fin.tail v) -
            iteratedFDeriv ℝ k y z (Fin.tail v)) := by
      have hy₁ : ContDiffAt ℝ k y (e z) := (hy.contDiffAt (ho.mem_nhds hz.2)).of_le (by simp)
      have hy₀ : ContDiffAt ℝ k y z := (hy.contDiffAt (ho.mem_nhds hz.1)).of_le (by simp)
      have hy₁' : ContDiffAt ℝ k (fun w => y (w + r • V)) z :=
        hy₁.comp z (contDiff_id.add contDiff_const).contDiffAt
      let j := (fun w => y (w + r • V)) - y
      change iteratedFDeriv ℝ k (r⁻¹ • j) z (Fin.tail v) = _
      rw [iteratedFDeriv_const_smul_apply (show ContDiffAt ℝ k j z from hy₁'.sub hy₀)]
      dsimp only [j]
      rw [iteratedFDeriv_sub_apply hy₁' hy₀, iteratedFDeriv_comp_add_right]
      rfl
    have hLb : ∀ᶠ i in l, ∀ z ∈ q, ‖iteratedFDeriv ℝ k (L (f i) r) z (Fin.tail v)‖ ≤ C := by
      filter_upwards [hf, hb] with i hi hB z hz
      have hm : ∀ t ∈ Icc 0 r, z + t • V ∈ s := by
        intro t ht
        have hc' := hc.segment_subset hz.1 hz.2
        apply hc'
        refine ⟨1 - t / r, t / r, sub_nonneg.mpr ((div_le_one hr₀).2 ht.2),
          div_nonneg ht.1 hr₀.le, by ring, ?_⟩
        simp only [e, smul_add, smul_smul, sub_smul, one_smul]
        rw [div_mul_cancel₀ t hr₀.ne']
        abel
      have hd (t : ℝ) (ht : t ∈ Icc 0 r) :=
        ordinaryDirectionalJet_internal ho hi v z (hm t ht)
      have h := (convex_Icc 0 r).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht => (hd t ht).hasDerivWithinAt) (fun t ht => hB _ (hm t ht))
        (left_mem_Icc.mpr hr₀.le) (right_mem_Icc.mpr hr₀.le)
      rw [hLjet hi z hz, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀]
      simpa only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs, abs_of_pos hr₀,
        ← div_eq_inv_mul, div_le_iff₀ hr₀, e] using h
    have hqz : x ∈ q := ⟨hx, hr⟩
    have h := ih hq hq' (hf.mono fun _ => hLdiff) (hLdiff hg)
      (fun z hz => ((hlim _ hz.2).sub (hlim _ hz.1)).const_smul _) (Fin.tail v) hLb hqz
    simpa only [hLjet hg x hqz, L, e, zero_add, zero_smul, add_zero] using h

end JetBounds

section Responses

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}

local notation "Cover" => (Fin 2 → ℝ)
local notation "Terminal" => (ℝ × Cover)
local notation "Kernel" => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#100; C5 interface). The positive cutoffs decrease to zero. -/
private theorem ordinaryCut_pos_internal (j : ℕ) : 0 < (restartResponseCut j : ℝ) := by
  simp only [restartResponseCut, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  positivity

/-- Internal (#100; C5 interface). The countable sequence of thresholds is cofinal at zero. -/
private theorem ordinaryCut_tendsto_internal :
    Tendsto (fun j : ℕ => (restartResponseCut j : ℝ)) atTop (𝓝 0) := by
  simpa only [restartResponseCut, NNReal.coe_div, NNReal.coe_add,
    NNReal.coe_natCast, NNReal.coe_one]
    using tendsto_one_div_add_atTop_nhds_zero_nat

omit [FiniteDimensional ℝ E] in
/-- Internal (#100; C5 interface). A norm estimate for multilinear maps from basis evaluations. -/
private theorem ordinaryFiniteJetBound_internal (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Terminal [×k]→L[ℝ] E) {d : ℝ}, 0 ≤ d →
      (∀ v : Fin k → Fin (Module.finrank ℝ Terminal),
        ‖f (Module.finBasis ℝ Terminal ∘ v)‖ ≤ d) → ‖f‖ ≤ C * d := by
  classical
  let B := Module.finBasis ℝ Terminal
  let D := Fin k → Fin (Module.finrank ℝ Terminal)
  let H : (D → E) →L[ℝ] (Terminal [×k]→L[ℝ] E) :=
    ∑ v : D,
      (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin k => Terminal) E
        ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compContinuousLinearMap
          (fun i => (B.coord (v i)).toContinuousLinearMap))).comp (ContinuousLinearMap.proj v)
  refine ⟨‖H‖, norm_nonneg H, fun f d hd hf => ?_⟩
  have he : H (fun v => f (B ∘ v)) = f := by
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ => B)
    intro v
    change H (fun w => f (B ∘ w)) (B ∘ v) = f (B ∘ v)
    simp only [H, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousMultilinearMap.smulRightL_apply, ContinuousMultilinearMap.smulRight_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply, LinearMap.coe_toContinuousLinearMap']
    rw [Finset.sum_eq_single v]
    · simp [Module.Basis.coord_apply]
    · intro w _ hw
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ w i := by
        by_contra! h
        exact hw (funext fun i => (h i).symm)
      have hz : (∏ i, B.coord (w i) ((B ∘ v) i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Module.Basis.coord_apply, hi])
      rw [hz, zero_smul]
    · simp
  rw [← he]
  exact (H.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hd).2 hf)
    (norm_nonneg H))

/-- Internal (#100; C5 interface). A raw integral is continuous at any positive
lower cutoff strictly earlier than its terminal time. -/
private theorem ordinaryPositiveCutContinuous_internal
    (hW : IsCylindricalWiener 𝓕 P W) (sample : Ω) {T : ℝ}
    {A : ℝ → (Torus2 → E) → Torus2 → E} {K : Kernel}
    (hK : IsFundamentalSolOn A T K) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {r t : ℝ} (hr : 0 < r) (hrt : r < t) (ht : t ≤ T) (x : Cover) :
    ContinuousAt (fun v : ℝ => noisePathIntegral (W sample)
      (fun s y => a (t - s) • K s y t (torusProj x)) v t) r := by
  let t₀ : ℝ≥0 := ⟨t, (hr.trans hrt).le⟩
  let K' := zeroExtendedLagKernel K a t (torusProj x)
  have hSmooth : KernelSmoothOnPositiveTails K' t₀ := by
    intro l hl
    refine ⟨Ioi 0, isOpen_Ioi, fun _ hs => hl.1.trans_le hs.1, ?_⟩
    let emb (p : Terminal) := ((p.1, (t, x)), p.2)
    have hm : ContDiff ℝ (⊤ : ℕ∞) emb := by fun_prop
    exact (contDiffOn_zeroExtendedLagKernel hK ha hδ ha₀).comp hm.contDiffOn
      (fun p hp => ⟨⟨hp.1, ⟨ht, mem_univ _⟩⟩, hp.2⟩)
  have hc := (hW.continuousOn_noisePathIntegral_lowerCutoff sample hSmooth)
    r ⟨hr, hrt.le⟩
  refine (hc.continuousAt (Ioc_mem_nhds hr hrt)).congr ?_
  filter_upwards [Ioo_mem_nhds hr hrt] with v hv
  apply noisePathIntegral_congr_of_eqOn_Icc (W sample) hv.2.le
  intro s hs
  funext y
  rcases hs.2.lt_or_eq with h | rfl
  · exact ite_eq_left h
  · simp [K', zeroExtendedLagKernel, ha₀ 0 ⟨le_rfl, hδ.le⟩]

/-- Internal (#100; C5 interface). Countable tests imply uniform Cauchy bounds
for the true terminal jets, including all real positive lower cutoffs. -/
private theorem ordinaryResponseJetCauchy_internal
    (hW : IsCylindricalWiener 𝓕 P W) (sample : Ω) {T : ℝ}
    {A : ℝ → (Torus2 → E) → Torus2 → E} {K : Kernel}
    (hK : IsFundamentalSolOn A T K) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    (hC : OrdinaryRationalTerminalJetCauchy_internal T K a (W sample))
    (j : ℕ) (hj : (restartResponseCut j : ℝ) < T) (k : ℕ) :
    let u (r : ℝ) (z : Terminal) := noisePathIntegral (W sample)
      (fun s y => a (z.1 - s) • K s y z.1 (torusProj z.2)) r z.1
    let Q : Set Terminal := Ioc (0 : ℝ) T ×ˢ univ
    UniformCauchySeqOn (fun r => iteratedFDerivWithin ℝ k (u r) Q) (𝓝[>] (0 : ℝ))
      (Ioc (restartResponseCut j : ℝ) T ×ˢ univ) := by
  classical
  intro u Q
  let l : ℝ := restartResponseCut j
  let O : Set Terminal := Ioo l T ×ˢ univ
  let F : Set Terminal := Ioc l T ×ˢ univ
  let B := Module.finBasis ℝ Terminal
  have hl : 0 < l := ordinaryCut_pos_internal j
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hOc : Convex ℝ O := (convex_Ioo _ _).prod convex_univ
  have hF : F ⊆ Q := fun _ hz => ⟨⟨hl.trans hz.1.1, hz.1.2⟩, hz.2⟩
  have hrS (r : ℝ) (hr : r ∈ Ioo 0 l) :
      ContDiffOn ℝ ∞ (u r) (Ioc r T ×ˢ univ) :=
    contDiffOn_weightedNoisePathIntegral_cutoff hW sample hK ha hδ ha₀ hr.1 (hr.2.trans hj)
  have hrO (r : ℝ) (hr : r ∈ Ioo 0 l) : ContDiffOn ℝ ∞ (u r) O :=
    (hrS r hr).mono fun _ hz => ⟨⟨hr.2.trans hz.1.1, hz.1.2.le⟩, hz.2⟩
  have hJet (r : ℝ) (hr : r ∈ Ioo 0 l) (z : Terminal) (hz : z ∈ O) :
      iteratedFDerivWithin ℝ k (u r) Q z = iteratedFDeriv ℝ k (u r) z := by
    have hQ : Q ∈ 𝓝 z := mem_of_superset (hO.mem_nhds hz)
      (fun _ hz => hF ⟨Ioo_subset_Ioc_self hz.1, hz.2⟩)
    have hEq : Q =ᶠ[𝓝 z] (univ : Set Terminal) := by
      filter_upwards [hQ] with y hy
      exact propext (iff_true_intro hy)
    exact (iteratedFDerivWithin_congr_set hEq k).trans (congrFun iteratedFDerivWithin_univ z)
  have hCont (r : ℝ) (hr : r ∈ Ioo 0 l) :
      ContinuousOn (iteratedFDerivWithin ℝ k (u r) Q) F := by
    let R : Set Terminal := Ioc r T ×ˢ univ
    have hFR : F ⊆ R := fun _ hz => ⟨⟨hr.2.trans hz.1.1, hz.1.2⟩, hz.2⟩
    refine (((hrS r hr).continuousOn_iteratedFDerivWithin (by simp)
      ((uniqueDiffOn_Ioc r T).prod uniqueDiffOn_univ)).mono hFR).congr ?_
    intro z hz
    apply iteratedFDerivWithin_congr_set _ k
    filter_upwards [continuous_fst.continuousAt.eventually
      (Ioi_mem_nhds (hr.2.trans hz.1.1))] with x hx
    change r < x.1 at hx
    change (x.1 ∈ Ioc 0 T ∧ x.2 ∈ univ) = (x.1 ∈ Ioc r T ∧ x.2 ∈ univ)
    simp [hx, hr.1.trans hx]
  have hValue (r : ℝ) (hr : r ∈ Ioo 0 l) (z : Terminal) (hz : z ∈ O) :
      ContinuousAt (fun v : ℝ => u v z) r := by
    exact ordinaryPositiveCutContinuous_internal hW sample hK ha hδ ha₀ hr.1
      (hr.2.trans hz.1.1) hz.1.2.le z.2
  have hRat : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  let rc (z : ℚ × (Fin 2 → ℚ)) : Terminal := (z.1, fun i => z.2 i)
  have hrc : DenseRange rc :=
    hRat.prodMap (DenseRange.piMap fun _ : Fin 2 => hRat)
  obtain ⟨C, hC₀, hCnorm⟩ := ordinaryFiniteJetBound_internal (E := E) k
  intro U hU
  obtain ⟨η, hη, hηU⟩ := Metric.mem_uniformity_dist.mp hU
  obtain ⟨p, hp⟩ := (ordinaryCut_tendsto_internal.eventually
    (Iio_mem_nhds (div_pos hη (by linarith : 0 < C + 1)))).exists
  choose N hN using fun v => hC j k p v
  have : NeZero (Module.finrank ℝ Terminal) := ⟨Module.finrank_pos.ne'⟩
  let d : ℝ := min l (Finset.univ.inf' Finset.univ_nonempty
    (fun v => (restartResponseCut (N v) : ℝ)))
  have hd : 0 < d := by
    apply lt_min hl
    rw [Finset.lt_inf'_iff]
    exact fun v _ => ordinaryCut_pos_internal (N v)
  have hdl : d ≤ l := min_le_left ..
  have hdN (v : Fin k → Fin (Module.finrank ℝ Terminal)) :
      d ≤ min l (restartResponseCut (N v) : ℝ) :=
    le_min hdl ((min_le_right ..).trans (Finset.inf'_le _ (Finset.mem_univ v)))
  let D := Ioo 0 d
  have hD : D ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hd
  have hbound (v : Fin k → Fin (Module.finrank ℝ Terminal)) (r r' : ℝ)
      (hr : r ∈ D) (hr' : r' ∈ D) (z : Terminal) (hz : z ∈ O) :
      dist (iteratedFDeriv ℝ k (u r) z (B ∘ v)) (iteratedFDeriv ℝ k (u r') z (B ∘ v)) ≤
        restartResponseCut p := by
    have hrad {s : ℝ} (hs : s ∈ D) : s ∈ Ioo 0 l := ⟨hs.1, hs.2.trans_le hdl⟩
    have hqbound (a a' : ℚ) (ha : (a : ℝ) ∈ D) (ha' : (a' : ℝ) ∈ D)
        (y : Terminal) (hy : y ∈ O) :
        dist (iteratedFDeriv ℝ k (u a) y (B ∘ v)) (iteratedFDeriv ℝ k (u a') y (B ∘ v)) ≤
          restartResponseCut p := by
      let R := range rc
      have : (𝓝[R] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hrc y)
      have cont (b : ℝ) (hb : b ∈ D) : ContinuousAt
          (fun y => iteratedFDeriv ℝ k (u b) y (B ∘ v)) y :=
        let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Terminal) E (B ∘ v)
        ev.continuous.continuousAt.comp
          (((hrO b (hrad hb)).contDiffAt (hO.mem_nhds hy)).continuousAt_iteratedFDeriv (by simp))
      have h := (cont a ha).dist (cont a' ha')
      apply le_of_tendsto (h.mono_left (nhdsWithin_le_nhds (s := R)))
      have hO' : O ∈ 𝓝[R] y := mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hy)
      filter_upwards [self_mem_nhdsWithin (s := R), hO'] with y' hy'R hy'
      obtain ⟨⟨t, ξ⟩, rfl⟩ := hy'R
      exact hN v a a' t ξ ⟨ha.1, ha.2.trans_le (hdN v)⟩ ⟨ha'.1, ha'.2.trans_le (hdN v)⟩ hy'.1
    have transfer (s : ℝ) (hs : s ∈ D) (g : Terminal → E) (hg : ContDiffOn ℝ ∞ g O)
        (H : ∀ a : ℚ, (a : ℝ) ∈ D → ∀ y ∈ O,
          dist (iteratedFDeriv ℝ k (u a) y (B ∘ v)) (iteratedFDeriv ℝ k g y (B ∘ v)) ≤
            restartResponseCut p) :
        ∀ y ∈ O, dist (iteratedFDeriv ℝ k (u s) y (B ∘ v))
          (iteratedFDeriv ℝ k g y (B ∘ v)) ≤ restartResponseCut p := by
      let R := range ((↑) : ℚ → ℝ)
      have : (𝓝[R] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hRat s)
      have hDs : D ∈ 𝓝[R] s := mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hs)
      have hdiff : ContDiffOn ℝ ∞ (u s - g) O := (hrO s (hrad hs)).sub hg
      have hS : ∀ᶠ b in 𝓝[R] s, ContDiffOn ℝ ∞ (u b - g) O :=
        mem_of_superset hDs fun b hb => (hrO b (hrad hb)).sub hg
      have hlim (y : Terminal) (hy : y ∈ O) :
          Tendsto (fun b => (u b - g) y) (𝓝[R] s) (𝓝 ((u s - g) y)) :=
        ((hValue s (hrad hs) y hy).tendsto.sub_const _).mono_left nhdsWithin_le_nhds
      have hsub (b : ℝ) (hb : b ∈ D) (y : Terminal) (hy : y ∈ O) :
          ‖iteratedFDeriv ℝ k (u b - g) y (B ∘ v)‖ =
            dist (iteratedFDeriv ℝ k (u b) y (B ∘ v))
              (iteratedFDeriv ℝ k g y (B ∘ v)) := by
        rw [iteratedFDeriv_sub_apply (((hrO b (hrad hb)).contDiffAt
          (hO.mem_nhds hy)).of_le (by simp))
          ((hg.contDiffAt (hO.mem_nhds hy)).of_le (by simp))]
        exact (dist_eq_norm _ _).symm
      have hB : ∀ᶠ b in 𝓝[R] s, ∀ y ∈ O,
          ‖iteratedFDeriv ℝ k (u b - g) y (B ∘ v)‖ ≤ (restartResponseCut p : ℝ) := by
        filter_upwards [self_mem_nhdsWithin, hDs] with b hbR hb y hy
        obtain ⟨a, rfl⟩ := hbR
        rw [hsub _ hb y hy]
        exact H a hb y hy
      intro y hy
      rw [← hsub s hs y hy]
      exact ordinaryClosedJetBound_internal hO hOc hS hdiff hlim _ hB y hy
    apply transfer r hr (u r') (hrO r' (hrad hr')) _ z hz
    intro a ha y hy
    rw [dist_comm]
    exact transfer r' hr' (u a) (hrO a (hrad ha))
      (fun a' ha' y hy => hqbound a' a ha' ha y hy) y hy
  filter_upwards [prod_mem_prod hD hD] with p' hp' z hz
  have hr : p'.1 ∈ Ioo 0 l := ⟨hp'.1.1, hp'.1.2.trans_le hdl⟩
  have hr' : p'.2 ∈ Ioo 0 l := ⟨hp'.2.1, hp'.2.2.trans_le hdl⟩
  apply hηU
  have hclose : z ∈ closure O := by
    change z ∈ closure (Ioo l T ×ˢ (univ : Set Cover))
    rw [closure_prod_eq, closure_Ioo hj.ne, closure_univ]
    exact ⟨⟨hz.1.1.le, hz.1.2⟩, hz.2⟩
  have : (𝓝[O] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hclose
  have hFz : O ⊆ F := prod_mono_left Ioo_subset_Ioc_self
  have hdist := continuous_dist.continuousAt.comp_continuousWithinAt
    ((hCont p'.1 hr z hz).prodMk (hCont p'.2 hr' z hz))
  have hdist' := hdist.tendsto.mono_left (nhdsWithin_mono _ hFz)
  have hn : dist (iteratedFDerivWithin ℝ k (u p'.1) Q z)
      (iteratedFDerivWithin ℝ k (u p'.2) Q z) ≤ C * (restartResponseCut p : ℝ) := by
    apply le_of_tendsto hdist'
    filter_upwards [self_mem_nhdsWithin] with y hy
    change dist (iteratedFDerivWithin ℝ k (u p'.1) Q y)
      (iteratedFDerivWithin ℝ k (u p'.2) Q y) ≤ _
    rw [hJet _ hr y hy, hJet _ hr' y hy, dist_eq_norm]
    apply hCnorm _ (ordinaryCut_pos_internal p).le
    intro v
    simpa only [sub_apply, ← dist_eq_norm] using hbound v p'.1 p'.2 hp'.1 hp'.2 y hy
  exact hn.trans_lt (by
    calc
      C * (restartResponseCut p : ℝ) ≤ (C + 1) * (restartResponseCut p : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (ordinaryCut_pos_internal p).le
      _ < η := by simpa [mul_comm] using (lt_div_iff₀ (by linarith : 0 < C + 1)).mp hp)

/-- Internal (#100; C5 interface). The rational jet tests recover the exact
smooth response and the limits along the full real lower-cutoff filter. -/
theorem OrdinaryRationalTerminalJetCauchy_internal.smoothResponse
    (hW : IsCylindricalWiener 𝓕 P W) (sample : Ω) {T : ℝ}
    {A : ℝ → (Torus2 → E) → Torus2 → E} {K : Kernel}
    (hK : IsFundamentalSolOn A T K) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    (hC : OrdinaryRationalTerminalJetCauchy_internal T K a (W sample)) :
    SmoothResponse T K a (W sample) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L := 𝓝[>] (0 : ℝ)
  let Q : Set Terminal := Ioc 0 T ×ˢ univ
  let u (r : ℝ) (z : Terminal) := noisePathIntegral (W sample)
    (fun s y => a (z.1 - s) • K s y z.1 (torusProj z.2)) r z.1
  let F (j : ℕ) : Set Terminal := Ioc (restartResponseCut j : ℝ) T ×ˢ univ
  let J (k : ℕ) (r : ℝ) := iteratedFDerivWithin ℝ k (u r) Q
  let G (k : ℕ) (z : Terminal) := limUnder L (fun r => J k r z)
  let U (z : Terminal) : E := (G 0 z).curry0
  let V (z : Terminal) : E := pathwiseResponse (W sample)
    (fun s y => a (z.1 - s) • K s y z.1 (torusProj z.2)) z.1
  have hG (j : ℕ) (hj : (restartResponseCut j : ℝ) < T) (k : ℕ) :
      TendstoUniformlyOn (J k) (G k) L (F j) := by
    have h := ordinaryResponseJetCauchy_internal hW sample hK ha hδ ha₀ hC j hj k
    exact h.tendstoUniformlyOn_of_tendsto fun z hz => by
      obtain ⟨v, hv⟩ := cauchy_map_iff_exists_tendsto.mp (h.cauchy_map hz)
      change Tendsto (fun r => J k r z) L (𝓝 v) at hv
      change Tendsto (fun r => J k r z) L (𝓝 (G k z))
      rw [show G k z = v from hv.limUnder_eq]
      exact hv
  have hloc (j : ℕ) (z : Terminal) (hz : z ∈ F j) :
      F j =ᶠ[𝓝 z] Q := by
    filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds hz.1.1)] with y hy
    change (restartResponseCut j : ℝ) < y.1 at hy
    change (y.1 ∈ Ioc (restartResponseCut j : ℝ) T ∧ y.2 ∈ univ) =
      (y.1 ∈ Ioc 0 T ∧ y.2 ∈ univ)
    simp [hy, (ordinaryCut_pos_internal j).trans hy]
  have hUG (j : ℕ) (hj : (restartResponseCut j : ℝ) < T) :
      ContDiffOn ℝ ∞ U (F j) ∧ ∀ k, EqOn (iteratedFDerivWithin ℝ k U Q) (G k) (F j) := by
    have hDiff : ∀ᶠ r in L, ContDiffOn ℝ ∞ (u r) (F j) := by
      filter_upwards [Ioo_mem_nhdsGT (ordinaryCut_pos_internal j)] with r hr
      exact (contDiffOn_weightedNoisePathIntegral_cutoff hW sample hK ha hδ ha₀
        hr.1 (hr.2.trans hj)).mono (prod_mono_left (Ioc_subset_Ioc_left hr.2.le))
    have hConv (k : ℕ) :
        TendstoUniformlyOn (fun r => iteratedFDerivWithin ℝ k (u r) (F j)) (G k) L (F j) :=
      (hG j hj k).congr (Eventually.of_forall fun r z hz =>
        (iteratedFDerivWithin_congr_set (hloc j z hz) k).symm)
    obtain ⟨f, hf, he⟩ := exists_contDiffOn_of_tendstoUniformlyOn_jets
      ((convex_Ioc _ _).prod convex_univ) ((uniqueDiffOn_Ioc _ _).prod uniqueDiffOn_univ)
      hDiff hConv
    have he' : EqOn U f (F j) := fun z hz => by
      dsimp [U]
      rw [← he 0 hz]
      rfl
    refine ⟨hf.congr he', fun k z hz => ?_⟩
    rw [← iteratedFDerivWithin_congr_set (hloc j z hz) k]
    exact (iteratedFDerivWithin_congr he' hz k).trans (he k hz)
  have hFind (b : ℝ) (hb : 0 < b) : ∃ j : ℕ, (restartResponseCut j : ℝ) < b :=
    (ordinaryCut_tendsto_internal.eventually (Iio_mem_nhds hb)).exists
  have hUV : EqOn V U Q := by
    intro z hz
    obtain ⟨j, hj⟩ := hFind z.1 hz.1.1
    have hz' : z ∈ F j := ⟨⟨hj, hz.1.2⟩, hz.2⟩
    let e := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Terminal) E (fun _ => 0)
    have h := e.continuous.continuousAt.tendsto.comp
      ((hG j (hj.trans_le hz.1.2) 0).tendsto_at hz')
    have he : (G 0 z) (fun _ => 0) = U z := by
      change (G 0 z) (fun _ => 0) = (G 0 z) _
      congr
    have h' : Tendsto (fun r => u r z) L (𝓝 (U z)) := by
      simpa only [Function.comp_def, e, J, ContinuousMultilinearMap.apply_apply,
        iteratedFDerivWithin_zero_apply, he] using h
    exact (ite_eq_left hz.1.1).trans h'.limUnder_eq
  have hU : ContDiffOn ℝ ∞ U Q := by
    intro z hz
    obtain ⟨j, hj⟩ := hFind z.1 hz.1.1
    have hz' : z ∈ F j := ⟨⟨hj, hz.1.2⟩, hz.2⟩
    exact ((hUG j (hj.trans_le hz.1.2)).1 z hz').congr_set (hloc j z hz')
  refine ⟨hU.congr hUV, fun b hb k => ?_⟩
  obtain ⟨j, hj⟩ := hFind b hb.1
  have hs : Icc b T ×ˢ (univ : Set Cover) ⊆ F j :=
    fun _ hz => ⟨⟨hj.trans_le hz.1.1, hz.1.2⟩, hz.2⟩
  refine ((hG j (hj.trans_le hb.2) k).mono hs).congr_right ?_
  intro z hz
  have hz' : z ∈ F j := ⟨⟨hj.trans_le hz.1.1, hz.1.2⟩, hz.2⟩
  have hzQ : z ∈ Q := ⟨⟨hb.1.trans_le hz.1.1, hz.1.2⟩, hz.2⟩
  exact ((iteratedFDerivWithin_congr hUV hzQ k).trans
    ((hUG j (hj.trans_le hb.2)).2 k hz')).symm

/-- Internal (#100; C5 interface). The zeroth jet supplies the pathwise limit
at every positive time, including the endpoint of the cap. -/
theorem ordinaryResponse_limit_of_smooth_internal {T : ℝ} {K : Kernel} {a : ℝ → ℝ}
    {w : ℝ → TestDual E} (h : SmoothResponse T K a w)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    Tendsto (fun r => noisePathIntegral w (fun s y => a (t - s) • K s y t x) r t) (𝓝[>] 0)
      (𝓝 (pathwiseResponse w (fun s y => a (t - s) • K s y t x) t)) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let z : Terminal := (t, y)
  let e := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Terminal) E (fun _ => 0)
  have hv := (h.2 t ht 0).tendsto_at (x := z) ⟨⟨le_rfl, ht.2⟩, mem_univ _⟩
  simpa only [Function.comp_def, e, z, ContinuousMultilinearMap.apply_apply,
    iteratedFDerivWithin_zero_apply] using e.continuous.continuousAt.tendsto.comp hv

end Responses

section FieldObservations

variable {X E F G : Type*} [mX : MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

local notation "Cover" => (Fin 2 → ℝ)
local notation "Terminal" => (ℝ × Cover)

/-- Internal (#100; C5 interface). Countable derivative evaluation with a
total value, also on tested inputs where the field has no derivative. -/
private noncomputable def ordinaryDerivativeRead_internal
    (f : ℝ → E) : E :=
  limUnder atTop fun n : ℕ =>
    let r := (restartResponseCut n : ℝ)
    r⁻¹ • (f r - f 0)

/-- Internal (#100; C5 interface). Countable derivative reads preserve measurability. -/
private theorem ordinaryDerivativeRead_measurable_internal {f : X → ℝ → E}
    (hf : ∀ t, Measurable[mX, borel E] (fun p => f p t)) :
    Measurable[mX, borel E] (fun p => ordinaryDerivativeRead_internal (f p)) := by
  borelize E
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder (l := atTop)
  exact fun _ => (((hf _).sub (hf 0)).const_smul _).stronglyMeasurable

omit [FiniteDimensional ℝ E] in
/-- Internal (#100; C5 interface). The read recovers the actual derivative
when the observed field agrees locally with a differentiable field. -/
private theorem ordinaryDerivativeRead_eq_internal {f g : ℝ → E} {d : E}
    (h : HasDerivAt g d 0) (he : f =ᶠ[𝓝 (0 : ℝ)] g) :
    ordinaryDerivativeRead_internal f = d := by
  have hn : Tendsto (fun n : ℕ => (restartResponseCut n : ℝ)) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ordinaryCut_tendsto_internal,
      Eventually.of_forall (fun n => (ordinaryCut_pos_internal n).ne')⟩
  simpa only [ordinaryDerivativeRead_internal, Function.comp_def, zero_add] using
    ((h.congr_of_eventuallyEq he).tendsto_slope_zero.comp hn).limUnder_eq

/-- Internal (#100; C5 interface). Observed point values for the classical
equations on the tested path space. -/
private structure OrdinaryFieldRead_internal (X E : Type*) [MeasurableSpace X]
    [NormedAddCommGroup E] where
  value : X → ℝ → Torus2 → E
  measured : ∀ t x, Measurable[_, borel E] (fun p => value p t x)

/-- Internal (#100; C5 interface). A smooth physical field represented by
the observations throughout its positive slab. -/
private def OrdinaryFieldRead_internal.Agrees (u : OrdinaryFieldRead_internal X E)
    (p : X) (T : ℝ) (f : ℝ → Torus2 → E) : Prop :=
  LiftSmooth T f ∧ EqOn (u.value p) f (Ioc 0 T)

/-- Internal (#100; C5 interface). Apply a smooth map at every observed point. -/
private def OrdinaryFieldRead_internal.map (u : OrdinaryFieldRead_internal X E)
    (f : E → F) (hf : ContDiff ℝ ∞ f) : OrdinaryFieldRead_internal X F where
  value p t x := f (u.value p t x)
  measured t x := by
    borelize E F
    exact hf.continuous.measurable.comp (u.measured t x)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Internal (#100; C5 interface). Smooth maps preserve agreement. -/
private theorem OrdinaryFieldRead_internal.Agrees.map {u : OrdinaryFieldRead_internal X E}
    {p : X} {T : ℝ} {U : ℝ → Torus2 → E} (h : u.Agrees p T U)
    {f : E → F} {hf : ContDiff ℝ ∞ f} :
    (u.map f hf).Agrees p T (fun t x => f (U t x)) :=
  ⟨hf.comp_contDiffOn h.1, fun _ ht => funext (fun x => congrArg f (congrFun (h.2 ht) x))⟩

/-- Internal (#100; C5 interface). Apply a smooth map to a pair of observed fields. -/
private def OrdinaryFieldRead_internal.map₂ (u : OrdinaryFieldRead_internal X E)
    (v : OrdinaryFieldRead_internal X F) (f : E × F → G) (hf : ContDiff ℝ ∞ f) :
    OrdinaryFieldRead_internal X G where
  value p t x := f (u.value p t x, v.value p t x)
  measured t x := by
    borelize E F G
    exact hf.continuous.measurable.comp ((u.measured t x).prodMk (v.measured t x))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] in
/-- Internal (#100; C5 interface). Smooth maps on pairs preserve agreement. -/
private theorem OrdinaryFieldRead_internal.Agrees.map₂ {u : OrdinaryFieldRead_internal X E}
    {v : OrdinaryFieldRead_internal X F} {p : X} {T : ℝ}
    {U : ℝ → Torus2 → E} {V : ℝ → Torus2 → F} (hu : u.Agrees p T U) (hv : v.Agrees p T V)
    {f : E × F → G} {hf : ContDiff ℝ ∞ f} :
    (u.map₂ v f hf).Agrees p T (fun t x => f (U t x, V t x)) :=
  ⟨hf.comp_contDiffOn (hu.1.prodMk hv.1), fun _ ht => by
    funext x
    change f (u.value p _ x, v.value p _ x) = _
    rw [hu.2 ht, hv.2 ht]⟩

/-- Internal (#100; C5 interface). Observe a finite tuple of fields. -/
private def OrdinaryFieldRead_internal.tuple {ι : Type*} [Fintype ι]
    (u : ι → OrdinaryFieldRead_internal X E) : OrdinaryFieldRead_internal X (ι → E) where
  value p t x i := (u i).value p t x
  measured t x := by
    borelize E
    rw [← BorelSpace.measurable_eq (α := ι → E)]
    exact Measurable.of_eval (fun i => (u i).measured t x)

/-- Internal (#100; C5 interface). Agreement is preserved by finite tuples. -/
private theorem OrdinaryFieldRead_internal.Agrees.tuple {ι : Type*} [Fintype ι]
    {u : ι → OrdinaryFieldRead_internal X E} {p : X} {T : ℝ} {U : ι → ℝ → Torus2 → E}
    (h : ∀ i, (u i).Agrees p T (U i)) :
    (OrdinaryFieldRead_internal.tuple u).Agrees p T (fun t x i => U i t x) :=
  ⟨contDiffOn_pi.mpr fun i => (h i).1,
    fun _ ht => funext fun x => funext fun i => congrFun ((h i).2 ht) x⟩

/-- Internal (#100; C5 interface). Observe a finite sum. -/
private def OrdinaryFieldRead_internal.sum {ι : Type*} [Fintype ι]
    (u : ι → OrdinaryFieldRead_internal X E) : OrdinaryFieldRead_internal X E where
  value p t x := ∑ i, (u i).value p t x
  measured t x := by
    borelize E
    exact Finset.measurable_sum _ fun i _ => (u i).measured t x

/-- Internal (#100; C5 interface). Agreement is preserved by finite sums. -/
private theorem OrdinaryFieldRead_internal.Agrees.sum {ι : Type*} [Fintype ι]
    {u : ι → OrdinaryFieldRead_internal X E} {p : X} {T : ℝ} {U : ι → ℝ → Torus2 → E}
    (h : ∀ i, (u i).Agrees p T (U i)) :
    (OrdinaryFieldRead_internal.sum u).Agrees p T (fun t x => ∑ i, U i t x) :=
  ⟨ContDiffOn.sum fun i _ => (h i).1, fun _ ht => funext fun x =>
    Finset.sum_congr rfl fun i _ => congrFun ((h i).2 ht) x⟩

/-- Internal (#100; C5 interface). Observe a spatial derivative at a point. -/
private noncomputable def OrdinaryFieldRead_internal.partial (u : OrdinaryFieldRead_internal X E)
    (j : Fin 2) : OrdinaryFieldRead_internal X E where
  value p t x := ordinaryDerivativeRead_internal
    (fun r => u.value p t (x + Pi.single j (r : AddCircle (2 * Real.pi))))
  measured t x := ordinaryDerivativeRead_measurable_internal
    (fun r => u.measured t (x + Pi.single j (r : AddCircle (2 * Real.pi))))

/-- Internal (#100; C5 interface). Translation along a lifted coordinate line. -/
private theorem ordinaryTorusTranslate_internal (y : Cover) (j : Fin 2) (r : ℝ) :
    torusProj (y + r • Pi.single j (1 : ℝ)) =
      torusProj y + Pi.single j (r : AddCircle (2 * Real.pi)) := by
  ext i
  by_cases hij : i = j
  · subst i
    simp [torusProj]
  · simp [torusProj, hij]

omit [FiniteDimensional ℝ E] in
/-- Internal (#100; C5 interface). A differentiable lift has the prescribed
coordinate-line derivative. -/
private theorem ordinaryTorusDerivative_internal {u : Torus2 → E} (y : Cover) (j : Fin 2)
    (h : DifferentiableAt ℝ (u ∘ torusProj) y) :
    HasDerivAt (fun r : ℝ => u (torusProj y + Pi.single j (r : AddCircle (2 * Real.pi))))
      (torusPartial j u (torusProj y)) 0 := by
  let v : Cover := Pi.single j (1 : ℝ)
  have hL : HasDerivAt (fun r : ℝ => y + r • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hd : HasFDerivAt (u ∘ torusProj)
      (fderiv ℝ (u ∘ torusProj) y) (y + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using h.hasFDerivAt
  have hP := hd.comp_hasDerivAt 0 hL
  rw [← torusPartial_torusProj h j] at hP
  simpa only [Function.comp_def, v, ordinaryTorusTranslate_internal] using hP

omit [FiniteDimensional ℝ E] in
/-- Internal (#100; C5 interface). If the entire slice is smooth, countable
coordinate differences recover its partial derivative. -/
private theorem ordinarySliceDerivativeRead_internal {o f : Torus2 → E}
    (he : o = f) (hs : ContDiff ℝ 1 (f ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    ordinaryDerivativeRead_internal
      (fun r => o (x + Pi.single j (r : AddCircle (2 * Real.pi)))) = torusPartial j f x := by
  subst o
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  exact ordinaryDerivativeRead_eq_internal
    (ordinaryTorusDerivative_internal y j (hs.differentiable (by simp) y)) (EventuallyEq.rfl)

/-- Internal (#100; C5 interface). Agreement for a spatial derivative follows
from smoothness of all lifts in the slab. -/
private theorem OrdinaryFieldRead_internal.Agrees.partial {u : OrdinaryFieldRead_internal X E}
    {p : X} {T : ℝ} {U : ℝ → Torus2 → E} (h : u.Agrees p T U) (j : Fin 2) :
    (u.partial j).Agrees p T (fun t => torusPartial j (U t)) := by
  have h₁ : LiftSmooth T (fun t => torusPartial j (U t)) :=
    contDiffOn_torusPartial_Ioc (f := U) (m := (⊤ : ℕ∞)) (h.1.of_le (by simp)) j
  refine ⟨h₁, fun t ht => funext fun x => ?_⟩
  have hs : ContDiff ℝ 1 (U t ∘ torusProj) := contDiff_torusLift_slice
    (f := U) (h.1.of_le (by simp)) ht
  exact ordinarySliceDerivativeRead_internal (h.2 ht) hs j x

/-- Internal (#100; C5 interface). Read the time equation at rational
terminal times and rational lifts of spatial points. -/
private def ordinaryClassicalTests_internal (cap : X → ℝ≥0)
    (u r : OrdinaryFieldRead_internal X E) : Set X :=
  {p | ∀ (t : ℚ) (x : Fin 2 → ℚ), (t : ℝ) ∉ Ioo 0 (cap p : ℝ) ∨
    let y := torusProj (fun i => (x i : ℝ))
    ordinaryDerivativeRead_internal (fun s => u.value p ((t : ℝ) + s) y) = r.value p t y}

/-- Internal (#100; C5 interface). The rational classical equations
define a measurable subset of the tested input space. -/
private theorem ordinaryClassicalTests_measurable_internal (cap : X → ℝ≥0)
    (hc : Measurable[mX] cap) (u r : OrdinaryFieldRead_internal X E) :
    MeasurableSet[mX] (ordinaryClassicalTests_internal cap u r) := by
  borelize E
  simp only [ordinaryClassicalTests_internal, ofPred_forall]
  refine MeasurableSet.iInter fun t => MeasurableSet.iInter fun x => ?_
  let y := torusProj (fun i => (x i : ℝ))
  have h₁ : Measurable fun p => ordinaryDerivativeRead_internal
      (fun s => u.value p ((t : ℝ) + s) y) :=
    ordinaryDerivativeRead_measurable_internal (fun s => u.measured ((t : ℝ) + s) y)
  have h₂ : MeasurableSet[mX] {p | (t : ℝ) ∈ Ioo 0 (cap p : ℝ)} :=
    (MeasurableSet.const _).inter (measurableSet_lt measurable_const hc.coe_nnreal_real)
  exact h₂.compl.union (measurableSet_eq_fun h₁ (r.measured t y))

omit [FiniteDimensional ℝ E] in
/-- Internal (#100; C5 interface). On smooth observed fields the rational
time equation is equivalent to the full classical equation. -/
private theorem ordinaryClassicalTests_iff_internal {cap : X → ℝ≥0}
    {u r : OrdinaryFieldRead_internal X E} {p : X} {U R : ℝ → Torus2 → E}
    (hu : u.Agrees p (cap p) U) (hr : r.Agrees p (cap p) R) :
    p ∈ ordinaryClassicalTests_internal cap u r ↔
      IsClassicalSolOn (fun t _ x => R t x) (Ioc 0 (cap p : ℝ)) U := by
  let T := (cap p : ℝ)
  let O : Set Terminal := Ioo 0 T ×ˢ univ
  let f (z : Terminal) := U z.1 (torusProj z.2)
  let D (z : Terminal) := fderiv ℝ f z ((1 : ℝ), 0)
  let V (z : Terminal) := R z.1 (torusProj z.2)
  let C (z : ℚ × (Fin 2 → ℚ)) : Terminal := (z.1, fun i => z.2 i)
  have hC : DenseRange C :=
    Rat.denseRange_cast.prodMap (DenseRange.piMap fun _ : Fin 2 => Rat.denseRange_cast)
  have ho : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hsub : O ⊆ Ioc 0 T ×ˢ univ := prod_mono_left Ioo_subset_Ioc_self
  have hf : ContDiffOn ℝ ∞ f O := hu.1.mono hsub
  have hD : ContinuousOn D O :=
    (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : Cover))).continuous.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen ho (by simp))
  have hV : ContinuousOn V O := hr.1.continuousOn.mono hsub
  have hd (z : Terminal) (hz : z ∈ O) :
      HasDerivAt (fun s => U s (torusProj z.2)) (D z) z.1 := by
    have hl : HasDerivAt (fun s : ℝ => (s, z.2)) (1, 0) z.1 :=
      (hasDerivAt_id z.1).prodMk (hasDerivAt_const _ _)
    have hF := ((hf.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    exact hF.comp_hasDerivAt z.1 hl
  have hRead (z : Terminal) (hz : z ∈ O) :
      ordinaryDerivativeRead_internal (fun s => u.value p (z.1 + s) (torusProj z.2)) = D z := by
    have hd' : HasDerivAt (fun s => U s (torusProj z.2)) (D z) (z.1 + 0) := by
      simpa only [add_zero] using hd z hz
    apply ordinaryDerivativeRead_eq_internal (hd'.comp_const_add z.1 0)
    have hn : ∀ᶠ s : ℝ in 𝓝 0, z.1 + s ∈ Ioo 0 T := by
      have h := (continuous_const.add continuous_id : Continuous (fun s : ℝ => z.1 + s))
      have hh : Tendsto (fun s : ℝ => z.1 + s) (𝓝 0) (𝓝 z.1) := by
        have he : Tendsto (fun s : ℝ => z.1 + s) (𝓝 0) (𝓝 (z.1 + 0)) := h.continuousAt
        simpa only [add_zero] using he
      exact hh.eventually (Ioo_mem_nhds hz.1.1 hz.1.2)
    exact hn.mono fun s hs => congrFun (hu.2 (Ioo_subset_Ioc_self hs)) _
  constructor
  · intro h
    refine ⟨hu.1, fun t ht x => ?_⟩
    obtain ⟨y, rfl⟩ := torusProj_surjective x
    rw [interior_Ioc] at ht
    let z : Terminal := (t, y)
    have hz : z ∈ O := ⟨ht, mem_univ _⟩
    let L := range C
    have : (𝓝[L] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hC z)
    have hn : O ∈ 𝓝[L] z := mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz)
    have hEq : D =ᶠ[𝓝[L] z] V := by
      filter_upwards [self_mem_nhdsWithin (s := L), hn] with z' hz'L hz'O
      obtain ⟨⟨t', x'⟩, rfl⟩ := hz'L
      have he := (h t' x').resolve_left (fun h => h hz'O.1)
      change ordinaryDerivativeRead_internal
        (fun s => u.value p ((C (t', x')).1 + s) (torusProj (C (t', x')).2)) =
          r.value p (C (t', x')).1 (torusProj (C (t', x')).2) at he
      rw [hRead (C (t', x')) hz'O, hr.2 (Ioo_subset_Ioc_self hz'O.1)] at he
      exact he
    have hDT := (hD z hz).tendsto.mono_left (nhdsWithin_le_of_mem hn)
    have hVT := (hV z hz).tendsto.mono_left (nhdsWithin_le_of_mem hn)
    have he := tendsto_nhds_unique (hDT.congr' hEq) hVT
    exact (hd z hz).congr_deriv he
  · intro h t y
    by_cases ht : (t : ℝ) ∈ Ioo 0 T
    swap
    · exact Or.inl ht
    apply Or.inr
    let z := C (t, y)
    have hz : z ∈ O := ⟨ht, mem_univ _⟩
    have he := (h.2 t (by rwa [interior_Ioc]) (torusProj z.2)).unique (hd z hz)
    change ordinaryDerivativeRead_internal (fun s => u.value p (z.1 + s) (torusProj z.2)) =
      r.value p z.1 (torusProj z.2)
    rw [hRead z hz, hr.2 (Ioo_subset_Ioc_self ht)]
    exact he.symm

end FieldObservations

section Generators

variable {n : ℕ} {𝔤 : Type uConn} {V : Type uHiggs}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Obs" => OrdinaryFieldRead_internal X

/-- Internal (#100; C5 interface). The component projection of a connection field. -/
private noncomputable def ordinaryComponent_internal (B : Obs Conn) (j : Fin 2) : Obs 𝔤 :=
  B.map (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j)
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; C5 interface). The component observation reads the true component. -/
private theorem ordinaryComponent_agrees_internal {B : Obs Conn} {p : X} {T : ℝ}
    {b : ℝ → Torus2 → Conn} (hb : B.Agrees p T b) (j : Fin 2) :
    (ordinaryComponent_internal B j).Agrees p T (fun t x => b t x j) :=
  hb.map

/-- Internal (#100; C5 interface). Observe covariant derivatives through a
spatial derivative and the pointwise action. -/
private noncomputable def ordinaryCovDRead_internal (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : Obs Conn) (j : Fin 2) (U : Obs E) : Obs E :=
  (U.partial j).map₂
    ((ordinaryComponent_internal B j).map₂ U (fun p => act p.1 p.2)
      ((act.toContinuousBilinearMap.contDiff.comp contDiff_fst).clm_apply contDiff_snd))
    (fun p => p.1 + p.2) (contDiff_fst.add contDiff_snd)

/-- Internal (#100; C5 interface). Covariant derivative observations agree
with the actual covariant derivative. -/
private theorem ordinaryCovDRead_agrees_internal (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B : Obs Conn}
    {U : Obs E} {p : X} {T : ℝ} {b : ℝ → Torus2 → Conn} {u : ℝ → Torus2 → E}
    (hb : B.Agrees p T b) (hu : U.Agrees p T u) (j : Fin 2) :
    (ordinaryCovDRead_internal act B j U).Agrees p T (fun t => covD act (b t) j (u t)) :=
  (hu.partial j).map₂ ((ordinaryComponent_agrees_internal hb j).map₂ hu)

/-- Internal (#100; C5 interface). The two iterated covariant derivatives
give a measurable observation of the covariant Laplacian. -/
private noncomputable def ordinaryCovLapRead_internal (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : Obs Conn) (U : Obs E) : Obs E :=
  OrdinaryFieldRead_internal.sum fun j : Fin 2 =>
    ordinaryCovDRead_internal act B j (ordinaryCovDRead_internal act B j U)

/-- Internal (#100; C5 interface). The Laplacian read agrees with the actual operator. -/
private theorem ordinaryCovLapRead_agrees_internal (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B : Obs Conn}
    {U : Obs E} {p : X} {T : ℝ} {b : ℝ → Torus2 → Conn} {u : ℝ → Torus2 → E}
    (hb : B.Agrees p T b) (hu : U.Agrees p T u) :
    (ordinaryCovLapRead_internal act B U).Agrees p T (fun t => covLap act (b t) (u t)) :=
  OrdinaryFieldRead_internal.Agrees.sum fun j =>
    ordinaryCovDRead_agrees_internal act hb (ordinaryCovDRead_agrees_internal act hb hu j) j

/-- Internal (#100; C5 interface). Observe curvature through the two
component derivatives and the Lie bracket. -/
private noncomputable def ordinaryCurvatureRead_internal (S : YMHSetting n 𝔤 V)
    (B : Obs Conn) (j k : Fin 2) : Obs 𝔤 :=
  let b := ordinaryComponent_internal B
  (((b k).partial j).map₂ ((b j).partial k) (fun p => p.1 - p.2)
    (contDiff_fst.sub contDiff_snd)).map₂
    ((b j).map₂ (b k) (fun p => S.bracket p.1 p.2)
      ((S.bracket.toContinuousBilinearMap.contDiff.comp contDiff_fst).clm_apply contDiff_snd))
    (fun p => p.1 + p.2) (contDiff_fst.add contDiff_snd)

/-- Internal (#100; C5 interface). The curvature observation agrees on
every smooth background. -/
private theorem ordinaryCurvatureRead_agrees_internal (S : YMHSetting n 𝔤 V) {B : Obs Conn}
    {p : X} {T : ℝ} {b : ℝ → Torus2 → Conn} (hb : B.Agrees p T b) (j k : Fin 2) :
    (ordinaryCurvatureRead_internal S B j k).Agrees p T (fun t x => curvature S (b t) x j k) :=
  (((ordinaryComponent_agrees_internal hb k).partial j).map₂
    ((ordinaryComponent_agrees_internal hb j).partial k)
    (f := fun p => p.1 - p.2) (hf := contDiff_fst.sub contDiff_snd)).map₂
    ((ordinaryComponent_agrees_internal hb j).map₂ (ordinaryComponent_agrees_internal hb k)
      (f := fun p => S.bracket p.1 p.2)
      (hf := (S.bracket.toContinuousBilinearMap.contDiff.comp contDiff_fst).clm_apply
        contDiff_snd)) (f := fun p => p.1 + p.2) (hf := contDiff_fst.add contDiff_snd)

/-- Internal (#100; C5 interface). The constant linear identification for observed one-forms. -/
private noncomputable def ordinaryFormRead_internal (u : Fin 2 → Obs 𝔤) : Obs Conn :=
  (OrdinaryFieldRead_internal.tuple u).map
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.contDiff

/-- Internal (#100; C5 interface). One-form observations recover all components. -/
private theorem ordinaryFormRead_agrees_internal {u : Fin 2 → Obs 𝔤} {p : X} {T : ℝ}
    {U : Fin 2 → ℝ → Torus2 → 𝔤} (hu : ∀ j, (u j).Agrees p T (U j)) :
    (ordinaryFormRead_internal u).Agrees p T (fun t x => WithLp.toLp 2 (fun j => U j t x)) :=
  (OrdinaryFieldRead_internal.Agrees.tuple hu).map

/-- Internal (#100; C5 interface). The connection generator is the observed
component Laplacian plus the curvature action. -/
private noncomputable def ordinaryCurvedLapRead_internal (S : YMHSetting n 𝔤 V)
    (B U : Obs Conn) : Obs Conn :=
  let u := ordinaryComponent_internal U
  let L := ordinaryFormRead_internal fun j => ordinaryCovLapRead_internal S.bracket B (u j)
  let R := ordinaryFormRead_internal fun j => OrdinaryFieldRead_internal.sum fun k : Fin 2 =>
    (ordinaryCurvatureRead_internal S B j k).map₂ (u k) (fun p => S.bracket p.1 p.2)
      ((S.bracket.toContinuousBilinearMap.contDiff.comp contDiff_fst).clm_apply contDiff_snd)
  L.map₂ R (fun p => p.1 + (2 : ℝ) • p.2) (contDiff_fst.add (contDiff_snd.const_smul _))

/-- Internal (#100; C5 interface). The observed connection generator
agrees with the actual curvature Laplacian. -/
private theorem ordinaryCurvedLapRead_agrees_internal (S : YMHSetting n 𝔤 V) {B U : Obs Conn}
    {p : X} {T : ℝ} {b u : ℝ → Torus2 → Conn}
    (hb : B.Agrees p T b) (hu : U.Agrees p T u) :
    (ordinaryCurvedLapRead_internal S B U).Agrees p T
      (fun t => covLapCurv S S.bracket (b t) (u t)) :=
  (ordinaryFormRead_agrees_internal fun j =>
    ordinaryCovLapRead_agrees_internal S.bracket hb (ordinaryComponent_agrees_internal hu j)).map₂
    (ordinaryFormRead_agrees_internal fun j => OrdinaryFieldRead_internal.Agrees.sum fun k =>
      (ordinaryCurvatureRead_agrees_internal S hb j k).map₂ (ordinaryComponent_agrees_internal hu k)
        (f := fun p => S.bracket p.1 p.2)
        (hf := (S.bracket.toContinuousBilinearMap.contDiff.comp contDiff_fst).clm_apply
          contDiff_snd)) (f := fun p => p.1 + (2 : ℝ) • p.2)
    (hf := contDiff_fst.add (contDiff_snd.const_smul _))

end Generators

section LinearFacts

open CertificateSize (Field)

variable {n : ℕ} {𝔤 : Type uConn} {V : Type uHiggs}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ : ℝ} {χ ρ : ℝ → ℝ}

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- Internal (#100; C5 interface). Smooth bands and a first-order field
identity suffice for the deterministic smoothness and quadratic clauses. -/
private theorem ordinaryLinearFacts_of_components_internal
    {T : ℝ} {w : ℝ → TestDual Noise} {d : Prepared S} (m : ℕ)
    (hT : 0 < T) (hShort : T ≤ 1 / 128) (hχ : χ ∈ dyadicCutoffClass)
    (hρ : ρ ∈ mollifierClass) (hB : LiftSmooth T d.B)
    (hq : IsCovHeatKernelCurv S S.bracket T d.B d.q)
    (hp' : IsCovHeatKernel (oneFormAct S.bracket) T d.B d.p')
    (hp : IsCovHeatKernel (higgsAct S) T d.B d.p)
    (hBandA : ∀ j, LiftSmooth T (cutoffLinearConn d.q χ ρ w m j))
    (hBandH : ∀ j, LiftSmooth T (cutoffLinearHiggs d.p χ ρ w m j))
    (hA : SmoothResponse T d.q (ordinaryLinearLag_internal ρ m false)
      (fun s => noiseConn (w s)))
    (hH : SmoothResponse T d.p (ordinaryLinearLag_internal ρ m false)
      (fun s => noiseHiggs (w s)))
    (hξ : SmoothResponse T d.q (ordinaryLinearLag_internal ρ m true)
      (fun s => noiseConn (w s)))
    (hζ : SmoothResponse T d.p (ordinaryLinearLag_internal ρ m true)
      (fun s => noiseHiggs (w s))) :
    let I : Inputs S χ Unit := ⟨Measure.dirac (), ⊥, fun _ => w, T, d.A₀, d.B, d.q, d.p', d.p, ρ⟩
    let ξ (t : ℝ) (x : Torus2) := pathwiseResponse (fun s => noiseConn (w s))
      (fun s y => ordinaryLinearLag_internal ρ m true (t - s) • d.q s y t x) t
    let ζ (t : ℝ) (x : Torus2) := pathwiseResponse (fun s => noiseHiggs (w s))
      (fun s y => ordinaryLinearLag_internal ρ m true (t - s) • d.p s y t x) t
    IsClassicalSolOn (fun t l x => covLapCurv S S.bracket (d.B t) l x + ξ t x)
      (Ioc 0 T) (fun t x => (I.L () m t x).fst) →
    IsClassicalSolOn (fun t l x => covLap (higgsAct S) (d.B t) l x + ζ t x)
      (Ioc 0 T) (fun t x => (I.L () m t x).snd) →
    ∃ ξ ζ,
      let ε := ((2 : ℝ) ^ m)⁻¹
      let L := I.L () m
      let D := I.D ϰ () m
      IsNoiseApprox ρ ε T d.q (fun s => noiseConn (w s)) ξ ∧
      IsNoiseApprox ρ ε T d.p (fun s => noiseHiggs (w s)) ζ ∧
      LiftSmooth T ξ ∧ LiftSmooth T ζ ∧
      SmoothResponse T d.q (rhoEps ρ ε) (fun s => noiseConn (w s)) ∧
      SmoothResponse T d.p (rhoEps ρ ε) (fun s => noiseHiggs (w s)) ∧
      SmoothResponse T d.q (deriv (rhoEps ρ ε)) (fun s => noiseConn (w s)) ∧
      SmoothResponse T d.p (deriv (rhoEps ρ ε)) (fun s => noiseHiggs (w s)) ∧
      IsClassicalSolOn (fun t l x => covLapCurv S S.bracket (d.B t) l x + ξ t x)
        (Ioc 0 T) (fun t x => (L t x).fst) ∧
      IsClassicalSolOn (fun t l x => covLap (higgsAct S) (d.B t) l x + ζ t x)
        (Ioc 0 T) (fun t x => (L t x).snd) ∧
      (∀ j, LiftSmooth T (D.ansatz.linear j) ∧ LiftSmooth T (D.ansatz.quadraticConn j) ∧
        LiftSmooth T (D.ansatz.quadraticHiggsCurrent j) ∧
        LiftSmooth T (D.ansatz.quadraticMixed j)) ∧
      (∀ t ∈ Icc 0 (ε ^ 2), L t = 0) ∧
      (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Ioc 0 T, ∀ x,
        localRemY D LocalUnknowns.zero j t x = dyadicDuhamel (yKernel d.q d.p) χ ((2 : ℝ) ^ j)
          (remainderPairProduct S d.B (fun _ => L) 0 0) t x) := by
  intro I ξ ζ hCA hCH
  let ε := ((2 : ℝ) ^ m)⁻¹
  let L := I.L () m
  have hL : LiftSmooth T L :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ Conn V).symm.contDiff.comp_contDiffOn
      (hCA.1.prodMk hCH.1)
  have hzero (t : ℝ) (ht : t ≤ ε ^ 2) : L t = 0 := by
    funext x
    change cutoffLinearSum T χ ρ d.q d.p w m t x = 0
    unfold cutoffLinearSum linSum
    exact Finset.sum_eq_zero fun j _ => by
      simp only [cutoffLinearConn, cutoffLinearHiggs,
        cutoffLinearBlock_eq_zero_of_early _ _ hρ m j ht x, map_zero, add_zero]
  have ha : 0 < ε ^ 2 := by dsimp [ε]; positivity
  have hBclosed := continuousOn_torus_slab_of_lift (f := Function.uncurry d.B) (hB.continuousOn.mono
    (fun _ (hz : _ ∈ Icc (ε ^ 2) T ×ˢ (univ : Set (Fin 2 → ℝ))) =>
      ⟨⟨ha.trans_le hz.1.1, hz.1.2⟩, hz.2⟩))
  have hJet : ContinuousOn (fun z : ℝ × Torus2 =>
      (L z.1 z.2, fun j => torusPartial j (L z.1) z.2)) (Icc (ε ^ 2) T ×ˢ univ) := by
    apply continuousOn_torus_slab_of_lift
    have hsub : Icc (ε ^ 2) T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
      fun _ hz => ⟨⟨ha.trans_le hz.1.1, hz.1.2⟩, hz.2⟩
    refine (hL.continuousOn.prodMk (continuousOn_pi.mpr fun j =>
      (contDiffOn_torusPartial_Ioc (f := L) (m := (⊤ : ℕ∞))
        (hL.of_le (by simp)) j).continuousOn)).mono hsub
  refine ⟨ξ, ζ, fun t ht x => ordinaryResponse_limit_of_smooth_internal hξ ht x,
    fun t ht x => ordinaryResponse_limit_of_smooth_internal hζ ht x, hξ.1, hζ.1,
    hA, hH, hξ, hζ, hCA, hCH, ?_, fun t ht => hzero t ht.2, ?_⟩
  · intro j
    have hl : LiftSmooth T ((I.D ϰ () m).ansatz.linear j) := by
      have hLa := (yInl : Conn →L[ℝ] Noise).contDiff.comp_contDiffOn (hBandA j)
      have hLh := (yInr : V →L[ℝ] Noise).contDiff.comp_contDiffOn (hBandH j)
      have hc := hLa.add hLh
      exact hc.congr fun z _ => cutoffLinear_eq_raw I hχ hρ ϰ () m j z.1 (torusProj z.2)
    exact ⟨hl, liftSmooth_ordinaryQuadraticBlocks_internal S m j hχ hρ hB hL hq hp⟩
  · have hId := cutoffEnhancedAnsatz_quadratic_identity S d.B (ϰ := ϰ) d.q d.p' d.p w m
      hT hShort hχ hρ hq hp' hp hBclosed hJet
    have hEq : linSum T (m + 1) (I.D ϰ () m).ansatz.linear = I.L () m := by
      funext s y
      unfold Inputs.L cutoffLinearSum linSum
      exact Finset.sum_congr rfl fun k _ => cutoffLinear_eq_raw I hχ hρ ϰ () m k s y
    intro j hj t ht x
    rw [← hEq]
    exact hId j hj t ht x

/-- Internal (#100; C5 interface). Finite, measurable band data provide
observations of the two projected cutoff sums. -/
private noncomputable def ordinaryBandSumRead_internal {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (m : ℕ) (H : ℕ → Field X Noise E) : OrdinaryFieldRead_internal (X × TestedWienerPath Noise) E :=
  OrdinaryFieldRead_internal.sum (ι := Fin (m + 2)) fun j =>
    ⟨(H j).value, fun t x => (H j).measured.comp
      (measurable_id.prodMk (measurable_const (a := (t, x))))⟩

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
/-- Internal (#100; C5 interface). Below-cap raw bands vanish, so observation
over a fixed finite index type agrees with the physically capped sum. -/
private theorem ordinaryBandSumRead_agrees_internal
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (m : ℕ) (H : ℕ → Field X Noise E) {p : X × TestedWienerPath Noise}
    {T : ℝ} {f : ℕ → ℝ → Torus2 → E}
    (hf : ∀ j, LiftSmooth T (f j) ∧ EqOn ((H j).value p) (f j) (Ioc 0 T))
    (hzero : ∀ j, (2 : ℝ) ^ j < lowDyadicScale T → ∀ t ∈ Ioc 0 T, ∀ x, f j t x = 0) :
    (ordinaryBandSumRead_internal m H).Agrees p T
      (fun t x => ∑ j ∈ cappedScales T (m + 1), f j t x) := by
  have hf' : (ordinaryBandSumRead_internal m H).Agrees p T
      (fun t x => ∑ j : Fin (m + 2), f j t x) :=
    OrdinaryFieldRead_internal.Agrees.sum (fun j => hf j)
  have he : EqOn (fun t x => ∑ j : Fin (m + 2), f j t x)
      (fun t x => ∑ j ∈ cappedScales T (m + 1), f j t x) (Ioc 0 T) := by
    intro t ht
    funext x
    change (∑ j : Fin (m + 2), f (j : ℕ) t x) = ∑ j ∈ cappedScales T (m + 1), f j t x
    rw [Fin.sum_univ_eq_sum_range (fun j => f j t x)]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    exact fun j hj hn => hzero j (lt_of_not_ge fun h => hn (Finset.mem_filter.mpr ⟨hj, h⟩)) t ht x
  exact ⟨hf'.1.congr (fun z hz => (congrFun (he hz.1) _).symm), hf'.2.trans he⟩

end LinearFacts

section FixedCap

open CertificateSize (Field)

variable {n : ℕ} {𝔤 : Type uConn} {V : Type uHiggs}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "State" => RestartState S ϰ a ε δ γ₀
local notation "Input" => State × TestedWienerPath Noise
local notation "Cap" => stateCap S ϰ a ε δ γ₀
local notation "Obs" => OrdinaryFieldRead_internal Input
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#100; C5 interface). Read a forcing from a weighted response
to one projection of the tested noise. -/
private noncomputable def ordinaryForcingRead_internal {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ι : E → Noise) (F : (State × ℝ≥0 × Torus2) × TestedWienerPath E → E)
    (hF : Measurable[_, borel E] F) : Obs E where
  value p t x := F ((p.1, t.toNNReal, x), restartResponseRead ι p.2)
  measured t x := hF.comp ((measurable_fst.prodMk (measurable_const (a := (t.toNNReal, x)))).prodMk
    ((measurable_restartResponseRead _).comp measurable_snd))

/-- Internal (#100; C5 interface). A verified smooth response determines
the jointly measurable forcing at every positive terminal point. -/
private theorem ordinaryForcingRead_agrees_internal {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {W : Ω → ℝ → TestDual Noise} {Z : Ω → ℝ → TestDual E}
    (hZ : IsCylindricalWiener 𝓕 P Z)
    (sample : Ω) (b : State) (ι : E → Noise)
    (hι : restartResponseRead ι (testedWienerPath W sample) = testedWienerPath Z sample)
    (K : State → Kernel E) {ρ f : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (h0 : f 0 = 0)
    (hF : Measurable[_, borel E] (restartWeightedResponse K Cap ρ f))
    (hs : SmoothResponse (Cap b) (K b) f (Z sample)) :
    (ordinaryForcingRead_internal ι (restartWeightedResponse K Cap ρ f) hF).Agrees
      (b, testedWienerPath W sample) (Cap b)
      (fun t x => pathwiseResponse (Z sample) (fun s y => f (t - s) • K b s y t x) t) := by
  refine ⟨hs.1, fun t ht => funext fun x => ?_⟩
  have he := Real.coe_toNNReal t ht.1.le
  have hv := ordinaryResponse_limit_of_smooth_internal hs ht x
  have h := restartWeightedResponse_eq_of_tendsto K Cap hρ h0 (b, t.toNNReal, x)
    (NNReal.coe_pos.mp (he.symm ▸ ht.1))
    (NNReal.coe_le_coe.mp (by simpa only [he] using ht.2)) Z sample
    (hZ.isDistribution_apply sample) (hZ.continuous sample)
    (by simpa only [he] using hv)
  simpa only [ordinaryForcingRead_internal, hι] using h

/-- Internal (#100; C5 interface). The two projections of the frozen
linear sum are the componentwise sums over admissible scales. -/
private theorem ordinaryCutoffSum_components_internal (T : ℝ) (χ ρ : ℝ → ℝ)
    (q : Kernel Conn) (p : Kernel V) (w : ℝ → TestDual Noise) (m : ℕ) (t : ℝ) (x : Torus2) :
    (cutoffLinearSum T χ ρ q p w m t x).fst = ∑ j ∈ cappedScales T (m + 1),
      cutoffLinearConn q χ ρ w m j t x ∧
    (cutoffLinearSum T χ ρ q p w m t x).snd = ∑ j ∈ cappedScales T (m + 1),
      cutoffLinearHiggs p χ ρ w m j t x := by
  simp only [cutoffLinearSum, linSum, Finset.sum_add_distrib, ← map_sum]
  constructor
  · exact add_zero _
  · exact zero_add _

/-- Internal (#100; C5 interface). Noise approximation fields are unique
on the positive slab, by uniqueness of the lower-cutoff limits. -/
private theorem ordinaryNoiseApprox_eq_internal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ρ : ℝ → ℝ} {e T : ℝ} {K : Kernel E} {w : ℝ → TestDual E} {ξ : ℝ → Torus2 → E}
    (h : IsNoiseApprox ρ e T K w ξ) {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    pathwiseResponse w (fun s y => deriv (rhoEps ρ e) (t - s) • K s y t x) t = ξ t x :=
  (ite_eq_left ht.1).trans (h t ht x).limUnder_eq

/-- Internal (#100; C5 interface). The four jet tests, the band agreement
and the countable classical equations give the full facts at the fixed cap. -/
private theorem ordinaryRestart_fixedCapWienerEvent_internal
    {C₀ : ℝ} {χ ρ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (d : State → Prepared S) (Bext : State → ℝ → Torus2 → Conn)
    (hm : MeasurablePreparation S d Bext)
    (hCap : ∀ b : State, (Cap b : ℝ) ∈ Ioc 0 (1 / 128) ∧
      IsCapPreparation S C₀ ϰ (Cap b) b.val.1 (d b) (Bext b)) :
    ∃ J : Set Input, MeasurableSet J ∧ WienerFull.{uLaw, _, _, _} J ∧
      ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
        {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise},
        IsCylindricalWiener 𝓕 P W → ∀ b sample,
        (b, testedWienerPath W sample) ∈ J →
          PathwiseLinearFacts S ϰ (Cap b) χ ρ (d b) (W sample) := by
  classical
  have hp (b : State) := (hCap b).2.1
  have hTm := ordinaryRestart_measurableCap_internal hm hp
  have hK (b : State) :
      IsYMFlowOn S (Ioc 0 (Cap b : ℝ)) (d b).B ∧
      IsCovHeatKernelCurv S S.bracket (Cap b) (d b).B (d b).q ∧
      IsCovHeatKernel (oneFormAct S.bracket) (Cap b) (d b).B (d b).p' ∧
      IsCovHeatKernel (higgsAct S) (Cap b) (d b).B (d b).p := by
    obtain ⟨_, _, _, _, _, _, _, _, hf, _, _, _, _, _, _, hq, hp', hp⟩ := hp b
    exact ⟨hf.1.2.1, hq, hp', hp⟩
  let Q (b : State) := (d b).q
  let P' (b : State) := (d b).p
  have hQ b : IsFundamentalSolOn (fun t => covLapCurv S S.bracket ((d b).B t)) (Cap b) (Q b) :=
    (hK b).2.1
  have hP b : IsFundamentalSolOn (fun t => covLap (higgsAct S) ((d b).B t)) (Cap b) (P' b) :=
    (hK b).2.2.2
  have hqm := hm.2.2.2.2.2.1 Prepared.q (Or.inl rfl)
  have hpm := hm.2.2.2.2.2.2
  have hκ₁ : kappaOf ϰ < 1 := hκ'.trans (by norm_num)
  obtain ⟨JA, hJAm, hJAf, hJA⟩ :=
    ordinaryRestart_jointLinearJetTests_internal.{uLaw} hχ hρ hκ hκ' d Bext hm hCap
  obtain ⟨A, H, JB, hJBm, hJBf, hJB⟩ :=
    exists_joint_ordinaryCutoffBands_internal.{uLaw} S ϰ hκ₁ hχ hρ Cap hTm
      (fun b => ⟨NNReal.coe_pos.mp (hCap b).1.1, (hCap b).1.2⟩) (fun b => b.val.1) d hp hqm hpm
  let e (m : ℕ) : ℝ := ((2 : ℝ) ^ m)⁻¹
  have he (m : ℕ) : 0 < e m := by dsimp [e]; positivity
  have hl (m : ℕ) (j : Bool) : ContDiff ℝ ∞ (ordinaryLinearLag_internal ρ m j) := by
    have hh : ContDiff ℝ ∞ (rhoEps ρ (e m)) := hρ.1.comp (contDiff_const.mul contDiff_id)
    cases j
    · exact hh
    · exact (hh.of_le (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).deriv'
  have h0 (m : ℕ) (j : Bool) : ∀ u ∈ Icc 0 (e m ^ 2), ordinaryLinearLag_internal ρ m j u = 0 := by
    cases j
    · exact fun _ => rhoEps_eq_zero_of_mem_Icc_lag hρ (he m)
    · exact fun _ => deriv_rhoEps_eq_zero_of_mem_Icc hρ (he m)
  let U (m : ℕ) : Obs Conn := ordinaryBandSumRead_internal m (A m)
  let Z (m : ℕ) : Obs V := ordinaryBandSumRead_internal m (H m)
  let B : Obs Conn := ⟨fun p => (d p.1).B, fun t x =>
    (hm.2.1 Prepared.B (Or.inr (Or.inl rfl))).comp
      (measurable_fst.prodMk (measurable_const (a := (t, x))))⟩
  have hAQ (m : ℕ) := measurable_restartWeightedResponse hTm hqm hQ hρ (hl m true)
    (sq_pos_of_pos (he m)) (h0 m true)
  have hHP (m : ℕ) := measurable_restartWeightedResponse hTm hpm hP hρ (hl m true)
    (sq_pos_of_pos (he m)) (h0 m true)
  let F (m : ℕ) : Obs Conn := ordinaryForcingRead_internal (connectionNoiseEmbedding (V := V))
    (restartWeightedResponse Q Cap ρ (ordinaryLinearLag_internal ρ m true)) (hAQ m)
  let G (m : ℕ) : Obs V := ordinaryForcingRead_internal (higgsNoiseEmbedding (𝔤 := 𝔤))
    (restartWeightedResponse P' Cap ρ (ordinaryLinearLag_internal ρ m true)) (hHP m)
  let R (m : ℕ) : Obs Conn := (ordinaryCurvedLapRead_internal S B (U m)).map₂ (F m)
    (fun p => p.1 + p.2) (contDiff_fst.add contDiff_snd)
  let S' (m : ℕ) : Obs V := (ordinaryCovLapRead_internal (higgsAct S) B (Z m)).map₂ (G m)
    (fun p => p.1 + p.2) (contDiff_fst.add contDiff_snd)
  let C : Set Input := ⋂ m : ℕ, ordinaryClassicalTests_internal (Cap ∘ Prod.fst) (U m) (R m) ∩
    ordinaryClassicalTests_internal (Cap ∘ Prod.fst) (Z m) (S' m)
  have hCm : MeasurableSet C := MeasurableSet.iInter fun m =>
    (ordinaryClassicalTests_measurable_internal _ (hTm.comp measurable_fst) _ _).inter
      (ordinaryClassicalTests_measurable_internal _ (hTm.comp measurable_fst) _ _)
  have hSmooth {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
      (hW : IsCylindricalWiener 𝓕 P W) (b : State) (sample : Ω)
      (h : (b, testedWienerPath W sample) ∈ JA) (m : ℕ) (j : Bool) :
      SmoothResponse (Cap b) (Q b) (ordinaryLinearLag_internal ρ m j)
        (fun s => noiseConn (W sample s)) ∧
      SmoothResponse (Cap b) (P' b) (ordinaryLinearLag_internal ρ m j)
        (fun s => noiseHiggs (W sample s)) := by
    have hw : RegularNoisePath (W sample) := ⟨hW.isDistribution_apply sample, hW.continuous sample⟩
    have hh := (hJA b (W sample) hw h) m j
    exact ⟨hh.1.smoothResponse hW.noiseConn sample (hQ b) (hl m j)
      (sq_pos_of_pos (he m)) (h0 m j), hh.2.smoothResponse hW.noiseHiggs sample (hP b)
      (hl m j) (sq_pos_of_pos (he m)) (h0 m j)⟩
  have hMatch {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
      (hW : IsCylindricalWiener 𝓕 P W) (b : State) (sample : Ω)
      (h : (b, testedWienerPath W sample) ∈ JA ∩ JB) (m : ℕ) :
      let z := (b, testedWienerPath W sample)
      let T := (Cap b : ℝ)
      let L := cutoffLinearSum T χ ρ (Q b) (P' b) (W sample) m
      let ξ := fun t x => pathwiseResponse (fun s => noiseConn (W sample s))
        (fun s y => ordinaryLinearLag_internal ρ m true (t - s) • Q b s y t x) t
      let ζ := fun t x => pathwiseResponse (fun s => noiseHiggs (W sample s))
        (fun s y => ordinaryLinearLag_internal ρ m true (t - s) • P' b s y t x) t
      (z ∈ ordinaryClassicalTests_internal (Cap ∘ Prod.fst) (U m) (R m) ↔
        IsClassicalSolOn (fun t l x => covLapCurv S S.bracket ((d b).B t) l x + ξ t x)
          (Ioc 0 T) (fun t x => (L t x).fst)) ∧
      (z ∈ ordinaryClassicalTests_internal (Cap ∘ Prod.fst) (Z m) (S' m) ↔
        IsClassicalSolOn (fun t l x => covLap (higgsAct S) ((d b).B t) l x + ζ t x)
          (Ioc 0 T) (fun t x => (L t x).snd)) := by
    intro z T L ξ ζ
    have hB : B.Agrees z T (d b).B := ⟨(hK b).1.1, fun _ _ => rfl⟩
    have hBands (j : ℕ) := hJB hW b sample h.2 m j
    have hAu := ordinaryBandSumRead_agrees_internal m (A m)
      (fun j => ⟨(hBands j).2.2.1, (hBands j).1⟩)
      (fun j hj t ht x => cutoffLinearBlock_eq_zero_below_scale _ _ hχ
        (hCap b).1.1 (hCap b).1.2 m j hj ht.2 x)
    have hHu := ordinaryBandSumRead_agrees_internal m (H m)
      (fun j => ⟨(hBands j).2.2.2, (hBands j).2.1⟩)
      (fun j hj t ht x => cutoffLinearBlock_eq_zero_below_scale _ _ hχ
        (hCap b).1.1 (hCap b).1.2 m j hj ht.2 x)
    have hpA (t : ℝ) (x : Torus2) :=
      (ordinaryCutoffSum_components_internal T χ ρ (Q b) (P' b) (W sample) m t x).1
    have hpH (t : ℝ) (x : Torus2) :=
      (ordinaryCutoffSum_components_internal T χ ρ (Q b) (P' b) (W sample) m t x).2
    have hU : (U m).Agrees z T (fun t x => (L t x).fst) :=
      ⟨hAu.1.congr (fun v _ => hpA v.1 (torusProj v.2)),
        fun t ht => (hAu.2 ht).trans (funext (hpA t)).symm⟩
    have hZ : (Z m).Agrees z T (fun t x => (L t x).snd) :=
      ⟨hHu.1.congr (fun v _ => hpH v.1 (torusProj v.2)),
        fun t ht => (hHu.2 ht).trans (funext (hpH t)).symm⟩
    have hAeq :
        restartResponseRead (connectionNoiseEmbedding (V := V)) (testedWienerPath W sample) =
          testedWienerPath (fun s t => noiseConn (W s t)) sample := by
      funext i
      change inner ℝ (W sample i.1 i.2.1) (WithLp.toLp 2 (i.2.2, (0 : V))) =
        inner ℝ (W sample i.1 i.2.1).fst i.2.2
      simp only [WithLp.prod_inner_apply, inner_zero_right, add_zero, WithLp.fst]
    have hHeq :
        restartResponseRead (higgsNoiseEmbedding (𝔤 := 𝔤)) (testedWienerPath W sample) =
          testedWienerPath (fun s t => noiseHiggs (W s t)) sample := by
      funext i
      change inner ℝ (W sample i.1 i.2.1) (WithLp.toLp 2 ((0 : Conn), i.2.2)) =
        inner ℝ (W sample i.1 i.2.1).snd i.2.2
      simp only [WithLp.prod_inner_apply, inner_zero_right, zero_add, WithLp.snd]
    have hlag := h0 m true 0 ⟨le_rfl, sq_nonneg _⟩
    have hF : (F m).Agrees z T ξ :=
      ordinaryForcingRead_agrees_internal hW.noiseConn sample b _ hAeq Q hρ hlag (hAQ m)
        (hSmooth hW b sample h.1 m true).1
    have hG : (G m).Agrees z T ζ :=
      ordinaryForcingRead_agrees_internal hW.noiseHiggs sample b _ hHeq P' hρ hlag (hHP m)
        (hSmooth hW b sample h.1 m true).2
    have hR : (R m).Agrees z T
        (fun t x => covLapCurv S S.bracket ((d b).B t) (fun y => (L t y).fst) x + ξ t x) :=
      (ordinaryCurvedLapRead_agrees_internal S hB hU).map₂ hF
    have hS : (S' m).Agrees z T
        (fun t x => covLap (higgsAct S) ((d b).B t) (fun y => (L t y).snd) x + ζ t x) :=
      (ordinaryCovLapRead_agrees_internal (higgsAct S) hB hZ).map₂ hG
    exact ⟨ordinaryClassicalTests_iff_internal (cap := Cap ∘ Prod.fst) hU hR,
      ordinaryClassicalTests_iff_internal (cap := Cap ∘ Prod.fst) hZ hS⟩
  let J := (JA ∩ JB) ∩ C
  refine ⟨J, (hJAm.inter hJBm).inter hCm, ?_, ?_⟩
  · intro Ω mΩ P hP 𝓕 W hW b
    have hPos : 0 < Cap b := NNReal.coe_pos.mp (hCap b).1.1
    obtain ⟨hPrep, hExt, hFlow, hLoss⟩ := (hCap b).2
    have hAll := pathwiseLinearFacts_allHorizons_internal_thm S P 𝓕 W hW hκ hκ' hχ hρ
      (Cap b) b.val.1 (d b) (Bext b) hPos (hCap b).1.2 hPrep hExt hFlow hLoss
    filter_upwards [hJAf P 𝓕 W hW b, hJBf P 𝓕 W hW b, hAll] with sample ha hb hl
    refine ⟨⟨ha, hb⟩, mem_iInter.mpr fun m => ?_⟩
    obtain ⟨ξ, ζ, hξ, hζ, _, _, _, _, _, _, hA, hH, _⟩ := hl (Cap b) hPos le_rfl m
    have hm' := hMatch hW b sample ⟨ha, hb⟩ m
    refine ⟨hm'.1.mpr ⟨hA.1, fun t ht x => ?_⟩, hm'.2.mpr ⟨hH.1, fun t ht x => ?_⟩⟩
    · exact (hA.2 t ht x).congr_deriv (congrArg (_ + ·)
        (ordinaryNoiseApprox_eq_internal hξ (interior_subset ht) x).symm)
    · exact (hH.2 t ht x).congr_deriv (congrArg (_ + ·)
        (ordinaryNoiseApprox_eq_internal hζ (interior_subset ht) x).symm)
  · intro Ω mΩ P 𝓕 W hW b sample h m
    have hBands (j : ℕ) := hJB hW b sample h.1.2 m j
    have hRaw := hSmooth hW b sample h.1.1 m
    have hTest := mem_iInter.mp h.2 m
    have hEq := hMatch hW b sample h.1 m
    obtain ⟨hFlow, hq, hp', hp⟩ := hK b
    exact ordinaryLinearFacts_of_components_internal (ϰ := ϰ) m (hCap b).1.1 (hCap b).1.2
      hχ hρ hFlow.1 hq hp' hp (fun j => (hBands j).2.2.1) (fun j => (hBands j).2.2.2)
      (hRaw false).1 (hRaw false).2 (hRaw true).1 (hRaw true).2
      (hEq.1.mp hTest.1) (hEq.2.mp hTest.2)

end FixedCap

/-- Internal (#100; C5 interface). A single measurable event supplies
the fixed-cap linear facts for every accepted regular tested path. -/
theorem fixedCapLinearFactsGuard_remaining_internal_thm
    {n : ℕ} {𝔤 : Type uConn} {V : Type uHiggs}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : YMHSetting n 𝔤 V) :
    fixedCapLinearFactsGuard_remaining_internal.{uLaw, uConn, uHiggs} S := by
  intro C₀ ϰ a ε δ γ₀ χ ρ hχ hρ hκ hκ' d Bext hm hCap
  classical
  by_cases hLaw : ∃ (Ω : Type uLaw) (mΩ : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := mΩ
    ∃ (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)),
        IsCylindricalWiener 𝓕 P W
  swap
  · refine ⟨∅, MeasurableSet.empty, ?_, fun _ _ _ h => False.elim h⟩
    intro Ω mΩ P hP 𝓕 W hW _b
    exact (hLaw ⟨Ω, mΩ, P, hP, 𝓕, W, hW⟩).elim
  obtain ⟨Ω₀, mΩ₀, P₀, hP₀, 𝓕₀, W₀, hW₀⟩ := hLaw
  obtain ⟨J, hJm, hJf, hJ⟩ :=
    ordinaryRestart_fixedCapWienerEvent_internal.{uLaw, uConn, uHiggs} hχ hρ hκ hκ'
      d Bext hm hCap
  obtain ⟨R, hR, hRAll, hRaw⟩ :=
    exists_ordinaryRegularityEvent_internal.{_, uLaw, uLaw} (Y := NoiseSpace 𝔤 V)
  refine ⟨J ∩ Prod.snd ⁻¹' R, hJm.inter (hR.preimage measurable_snd), ?_, ?_⟩
  · intro Ω mΩ P hP 𝓕 W hW b
    filter_upwards [hJf P 𝓕 W hW b] with sample hs
    exact ⟨hs, hRAll hW sample⟩
  · intro b w hw hj
    let U : ULift.{uLaw} Unit → ℝ → TestDual (NoiseSpace 𝔤 V) := fun _ => w
    obtain ⟨h0, hD⟩ := hRaw U (ULift.up ()) hw.1 hw.2 hj.2
    let : MeasurableSpace Ω₀ := mΩ₀
    let : IsProbabilityMeasure P₀ := hP₀
    obtain ⟨F, W, hW, hEq⟩ := exists_ordinaryWienerWithPath_internal hW₀ w hD h0 hw.2
    have hs : testedWienerPath W (Sum.inr ()) = testedWienerPath (fun _ : Unit => w) () := by
      funext i
      simp only [testedWienerPath, hEq]
    rw [← hEq]
    exact hJ hW b (Sum.inr ()) (hs.symm ▸ hj.1)

/-- Internal (#100; C5 interface). The concrete ordinary restart has a
causal measurable path and selects the least admissible endpoint index. -/
theorem ordinaryCloseAndSelect_internal_thm
    {n : ℕ} {𝔤 : Type uConn} {V : Type uHiggs}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : YMHSetting n 𝔤 V) : ordinaryCloseAndSelect_internal.{uLaw, uConn, uHiggs} S :=
  ordinaryCloseAndSelect_of_fixedCapGuard_internal S
    (fixedCapLinearFactsGuard_remaining_internal_thm S)
end YangMillsGlobal
