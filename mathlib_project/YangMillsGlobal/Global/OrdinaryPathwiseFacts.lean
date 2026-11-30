/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryClosedStep

import Mathlib.Tactic.Positivity
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.Stochastic.CutoffEnhancementClassical
import YangMillsGlobal.Stochastic.CutoffPathwiseRegularity
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.CylindricalKernelTerminalRegulator

/-! # Pathwise cutoff facts on all ordinary step horizons -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

open Proofs Proofs.CutoffEnhancement

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#100; C4 support). Within derivatives agree locally above both lower endpoints. -/
private theorem cutoffJet_lowerEdge_internal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T r : ℝ} (hr : 0 < r) {z : ℝ × (Fin 2 → ℝ)} (hz : r < z.1)
    (f : ℝ × (Fin 2 → ℝ) → E) (k : ℕ) :
    iteratedFDerivWithin ℝ k f (Ioc r T ×ˢ univ) z =
      iteratedFDerivWithin ℝ k f (Ioc 0 T ×ˢ univ) z := by
  apply iteratedFDerivWithin_congr_set _ k
  filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds hz)] with v hv
  change r < v.1 at hv
  change (v.1 ∈ Ioc r T ∧ v.2 ∈ univ) = (v.1 ∈ Ioc 0 T ∧ v.2 ∈ univ)
  simp [hv, hr.trans hv]

/-- Internal (#100; C4 support). Restrict smooth responses, including their within derivatives
at the shorter right endpoint, using smoothness at positive lower cutoffs. -/
private theorem smoothResponse_restrict_internal {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W)
    (ω : Ω) {T s : ℝ} (hsT : s ≤ T) {A : ℝ → (Torus2 → E) → Torus2 → E}
    {K : Kernel E} (hK : IsFundamentalSolOn A T K) {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    (h : SmoothResponse T K a (W ω)) : SmoothResponse s K a (W ω) := by
  have hsub : Ioc 0 s ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono_left (Ioc_subset_Ioc_right hsT)
  have hUnique (t : ℝ) : UniqueDiffOn ℝ (Ioc 0 t ×ˢ (univ : Set (Fin 2 → ℝ))) :=
    (uniqueDiffOn_Ioc 0 t).prod uniqueDiffOn_univ
  refine ⟨h.1.mono hsub, fun b hb k => ?_⟩
  have hConv := (h.2 b (Ioc_subset_Ioc_right hsT hb) k).mono
    (prod_mono_left (Icc_subset_Icc_right hsT))
  refine (hConv.congr_right ?_).congr ?_
  · intro z hz
    have hz' : z ∈ Ioc 0 s ×ˢ univ := ⟨⟨hb.1.trans_le hz.1.1, hz.1.2⟩, hz.2⟩
    exact (iteratedFDerivWithin_subset hsub (hUnique s) (hUnique T)
      (h.1.of_le (by simp)) hz').symm
  · filter_upwards [Ioo_mem_nhdsGT hb.1] with r hr z hz
    have hzr : r < z.1 := hr.2.trans_le hz.1.1
    have hSmooth := contDiffOn_weightedNoisePathIntegral_cutoff hW ω hK ha hδ ha₀
      hr.1 (hr.2.trans_le (hb.2.trans hsT))
    have hEq := iteratedFDerivWithin_subset (n := k)
      (prod_mono_left (Ioc_subset_Ioc_right hsT) :
        Ioc r s ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc r T ×ˢ univ)
      ((uniqueDiffOn_Ioc r s).prod uniqueDiffOn_univ)
      ((uniqueDiffOn_Ioc r T).prod uniqueDiffOn_univ) (hSmooth.of_le (by simp))
      (show z ∈ Ioc r s ×ˢ univ from ⟨⟨hzr, hz.1.2⟩, hz.2⟩)
    simpa only [cutoffJet_lowerEdge_internal hr.1 hzr] using hEq.symm

/-- Internal (#100; C4 support). Smoothness transfers to a field agreeing on a shorter slab. -/
private theorem liftSmooth_prefix_internal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s T : ℝ} (hsT : s ≤ T) {f g : ℝ → Torus2 → E}
    (he : EqOn f g (Ioc 0 s)) (hg : LiftSmooth T g) : LiftSmooth s f :=
  (hg.mono (prod_mono_left (Ioc_subset_Ioc_right hsT))).congr
    (fun z hz => congrFun (he hz.1) (torusProj z.2))

/-- Internal (#100; C4 support). Classical linear equations transfer on the shorter slab. -/
private theorem classicalSol_prefix_internal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s T : ℝ} (hsT : s ≤ T) {L : ℝ → (Torus2 → E) → Torus2 → E}
    {f g : ℝ → Torus2 → E} (he : EqOn f g (Ioc 0 s))
    (hg : IsClassicalSolOn L (Ioc 0 T) g) : IsClassicalSolOn L (Ioc 0 s) f := by
  refine ⟨liftSmooth_prefix_internal hsT he hg.1, fun t ht x => ?_⟩
  rw [he (interior_subset ht)]
  apply (hg.2 t (interior_mono (Ioc_subset_Ioc_right hsT) ht) x).congr_of_eventuallyEq
  filter_upwards [mem_interior_iff_mem_nhds.mp ht] with a ha
  exact congrFun (he ha) x

/-- Internal (#100; C4 support). The remainder at zero unknowns uses only quadratic blocks. -/
private theorem localRemY_prefix_internal (S : YMHSetting n 𝔤 V)
    {ϰ s T : ℝ} {χ ρ : ℝ → ℝ} {d : Prepared S} {w : ℝ → TestDual Noise}
    (hs : 0 < s) (hsT : s ≤ T) (hT : T ≤ 1 / 128) (hχ : χ ∈ dyadicCutoffClass)
    (m j : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 s) (x : Torus2) :
    localRemY (dataAt S ϰ s χ ρ d w m) LocalUnknowns.zero j t x =
      localRemY (dataAt S ϰ T χ ρ d w m) LocalUnknowns.zero j t x := by
  have hA := cutoffEnhancedAnsatz_restrict_internal S d.B hs hsT hT
    (ρ := ρ) hχ d.q d.p w m j
  simp only [localRemY, dataAt, makeEnhancedData]
  rw [congrFun (hA.2.1 ht) x, congrFun (hA.2.2.1 ht) x, congrFun (hA.2.2.2 ht) x]

/-- Internal (#100; C4 support). The quadratic forcing uses only earlier linear slices. -/
private theorem quadraticDuhamel_prefix_internal (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → Conn) (K : Kernel Noise) (χ : ℝ → ℝ) (N : ℝ)
    {Ls LT : ℝ → Torus2 → Noise} {s t : ℝ} (ht : t ≤ s)
    (he : EqOn Ls LT (Ioc 0 s)) (x : Torus2) :
    dyadicDuhamel K χ N (remainderPairProduct S B (fun _ => Ls) 0 0) t x =
      dyadicDuhamel K χ N (remainderPairProduct S B (fun _ => LT) 0 0) t x := by
  apply dyadicDuhamel_congr_Ioo
  intro u hu
  exact congrArg (fun L => remainderPairProduct S B (fun _ _ => L) 0 0 u)
    (he (show u ∈ Ioc 0 s from ⟨hu.1, hu.2.le.trans ht⟩))

/-- Internal (#100; C4 support). Restrict the full cutoff facts on a fixed Wiener sample.
Lag support preserves the capped sum across changes in the dyadic floor. -/
theorem pathwiseLinearFacts_restrict_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω)
    {ϰ T s : ℝ} {χ ρ : ℝ → ℝ} {d : Prepared S}
    (hs : 0 < s) (hsT : s ≤ T) (hT : T ≤ 1 / 128)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (hq : IsCovHeatKernelCurv S S.bracket T d.B d.q)
    (hp : IsCovHeatKernel (higgsAct S) T d.B d.p)
    (hFacts : PathwiseLinearFacts S ϰ T χ ρ d (W ω)) :
    PathwiseLinearFacts S ϰ s χ ρ d (W ω) := by
  simp only [PathwiseLinearFacts, Inputs.LinearFacts, Inputs.L, Inputs.D] at hFacts ⊢
  intro m
  obtain ⟨ξ, ζ, hξ, hζ, hξSmooth, hζSmooth, hqResponse, hpResponse, hqDeriv, hpDeriv,
    hConn, hHiggs, hBlocks, _, hQuad⟩ := hFacts m
  let ε := ((2 : ℝ) ^ m)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have ha : ContDiff ℝ (⊤ : ℕ∞) (rhoEps ρ ε) :=
    hρ.1.comp (contDiff_const.mul contDiff_id)
  have ha' : ContDiff ℝ (⊤ : ℕ∞) (deriv (rhoEps ρ ε)) :=
    (ha.of_le (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).deriv'
  have hlag := sq_pos_of_pos hε
  have hρ₀ (u : ℝ) (hu : u ∈ Icc 0 (ε ^ 2)) := rhoEps_eq_zero_of_mem_Icc_lag hρ hε hu
  have hρ'₀ (u : ℝ) (hu : u ∈ Icc 0 (ε ^ 2)) := deriv_rhoEps_eq_zero_of_mem_Icc hρ hε hu
  have hsub : Ioc (0 : ℝ) s ⊆ Ioc 0 T := Ioc_subset_Ioc_right hsT
  have hL := cutoffLinearSum_restrict_internal S hs hsT hT (ρ := ρ) hχ d.q d.p (W ω) m
  have hL' : EqOn
      (cutoffLinearSum s χ ρ d.q d.p (W ω) m)
      (cutoffLinearSum T χ ρ d.q d.p (W ω) m) (Ioc 0 s) :=
    fun _ ht => hL ⟨ht.1.le, ht.2⟩
  have hA := cutoffEnhancedAnsatz_restrict_internal S d.B hs hsT hT
    (ρ := ρ) hχ d.q d.p (W ω) m
  refine ⟨ξ, ζ, fun t ht => hξ t (hsub ht), fun t ht => hζ t (hsub ht),
    liftSmooth_prefix_internal hsT (fun _ _ => rfl) hξSmooth,
    liftSmooth_prefix_internal hsT (fun _ _ => rfl) hζSmooth,
    smoothResponse_restrict_internal hW.noiseConn ω hsT hq ha hlag hρ₀ hqResponse,
    smoothResponse_restrict_internal hW.noiseHiggs ω hsT hp ha hlag hρ₀ hpResponse,
    smoothResponse_restrict_internal hW.noiseConn ω hsT hq ha' hlag hρ'₀ hqDeriv,
    smoothResponse_restrict_internal hW.noiseHiggs ω hsT hp ha' hlag hρ'₀ hpDeriv,
    classicalSol_prefix_internal hsT (fun _ ht => congrArg (fun L x => (L x).fst) (hL' ht)) hConn,
    classicalSol_prefix_internal hsT (fun _ ht => congrArg (fun L x => (L x).snd) (hL' ht)) hHiggs,
    ?_, ?_, ?_⟩
  · intro j
    exact ⟨liftSmooth_prefix_internal hsT (fun _ _ => rfl) (hBlocks j).1,
      liftSmooth_prefix_internal hsT (hA j).2.1 (hBlocks j).2.1,
      liftSmooth_prefix_internal hsT (hA j).2.2.1 (hBlocks j).2.2.1,
      liftSmooth_prefix_internal hsT (hA j).2.2.2 (hBlocks j).2.2.2⟩
  · intro t ht
    funext x
    unfold cutoffLinearSum linSum
    exact Finset.sum_eq_zero fun j _ => by
      simp only [cutoffLinearConn, cutoffLinearHiggs,
        cutoffLinearBlock_eq_zero_of_early _ _ hρ m j ht.2 x, map_zero, add_zero]
  · intro j hj t ht x
    exact (localRemY_prefix_internal S (ϰ := ϰ) (d := d) (w := W ω) hs hsT hT hχ m j ht x).trans
      ((hQuad j ((lowDyadicScale_le_of_le hs hsT hT).trans hj) t (hsub ht) x).trans
        (quadraticDuhamel_prefix_internal S d.B (yKernel d.q d.p) χ _ ht.2 hL' x).symm)

/-- Internal (#100; C4 support). One almost-sure event supplies all accepted horizons. -/
@[expose] def pathwiseLinearFacts_allHorizons_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise), IsCylindricalWiener 𝓕 P W →
    ∀ {C₀ ϰ : ℝ} {χ ρ : ℝ → ℝ},
      0 < kappaOf ϰ → kappaOf ϰ < 1 / 2 → χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass →
      ∀ (T : ℝ≥0) (z : Split 𝔤 V) (d : Prepared S) (Bext : ℝ → Torus2 → Conn),
        0 < T → (T : ℝ) ≤ 1 / 128 → IsPrepared S ϰ T z d → EqOn Bext d.B (Ioc 0 (T : ℝ)) →
        IsInitialClassFlow S (kappaOf ϰ) (2 * (T : ℝ)) d.A₀ Bext →
        lossFactor S C₀ ϰ T d.B ≤ ENNReal.ofReal ((T : ℝ) ^ (-deltaLossOf ϰ)) →
        ∀ᵐ x ∂P, ∀ s : ℝ≥0, 0 < s → s ≤ T → PathwiseLinearFacts S ϰ s χ ρ d (W x)

/-- Internal (#100; C4 support). Restrict the fixed-cap event on each of its Wiener samples. -/
theorem pathwiseLinearFacts_allHorizons_internal_thm (S : YMHSetting n 𝔤 V) :
    pathwiseLinearFacts_allHorizons_internal S := by
  intro Ω mΩ P hP 𝓕 W hW C₀ ϰ χ ρ hκ hκHalf hχ hρ T z d _Bext
    hT hShort hPrep _hBext _hFlowExt hLoss
  obtain ⟨_, _, _, _, _, _, _, _, hFlow, _, _, _, _, _, _, hq, hp', hp⟩ := hPrep
  let I : Inputs S χ Ω := ⟨P, 𝓕, W, T, d.A₀, d.B, d.q, d.p', d.p, ρ⟩
  have hTreal : (0 : ℝ) < T := NNReal.coe_pos.mpr hT
  have hI : I.Admissible C₀ ϰ (1 / 128) :=
    ⟨hP, hW, ⟨hTreal, hShort⟩, hρ, hFlow, hLoss, hq, hp', hp⟩
  have hκ₁ : kappaOf ϰ < 1 := hκHalf.trans (by norm_num)
  filter_upwards [ae_cutoffLinearEquationsAndQuadraticIdentity I hχ le_rfl hκ hκ₁ hI]
    with ω hFacts s hs hsT
  exact pathwiseLinearFacts_restrict_internal S hW ω (NNReal.coe_pos.mpr hs)
    (NNReal.coe_le_coe.mpr hsT) hShort hχ hρ hq hp hFacts

end YangMillsGlobal

end
