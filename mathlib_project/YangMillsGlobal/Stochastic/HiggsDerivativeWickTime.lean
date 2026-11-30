/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.HiggsDuhamelClosedRows
public import YangMillsGlobal.Stochastic.SharpHiggsDerivativeRows
public import YangMillsGlobal.Stochastic.DerivativeDuhamelWickTime

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Heat.PositiveTimeL1Smoothing
import YangMillsGlobal.Stochastic.CylindricalKernelMeasurability
import YangMillsGlobal.YMFlow.FlatHeat.Fourier
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-! # Fixed-time and interval moments for the differentiated Higgs Wick product -/

public section

open ENNReal Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace YangMillsGlobal

open Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private abbrev SpatialLift := Fin 2 → ℝ
private abbrev KernelLift := ℝ × SpatialLift × ℝ × SpatialLift

private theorem continuous_of_lag_zero {A E : Type*} [TopologicalSpace A]
    [TopologicalSpace E] [Zero E] {lag : A → ℝ} (hlag : Continuous lag)
    {δ : ℝ} (hδ : 0 < δ) {f : A → E}
    (hf : ContinuousOn f (lag ⁻¹' Ioi 0)) (hzero : ∀ a, lag a < δ → f a = 0) :
    Continuous f := by
  have h₁ : IsOpen (lag ⁻¹' Ioi (0 : ℝ)) := isOpen_Ioi.preimage hlag
  have h₂ : IsOpen (lag ⁻¹' Iio δ) := isOpen_Iio.preimage hlag
  have hV : ContinuousOn f (lag ⁻¹' Iio δ) :=
    (continuousOn_const (c := (0 : E))).congr (fun a ha => hzero a ha)
  apply continuousOn_univ.1
  exact (hf.union_of_isOpen hV h₁ h₂).mono fun a _ => by
    by_cases ha : 0 < lag a
    · exact Or.inl ha
    · exact Or.inr ((le_of_not_gt ha).trans_lt hδ)

private theorem chi_eq_zero_of_small_lag {χ : ℝ → ℝ}
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {N d : ℝ} (hN : 0 < N) (hd : d < (N ^ 2)⁻¹ / 32) :
    χ (N ^ 2 * d) = 0 := by
  by_contra h
  have hscaled := mul_lt_mul_of_pos_left hd (pow_pos hN 2)
  rw [← mul_div_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hN.ne')] at hscaled
  have hs := (hSupp h).1
  linarith only [hscaled, hs]


private theorem continuousOn_higgsTerminalGradient_timeSpace
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p)
    (j : Fin 2) :
    ContinuousOn (fun z : (ℝ × Torus2) × (ℝ × Torus2) =>
      higgsTerminalGradientKernel S B p j z.1.1 z.1.2 z.2.1 z.2.2)
      {z | 0 < z.1.1 ∧ z.1.1 < z.2.1 ∧ z.2.1 ≤ T} := by
  let P : ℝ × SpatialLift → ℝ × Torus2 := Prod.map id torusProj
  have hP : IsOpenQuotientMap P := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  let D : Set ((ℝ × Torus2) × (ℝ × Torus2)) :=
    {z | 0 < z.1.1 ∧ z.1.1 < z.2.1 ∧ z.2.1 ≤ T}
  rw [continuousOn_iff_continuous_domRestrict]
  apply ((hP.prodMap hP).restrictPreimage D).continuous_comp_iff.mp
  let R (z : (ℝ × SpatialLift) × (ℝ × SpatialLift)) : KernelLift :=
    (z.1.1, z.1.2, z.2.1, z.2.2)
  have hR : Continuous R := (continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact (contDiffOn_higgsTerminalGradientKernel S hT hB hp j).continuousOn.comp_continuous
    (hR.comp continuous_subtype_val) (fun z => z.property)

private theorem continuous_lagLocalizedDuhamelHiggsTerminalKernel_time
    (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hT : 0 < T)
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p)
    (k : Fin 2) (x : Torus2) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) {M : ℝ} (hM : 0 < M)
    {I : Set ℝ} (hI : I ⊆ Ioi 0) :
    Continuous (fun a : Icc (0 : ℝ) T × (I × Torus2) =>
      lagLocalizedDuhamelHiggsTerminalKernel S B p k χ M a.1 x a.2.1 a.2.2) := by
  let A := Icc (0 : ℝ) T × (I × Torus2)
  let lag (a : A) := (a.1 : ℝ) - a.2.1
  have hLag : Continuous lag := (continuous_subtype_val.comp continuous_fst).sub
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  let R (a : A) : (ℝ × Torus2) × (ℝ × Torus2) :=
    ((a.2.1, a.2.2), (a.1, x))
  have hR : Continuous R :=
    ((continuous_subtype_val.prodMap continuous_id).comp continuous_snd).prodMk
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)
  have hRaw : ContinuousOn (fun a : A => higgsTerminalGradientKernel S B p k a.2.1 a.2.2 a.1 x)
      (lag ⁻¹' Ioi 0) :=
    (continuousOn_higgsTerminalGradient_timeSpace S hT hB hp k).comp hR.continuousOn
      (fun a ha => ⟨hI a.2.1.2, sub_pos.1 ha, a.1.2.2⟩)
  have hCoeff : Continuous (fun a : A => χ (M ^ 2 * lag a)) :=
    hχ.comp (continuous_const.mul hLag)
  refine continuous_of_lag_zero hLag (show 0 < (M ^ 2)⁻¹ / 32 by positivity)
    (hCoeff.continuousOn.smul hRaw) (fun a ha => ?_)
  change χ (M ^ 2 * lag a) • higgsTerminalGradientKernel S B p k a.2.1 a.2.2 a.1 x = 0
  rw [chi_eq_zero_of_small_lag hSupp hM ha, zero_smul]

private theorem continuous_lagLocalizedHiggsTerminalGradient_fixedSource
    (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤} {T r : ℝ}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hT : 0 < T) (hr : 0 < r)
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p)
    (j : Fin 2) (x y : Torus2) {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : Continuous χ) (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) :
    Continuous (fun t : Icc (0 : ℝ) T =>
      lagLocalizedCovariantHeatKernel (higgsTerminalGradientKernel S B p j) ρ χ ε N t x r y) := by
  let A := Icc (0 : ℝ) T
  let lag (t : A) := (t : ℝ) - r
  have hLag : Continuous lag := continuous_subtype_val.sub continuous_const
  let R (t : A) : (ℝ × Torus2) × (ℝ × Torus2) := ((r, y), (t, x))
  have hR : Continuous R := continuous_const.prodMk (continuous_subtype_val.prodMk continuous_const)
  have hRaw : ContinuousOn (fun t : A => higgsTerminalGradientKernel S B p j r y t x)
      (lag ⁻¹' Ioi 0) :=
    (continuousOn_higgsTerminalGradient_timeSpace S hT hB hp j).comp hR.continuousOn
      (fun t ht => ⟨hr, sub_pos.1 ht, t.2.2⟩)
  have hCoeff : Continuous (fun t : A => rhoEps ρ ε (lag t) * χ (N ^ 2 * lag t)) :=
    (hρ.1.continuous.comp (continuous_const.mul hLag)).mul (hχ.comp (continuous_const.mul hLag))
  refine continuous_of_lag_zero hLag (show 0 < (N ^ 2)⁻¹ / 32 by positivity)
    (hCoeff.continuousOn.smul hRaw) (fun t ht => ?_)
  change (rhoEps ρ ε (lag t) * χ (N ^ 2 * lag t)) •
    higgsTerminalGradientKernel S B p j r y t x = 0
  rw [chi_eq_zero_of_small_lag hSupp hN ht, mul_zero, zero_smul]

private theorem continuous_integral_compact {A X E : Type*} [TopologicalSpace A]
    [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure A} [IsFiniteMeasure μ] {f : X × A → E} (hf : Continuous f) :
    Continuous (fun t => ∫ a, f (t, a) ∂μ) := by
  let F : C(A × X, E) := ⟨f ∘ Prod.swap, hf.comp continuous_swap⟩
  have hInt : Integrable F.curry μ :=
    F.curry.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  exact ((∫ a, F.curry a ∂μ).continuous).congr
    (fun t => ContinuousMap.integral_apply hInt t)

private theorem continuous_lagLocalizedKernel_fixed_source_timeSpace
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T r : ℝ} (hr : 0 < r)
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {I : Set ℝ} (hI : I ⊆ Iic T)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : Continuous χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) (y : Torus2) :
    Continuous (fun a : I × Torus2 =>
      lagLocalizedCovariantHeatKernel K ρ χ ε N a.1 a.2 r y) := by
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  let A := I × Torus2
  let lag (a : A) := (a.1 : ℝ) - r
  let D : Set A := lag ⁻¹' Ioi 0
  have hLag : Continuous lag := (continuous_subtype_val.comp continuous_fst).sub continuous_const
  have hRaw : ContinuousOn (fun a : A => K r (torusProj η) a.1 a.2) D := by
    let π : I × SpatialLift → A := Prod.map id torusProj
    have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
    apply continuousOn_iff_continuous_domRestrict.2
    apply (hπ.restrictPreimage D).continuous_comp_iff.1
    let g (a : I × SpatialLift) : KernelLift := (r, η, a.1, a.2)
    have hg : Continuous g := continuous_const.prodMk (continuous_const.prodMk
      (continuous_subtype_val.prodMap continuous_id))
    exact hK.1.continuousOn.comp_continuous (hg.comp continuous_subtype_val)
      (fun a => ⟨hr, sub_pos.1 a.2, hI a.1.1.2⟩)
  have hCoeff : Continuous (fun a : A => rhoEps ρ ε (lag a) * χ (N ^ 2 * lag a)) :=
    (hρ.1.continuous.comp (continuous_const.mul hLag)).mul
      (hχ.comp (continuous_const.mul hLag))
  let f (a : A) := lagLocalizedCovariantHeatKernel K ρ χ ε N a.1 a.2 r (torusProj η)
  have hf : ContinuousOn f D := hCoeff.continuousOn.smul hRaw
  apply continuous_of_lag_zero hLag (show 0 < (N ^ 2)⁻¹ / 32 by positivity) hf
  intro a ha
  change (rhoEps ρ ε (lag a) * χ (N ^ 2 * lag a)) • K r (torusProj η) a.1 a.2 = 0
  rw [chi_eq_zero_of_small_lag hSupp hN ha, mul_zero, zero_smul]

private noncomputable def fixedIntermediateTime (N T : ℝ) : Set ℝ := Icc ((N ^ 2)⁻¹ / 16) T

private theorem duhamel_row_eq_fixed_setIntegral
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V)
    (k : Fin 2) (ρ : ℝ → ℝ) {χ : ℝ → ℝ}
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) (ε : ℝ)
    {M N : ℝ} (hM : 0 < M) (hN : 0 < N) {r t T : ℝ} (hr : 0 ≤ r) (ht : t ≤ T)
    (x y : Torus2) :
    derivativeDuhamelHiggsKernel S B p k ρ χ ε M N r y t x =
      ∫ s in fixedIntermediateTime N T, ∫ z : Torus2,
        (lagLocalizedDuhamelHiggsTerminalKernel S B p k χ M t x s z).comp
          (lagLocalizedCovariantHeatKernel p ρ χ ε N s z r y) := by
  classical
  rw [derivativeDuhamelHiggsKernel_eq_setIntegral S B p k ρ hSupp ε hM hN r y t x,
    ← integral_indicator (measurableSet_duhamelLagWindow M N r t),
    ← integral_indicator (show MeasurableSet (fixedIntermediateTime N T) from measurableSet_Icc)]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : s ∈ duhamelLagWindow M N r t
  · have hInner : (N ^ 2)⁻¹ / 16 ≤ s - r := by
      rw [show (N ^ 2)⁻¹ / 16 = (1 / 16) / N ^ 2 by ring, div_le_iff₀ (pow_pos hN 2), mul_comm]
      exact hs.2.1
    have hMem : s ∈ fixedIntermediateTime N T := ⟨by linarith only [hInner, hr],
      (duhamelLagWindow_subset_Ioc hM hN hs).2.trans ht⟩
    rw [indicator_of_mem hs, indicator_of_mem hMem]
    rfl
  · rw [indicator_of_notMem hs]
    by_cases hMem : s ∈ fixedIntermediateTime N T
    · rw [indicator_of_mem hMem]
      symm
      apply integral_eq_zero_of_ae
      filter_upwards with z
      by_cases hOuter : M ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
      · rw [lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem p hSupp ρ ε N
          s z r y (fun hInner => hs ⟨hOuter, hInner⟩), ContinuousLinearMap.comp_zero]
        rfl
      · have hzero : χ (M ^ 2 * (t - s)) = 0 := by
          by_contra h
          exact hOuter (hSupp h)
        rw [lagLocalizedDuhamelHiggsTerminalKernel, hzero, zero_smul, ContinuousLinearMap.zero_comp]
        rfl
    · rw [indicator_of_notMem hMem]

private theorem continuous_derivativeDuhamelHiggs_row_time
    (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤} {T r : ℝ}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hT : 0 < T) (hr : 0 < r)
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p)
    (k : Fin 2) (x y : Torus2)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : Continuous χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {M N : ℝ} (hM : 0 < M) (hN : 0 < N) :
    Continuous (fun t : Icc (0 : ℝ) T =>
      derivativeDuhamelHiggsKernel S B p k ρ χ ε M N r y t x) := by
  let I := fixedIntermediateTime N T
  let U := Icc (0 : ℝ) T
  let A := I × Torus2
  let ν : Measure I := (volume : Measure ℝ).comap Subtype.val
  have : IsFiniteMeasure ν := ⟨by
    have hI : MeasurableSet I := measurableSet_Icc
    change ((volume : Measure ℝ).comap (Subtype.val : I → ℝ)) univ < ∞
    rw [comap_subtype_coe_apply hI, image_univ, Subtype.range_coe]
    exact isCompact_Icc.measure_lt_top⟩
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_Icc
  let O (a : U × A) := lagLocalizedDuhamelHiggsTerminalKernel S B p k χ M
    a.1 x a.2.1 a.2.2
  let Q (a : A) := lagLocalizedCovariantHeatKernel p ρ χ ε N a.1 a.2 r y
  have hO : Continuous O :=
    continuous_lagLocalizedDuhamelHiggsTerminalKernel_time S hB hT hp k x hχ hSupp hM
      (fun _ hs => (show 0 < (N ^ 2)⁻¹ / 16 by positivity).trans_le hs.1)
  have hSub : I ⊆ Iic T := fun _ hs => hs.2
  have hQ : Continuous Q := continuous_lagLocalizedKernel_fixed_source_timeSpace hr
    (show IsFundamentalSolOn
      (fun u => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B u)) T p from hp)
    hSub hρ hχ hSupp ε hN y
  let G (a : U × A) := (O a).comp (Q a.2)
  have hG : Continuous G := hO.clm_comp (hQ.comp continuous_snd)
  refine (continuous_integral_compact (μ := ν.prod volume) hG).congr ?_
  intro t
  have hGt : Integrable (fun a : A => G (t, a)) (ν.prod volume) :=
    (hG.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_prod _ hGt, duhamel_row_eq_fixed_setIntegral S B p k ρ hSupp ε hM hN hr.le
    t.2.2 x y]
  exact integral_subtype_comap (μ := (volume : Measure ℝ))
    (show MeasurableSet I from measurableSet_Icc)
    (fun s => ∫ z : Torus2, (lagLocalizedDuhamelHiggsTerminalKernel S B p k χ M t x s z).comp
      (lagLocalizedCovariantHeatKernel p ρ χ ε N s z r y))

private theorem exists_heat_le_inv_lag :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ x, torusHeatKernel d x ≤ C / d := by
  obtain ⟨C, hC, hH⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  refine ⟨C, hC, fun hd h₁ x => (hH hd h₁ x).trans ?_⟩
  apply div_le_div_of_nonneg_right _ hd.le
  exact mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)))

private theorem exists_heat_double_le_inv_lag :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ x, torusHeatKernel (2 * d) x ≤ C / d := by
  obtain ⟨C, hC, hH⟩ := exists_heat_le_inv_lag
  refine ⟨C, hC, fun {d} hd h₁ x => ?_⟩
  have hCont : Continuous (torusHeatKernel d) := continuous_torusHeatKernel hd
  rw [two_mul, ← integral_torusHeatKernel_mul_sub hd hd]
  calc
    _ ≤ ∫ y : Torus2, (C / d) * torusHeatKernel d y :=
      integral_mono_of_nonneg
        (ae_of_all _ fun y => mul_nonneg (torusHeatKernel_pos hd y).le
          (torusHeatKernel_pos hd (x - y)).le)
        ((hCont.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _))
        (ae_of_all _ fun y => (mul_comm _ _).le.trans
          (mul_le_mul_of_nonneg_right (hH hd h₁ (x - y)) (torusHeatKernel_pos hd y).le))
    _ = _ := by rw [integral_const_mul, integral_torusHeatKernel hd, mul_one]

private theorem exists_uniform_norm_derivativeDuhamelHiggs
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p)
    (k : Fin 2) {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {M N : ℝ} (hM : 0 < M) (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Ioc (0 : ℝ) t, ∀ (x y : Torus2),
      ‖derivativeDuhamelHiggsKernel S B p k ρ χ ε M N s y t x‖ ≤ C := by
  obtain ⟨A, hA, hPoint⟩ := exists_norm_derivativeDuhamelHiggsKernel_le_fullInterval
    (n := n) (𝔤 := 𝔤) (V := V)
  have hD := hPoint S hI hκ hT hp
  let L := 2 * ‖(((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)).toContinuousBilinearMap‖
  let W := Real.sqrt (weightedCurvature01L2Sq S B 0 T)
  obtain ⟨E, hE, hHeat⟩ := exists_heat_double_le_inv_lag
  let δ := ((M ^ 2)⁻¹ + (N ^ 2)⁻¹) / 16
  let D := A * (1 + L * W) * M * (max M N ^ 2)⁻¹
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hD₀ : 0 ≤ D := by dsimp only [D, L, W]; positivity
  refine ⟨D * (E / δ), mul_nonneg hD₀ (div_nonneg hE.le hδ.le), ?_⟩
  intro t ht s hs x y
  by_cases hb : t - s ∈ Icc δ (16 * ((M ^ 2)⁻¹ + (N ^ 2)⁻¹))
  · have hd : 0 < t - s := hδ.trans_le hb.1
    have hOne : t - s ≤ 1 := (sub_le_self _ hs.1.le).trans (ht.2.trans hT)
    exact (hD k hρ hχ hSupp ε hM hN hs.1 (sub_pos.1 hd) ht.2 y x).trans
      (mul_le_mul_of_nonneg_left ((hHeat hd hOne _).trans
        (div_le_div_of_nonneg_left hE.le hδ hb.1)) hD₀)
  · rw [derivativeDuhamelHiggsKernel_eq_zero_outside_lag S B p k ρ hSupp ε hM hN y x hb,
      norm_zero]
    exact mul_nonneg hD₀ (div_nonneg hE.le hδ.le)

section ClosedTestContinuity

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

private theorem continuous_closedTest_of_kernel_time
    {T : ℝ} (K : Icc (0 : ℝ) T → ℝ → Torus2 → Y →L[ℝ] Y)
    (hK : ∀ r y, 0 < r → Continuous (fun t => K t r y))
    (hZero : ∀ (t : Icc (0 : ℝ) T) r, (t : ℝ) < r → ∀ y, K t r y = 0)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ (t : Icc (0 : ℝ) T) r, r ∈ Ioc (0 : ℝ) t →
      ∀ y, ‖K t r y‖ ≤ C) (u : Y)
    (F : Icc (0 : ℝ) T → cylindricalIntervalClosure Y)
    (hF : ∀ t, (F t : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator (fun z => (K t z.1 z.2).adjoint u)) :
    Continuous F := by
  let X := Icc (0 : ℝ) T
  let Z := ℝ × Torus2
  let μ : Measure Z := volume
  let f (t : X) : Lp Y 2 μ := F t
  let R (t : X) := (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator
    (fun z : Z => (K t z.1 z.2).adjoint u)
  let D : Set Z := Prod.fst ⁻¹' Ioc (0 : ℝ) T
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  have hμ : μ D ≠ ∞ := by
    have he : D = Ioc (0 : ℝ) T ×ˢ (univ : Set Torus2) := by
      ext z
      change z.1 ∈ Ioc (0 : ℝ) T ↔ z.1 ∈ Ioc (0 : ℝ) T ∧ z.2 ∈ (univ : Set Torus2)
      simp only [mem_univ, and_true]
    change (volume : Measure Z) D ≠ ∞
    rw [he, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hz (t : X) (z : Z) (hn : z ∉ D) : R t z = 0 :=
    indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ) from
      fun hm => hn ⟨hm.1, hm.2.trans t.2.2⟩) _
  let M := C * ‖u‖
  have hM : 0 ≤ M := mul_nonneg hC (norm_nonneg _)
  have hR (t : X) (z : Z) : ‖R t z‖ ≤ M := by
    by_cases hm : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)
    · rw [show R t z = (K t z.1 z.2).adjoint u from indicator_of_mem hm _]
      exact ((K t z.1 z.2).adjoint.le_opNorm u).trans (by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_mul_of_nonneg_right (hBound t z.1 hm z.2) (norm_nonneg _))
    · rw [show R t z = 0 from indicator_of_notMem hm _, norm_zero]
      exact hM
  have hCont (z : Z) : Continuous (fun t => R t z) := by
    by_cases hp : 0 < z.1
    · have hc : Continuous (fun t => (K t z.1 z.2).adjoint u) :=
        ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp (hK z.1 z.2 hp)).clm_apply
          continuous_const
      apply hc.congr
      intro t
      by_cases ht : z.1 ≤ (t : ℝ)
      · exact (show R t z = (K t z.1 z.2).adjoint u from
          indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ) from ⟨hp, ht⟩) _).symm
      · rw [show R t z = 0 from indicator_of_notMem
            (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ) from fun h => ht h.2) _,
          hZero t z.1 (lt_of_not_ge ht) z.2, map_zero, zero_apply]
    · exact (continuous_const (y := (0 : Y))).congr (fun t => (hz t z (fun h => hp h.1)).symm)
  apply continuous_induced_rng.2
  change Continuous f
  apply continuous_iff_continuousAt.2
  intro t
  change Tendsto f (𝓝 t) (𝓝 (f t))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm' f (f t)]
  let G (a : X) (z : Z) := ‖R a z - R t z‖ₑ ^ (2 : ℕ)
  let E := D.indicator (fun _ => ENNReal.ofReal ((2 * M) ^ 2))
  have hMeas (a : X) : AEStronglyMeasurable (R a - R t) μ :=
    ((Lp.aestronglyMeasurable (f a)).congr (hF a)).sub
      ((Lp.aestronglyMeasurable (f t)).congr (hF t))
  have hE : (∫⁻ z, E z ∂μ) ≠ ∞ := by
    rw [lintegral_indicator_const hD]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ
  have hp (s : ℝ≥0∞) : s ^ (2 : ℝ) = s ^ (2 : ℕ) := by
    exact_mod_cast ENNReal.rpow_natCast s 2
  have hlim : Tendsto (fun a => ∫⁻ z, G a z ∂μ) (𝓝 t) (𝓝 0) := by
    rw [← lintegral_zero (α := Z) (μ := μ)]
    apply tendsto_lintegral_filter_of_dominated_convergence' E ?_ ?_ hE ?_
    · exact Eventually.of_forall fun a =>
        (show AEMeasurable (fun z => ‖(R a - R t) z‖ₑ) μ from (hMeas a).enorm).pow_const _
    · refine Eventually.of_forall fun a => ae_of_all _ fun z => ?_
      by_cases hm : z ∈ D
      · change ‖R a z - R t z‖ₑ ^ (2 : ℕ) ≤ D.indicator
          (fun _ => ENNReal.ofReal ((2 * M) ^ 2)) z
        rw [indicator_of_mem hm, ENNReal.ofReal_pow (by positivity)]
        refine pow_le_pow_left' (b := ENNReal.ofReal (2 * M)) ?_ 2
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (by linarith only [hR a z, hR t z]))
      · simp only [G, hz a z hm, hz t z hm, sub_zero, enorm_zero,
          zero_pow (by decide : (2 : ℕ) ≠ 0), zero_le]
    · refine ae_of_all _ fun z => ?_
      have hc : Continuous (fun a : X => ‖R a z - R t z‖ₑ ^ (2 : ℝ)) :=
        (ENNReal.continuous_rpow_const (y := (2 : ℝ))).comp
          ((hCont z).sub (continuous_const (y := R t z))).enorm
      simpa only [G, sub_self, enorm_zero, hp,
        zero_pow (by decide : (2 : ℕ) ≠ 0)] using hc.tendsto t
  have hNorm (a : X) :
      eLpNorm (⇑(f a) - ⇑(f t)) 2 μ = (∫⁻ z, G a z ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_congr_ae ((hF a).sub (hF t)),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (hMeas a),
      ENNReal.toReal_ofNat]
    simp only [G, Pi.sub_apply]
    congr 1
    exact lintegral_congr fun z => hp _
  simp_rw [hNorm]
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
    (((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hlim)

end ClosedTestContinuity

section HiggsRows

variable [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

/-- The two actual Higgs derivative tests admit continuous closed Wiener rows in terminal time. -/
theorem IsInitialClassFlow.exists_continuous_derivativeDuhamelHiggsWick_inputs
    (hW : IsCylindricalWiener 𝓕 P w)
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχs : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {M N₁ N₂ : ℝ} (hM : 0 < M) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (x : Torus2) (k j : Fin 2) (u v : V) :
    let X := Icc (0 : ℝ) T
    let K₁ (t : X) (r : ℝ) (y : Torus2) :=
      derivativeDuhamelHiggsKernel S B p k ρ χ ε M N₁ r y t x
    let K₂ (t : X) :=
      lagLocalizedCovariantHeatKernel (higgsTerminalGradientKernel S B p j) ρ χ ε N₂ t x
    ∃ a b : X → cylindricalIntervalClosure V,
      Continuous a ∧ Continuous b ∧
      (∀ t, (a t : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator (fun z => (K₁ t z.1 z.2).adjoint u)) ∧
      (∀ t, (b t : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator (fun z => (K₂ t z.1 z.2).adjoint v)) := by
  intro X K₁ K₂
  choose a ha using fun t : X =>
    hI.exists_closed_derivativeDuhamelHiggs_test hW hT hp hρ hχs hχ hSupp k ε hM hN₁ t.2 x u
  have hGrad (t : X) : ∃ F : Fin (Module.finrank ℝ V) → cylindricalIntervalClosure V,
      ∀ i, (F i : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (K₂ t) i 0 t := by
    by_cases ht : 0 < (t : ℝ)
    · obtain ⟨F, hF, _⟩ := hI.exists_lagLocalizedHiggsGradient_closedRows hW hκ hT hp j
        hρ hχs hχ hSupp ε hN₂ (t := t) ⟨ht, t.2.2⟩ x
      exact ⟨F, hF⟩
    · have ht₀ : (t : ℝ) = 0 := le_antisymm (le_of_not_gt ht) t.2.1
      refine ⟨fun _ => 0, fun i => ?_⟩
      rw [show cylindricalKernelRowOn (K₂ t) i 0 t = 0 by
        simp only [ht₀, cylindricalKernelRowOn, Ioc_self, preimage_empty, indicator_empty,
          Pi.zero_def]]
      exact Lp.coeFn_zero (E := V) (p := 2) (μ := (volume : Measure (ℝ × Torus2)))
  choose F hF using hGrad
  let b (t : X) := cylindricalVectorTest (F t) (innerSL ℝ v)
  have hb (t : X) :
      (b t : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator (fun z => (K₂ t z.1 z.2).adjoint v) :=
    ae_cylindricalVectorTest_eq_adjoint (K₂ t) 0 t (F t) v (hF t)
  obtain ⟨C, hC, hBound⟩ := exists_uniform_norm_derivativeDuhamelHiggs hI hκ hT hp
    k hρ hχ hSupp ε hM hN₁
  obtain ⟨D, hBound'⟩ := exists_norm_lagLocalizedHiggsGradient_le hI hκ hT hp j hρ hχ hSupp ε N₂
  refine ⟨a, b, ?_, ?_, ha, hb⟩
  · refine continuous_closedTest_of_kernel_time K₁ (fun r y hr => ?_) (fun t r hr y => ?_)
      hC (fun t r h y => hBound t t.2 r h x y) u a ha
    · exact continuous_derivativeDuhamelHiggs_row_time S hI.1.2.1 hI.1.1 hr
        hp k x y hρ hχs.continuous hSupp ε hM hN₁
    · apply derivativeDuhamelHiggsKernel_eq_zero_outside_lag S B p k ρ hSupp ε hM hN₁ y x
      exact fun h => (not_le_of_gt (sub_neg.2 hr))
        ((show 0 ≤ ((M ^ 2)⁻¹ + (N₁ ^ 2)⁻¹) / 16 by positivity).trans h.1)
  · refine continuous_closedTest_of_kernel_time K₂ (fun r y hr => ?_) (fun t r hr y => ?_)
      D.coe_nonneg (fun t r h y => hBound' t t.2 r h x y) v b hb
    · exact continuous_lagLocalizedHiggsTerminalGradient_fixedSource S hI.1.2.1 hI.1.1 hr
        hp j x y hρ hχs.continuous hSupp ε hN₂
    · change lagLocalizedCovariantHeatKernel _ ρ χ ε N₂ t x r y = 0
      rw [lagLocalizedCovariantHeatKernel, chi_eq_zero_of_small_lag hSupp hN₂
        ((sub_neg.2 hr).trans (by positivity)), mul_zero, zero_smul]

end HiggsRows

section Versions

variable {Y Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual Y}

/-- Two continuous families of cylindrical tests admit jointly measurable noise variables
and a jointly measurable centered product. -/
theorem exists_measurable_centeredCylindricalPair_family
    {A : Type*} [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    (hW : IsCylindricalWiener 𝓕 P w)
    (a b : A → cylindricalIntervalClosure Y) (ha : Continuous a) (hb : Continuous b) :
    ∃ X Z Q : A × Ω → ℝ,
      Measurable X ∧ Measurable Z ∧ Measurable Q ∧
      (∀ t, (fun ω => X (t, ω)) =ᵐ[P] hW.cylindricalIntegration (a t)) ∧
      (∀ t, (fun ω => Z (t, ω)) =ᵐ[P] hW.cylindricalIntegration (b t)) ∧
      (∀ t ω, Q (t, ω) = X (t, ω) * Z (t, ω) - ∫ ω', X (t, ω') * Z (t, ω') ∂P) ∧
      (∀ t, (fun ω => Q (t, ω)) =ᵐ[P] hW.centeredPairLp (a t) (b t)) := by
  let : MeasurableSpace (cylindricalIntervalClosure Y) := borel _
  let : BorelSpace (cylindricalIntervalClosure Y) := ⟨rfl⟩
  obtain ⟨X, hX, hXeq⟩ := hW.exists_measurable_cylindricalIntegration_family a
    ha.measurable (isCompact_range ha).isSeparable
  obtain ⟨Z, hZ, hZeq⟩ := hW.exists_measurable_cylindricalIntegration_family b
    hb.measurable (isCompact_range hb).isSeparable
  let c (t : A) := inner ℝ (a t) (b t)
  have hc : Continuous c := ha.inner hb
  let Q (z : A × Ω) := X z * Z z - c z.1
  have hQ : Measurable Q := (hX.mul hZ).sub (hc.measurable.comp measurable_fst)
  have hm (t : A) : (∫ ω, X (t, ω) * Z (t, ω) ∂P) = c t := calc
    _ = ∫ ω, hW.cylindricalIntegration (a t) ω * hW.cylindricalIntegration (b t) ω ∂P :=
      integral_congr_ae ((hXeq t).mul (hZeq t))
    _ = _ := hW.integral_mul_cylindricalIntegration (a t) (b t)
  refine ⟨X, Z, Q, hX, hZ, hQ, hXeq, hZeq, fun t ω => ?_, fun t => ?_⟩
  · change X (t, ω) * Z (t, ω) - c t =
      X (t, ω) * Z (t, ω) - ∫ ω', X (t, ω') * Z (t, ω') ∂P
    rw [hm t]
  · filter_upwards [hXeq t, hZeq t, hW.ae_centeredPairLp (a t) (b t)] with ω h₁ h₂ h₃
    change X (t, ω) * Z (t, ω) - inner ℝ (a t) (b t) = _
    rw [h₁, h₂, h₃]

end Versions

private theorem sqrt_covariance_time_width_le {δ R w : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hw : 0 ≤ w) (hWidth : 2 * R ≤ 64 * w ^ 2) :
    Real.sqrt (δ * min δ (2 * R)) ≤ 8 * Real.sqrt δ * min (Real.sqrt δ) w := by
  have hMin : min δ (2 * R) ≤ 64 * (min (Real.sqrt δ) w) ^ 2 := by
    rcases le_total (Real.sqrt δ) w with h | h
    · rw [min_eq_left h, Real.sq_sqrt hδ]
      exact (min_le_left _ _).trans (by linarith only [hδ])
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans hWidth
  have hProd : 0 ≤ δ * min δ (2 * R) := mul_nonneg hδ (le_min hδ (by positivity))
  have hRhs : 0 ≤ 8 * Real.sqrt δ * min (Real.sqrt δ) w :=
    mul_nonneg (by positivity) (le_min (Real.sqrt_nonneg _) hw)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) hRhs).mp
  rw [Real.sq_sqrt hProd, mul_pow, mul_pow, Real.sq_sqrt hδ]
  calc
    _ ≤ δ * (64 * (min (Real.sqrt δ) w) ^ 2) := mul_le_mul_of_nonneg_left hMin hδ
    _ = _ := by ring

section HiggsMoment

variable [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

/-- The two actual Higgs tests give a jointly measurable same-noise Wick
product with the sharp fixed-time and ordinary interval moment bounds. -/
theorem exists_derivativeDuhamelHiggsWick_eLpNorm_le_fullInterval :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ}
      {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
      ∀ (hI : IsInitialClassFlow S κ T A₀ B), κ < 1 → T ≤ 1 →
      ∀ {p₀ : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p₀ →
      ∀ (hW : IsCylindricalWiener 𝓕 P w),
      let L := 2 * ‖((ContinuousLinearMap.coeLM ℝ).comp S.ρStar).toContinuousBilinearMap‖
      let W := Real.sqrt (weightedCurvature01L2Sq S B 0 T)
      ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ (ε : ℝ) {M N₁ N₂ : ℝ}, 0 < M → 0 < N₁ → 0 < N₂ →
        ∀ (x : Torus2) (k j : Fin 2) (u v : V),
        let I := Icc (0 : ℝ) T
        let K₁ (t : I) (s : ℝ) (y : Torus2) :=
          derivativeDuhamelHiggsKernel S B p₀ k ρ χ ε M N₁ s y t x
        let K₂ (t : I) :=
          lagLocalizedCovariantHeatKernel (higgsTerminalGradientKernel S B p₀ j) ρ χ ε N₂ t x
        ∃ (a b : I → cylindricalIntervalClosure V) (X Z Q : I × Ω → ℝ),
          Continuous a ∧ Continuous b ∧ Measurable X ∧ Measurable Z ∧ Measurable Q ∧
          (∀ t, (a t : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator (fun z => (K₁ t z.1 z.2).adjoint u)) ∧
          (∀ t, (b t : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator (fun z => (K₂ t z.1 z.2).adjoint v)) ∧
          (∀ t, (fun ω => X (t, ω)) =ᵐ[P] hW.noiseHiggs.cylindricalIntegration (a t)) ∧
          (∀ t, (fun ω => Z (t, ω)) =ᵐ[P] hW.noiseHiggs.cylindricalIntegration (b t)) ∧
          (∀ t ω, Q (t, ω) = X (t, ω) * Z (t, ω) - ∫ ξ, X (t, ξ) * Z (t, ξ) ∂P) ∧
          (∀ t, (fun ω => Q (t, ω)) =ᵐ[P] hW.noiseHiggs.centeredPairLp (a t) (b t)) ∧
          (∀ (t : I) (p : ℝ), 1 ≤ p →
            MemLp (fun ω => Q (t, ω)) (ENNReal.ofReal p) P ∧
            eLpNorm (fun ω => Q (t, ω)) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (C * p * (1 + L * W) ^ 2 * (N₂ / max M N₁) * ‖u‖ * ‖v‖)) ∧
          ∀ {l r : ℝ}, 0 ≤ l → l ≤ r → r ≤ T →
            let f (t : ℝ) (ω : Ω) := Q (projIcc (0 : ℝ) T hI.1.1.le t, ω)
            (∀ᵐ ω ∂P, IntervalIntegrable (fun t => f t ω) volume l r) ∧
              ∀ p : ℝ, 1 ≤ p →
                MemLp (fun ω => ∫ t in l..r, f t ω) (ENNReal.ofReal p) P ∧
                eLpNorm (fun ω => ∫ t in l..r, f t ω) (ENNReal.ofReal p) P ≤
                  ENNReal.ofReal (C * p * (1 + L * W) ^ 2 *
                    (Real.sqrt (r - l) * min (Real.sqrt (r - l)) (max (min M N₁) N₂)⁻¹) *
                    (N₂ / max M N₁) * ‖u‖ * ‖v‖) := by
  obtain ⟨C₁, hC₁, hDuhamel⟩ := exists_norm_sq_closed_derivativeDuhamelHiggs_test_le_fullInterval
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨C₂, hC₂, hGradient⟩ :=
    exists_norm_sq_closed_lagLocalizedHiggsGradient_test_le_fullInterval
      (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨192 * Real.sqrt 2 * Real.sqrt C₁ * Real.sqrt C₂, by positivity, ?_⟩
  intro S κ T A₀ B hI hκ hT p₀ hp₀ hW L W
    ρ χ hρ hSmooth hχ hSupp ε M N₁ N₂ hM hN₁ hN₂ x k j u v I K₁ K₂
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let hV := hW.noiseHiggs
  obtain ⟨a, b, ha, hb, ha', hb'⟩ := hI.exists_continuous_derivativeDuhamelHiggsWick_inputs
    hW hκ hT hp₀ hρ hSmooth hχ hSupp ε hM hN₁ hN₂ x k j u v
  obtain ⟨X, Z, Q, hX, hZ, hQ, hXe, hZe, hCenter, hAe⟩ :=
    exists_measurable_centeredCylindricalPair_family hV a b ha hb
  let A := C₁ * (1 + L * W) ^ 2
  let G := C₂ * (1 + L ^ 2 * weightedCurvature01L2Sq S B 0 T)
  let R₁ := 16 * ((M ^ 2)⁻¹ + (N₁ ^ 2)⁻¹)
  let R₂ := 16 * (N₂ ^ 2)⁻¹
  let R := min R₁ R₂
  let Ctime := Real.sqrt 2 * ((N₂ / max M N₁) * ‖u‖ * ‖v‖ *
    (Real.sqrt C₁ * Real.sqrt C₂ * (1 + L * W) ^ 2))
  obtain ⟨_, _, _, _, _, hFull, _⟩ := hI.curvatureLoss_le_fullInterval hκ
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hW₀ : 0 ≤ W := Real.sqrt_nonneg _
  have hLW : 0 ≤ 1 + L * W := by positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hMax : 0 < max M N₁ := hM.trans_le (le_max_left _ _)
  have hCtime : 0 ≤ Ctime := by dsimp only [Ctime]; positivity
  have hWsq : W ^ 2 = weightedCurvature01L2Sq S B 0 T := Real.sq_sqrt hFull
  have hCoeff : 1 + L ^ 2 * weightedCurvature01L2Sq S B 0 T ≤ (1 + L * W) ^ 2 := by
    rw [← hWsq]
    nlinarith only [mul_nonneg hL hW₀]
  have hSqrtA : Real.sqrt A = Real.sqrt C₁ * (1 + L * W) := by
    rw [show A = C₁ * (1 + L * W) ^ 2 from rfl, Real.sqrt_mul hC₁.le, Real.sqrt_sq hLW]
  have hSqrtG : Real.sqrt G ≤ Real.sqrt C₂ * (1 + L * W) := by
    calc
      _ ≤ Real.sqrt (C₂ * (1 + L * W) ^ 2) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hCoeff hC₂.le)
      _ = _ := by rw [Real.sqrt_mul hC₂.le, Real.sqrt_sq hLW]
  have hCoef : Real.sqrt A * Real.sqrt G ≤
      Real.sqrt C₁ * Real.sqrt C₂ * (1 + L * W) ^ 2 := by
    calc
      _ ≤ Real.sqrt A * (Real.sqrt C₂ * (1 + L * W)) :=
        mul_le_mul_of_nonneg_left hSqrtG (Real.sqrt_nonneg _)
      _ = _ := by rw [hSqrtA]; ring
  have hNorm (t : I) : ‖hV.centeredPairLp (a t) (b t)‖ ≤ Ctime := by
    have hArow := hDuhamel S hI hκ hT hp₀ k hρ hχ hSupp ε hM hN₁ t t.2 x u (a t) (ha' t)
    have hGrow := hGradient S hI hκ hT hp₀ hρ hχ hSupp ε hN₂ t t.2 j x v (b t) (hb' t)
    have hNormA : ‖a t‖ ≤ ‖u‖ * (Real.sqrt A / max M N₁) := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, div_pow, Real.sq_sqrt hA]
      exact hArow
    have hNormB : ‖b t‖ ≤ ‖v‖ * (Real.sqrt G * N₂) := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, mul_pow, Real.sq_sqrt hG]
      exact hGrow
    apply (norm_centeredPairLp_le_row_norms hV (a t) (b t)).trans
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    calc
      _ ≤ (‖u‖ * (Real.sqrt A / max M N₁)) * (‖v‖ * (Real.sqrt G * N₂)) :=
        mul_le_mul hNormA hNormB (norm_nonneg _) (by positivity)
      _ = (N₂ / max M N₁) * ‖u‖ * ‖v‖ * (Real.sqrt A * Real.sqrt G) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCoef (by positivity)
  refine ⟨a, b, X, Z, Q, ha, hb, hX, hZ, hQ, ha', hb', hXe, hZe, hCenter, hAe, ?_, ?_⟩
  · intro t p hp
    have hPoint : eLpNorm (fun ω => Q (t, ω)) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (24 * p * Ctime) := by
      rw [eLpNorm_congr_ae (hAe t)]
      have hChaos := hV.centeredPairLp_mem_secondChaos (a t) (b t)
      exact (hV.eLpNorm_le_of_mem_secondChaos hChaos hp).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hNorm t) (by positivity)))
    refine ⟨memLp_iff.2 (hPoint.trans_lt ENNReal.ofReal_lt_top), hPoint.trans ?_⟩
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 192 * p * Ctime := mul_le_mul_of_nonneg_right (by linarith only [hp]) hCtime
      _ = _ := by dsimp only [Ctime]; ring
  · have hR : 0 ≤ R := by dsimp only [R, R₁, R₂]; positivity
    have hSupp₁ (t : I) := ae_closedTest_zero_outside_lag (ha' t)
      (R := R₁) (fun s y hs =>
        derivativeDuhamelHiggsKernel_eq_zero_outside_lag S B p₀ k ρ hSupp ε
          hM hN₁ y x (fun ht => (not_le_of_gt hs) ht.2))
    have hSupp₂ (t : I) := ae_closedTest_zero_outside_lag (hb' t)
      (R := R₂) (fun s y hs => lagLocalized_eq_zero_of_lag_upper
        (higgsTerminalGradientKernel S B p₀ j) hSupp ρ ε hN₂ x y hs)
    have hOrth : ∀ s t : I, R < |(t : ℝ) - s| →
        inner ℝ (hV.centeredPairLp (a s) (b s)) (hV.centeredPairLp (a t) (b t)) = 0 :=
      inner_centeredPairLp_eq_zero_of_separated hV a b hSupp₁ hSupp₂
    intro l r hl hlr hr f
    obtain ⟨hInt, hMom⟩ := hV.intervalIntegral_eLpNorm_le_of_secondChaos_covarianceSupport
      hI.1.1.le hR hCtime (fun t => hV.centeredPairLp (a t) (b t))
      (continuous_centeredPairLp_of_continuous hV ha hb)
      (fun t => hV.centeredPairLp_mem_secondChaos (a t) (b t)) hQ hAe hNorm hOrth hl hlr hr
    refine ⟨hInt, fun p hp => ⟨(hMom p hp).1, (hMom p hp).2.trans ?_⟩⟩
    let width := (max (min M N₁) N₂)⁻¹
    have hWidth : 2 * R ≤ 64 * width ^ 2 := by
      rw [show width ^ 2 = (max (min M N₁) N₂ ^ 2)⁻¹ by dsimp only [width]; rw [inv_pow]]
      exact derivativeDuhamelWick_two_lagWidths_le hM hN₁ hN₂
    have hGain := sqrt_covariance_time_width_le (sub_nonneg.2 hlr) hR
      (show 0 ≤ width by dsimp only [width]; positivity) hWidth
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 24 * p * ((8 * Real.sqrt (r - l) * min (Real.sqrt (r - l)) width) * Ctime) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGain hCtime) (by positivity)
      _ = _ := by dsimp only [Ctime, width]; ring

end HiggsMoment

section TerminalKernelLipschitz

open Proofs

private abbrev TerminalKernelCover := ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)

private def terminalKernelPositiveSlab (T : ℝ) : Set TerminalKernelCover :=
  {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T}

private theorem uniqueDiffOn_terminalKernelPositiveSlab {T : ℝ} (hT : 0 < T) :
    UniqueDiffOn ℝ (terminalKernelPositiveSlab T) := by
  let X := Fin 2 → ℝ
  let a : TerminalKernelCover →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (X × ℝ × X)
  let b : TerminalKernelCover →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ X).comp
    ((LinearMap.snd ℝ X (ℝ × X)).comp (LinearMap.snd ℝ ℝ (X × ℝ × X)))
  have hConv : Convex ℝ (terminalKernelPositiveSlab T) := by
    rw [show terminalKernelPositiveSlab T = ({p | 0 < a p} ∩ {p | 0 < (b - a) p}) ∩
        {p | b p ≤ T} by
      ext p
      change (0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T) ↔
        (0 < p.1 ∧ 0 < p.2.2.1 - p.1) ∧ p.2.2.1 ≤ T
      simp only [sub_pos, and_assoc]]
    exact ((convex_halfSpace_gt a.isLinear (0 : ℝ)).inter
      (convex_halfSpace_gt (b - a).isLinear (0 : ℝ))).inter (convex_halfSpace_le b.isLinear T)
  let O : Set TerminalKernelCover := {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 < T}
  have hb : Continuous (fun p : TerminalKernelCover => p.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hOpen : IsOpen O := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst hb).inter (isOpen_lt hb continuous_const))
  have hSub : O ⊆ terminalKernelPositiveSlab T := fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.le⟩
  let q : TerminalKernelCover := (T / 3, 0, 2 * T / 3, 0)
  have hq : q ∈ O := ⟨by dsimp only [q]; linarith, by dsimp only [q]; linarith,
    by dsimp only [q]; linarith⟩
  exact uniqueDiffOn_convex hConv ⟨q, interior_maximal hSub hOpen hq⟩

private theorem exists_torusProj_mem_closed_cell (x : Torus2) :
    ∃ ξ ∈ Icc (0 : Fin 2 → ℝ) (fun _ => 2 * Real.pi), torusProj ξ = x := by
  let ξ (j : Fin 2) : ℝ := AddCircle.equivIco (2 * Real.pi) 0 (x j)
  refine ⟨ξ, ⟨fun j => (AddCircle.equivIco _ _ (x j)).2.1, fun j => ?_⟩, ?_⟩
  · have h : ξ j < (0 : ℝ) + 2 * Real.pi := (AddCircle.equivIco _ _ (x j)).2.2
    simpa only [zero_add] using h.le
  · exact funext fun _ => AddCircle.coe_equivIco

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- On a fixed compact positive-lag region the actual differentiated band
has a uniform terminal-time Lipschitz constant over both spatial variables. -/
theorem exists_lipschitzOnWith_lagLocalizedDuhamelHiggsTerminalKernel_positive_lag
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p)
    (k : Fin 2) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (M : ℝ)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ s ≥ a, ∀ x y : Torus2,
      LipschitzOnWith C (fun t => lagLocalizedDuhamelHiggsTerminalKernel S B p k χ M t x s y)
        (Icc (s + δ) T) := by
  let D := terminalKernelPositiveSlab T
  let F (z : TerminalKernelCover) := lagLocalizedDuhamelHiggsTerminalKernel S B p k χ M
    z.2.2.1 (torusProj z.2.2.2) z.1 (torusProj z.2.1)
  have ht : ContDiff ℝ 1 (fun z : TerminalKernelCover => z.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hWeight : ContDiff ℝ 1 (fun z : TerminalKernelCover => χ (M ^ 2 * (z.2.2.1 - z.1))) :=
    hχ.comp (contDiff_const.mul (ht.sub contDiff_fst))
  have hF : ContDiffOn ℝ 1 F D := hWeight.contDiffOn.smul
    ((contDiffOn_higgsTerminalGradientKernel S hT hB hp k).of_le (by simp))
  let Q : Set (Fin 2 → ℝ) := Icc 0 (fun _ => 2 * Real.pi)
  let K₀ : Set TerminalKernelCover := Icc a T ×ˢ (Q ×ˢ (Icc a T ×ˢ Q))
  let K : Set TerminalKernelCover := K₀ ∩ {z | z.1 + δ ≤ z.2.2.1}
  have hc₀ : IsCompact K₀ := isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have htime : Continuous (fun z : TerminalKernelCover => z.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hc : IsCompact K := hc₀.inter_right (isClosed_le (continuous_fst.add continuous_const) htime)
  have hKD : K ⊆ D := by
    intro z hz
    exact ⟨ha.trans_le hz.1.1.1, (lt_add_of_pos_right _ hδ).trans_le hz.2, hz.1.2.2.1.2⟩
  let W (z : TerminalKernelCover) := fderivWithin ℝ F D z
  let : NormedAddCommGroup (TerminalKernelCover →L[ℝ] V →L[ℝ] V) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
  have hW : ContinuousOn W D :=
    (hF.fderivWithin (uniqueDiffOn_terminalKernelPositiveSlab hT) (m := 0) (by simp)).continuousOn
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (f := W) (hW.mono hKD)
  let w : TerminalKernelCover := (0, 0, 1, 0)
  refine ⟨C.toNNReal * ‖w‖₊, fun s hs x y => ?_⟩
  obtain ⟨ξ, hξ, rfl⟩ := exists_torusProj_mem_closed_cell x
  obtain ⟨η, hη, rfl⟩ := exists_torusProj_mem_closed_cell y
  let path (t : ℝ) : TerminalKernelCover := (s, η, t, ξ)
  have hK : MapsTo path (Icc (s + δ) T) K := by
    intro t ht
    have hst := (lt_add_of_pos_right s hδ).le.trans ht.1
    exact ⟨⟨⟨hs, hst.trans ht.2⟩, hη, ⟨hs.trans hst, ht.2⟩, hξ⟩, ht.1⟩
  have hmaps : MapsTo path (Icc (s + δ) T) D := fun _ ht => hKD (hK ht)
  have hPath (t : ℝ) : HasDerivAt path w t := by
    have h := ((hasDerivAt_id' t).smul_const w).const_add ((s, η, 0, ξ) : TerminalKernelCover)
    rw [one_smul] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t' => ?_)
    simp [path, w]
  change LipschitzOnWith _ (F ∘ path) (Icc (s + δ) T)
  apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (f' := fun t => W (path t) w)
  · intro t htm
    exact ((hF.differentiableOn (by simp) (path t) (hmaps htm)).hasFDerivWithinAt)
      |>.comp_hasDerivWithinAt t (hPath t).hasDerivWithinAt hmaps
  · intro t htm
    change (‖W (path t) w‖₊ : ℝ) ≤ ((C.toNNReal * ‖w‖₊ : ℝ≥0) : ℝ)
    simp only [NNReal.coe_mul, coe_nnnorm]
    exact ((W (path t)).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right ((hC _ (hK htm)).trans (Real.le_coe_toNNReal _)) (norm_nonneg _))
end TerminalKernelLipschitz

section CutoffLipschitz

/-- A row that vanishes up to the start of its positive-lag region keeps the
same terminal-time Lipschitz constant across the cutoff. -/
theorem lipschitzOnWith_of_eq_zero_on_Iic
    {E : Type*} [PseudoMetricSpace E] [Zero E] {K : ℝ≥0} {f : ℝ → E}
    {a b c : ℝ} (hc : c ≤ b)
    (hZero : ∀ t ≤ c, f t = 0)
    (hLip : LipschitzOnWith K f (Icc (max a c) b)) :
    LipschitzOnWith K f (Icc a b) := by
  have hEq (t : ℝ) : f t = f (max c t) := by
    by_cases ht : c ≤ t
    · rw [max_eq_right ht]
    · rw [max_eq_left (le_of_not_ge ht), hZero t (le_of_not_ge ht), hZero c le_rfl]
  have hMaps (t : ℝ) (ht : t ∈ Icc a b) : max c t ∈ Icc (max a c) b :=
    ⟨max_le (ht.1.trans (le_max_right _ _)) (le_max_left _ _), max_le hc ht.2⟩
  have hMax : LipschitzWith 1 (fun t : ℝ => max c t) := by
    have h : LipschitzWith 1 (fun t : ℝ => max t c) := LipschitzWith.id.max_const c
    simpa only [max_comm] using h
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht t' ht'
  rw [hEq t, hEq t']
  exact ((hLip.dist_le_mul (max c t) (hMaps t ht) (max c t') (hMaps t' ht')).trans
    (mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_one, one_mul] using hMax.dist_le_mul t t')
      K.coe_nonneg))
end CutoffLipschitz

section IntegralLipschitz

/-- Parameter-Lipschitz bound for `t ↦ ∫ a, (O t a).comp (Q a) ∂μ` on `U`, from a
pointwise Lipschitz bound on `O` in `t` and a uniform operator-norm bound on `Q`. -/
theorem lipschitzOnWith_integral_clm_comp
    {A V : Type*} [MeasurableSpace A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {μ : Measure A} [IsFiniteMeasure μ] {U : Set ℝ}
    (O : ℝ → A → V →L[ℝ] V) (Q : A → V →L[ℝ] V) {K CQ : ℝ≥0}
    (hO : ∀ a, LipschitzOnWith K (fun t => O t a) U)
    (hQ : ∀ a, ‖Q a‖ ≤ CQ)
    (hInt : ∀ t ∈ U, Integrable (fun a => (O t a).comp (Q a)) μ) :
    LipschitzOnWith (K * CQ * (μ Set.univ).toNNReal)
      (fun t => ∫ a, (O t a).comp (Q a) ∂μ) U := by
  refine LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => ?_
  rw [dist_eq_norm, ← integral_sub (hInt t ht) (hInt t' ht')]
  have hb : ∀ a, ‖(O t a).comp (Q a) - (O t' a).comp (Q a)‖
      ≤ (K : ℝ) * CQ * dist t t' := by
    intro a
    rw [← ContinuousLinearMap.sub_comp]
    calc ‖(O t a - O t' a).comp (Q a)‖ ≤ ‖O t a - O t' a‖ * ‖Q a‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ((K : ℝ) * dist t t') * CQ := by
          refine mul_le_mul ?_ (hQ a) (norm_nonneg _) (by positivity)
          rw [← dist_eq_norm]
          exact (hO a).dist_le_mul t ht t' ht'
      _ = (K : ℝ) * CQ * dist t t' := by ring
  calc _ ≤ ((K : ℝ) * CQ * dist t t') * μ.real Set.univ :=
        norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hb)
    _ = ((K * CQ * (μ Set.univ).toNNReal : ℝ≥0) : ℝ) * dist t t' := by
        simp only [Measure.real, NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal]
        ring
end IntegralLipschitz

section TerminalLipschitz

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- At fixed positive regularization and lag cutoffs, the actual differentiated
Higgs Duhamel row is Lipschitz in its terminal time. The constant is allowed
to depend on the bands and the fixed inner row. -/
theorem exists_lipschitzOnWith_derivativeDuhamelHiggs_row_time
    (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤} {T r : ℝ}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hT : 0 < T) (hr : 0 < r)
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p)
    (k : Fin 2) (x y : Torus2)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ 1 χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {M N : ℝ} (hM : 0 < M) (hN : 0 < N) :
    ∃ K : ℝ≥0,
      LipschitzOnWith K (fun t => derivativeDuhamelHiggsKernel S B p k ρ χ ε M N r y t x)
        (Icc 0 T) := by
  let I := fixedIntermediateTime N T
  let U := Icc (0 : ℝ) T
  let A := I × Torus2
  let ν : Measure I := (volume : Measure ℝ).comap Subtype.val
  have : IsFiniteMeasure ν := ⟨by
    have hI : MeasurableSet I := measurableSet_Icc
    change ((volume : Measure ℝ).comap (Subtype.val : I → ℝ)) univ < ∞
    rw [comap_subtype_coe_apply hI, image_univ, Subtype.range_coe]
    exact isCompact_Icc.measure_lt_top⟩
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_Icc
  let O (t : ℝ) (a : A) :=
    lagLocalizedDuhamelHiggsTerminalKernel S B p k χ M t x a.1 a.2
  let Q (a : A) := lagLocalizedCovariantHeatKernel p ρ χ ε N a.1 a.2 r y
  have hO : Continuous (fun a : U × A => O a.1 a.2) :=
    continuous_lagLocalizedDuhamelHiggsTerminalKernel_time S hB hT hp k x hχ.continuous hSupp hM
      (fun _ hs => (show 0 < (N ^ 2)⁻¹ / 16 by positivity).trans_le hs.1)
  have hSub : I ⊆ Iic T := fun _ hs => hs.2
  have hQ : Continuous Q := continuous_lagLocalizedKernel_fixed_source_timeSpace hr
    (show IsFundamentalSolOn
      (fun u => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B u)) T p from hp)
    hSub hρ hχ.continuous hSupp ε hN y
  let δ := (M ^ 2)⁻¹ / 64
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ' : δ < (M ^ 2)⁻¹ / 32 := by
    dsimp only [δ]
    linarith [show 0 < (M ^ 2)⁻¹ from inv_pos.mpr (pow_pos hM 2)]
  have ha : 0 < (N ^ 2)⁻¹ / 16 := by positivity
  obtain ⟨K, hK⟩ :=
    exists_lipschitzOnWith_lagLocalizedDuhamelHiggsTerminalKernel_positive_lag
      S hT hB hp k hχ M ha hδ
  have hLipO (a : A) : LipschitzOnWith K (fun t => O t a) U := by
    let s : ℝ := a.1
    have hs : (N ^ 2)⁻¹ / 16 ≤ s := a.1.2.1
    have hRight : 0 < s + δ := add_pos (ha.trans_le hs) hδ
    have hZero (t : ℝ) (ht : t ≤ s + δ) : O t a = 0 := by
      have hLag : t - s < (M ^ 2)⁻¹ / 32 :=
        (show t - s ≤ δ by linarith).trans_lt hδ'
      change lagLocalizedDuhamelHiggsTerminalKernel S B p k χ M t x s a.2 = 0
      rw [lagLocalizedDuhamelHiggsTerminalKernel, chi_eq_zero_of_small_lag hSupp hM hLag, zero_smul]
    by_cases hc : s + δ ≤ T
    · refine lipschitzOnWith_of_eq_zero_on_Iic hc hZero ?_
      rw [max_eq_right hRight.le]
      exact hK s hs x a.2
    · apply LipschitzOnWith.of_dist_le_mul
      intro t ht t' ht'
      rw [hZero _ (ht.2.trans (lt_of_not_ge hc).le), hZero _ (ht'.2.trans (lt_of_not_ge hc).le),
        dist_self]
      positivity
  obtain ⟨CQ₀, hCQ₀⟩ := (isCompact_univ : IsCompact (univ : Set A)).exists_bound_of_continuousOn
    hQ.continuousOn
  let CQ := CQ₀.toNNReal
  have hCQ (a : A) : ‖Q a‖ ≤ (CQ : ℝ) :=
    (hCQ₀ a (mem_univ _)).trans (Real.le_coe_toNNReal _)
  have hInt (t : ℝ) (ht : t ∈ U) : Integrable (fun a : A => (O t a).comp (Q a)) (ν.prod volume) :=
    ((hO.comp (continuous_const.prodMk continuous_id) :
      Continuous (fun a : A => O (⟨t, ht⟩ : U) a)).clm_comp hQ).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hLip := lipschitzOnWith_integral_clm_comp (μ := ν.prod volume) O Q hLipO hCQ hInt
  have hEq (t : ℝ) (ht : t ∈ U) :
      (∫ a : A, (O t a).comp (Q a) ∂(ν.prod volume)) =
        derivativeDuhamelHiggsKernel S B p k ρ χ ε M N r y t x := by
    rw [integral_prod _ (hInt t ht), duhamel_row_eq_fixed_setIntegral S B p k ρ hSupp ε hM hN hr.le
      ht.2 x y]
    exact integral_subtype_comap (μ := (volume : Measure ℝ))
      (show MeasurableSet I from measurableSet_Icc)
      (fun s => ∫ z : Torus2, (lagLocalizedDuhamelHiggsTerminalKernel S B p k χ M t x s z).comp
        (lagLocalizedCovariantHeatKernel p ρ χ ε N s z r y))
  refine ⟨K * CQ * ((ν.prod (volume : Measure Torus2)) univ).toNNReal,
    LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => ?_⟩
  rw [← hEq t ht, ← hEq t' ht']
  exact hLip.dist_le_mul t ht t' ht'

end TerminalLipschitz

end YangMillsGlobal
