/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.BackwardKernelEquation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Positive-time composition of actual covariant heat kernels -/

public section

namespace YangMillsGlobal.Proofs

open MeasureTheory Set
open scoped NNReal

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private theorem continuous_fundamentalSol_spatial_pair
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T s t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    Continuous (fun z : Torus2 × Torus2 => p s z.1 t z.2) := by
  apply (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  let Q (v : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := (s, v.1, t, v.2)
  have hQ : Continuous Q :=
    continuous_const.prodMk (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  exact continuousOn_univ.mp (hp.1.continuousOn.comp hQ.continuousOn
    (fun _ _ => ⟨hs, hst, ht⟩))

private theorem smooth_flat_source_row {r : ℝ} (hr : 0 < r) (x : Torus2) :
    ContDiff ℝ (⊤ : ℕ∞) ((fun y => torusHeatKernel r (x - y)) ∘ torusProj) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let Q (y : Fin 2 → ℝ) := (r, ξ - y)
  have hQ : ContDiff ℝ (⊤ : ℕ∞) Q := contDiff_const.prodMk (contDiff_const.sub contDiff_id)
  have heq : ((fun y => torusHeatKernel r (torusProj ξ - y)) ∘ torusProj) =
      (fun p : ℝ × (Fin 2 → ℝ) => torusHeatKernel p.1 (torusProj p.2)) ∘ Q := by
    funext y
    change torusHeatKernel r (torusProj ξ - torusProj y) = torusHeatKernel r (torusProj (ξ - y))
    apply congrArg (torusHeatKernel r)
    funext i
    exact (AddCircle.coe_sub (2 * Real.pi) (ξ i) (y i)).symm
  rw [heq]
  exact contDiffOn_univ.mp
    (contDiffOn_torusHeatKernel_lift.comp hQ.contDiffOn (fun _ _ => ⟨hr, mem_univ _⟩))

private theorem eq_of_continuous_and_smooth_row_tests
    {A B : Torus2 → W →L[ℝ] W} (hA : Continuous A) (hB : Continuous B)
    (h : ∀ φ : Torus2 → W, ContDiff ℝ (⊤ : ℕ∞) (φ ∘ torusProj) →
      (∫ y, A y (φ y)) = ∫ y, B y (φ y)) : A = B := by
  funext x
  apply ContinuousLinearMap.ext
  intro w
  let f₁ (y : Torus2) := A y w
  let f₂ (y : Torus2) := B y w
  have hc₁ : Continuous f₁ := hA.clm_apply continuous_const
  have hc₂ : Continuous f₂ := hB.clm_apply continuous_const
  let f : C(Torus2, W) := ⟨fun y => f₁ y - f₂ y, hc₁.sub hc₂⟩
  have heq : EqOn (fun r : ℝ≥0 => flatHeatEvolution r f x) (fun _ => 0) (Ioi 0) := by
    intro r hr
    have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r from hr)
    change flatHeatEvolution r f x = 0
    rw [flatHeatEvolution_apply_pos_kernel_sub hr']
    let χ (y : Torus2) := torusHeatKernel r (x - y)
    have hc : Continuous χ :=
      (continuous_torusHeatKernel hr').comp (continuous_const.sub continuous_id)
    have hχ : ContDiff ℝ (⊤ : ℕ∞) (χ ∘ torusProj) := smooth_flat_source_row hr' x
    let φ (y : Torus2) := χ y • w
    have ht := h φ (hχ.smul_const w)
    simp only [φ, map_smul] at ht
    change (∫ y, χ y • (f₁ y - f₂ y)) = 0
    simp_rw [smul_sub]
    have h₁ : Integrable (fun y => χ y • f₁ y) volume :=
      (hc.smul hc₁).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h₂ : Integrable (fun y => χ y • f₂ y) volume :=
      (hc.smul hc₂).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_sub h₁ h₂]
    exact sub_eq_zero.mpr ht
  have hcont : Continuous (fun r : ℝ≥0 => flatHeatEvolution r f x) :=
    (ContinuousMap.evalCLM ℝ x).continuous.comp (continuous_flatHeatEvolution f)
  have hex : (0 : ℝ≥0) ∈ closure (Ioi (0 : ℝ≥0)) := by
    rw [closure_Ioi]
    exact le_rfl
  have hz := heq.closure hcont continuous_const hex
  change flatHeatEvolution 0 f x = 0 at hz
  rw [flatHeatEvolution_zero, ContinuousLinearMap.id_apply] at hz
  change A x w - B x w = 0 at hz
  exact sub_eq_zero.mp hz

private theorem fundamental_kernel_comp
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T s r t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p)
    (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T)
    (hProp : ∀ {u : ℝ → Torus2 → W}, IsClassicalSolOn L (Icc s T) u →
      ∀ x, (∫ z, p r z t x (u r z)) = u t x) (y x : Torus2) :
    p s y t x = ∫ z, (p r z t x).comp (p s y r z) := by
  let : NormedAddCommGroup (W →L[ℝ] W) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let A (y : Torus2) := p s y t x
  let R (z : Torus2) := p r z t x
  let P (y z : Torus2) := (R z).comp (p s y r z)
  let C (y : Torus2) := ∫ z, P y z
  have hAR := continuous_fundamentalSol_spatial_pair hp hs (hsr.trans hrt) ht
  have hRR := continuous_fundamentalSol_spatial_pair hp (hs.trans hsr) hrt ht
  have hM := continuous_fundamentalSol_spatial_pair hp hs hsr (hrt.le.trans ht)
  have hA : Continuous A := hAR.comp (continuous_id.prodMk continuous_const)
  have hR : Continuous R := hRR.comp (continuous_id.prodMk continuous_const)
  have hP : Continuous (fun z : Torus2 × Torus2 => P z.1 z.2) :=
    (hR.comp continuous_snd).clm_comp hM
  have hC : Continuous C := by
    simpa only [C, setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (f := P) (s := univ) hP isCompact_univ
  have hEq : A = C := by
    apply eq_of_continuous_and_smooth_row_tests hA hC
    intro φ hφ
    have hcφ := continuous_of_continuous_comp_torusProj hφ.continuous
    obtain ⟨u, hu, _, huRep⟩ := hp.2 s ⟨hs, (hsr.trans hrt).trans_le ht⟩ φ hφ
    have hprop := hProp hu x
    have hIP (y : Torus2) : Integrable (P y) volume := by
      have hpc : Continuous (P y) :=
        hP.comp (continuous_const.prodMk continuous_id :
          Continuous (fun z : Torus2 => (y, z)))
      exact hpc.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hMφ (z : Torus2) : Integrable (fun y => p s y r z (φ y)) volume :=
      ((hM.comp (continuous_id.prodMk continuous_const)).clm_apply hcφ)
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hswap : Integrable (fun yz : Torus2 × Torus2 => P yz.1 yz.2 (φ yz.1))
        ((volume : Measure Torus2).prod volume) :=
      (hP.clm_apply (hcφ.comp continuous_fst)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    calc
      (∫ y, A y (φ y)) = u t x := (huRep t ⟨hsr.trans hrt, ht⟩ x).symm
      _ = ∫ z, R z (u r z) := hprop.symm
      _ = ∫ z, ∫ y, P y z (φ y) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => by
          change R z (u r z) = ∫ y, P y z (φ y)
          rw [huRep r ⟨hsr, hrt.le.trans ht⟩ z]
          simpa only [P, ContinuousLinearMap.comp_apply] using
            ((R z).integral_comp_comm (hMφ z)).symm
      _ = ∫ y, ∫ z, P y z (φ y) := (integral_integral_swap hswap).symm
      _ = ∫ y, C y (φ y) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          change (∫ z, P y z (φ y)) = (∫ z, P y z) (φ y)
          exact (ContinuousLinearMap.integral_apply (hIP y) (φ y)).symm
  exact congrFun hEq y

variable {n : ℕ} {𝔨 V E : Type*}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual scalar covariant heat kernel composes across a positive intermediate time. -/
theorem isCovHeatKernel_comp
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T s r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p)
    (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ × (Fin 2 → ℝ) => B u.1 (torusProj u.2))
      (Icc r T ×ˢ univ)) (y x : Torus2) :
    p s y t x = ∫ z, (p r z t x).comp (p s y r z) :=
  fundamental_kernel_comp hp hs hsr hrt ht
    (fun hu => integral_covHeatKernel_apply_classical_eq act hskew
      hp hsr.le (hs.trans hsr) hrt ht hB hu) y x

/-- The actual one-form curvature heat kernel composes across a positive intermediate time. -/
theorem isCovHeatKernelCurv_comp
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T s r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ × (Fin 2 → ℝ) => B u.1 (torusProj u.2))
      (Icc r T ×ˢ univ)) (y x : Torus2) :
    q s y t x = ∫ z, (q r z t x).comp (q s y r z) :=
  fundamental_kernel_comp hq hs hsr hrt ht
    (fun hu => integral_covHeatKernelCurv_apply_classical_eq S act hskew
      hq hsr.le (hs.trans hsr) hrt ht hB hu) y x

/-- Composition for the canonical adjoint-carrier curvature kernel of a Yang–Mills flow. -/
theorem isCovHeatKernelCurv_bracket_comp
    (S : YMHSetting n 𝔨 V) {T s r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔨 →L[ℝ] OneFormVal 𝔨}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T) (y x : Torus2) :
    q s y t x = ∫ z, (q r z t x).comp (q s y r z) := by
  have hSmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : ℝ × (Fin 2 → ℝ) => B u.1 (torusProj u.2)) (Icc r T ×ˢ univ) :=
    hB.1.mono fun _ hu => ⟨⟨(hs.trans hsr).trans_le hu.1.1, hu.1.2⟩, hu.2⟩
  exact isCovHeatKernelCurv_comp S S.bracket S.inner_bracket_left hq hs hsr hrt ht hSmooth y x

private theorem continuous_kernel_composition_row
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T s t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (x : Torus2) :
    Continuous (fun z => p s z t x) :=
  (continuous_fundamentalSol_spatial_pair hp hs hst ht).comp
    (continuous_id.prodMk continuous_const)

private theorem continuous_kernel_composition_column
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T s t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (y : Torus2) :
    Continuous (fun z => p s y t z) :=
  (continuous_fundamentalSol_spatial_pair hp hs hst ht).comp
    (continuous_const.prodMk continuous_id)

private theorem adjoint_apply_integral_comp
    {L M : Torus2 → W →L[ℝ] W} (hL : Continuous L) (hM : Continuous M) (w : W) :
    (∫ z, (L z).comp (M z)).adjoint w = ∫ z, (M z).adjoint ((L z).adjoint w) := by
  let P (z : Torus2) := (L z).comp (M z)
  let U (z : Torus2) := (M z).adjoint ((L z).adjoint w)
  have hp : Continuous P := hL.clm_comp hM
  have hLw : Continuous (fun z => (L z).adjoint w) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp hL).clm_apply continuous_const
  have hu : Continuous U :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp hM).clm_apply hLw
  have hpInt : Integrable P volume :=
    hp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have huInt : Integrable U volume :=
    hu.integrable_of_hasCompactSupport (.of_compactSpace _)
  apply ext_inner_right ℝ
  intro v
  have hpv : Integrable (fun z => P z v) volume :=
    (hp.clm_apply continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  change inner ℝ ((∫ z, P z).adjoint w) v = inner ℝ (∫ z, U z) v
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.integral_apply hpInt]
  calc
    inner ℝ w (∫ z, P z v) = ∫ z, inner ℝ w (P z v) :=
      ((innerSL ℝ w).integral_comp_comm hpv).symm
    _ = ∫ z, inner ℝ v (U z) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by
        change inner ℝ w (L z (M z v)) = inner ℝ v ((M z).adjoint ((L z).adjoint w))
        symm
        calc
          _ = inner ℝ ((M z).adjoint ((L z).adjoint w)) v := real_inner_comm _ _
          _ = inner ℝ ((L z).adjoint w) (M z v) :=
            (M z).adjoint_inner_left v ((L z).adjoint w)
          _ = _ := (L z).adjoint_inner_left (M z v) w)
    _ = inner ℝ v (∫ z, U z) := (innerSL ℝ v).integral_comp_comm huInt
    _ = _ := real_inner_comm _ _

private theorem norm_integral_evaluated_adjoint_le_sqrt_mul_sqrt
    {L M : Torus2 → W →L[ℝ] W} (hL : Continuous L) (hM : Continuous M) (w : W) :
    ‖∫ z, (M z).adjoint ((L z).adjoint w)‖ ≤
      Real.sqrt (∫ z, ‖M z‖ ^ 2) * Real.sqrt (∫ z, ‖(L z).adjoint w‖ ^ 2) := by
  let f (z : Torus2) := ‖M z‖
  let g (z : Torus2) := ‖(L z).adjoint w‖
  let U (z : Torus2) := (M z).adjoint ((L z).adjoint w)
  let A : (W →L[ℝ] W) →ₗᵢ[ℝ] W →L[ℝ] W := ContinuousLinearMap.adjoint.toLinearIsometry
  have hLw : Continuous (fun z => (L z).adjoint w) :=
    (A.continuous.comp hL).clm_apply continuous_const
  have hf : Continuous f := hM.norm
  have hg : Continuous g := hLw.norm
  have hU : Continuous U := (A.continuous.comp hM).clm_apply hLw
  have hf₂ : MemLp f (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
      ((hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  have hg₂ : MemLp g (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
      ((hg.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun z => norm_nonneg (M z)))
    (Filter.Eventually.of_forall (fun z => norm_nonneg ((L z).adjoint w))) hf₂ hg₂
  have hfg : Integrable (fun z => f z * g z) volume :=
    (hf.mul hg).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hStep : (∫ z, ‖U z‖) ≤ ∫ z, f z * g z := by
    refine integral_mono (hU.norm.integrable_of_hasCompactSupport (.of_compactSpace _)) hfg ?_
    intro z
    exact ((M z).adjoint.le_opNorm _).trans_eq
      (congrArg (· * g z) (A.norm_map (M z)))
  exact (norm_integral_le_integral_norm U).trans (hStep.trans
    (by simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using hH))

/-- The evaluated adjoint scalar kernel composes in reverse order. -/
theorem isCovHeatKernel_adjoint_comp_apply
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T s r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p)
    (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ × (Fin 2 → ℝ) => B u.1 (torusProj u.2))
      (Icc r T ×ˢ univ)) (y x : Torus2) (w : E) :
    (p s y t x).adjoint w = ∫ z, (p s y r z).adjoint ((p r z t x).adjoint w) := by
  have h := (show IsFundamentalSolOn (fun r => covLap act (B r)) T p from hp)
  rw [isCovHeatKernel_comp act hskew hp hs hsr hrt ht hB y x]
  exact adjoint_apply_integral_comp
    (continuous_kernel_composition_row h (hs.trans hsr) hrt ht x)
    (continuous_kernel_composition_column h hs hsr (hrt.le.trans ht) y) w

/-- The evaluated adjoint curvature kernel composes in reverse order on the adjoint carrier. -/
theorem isCovHeatKernelCurv_bracket_adjoint_comp_apply
    (S : YMHSetting n 𝔨 V) {T s r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔨 →L[ℝ] OneFormVal 𝔨}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T)
    (y x : Torus2) (w : OneFormVal 𝔨) :
    (q s y t x).adjoint w = ∫ z, (q s y r z).adjoint ((q r z t x).adjoint w) := by
  have h := (show IsFundamentalSolOn (fun r => covLapCurv S S.bracket (B r)) T q from hq)
  rw [isCovHeatKernelCurv_bracket_comp S hB hq hs hsr hrt ht y x]
  exact adjoint_apply_integral_comp
    (continuous_kernel_composition_row h (hs.trans hsr) hrt ht x)
    (continuous_kernel_composition_column h hs hsr (hrt.le.trans ht) y) w

/-- The two positive-time factors in adjoint curvature composition are controlled
separately in spatial L². -/
theorem norm_isCovHeatKernelCurv_bracket_adjoint_le_sqrt_mul_sqrt
    (S : YMHSetting n 𝔨 V) {T s r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔨 →L[ℝ] OneFormVal 𝔨}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T)
    (y x : Torus2) (w : OneFormVal 𝔨) :
    ‖(q s y t x).adjoint w‖ ≤
      Real.sqrt (∫ z, ‖q s y r z‖ ^ 2) * Real.sqrt (∫ z, ‖(q r z t x).adjoint w‖ ^ 2) := by
  have h := (show IsFundamentalSolOn (fun r => covLapCurv S S.bracket (B r)) T q from hq)
  rw [isCovHeatKernelCurv_bracket_adjoint_comp_apply S hB hq hs hsr hrt ht y x w]
  exact norm_integral_evaluated_adjoint_le_sqrt_mul_sqrt
    (continuous_kernel_composition_row h (hs.trans hsr) hrt ht x)
    (continuous_kernel_composition_column h hs hsr (hrt.le.trans ht) y) w

section MixedRowMidpoint

open Filter
open scoped ContDiff Topology

private abbrev MidpointSpace := Fin 2 → ℝ

private noncomputable abbrev midpointLift {F : Type*} (f : Torus2 → ℝ → Torus2 → F)
    (p : ℝ × MidpointSpace × MidpointSpace) : F :=
  f (torusProj p.2.2) p.1 (torusProj p.2.1)

private theorem midpoint_continuousOn_of_lift {P F : Type*}
    [TopologicalSpace P] [TopologicalSpace F] {U : Set P} {f : P → Torus2 → F}
    (hf : ContinuousOn (fun p : P × MidpointSpace => f p.1 (torusProj p.2)) (U ×ˢ univ)) :
    ContinuousOn (fun p : P × Torus2 => f p.1 p.2) (U ×ˢ univ) := by
  have hπ : IsOpenQuotientMap (Prod.map (id : P → P) torusProj) :=
    IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  rw [continuousOn_iff_continuous_domRestrict]
  exact (hπ.restrictPreimage (U ×ˢ univ)).continuous_comp_iff.mp
    (continuousOn_iff_continuous_domRestrict.mp hf)

private theorem midpoint_hasDerivWithinAt_integral {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {J : Set ℝ} (hJ : Convex ℝ J) {a : ℝ} (ha : a ∈ J)
    {f D : ℝ → Torus2 → F} (hf : ∀ b ∈ J, Continuous (f b))
    (hD : ContinuousOn (fun p : ℝ × Torus2 => D p.1 p.2) (J ×ˢ univ))
    (hd : ∀ b ∈ J, ∀ z, HasDerivWithinAt (fun c => f c z) (D b z) J b) :
    HasDerivWithinAt (fun b => ∫ z, f b z) (∫ z, D a z) J a := by
  have hDa : Continuous (D a) :=
    hD.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ha, mem_univ _⟩)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hDa.continuousOn
  have hbound : ∀ᶠ b in 𝓝[J] a, ∀ z, ‖D b z‖ < C + 1 := by
    have hloc (z : Torus2) : ∀ᶠ p in (𝓝[J] a) ×ˢ 𝓝 z, ‖D p.1 p.2‖ < C + 1 := by
      rw [← nhdsWithin_univ z, ← nhdsWithin_prod_eq]
      exact (hD (a, z) ⟨ha, mem_univ _⟩).norm.eventually_lt continuousWithinAt_const
        ((hC z (mem_univ _)).trans_lt (lt_add_one C))
    have hprod := (isCompact_univ (X := Torus2)).mem_prod_nhdsSet_of_forall
      (s := {p : ℝ × Torus2 | ‖D p.1 p.2‖ < C + 1}) (fun z _ => hloc z)
    simpa using (Filter.Eventually.curry hprod).mono (fun _ h => h.self_of_nhdsSet)
  obtain ⟨ε, hε, hεD⟩ := Metric.mem_nhdsWithin_iff.mp hbound
  let S := J ∩ Metric.ball a ε
  have haS : a ∈ S := ⟨ha, Metric.mem_ball_self hε⟩
  have hS : ∀ᶠ b in 𝓝[J \ {a}] a, b ∈ S :=
    (nhdsWithin_mono _ sdiff_subset) (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ hε))
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hInt (b : ℝ) (hb : b ∈ J) : Integrable (f b) volume :=
    (hf b hb).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure Torus2)) (l := 𝓝[J \ {a}] a)
    (F := fun b z => slope (fun c => f c z) a b) (f := D a) (fun _ => C + 1)
    (hS.mono fun b hb => by
      rw [show (fun z => slope (fun c => f c z) a b) =
        fun z => (b - a)⁻¹ • (f b z - f a z) from funext fun _ => slope_def_module _ _ _]
      exact ((hf b hb.1).sub (hf a ha)).const_smul _ |>.aestronglyMeasurable)
    (hS.mono fun b hb => Eventually.of_forall fun z => by
      have hmv := (hJ.inter (convex_ball a ε)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun c => f c z) (f' := fun c => D c z) (s := S)
        (fun c hc => (hd c hc.1 z).mono inter_subset_left)
        (fun c hc => (hεD ⟨hc.2, hc.1⟩ z).le) haS hb
      rw [slope_def_module, norm_smul, norm_inv]
      calc
        _ ≤ ‖b - a‖⁻¹ * ((C + 1) * ‖b - a‖) :=
          mul_le_mul_of_nonneg_left hmv (by positivity)
        _ = (C + 1) * (‖b - a‖ * ‖b - a‖⁻¹) := by ring
        _ ≤ C + 1 := by
          by_cases h : ‖b - a‖ = 0
          · have hC₀ := (norm_nonneg (D a z)).trans (hC z (mem_univ _))
            simp only [h, zero_mul, mul_zero]
            linarith
          · rw [mul_inv_cancel₀ h, mul_one])
    (integrable_const _) (Eventually.of_forall fun z =>
      hasDerivWithinAt_iff_tendsto_slope.mp (hd a ha z))
  refine hlim.congr' (hS.mono fun b hb => ?_)
  simp only [slope_def_module, integral_smul, integral_sub (hInt b hb.1) (hInt a ha)]

private theorem midpoint_lift_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I J : Set ℝ} {f : Torus2 → ℝ → Torus2 → F}
    (hf : DifferentiableOn ℝ (midpointLift f) (I ×ˢ univ))
    {line : ℝ → ℝ × MidpointSpace} {v : ℝ × MidpointSpace} {a : ℝ} (ha : a ∈ J)
    (hl : HasDerivAt line v a) (hmap : ∀ b ∈ J, (line b).1 ∈ I) (η : MidpointSpace) :
    HasDerivWithinAt (fun b => f (torusProj η) (line b).1 (torusProj (line b).2))
      (fderivWithin ℝ (midpointLift f) (I ×ˢ univ) ((line a).1, (line a).2, η)
        (v.1, v.2, 0)) J a := by
  have h := (hf ((line a).1, (line a).2, η) ⟨hmap a ha, mem_univ _⟩).hasFDerivWithinAt
  have h₁ : HasDerivAt (fun b => (line b).1) v.1 a := by
    simpa using hl.hasFDerivAt.fst.hasDerivAt
  have h₂ : HasDerivAt (fun b => (line b).2) v.2 a := by
    simpa using hl.hasFDerivAt.snd.hasDerivAt
  have hmap' : MapsTo (fun b => ((line b).1, (line b).2, η)) J (I ×ˢ univ) :=
    fun b hb => ⟨hmap b hb, mem_univ _⟩
  exact h.comp_hasDerivWithinAt a
    (HasDerivAt.prodMk h₁ (HasDerivAt.prodMk h₂ (hasDerivAt_const a η))).hasDerivWithinAt hmap'

private theorem midpoint_torus_line (ξ : MidpointSpace) (i : Fin 2) (a : ℝ) :
    torusProj (ξ + a • Pi.single i 1) =
      torusProj ξ + Pi.single i (a : AddCircle (2 * Real.pi)) := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [torusProj]
  · simp [torusProj, hj]

private theorem midpoint_contDiffOn_word {𝔤 F : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (act : 𝔤 →ₗ[ℝ] F →ₗ[ℝ] F) {B : ℝ → Torus2 → OneFormVal 𝔤} {I : Set ℝ} {T : ℝ}
    (hI : UniqueDiffOn ℝ I) (hsub : I ⊆ Ioc 0 T) (hnear : ∀ a ∈ I, I ∈ 𝓝[Ioc 0 T] a)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × MidpointSpace => B p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    {f : Torus2 → ℝ → Torus2 → F} (hf : ContDiffOn ℝ (⊤ : ℕ∞) (midpointLift f) (I ×ˢ univ))
    (w : List (Option (Fin 2))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (midpointLift (fun z => spaceTimeDerivativeWord act B T (f z) w))
      (I ×ˢ univ) := by
  induction w with
  | nil => exact hf
  | cons a w ih =>
    let u := fun z => spaceTimeDerivativeWord act B T (f z) w
    change ContDiffOn ℝ (⊤ : ℕ∞) (midpointLift u) (I ×ˢ univ) at ih
    have hD := ih.fderivWithin (m := (⊤ : ℕ∞)) (hI.prod uniqueDiffOn_univ) (by simp)
    have hdiff := ih.differentiableOn (by simp)
    cases a with
    | none =>
      apply ((ContinuousLinearMap.apply ℝ F (1, 0, 0)).contDiff.comp_contDiffOn hD).congr
      rintro ⟨a, ξ, η⟩ ha
      have hline : HasDerivAt (fun b : ℝ => (b, ξ)) (1, 0) a :=
        HasDerivAt.prodMk (hasDerivAt_id' a) (hasDerivAt_const a ξ)
      have h := midpoint_lift_line hdiff ha.1 hline (fun _ hb => hb) η
      exact (h.mono_of_mem_nhdsWithin (hnear a ha.1)).derivWithin
        (uniqueDiffOn_Ioc 0 T a (hsub ha.1))
    | some i =>
      have hP := (ContinuousLinearMap.apply ℝ F (0, Pi.single i 1, 0)).contDiff.comp_contDiffOn hD
      have hBi : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × MidpointSpace × MidpointSpace =>
          B p.1 (torusProj p.2.1) i) (I ×ˢ univ) :=
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn hB).comp
          (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
          (fun p hp => ⟨hsub hp.1, mem_univ p.2.1⟩)
      apply (hP.add ((act.toContinuousBilinearMap.contDiff.comp_contDiffOn hBi).clm_apply ih)).congr
      rintro ⟨a, ξ, η⟩ ha
      have hline : HasDerivAt (fun b : ℝ => (a, ξ + b • Pi.single i (1 : ℝ)))
          (0, Pi.single i 1) 0 :=
        HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) a)
          (by simpa only [one_smul] using
            (((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add ξ))
      have h := midpoint_lift_line hdiff (mem_univ (0 : ℝ)) hline (fun _ _ => ha.1) η
      rw [hasDerivWithinAt_univ, zero_smul, add_zero] at h
      change torusPartial i (u (torusProj η) a) (torusProj ξ) + _ = _
      rw [torusPartial, ← show (fun b : ℝ => u (torusProj η) a
          (torusProj (ξ + b • Pi.single i 1))) = _ from funext fun b =>
            congrArg (u (torusProj η) a) (midpoint_torus_line ξ i b), h.deriv]
      rfl

private theorem midpoint_continuous_slice {F : Type*} [TopologicalSpace F]
    {I : Set ℝ} {f : Torus2 → ℝ → Torus2 → F}
    (hf : ContinuousOn (midpointLift f) (I ×ˢ univ)) {a : ℝ} (ha : a ∈ I) (x : Torus2) :
    Continuous (fun z => f z a x) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  exact continuous_of_continuous_comp_torusProj
    (hf.comp_continuous (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      (fun _ => ⟨ha, mem_univ _⟩))

private theorem midpoint_derivative_integral_line {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {I J : Set ℝ} (hI : UniqueDiffOn ℝ I) (hJ : Convex ℝ J) (hJu : UniqueDiffOn ℝ J)
    {f : Torus2 → ℝ → Torus2 → F} (hf : ContDiffOn ℝ (⊤ : ℕ∞) (midpointLift f) (I ×ˢ univ))
    {L : Torus2 → F →L[ℝ] F} (hL : Continuous L)
    {line : ℝ → ℝ × MidpointSpace} {v : ℝ × MidpointSpace}
    (hl : ∀ b, HasDerivAt line v b) (hmap : ∀ b ∈ J, (line b).1 ∈ I) {a : ℝ} (ha : a ∈ J) :
    let g (b : ℝ) (z : Torus2) := f z (line b).1 (torusProj (line b).2)
    let D (b : ℝ) (z : Torus2) := L z (derivWithin (fun c => g c z) J b)
    HasDerivWithinAt (fun b => ∫ z, L z (g b z)) (∫ z, D a z) J a ∧ Continuous (D a) := by
  intro g D
  have hdiff (b : ℝ) (hb : b ∈ J) (z : Torus2) :
      HasDerivWithinAt (fun c => g c z) (derivWithin (fun c => g c z) J b) J b := by
    obtain ⟨η, rfl⟩ := torusProj_surjective z
    have hd := midpoint_lift_line (hf.differentiableOn (by simp)) hb (hl b) hmap η
    exact hd.differentiableWithinAt.hasDerivWithinAt
  have hDlift := (ContinuousLinearMap.apply ℝ F (v.1, v.2, 0)).continuous.comp_continuousOn
    (hf.fderivWithin (m := (⊤ : ℕ∞)) (hI.prod uniqueDiffOn_univ) (by simp)).continuousOn
  have hline : Continuous line := continuous_iff_continuousAt.mpr fun b => (hl b).continuousAt
  have hD : ContinuousOn (fun p : ℝ × Torus2 => D p.1 p.2) (J ×ˢ univ) := by
    apply midpoint_continuousOn_of_lift
    have hmap' : MapsTo (fun p : ℝ × MidpointSpace => ((line p.1).1, (line p.1).2, p.2))
        (J ×ˢ univ) (I ×ˢ univ) := fun p hp => ⟨hmap p.1 hp.1, mem_univ _⟩
    have hDline := hDlift.comp ((hline.fst.comp continuous_fst).prodMk
      ((hline.snd.comp continuous_fst).prodMk continuous_snd)).continuousOn hmap'
    have hLlift : Continuous (fun p : ℝ × MidpointSpace => L (torusProj p.2)) :=
      hL.comp (torusProj_isOpenQuotientMap.continuous.comp continuous_snd)
    apply (hLlift.continuousOn.clm_apply hDline).congr
    intro p hp
    have hd := midpoint_lift_line (hf.differentiableOn (by simp)) hp.1 (hl p.1) hmap p.2
    exact congrArg (L (torusProj p.2)) (hd.derivWithin (hJu p.1 hp.1))
  refine ⟨midpoint_hasDerivWithinAt_integral hJ ha (fun b hb =>
    hL.clm_apply (midpoint_continuous_slice hf.continuousOn (hmap b hb) _)) hD (fun b hb z =>
      (L z).hasFDerivAt.comp_hasDerivWithinAt b (hdiff b hb z)), ?_⟩
  exact hD.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ha, mem_univ _⟩)

private theorem midpoint_word_integral {𝔤 F : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (act : 𝔤 →ₗ[ℝ] F →ₗ[ℝ] F) {B : ℝ → Torus2 → OneFormVal 𝔤} {I : Set ℝ} {T : ℝ}
    (hI : Convex ℝ I) (hIu : UniqueDiffOn ℝ I) (hsub : I ⊆ Ioc 0 T)
    (hnear : ∀ a ∈ I, I ∈ 𝓝[Ioc 0 T] a)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × MidpointSpace => B p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    {f : Torus2 → ℝ → Torus2 → F} (hf : ContDiffOn ℝ (⊤ : ℕ∞) (midpointLift f) (I ×ˢ univ))
    {L : Torus2 → F →L[ℝ] F} (hL : Continuous L)
    (hact : ∀ z (X : 𝔤) (U : F), act X (L z U) = L z (act X U))
    {u : ℝ → Torus2 → F} (hu : ∀ a ∈ I, ∀ x, u a x = ∫ z, L z (f z a x))
    (w : List (Option (Fin 2))) : ∀ a ∈ I, ∀ x,
    spaceTimeDerivativeWord act B T u w a x =
      ∫ z, L z (spaceTimeDerivativeWord act B T (f z) w a x) := by
  induction w with
  | nil => exact hu
  | cons j w ih =>
    intro a ha x
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    let x := torusProj ξ
    let g := fun z => spaceTimeDerivativeWord act B T (f z) w
    let U := spaceTimeDerivativeWord act B T u w
    have hg := midpoint_contDiffOn_word act hIu hsub hnear hB hf w
    change ContDiffOn ℝ (⊤ : ℕ∞) (midpointLift g) (I ×ˢ univ) at hg
    cases j with
    | none =>
      have hline (b : ℝ) : HasDerivAt (fun c : ℝ => (c, ξ)) (1, 0) b :=
        HasDerivAt.prodMk (hasDerivAt_id' b) (hasDerivAt_const b ξ)
      have hmap : ∀ b ∈ I, ((b, ξ) : ℝ × MidpointSpace).1 ∈ I := fun _ hb => hb
      have hder := (midpoint_derivative_integral_line hIu hI hIu hg hL hline hmap ha).1
      have hunique := uniqueDiffOn_Ioc 0 T a (hsub ha)
      have heq : EqOn (fun b => U b x) (fun b => ∫ z, L z (g z b x)) I :=
        fun b hb => ih b hb x
      change derivWithin (fun b => U b x) (Ioc 0 T) a =
        ∫ z, L z (derivWithin (fun b => g z b x) (Ioc 0 T) a)
      rw [((hder.congr heq (heq ha)).mono_of_mem_nhdsWithin (hnear a ha)).derivWithin hunique]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        obtain ⟨η, rfl⟩ := torusProj_surjective z
        have hd := midpoint_lift_line (hg.differentiableOn (by simp)) ha (hline a) hmap η
        exact congrArg _ (derivWithin_of_mem_nhdsWithin (hnear a ha) hunique
          hd.differentiableWithinAt).symm
    | some i =>
      let line (b : ℝ) := (a, ξ + b • Pi.single i (1 : ℝ))
      have hline (b : ℝ) : HasDerivAt line (0, Pi.single i 1) b :=
        HasDerivAt.prodMk (hasDerivAt_const b a) (by simpa only [one_smul] using
          (((hasDerivAt_id' b).smul_const (Pi.single i (1 : ℝ))).const_add ξ))
      have hmap : ∀ b ∈ (univ : Set ℝ), (line b).1 ∈ I := fun _ _ => ha
      obtain ⟨hder, hcont⟩ := midpoint_derivative_integral_line hIu (convex_univ (𝕜 := ℝ))
        uniqueDiffOn_univ hg hL hline hmap (mem_univ (0 : ℝ))
      simp only [line, midpoint_torus_line, hasDerivWithinAt_univ, derivWithin_univ] at hder hcont
      change covD act (B a) i (U a) x = ∫ z, L z (covD act (B a) i (g z a) x)
      have heq : U a = fun y => ∫ z, L z (g z a y) := funext (ih a ha)
      let A := (act (B a x i)).toContinuousLinearMap
      have hF : Continuous (fun z => L z (g z a x)) :=
        hL.clm_apply (midpoint_continuous_slice hg.continuousOn ha x)
      have hP : Continuous (fun z => L z (torusPartial i (g z a) x)) := hcont
      have hInt : Integrable (fun z => L z (g z a x)) volume :=
        hF.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hpartial : torusPartial i (fun y => ∫ z, L z (g z a y)) x =
          ∫ z, L z (torusPartial i (g z a) x) := hder.deriv
      rw [covD, heq]
      change torusPartial i (fun y => ∫ z, L z (g z a y)) x + A (∫ z, L z (g z a x)) = _
      rw [hpartial, ← A.integral_comp_comm hInt,
        ← integral_add (hP.integrable_of_hasCompactSupport (.of_compactSpace _))
          (A.integrable_comp hInt)]
      exact integral_congr_ae (Eventually.of_forall fun z => by
        change _ + act (B a x i) (L z (g z a x)) = L z (_ + _)
        rw [map_add, hact])

variable {𝔤 : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]

/-- TeX L4736–4741 and L4869–4890. Differentiate the midpoint composition on positive-gap
neighborhoods, keeping the midpoint fixed and using a left derivative at the final time. -/
theorem mixedKernelRow_eq_integral_midpoint (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {K : OperatorKernel E} {B : ℝ → Torus2 → OneFormVal 𝔤} {T s r t : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    (hK : IsPositiveGapSmooth K T)
    (hcomp : ∀ {a b c : ℝ}, 0 < a → a < b → b < c → c ≤ T →
      ∀ x y : Torus2, K a y c x = ∫ z, (K b z c x).comp (K a y b z))
    (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T)
    (w : List (Option (Fin 2))) (v : List (Fin 2)) {d : ℕ} (hd : d ≤ 1) (y x : Torus2) :
    (Integrable fun z : Torus2 =>
      (mixedKernelRow act B K T w [] 0 r z t x).comp (mixedKernelRow act B K T [] v d s y r z)) ∧
    mixedKernelRow act B K T w v d s y t x =
      ∫ z : Torus2,
        (mixedKernelRow act B K T w [] 0 r z t x).comp
          (mixedKernelRow act B K T [] v d s y r z) := by
  -- The fixed order bound is unused by the word induction.
  have _ := hd
  let c := ContinuousLinearMap.compL ℝ E E E
  let f (z : Torus2) := K r z
  let g (z : Torus2) (a : ℝ) (b : Torus2) := K a b r z
  have hr := hs.trans hsr
  have hrT := hrt.trans_le ht
  have hfs : ContDiffOn ℝ (⊤ : ℕ∞) (midpointLift f) (Ioc r T ×ˢ univ) :=
    hK.comp (contDiff_const.prodMk ((contDiff_snd.comp contDiff_snd).prodMk
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))).contDiffOn
      (fun _ hp => ⟨hr, hp.1.1, hp.1.2⟩)
  have hgs : ContDiffOn ℝ (⊤ : ℕ∞) (midpointLift g) (Ioo 0 r ×ˢ univ) :=
    hK.comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)))).contDiffOn
      (fun _ hp => ⟨hp.1.1, hp.1.2, hrT.le⟩)
  have hsubT : Ioc r T ⊆ Ioc 0 T := fun _ ha => ⟨hr.trans ha.1, ha.2⟩
  have hsubS : Ioo 0 r ⊆ Ioc 0 T := fun _ ha => ⟨ha.1, ha.2.le.trans hrT.le⟩
  have hnearT : ∀ a ∈ Ioc r T, Ioc r T ∈ 𝓝[Ioc 0 T] a := by
    intro a ha
    exact mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds ha.1))
      (fun _ hb => ⟨hb.2, hb.1.2⟩)
  have hnearS : ∀ a ∈ Ioo 0 r, Ioo 0 r ∈ 𝓝[Ioc 0 T] a := fun a ha =>
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ha)
  let F (z : Torus2) := spaceTimeDerivativeWord (kernelTerminalAction act) B T (f z) w t x
  let sw := List.replicate d none ++ v.map some
  have hF : Continuous F := midpoint_continuous_slice
    (midpoint_contDiffOn_word (kernelTerminalAction act) (uniqueDiffOn_Ioc r T) hsubT hnearT
      hB hfs w).continuousOn (show t ∈ Ioc r T from ⟨hrt, ht⟩) x
  have hterm (a : ℝ) (ha : a ∈ Ioo 0 r) (b : Torus2) :
      spaceTimeDerivativeWord (kernelTerminalAction act) B T (K a b) w t x =
        ∫ z, (F z).comp (g z a b) := by
    have hg := midpoint_continuous_slice hgs.continuousOn ha b
    exact midpoint_word_integral (kernelTerminalAction act) (convex_Ioc r T)
      (uniqueDiffOn_Ioc r T) hsubT hnearT hB hfs (c.flip.continuous.comp hg)
      (fun z X U => (ContinuousLinearMap.comp_assoc _ _ _).symm)
      (fun _ hb x' => hcomp ha.1 ha.2 hb.1 hb.2 x' b) w t ⟨hrt, ht⟩ x
  have hsource := midpoint_word_integral (kernelSourceAction act) (convex_Ioo 0 r)
    (uniqueDiffOn_Ioo 0 r) hsubS hnearS hB hgs (c.continuous.comp hF)
    (fun z X U => ContinuousLinearMap.comp_assoc _ _ _) hterm sw s ⟨hs, hsr⟩ y
  have hG := midpoint_continuous_slice
    (midpoint_contDiffOn_word (kernelSourceAction act) (uniqueDiffOn_Ioo 0 r) hsubS hnearS
      hB hgs sw).continuousOn (show s ∈ Ioo 0 r from ⟨hs, hsr⟩) y
  exact ⟨(hF.clm_comp hG).integrable_of_hasCompactSupport (.of_compactSpace _), hsource⟩

end MixedRowMidpoint

end YangMillsGlobal.Proofs
