/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.CovariantGradientLocalization
public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantSmoothing

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.Heat.CovariantIntegralCalculus
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Spatial bounds for the scalar covariant heat operator

The mass-one bound and the integrated first derivative estimate are the
positive-lag spatial inputs to the weighted Duhamel estimate.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal

open Proofs

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem continuous_covHeatKernel_row
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T s t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsFundamentalSolOn L T p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (x : Torus2) :
    Continuous (fun y => p s y t x) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  apply continuous_of_continuous_comp_torusProj
  let h (y : Fin 2 → ℝ) := (s, y, t, ξ)
  have hh : Continuous h :=
    continuous_const.prodMk (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  exact continuousOn_univ.mp (hp.1.continuousOn.comp hh.continuousOn
    (fun _ _ => ⟨hs, hst, ht⟩))

/-- The actual scalar covariant heat operator contracts the supremum norm
on each strictly positive lag. -/
theorem integrable_and_norm_integral_covHeatKernel_apply_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (g : C(Torus2, E)) (x : Torus2) :
    Integrable (fun y => p s y t x (g y)) volume ∧ ‖∫ y, p s y t x (g y)‖ ≤ ‖g‖ := by
  have hF : IsFundamentalSolOn (fun r => covLap act (B r)) T p := hp
  have hRow := (continuous_covHeatKernel_row hF hs hst ht x).clm_apply g.continuous
  let K (y : Torus2) := torusHeatKernel (t - s) (x - y)
  have hLag : 0 < t - s := sub_pos.mpr hst
  have hK : Continuous K :=
    (continuous_torusHeatKernel hLag).comp (continuous_const.sub continuous_id)
  have hB₁ : ∀ r ∈ Ioo s t, ContDiff ℝ 1 (B r ∘ torusProj) := fun r hr =>
    contDiff_torusLift_slice (hB.1.of_le (by simp)) ⟨hs.trans hr.1, hr.2.le.trans ht⟩
  have hPoint (y : Torus2) : ‖p s y t x (g y)‖ ≤ ‖g‖ * K y := by
    calc
      _ ≤ ‖p s y t x‖ * ‖g y‖ := (p s y t x).le_opNorm _
      _ ≤ K y * ‖g‖ :=
        mul_le_mul (norm_isCovHeatKernel_le_torusHeatKernel_of_skew
          act hSkew hp hs hst ht hB₁ y x) (g.norm_coe_le_norm y) (norm_nonneg _)
          (torusHeatKernel_pos hLag _).le
      _ = _ := mul_comm _ _
  refine ⟨hRow.integrable_of_hasCompactSupport (.of_compactSpace _), ?_⟩
  calc
    _ ≤ ∫ y, ‖g‖ * K y :=
      norm_integral_le_of_norm_le
        ((hK.const_mul ‖g‖).integrable_of_hasCompactSupport (.of_compactSpace _))
        (Eventually.of_forall hPoint)
    _ = _ := by
      rw [integral_const_mul]
      change ‖g‖ * (∫ y, torusHeatKernel (t - s) (x - y)) = ‖g‖
      rw [integral_sub_left_eq_self (torusHeatKernel (t - s)) volume x,
        integral_torusHeatKernel hLag, mul_one]

omit [FiniteDimensional ℝ E] in
private theorem continuous_terminalPartial_apply_pair
    {K : Torus2 → Torus2 → E →L[ℝ] E}
    (hK : ContDiff ℝ 1
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => K (torusProj p.1) (torusProj p.2)))
    (g : C(Torus2, E)) (j : Fin 2) :
    Continuous (fun q : Torus2 × Torus2 => torusPartial j (fun z => K q.1 z (g q.1)) q.2) := by
  apply (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  let lift (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := K (torusProj p.1) (torusProj p.2)
  let e : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (0, Pi.single j 1)
  have hD := (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) e).continuous.comp
    (contDiff_one_iff_fderiv.mp hK).2
  apply (hD.clm_apply (g.continuous.comp
    (torusProj_isOpenQuotientMap.continuous.comp continuous_fst))).congr
  intro p
  have hLine := (hK.differentiable (by simp) p).hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
  have hApply := (ContinuousLinearMap.apply ℝ E (g (torusProj p.1))).hasFDerivAt.comp p.2 hLine
  change HasFDerivAt ((fun z => K (torusProj p.1) z (g (torusProj p.1))) ∘ torusProj) _ p.2
    at hApply
  change fderiv ℝ lift p e (g (torusProj p.1)) =
    torusPartial j (fun z => K (torusProj p.1) z (g (torusProj p.1))) (torusProj p.2)
  rw [torusPartial_torusProj hApply.differentiableAt, hApply.fderiv]
  rfl

/-- The terminal gradient of the actual scalar covariant kernel has an
integrable action on continuous data, with one inverse square root of
the lag after spatial integration. -/
theorem exists_integrable_and_norm_integral_covHeatKernelGradient_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (g : C(Torus2, E)) (x : Torus2),
      let G (y : Torus2) := covariantGradient act (B t) (fun z => p s y t z (g y)) x
      Integrable G volume ∧ ‖∫ y, G y‖ ≤
        C * (1 + 2 * ‖act.toContinuousBilinearMap‖ *
          Real.sqrt (weightedCurvature01L2Sq S B s t)) * ‖g‖ / Real.sqrt (t - s) := by
  obtain ⟨C, hC, hGrad⟩ :=
    exists_norm_covariantGradient_isCovHeatKernel_le_gaussian_weightedCurvature01L2
      (n := n) (𝔨 := 𝔤) (E := E) (V := V)
  refine ⟨32 * Real.pi * C, by positivity, ?_⟩
  intro S act hAct hSkew s t T B hB p hp hs hst ht hLag g x G
  have hF : IsFundamentalSolOn (fun r => covLap act (B r)) T p := hp
  have hK : ContDiff ℝ 1 (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      p s (torusProj z.1) t (torusProj z.2)) :=
    (hF.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
      (fun _ => ⟨hs, hst, ht⟩)).of_le (by simp)
  have hRow := (continuous_covHeatKernel_row hF hs hst ht x).clm_apply g.continuous
  have hD (j : Fin 2) : Continuous (fun y => covD act (B t) j
      (fun z => p s y t z (g y)) x) := by
    exact ((continuous_terminalPartial_apply_pair (K := fun y z => p s y t z) hK g j).comp
      (continuous_id.prodMk continuous_const)).add
      ((act (B t x j)).toContinuousLinearMap.continuous.comp hRow)
  have hG : Continuous G :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => E)).comp (continuous_pi hD)
  let d := t - s
  let M := 1 + 2 * ‖act.toContinuousBilinearMap‖ * Real.sqrt (weightedCurvature01L2Sq S B s t)
  let D := C * M * ‖g‖ / (d * Real.sqrt d)
  let η (y : Torus2) := Real.exp (-dist x y ^ 2 / (16 * d))
  have hd : 0 < d := sub_pos.mpr hst
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
  have hη : Continuous η :=
    Real.continuous_exp.comp (((continuous_const.dist continuous_id).pow 2).neg.div_const _)
  have hPoint (y : Torus2) : ‖G y‖ ≤ D * η y := by
    have h := hGrad S act hAct hSkew hB hp hs hst ht hLag y x (g y)
    refine h.trans ?_
    dsimp only [D, η]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm y) (mul_nonneg hC.le hM))
      (Real.exp_nonneg _)
  refine ⟨hG.integrable_of_hasCompactSupport (.of_compactSpace _), ?_⟩
  calc
    _ ≤ ∫ y, D * η y :=
      norm_integral_le_of_norm_le
        ((hη.const_mul D).integrable_of_hasCompactSupport (.of_compactSpace _))
        (Eventually.of_forall hPoint)
    _ = D * ∫ y, η y := integral_const_mul _ _
    _ ≤ D * (32 * Real.pi * d) :=
      mul_le_mul_of_nonneg_left (integral_exp_neg_dist_sq_le hd x) hD₀
    _ = _ := by
      dsimp only [D]
      change C * M * ‖g‖ / (d * Real.sqrt d) * (32 * Real.pi * d) =
        (32 * Real.pi * C) * M * ‖g‖ / Real.sqrt d
      field_simp [hd.ne', (Real.sqrt_pos.2 hd).ne']

/-- At a strictly positive lag, the terminal covariant gradient of the
actual scalar heat action is the spatial integral of the terminal
covariant gradients of the kernel columns. -/
theorem covariantGradient_integral_covHeatKernel_apply
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (g : C(Torus2, E)) (x : Torus2) :
    covariantGradient act (B t) (fun z => ∫ y, p s y t z (g y)) x =
      ∫ y, covariantGradient act (B t) (fun z => p s y t z (g y)) x := by
  have hF : IsFundamentalSolOn (fun r => covLap act (B r)) T p := hp
  have hK : ContDiff ℝ 1 (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      p s (torusProj z.1) t (torusProj z.2)) :=
    (hF.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
      (fun _ => ⟨hs, hst, ht⟩)).of_le (by simp)
  have hBt : Continuous (B t) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice (f := B) hB.1 ⟨hs.trans hst, ht⟩).continuous
  let F (y z : Torus2) := p s y t z (g y)
  have hKc : Continuous (fun q : Torus2 × Torus2 => p s q.1 t q.2) := by
    apply (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
    exact hK.continuous
  have hV : Continuous (fun q : Torus2 × Torus2 => F q.1 q.2) :=
    hKc.clm_apply (g.continuous.comp continuous_fst)
  have hCov (j : Fin 2) :
      Continuous (fun q : Torus2 × Torus2 => covD act (B t) j (F q.1) q.2) := by
    have hA : Continuous (fun q : Torus2 × Torus2 =>
        act.toContinuousBilinearMap (B t q.2 j) (F q.1 q.2)) :=
      (act.toContinuousBilinearMap.continuous.comp
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp
          (hBt.comp continuous_snd))).clm_apply hV
    have hEq : (fun q : Torus2 × Torus2 => covD act (B t) j (F q.1) q.2) =
        fun q => torusPartial j (F q.1) q.2 +
          act.toContinuousBilinearMap (B t q.2 j) (F q.1 q.2) := by
      funext q
      rw [covD, LinearMap.toContinuousBilinearMap_apply]
    rw [hEq]
    exact (continuous_terminalPartial_apply_pair (K := fun y z => p s y t z) hK g j).add hA
  have hGint : Integrable (fun y => covariantGradient act (B t) (F y) x) volume :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => E)).comp
      (continuous_pi fun j => (hCov j).comp (continuous_id.prodMk continuous_const))
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨Mv, hMv⟩ := isCompact_univ.exists_bound_of_continuousOn hV.continuousOn
  apply PiLp.ext
  intro j
  obtain ⟨Md, hMd⟩ := isCompact_univ.exists_bound_of_continuousOn (hCov j).continuousOn
  change covD act (B t) j (fun z => ∫ y, F y z) x =
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) j (∫ y, covariantGradient act (B t) (F y) x)
  rw [← (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) j).integral_comp_comm hGint]
  refine covD_integral_of_dominated act (B t) hBt j F (fun _ => Mv) (fun _ => Md)
    ((continuous_const : Continuous fun _ : Torus2 => Mv).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    ((continuous_const : Continuous fun _ : Torus2 => Md).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (fun z => (hV.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (fun z => ((hCov j).comp (continuous_id.prodMk continuous_const)
      ).integrable_of_hasCompactSupport (.of_compactSpace _))
    (Eventually.of_forall fun y z => ⟨hMv (y, z) (mem_univ _), hMd (y, z) (mem_univ _)⟩)
    (Eventually.of_forall fun y => ?_) x
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  exact ((ContinuousLinearMap.apply ℝ E (g (torusProj η))).contDiff.comp
    (hK.comp ((contDiff_const (c := η)).prodMk contDiff_id))).differentiable (by simp)

/-- The exact scalar heat action has terminal covariant gradient of
order one inverse square root of a strictly positive lag. -/
theorem exists_norm_covariantGradient_integral_covHeatKernel_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (g : C(Torus2, E)) (x : Torus2),
      ‖covariantGradient act (B t) (fun z => ∫ y, p s y t z (g y)) x‖ ≤
        C * (1 + 2 * ‖act.toContinuousBilinearMap‖ *
          Real.sqrt (weightedCurvature01L2Sq S B s t)) * ‖g‖ / Real.sqrt (t - s) := by
  obtain ⟨C, hC, hInt⟩ := exists_integrable_and_norm_integral_covHeatKernelGradient_le
    (n := n) (𝔤 := 𝔤) (E := E) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S act hAct hSkew s t T B hB p hp hs hst ht hLag g x
  rw [covariantGradient_integral_covHeatKernel_apply S act hB hp hs hst ht g x]
  exact (hInt S act hAct hSkew hB hp hs hst ht hLag g x).2

end YangMillsGlobal
