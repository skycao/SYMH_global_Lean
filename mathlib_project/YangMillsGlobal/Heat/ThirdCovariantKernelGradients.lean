/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.HigherCurvatureKernelGradients

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Group.Integral
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.FlatHeat.Fourier
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-! # Third terminal covariant derivative of the scalar heat kernel -/

public section

namespace YangMillsGlobal

open Set MeasureTheory
open scoped ContDiff Topology

variable {𝔨 E V : Type*} {n : ℕ}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The third derivative with the first derivative direction outermost
and the final derivative direction innermost. -/
@[expose] noncomputable def covariantThirdDerivative (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (u : Torus2 → E) (x : Torus2) :
    OneFormVal (OneFormVal (OneFormVal E)) :=
  covariantHessianOneForm act A (covariantGradient act A u) x

/-- Third ordered terminal derivative as a continuous linear operator. -/
@[expose] noncomputable def covariantThirdDerivativeKernel (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (K : Torus2 → E →L[ℝ] E) (x : Torus2)
    (i j k : Fin 2) : E →L[ℝ] E :=
  covDTerminalKernel (kernelConnection act A k) k
    (fun z => covariantHessianKernel act A K z i j) x

/-- Combined source-relative curvature control for the third derivative.
The zeroth order uses weighted L². The first and second orders use weighted L¹. -/
@[expose] noncomputable def thirdTerminalCurvatureControl (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔨) (s t : ℝ) : ℝ :=
  (2 * ‖act.toContinuousBilinearMap‖) ^ 2 * weightedCurvature01L2Sq S B s t +
    curvatureHessianWindowControl S act B s t

namespace Proofs

private noncomputable abbrev thirdLift {W : Type*} (u : ℝ → Torus2 → W)
    (p : ℝ × (Fin 2 → ℝ)) : W := u p.1 (torusProj p.2)

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
/-- Coordinate k differentiates coordinate j, which differentiates i. -/
theorem covariantThirdDerivative_apply (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (u : Torus2 → E) (x : Torus2) (i j k : Fin 2) :
    covariantThirdDerivative act A u x i j k =
      covD act A k (covD act A j (covD act A i u)) x :=
  rfl

/-- Third differentiated scalar heat equation on a forward Yang–Mills
background. The forcing acts on the first and second derivatives. -/
theorem covariantThirdDerivative_evolution_of_isYMFlowOn
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → E}
    (hu : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a b) u) :
    let G := fun r => covariantGradient act (B r) (u r)
    let H := fun r => covariantHessian act (B r) (u r)
    let J := fun r => covariantThirdDerivative act (B r) (u r)
    let F := fun r (i l : Fin 2) z => curvature S (B r) z i l
    let D := fun r (i l j : Fin 2) => covD S.bracket (B r) j (F r i l)
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => J p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) ∧
    ∀ r ∈ Ioo a b, ∀ (x : Torus2) (i j k : Fin 2),
      HasDerivAt (fun v => J v x i j k)
        (covLap act (B r) (fun z => J r z i j k) x +
          curvatureContraction act (fun l => F r k l x) (fun l => J r x i j l) +
          curvatureContraction act (fun l => F r j l x) (fun l => J r x i l k) +
          curvatureContraction act (fun l => F r i l x) (fun l => J r x l j k) +
          curvatureContraction act (fun l => D r j l k x) (fun l => H r x i l) +
          curvatureContraction act (fun l => D r i l k x) (fun l => H r x l j) +
          curvatureContraction act (fun l => D r i l j x) (fun l => H r x l k) +
          curvatureContraction act (fun l => covD S.bracket (B r) k (D r i l j) x)
            (fun l => G r x l)) r := by
  have hg := isClassicalSolOn_covariantGradient_of_isYMFlowOn S act hact ha hab hb hB hu
  exact covariantHessianOneForm_evolution_of_isYMFlowOn S act hact ha hab hb hB hg

/-- Third differentiated evolution for an actual scalar kernel column
on a closed positive-gap slab. -/
theorem covariantThirdDerivative_isCovHeatKernel_evolution
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s a b T : ℝ} (hs : 0 < s) (hsa : s < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) (y : Torus2) (w : E) :
    let u := fun r z => p s y r z w
    let G := fun r => covariantGradient act (B r) (u r)
    let H := fun r => covariantHessian act (B r) (u r)
    let J := fun r => covariantThirdDerivative act (B r) (u r)
    let F := fun r (i l : Fin 2) z => curvature S (B r) z i l
    let D := fun r (i l j : Fin 2) => covD S.bracket (B r) j (F r i l)
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => J p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) ∧
    ∀ r ∈ Ioo a b, ∀ (x : Torus2) (i j k : Fin 2),
      HasDerivAt (fun v => J v x i j k)
        (covLap act (B r) (fun z => J r z i j k) x +
          curvatureContraction act (fun l => F r k l x) (fun l => J r x i j l) +
          curvatureContraction act (fun l => F r j l x) (fun l => J r x i l k) +
          curvatureContraction act (fun l => F r i l x) (fun l => J r x l j k) +
          curvatureContraction act (fun l => D r j l k x) (fun l => H r x i l) +
          curvatureContraction act (fun l => D r i l k x) (fun l => H r x l j) +
          curvatureContraction act (fun l => D r i l j x) (fun l => H r x l k) +
          curvatureContraction act (fun l => covD S.bracket (B r) k (D r i l j) x)
            (fun l => G r x l)) r := by
  intro u G H J F D
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (thirdLift B) (Icc a T ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨(hs.trans hsa).trans_le hp.1.1, hp.1.2⟩, hp.2⟩)
  have hu : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a b) u :=
    isClassicalSolOn_isCovHeatKernel_column act hskew hs hsa hab hb hBa hp y w
  exact covariantThirdDerivative_evolution_of_isYMFlowOn S act hact
    (hs.trans hsa) hab hb hB hu

private theorem third_sup_norm_continuous {W : Type*} [NormedAddCommGroup W]
    {f : ℝ → Torus2 → W} {a b : ℝ}
    (hf : Continuous (fun p : Icc a b × Torus2 => f p.1 p.2)) :
    ContinuousOn (fun r => ⨆ y : Torus2, ‖f r y‖) (Icc a b) ∧
    ∀ r ∈ Icc a b, ∀ y, ‖f r y‖ ≤ ⨆ z : Torus2, ‖f r z‖ := by
  let C : C(Icc a b × Torus2, W) := ⟨_, hf⟩
  have hC (r : Icc a b) : ‖C.curry r‖ = ⨆ y : Torus2, ‖f r y‖ :=
    ContinuousMap.norm_eq_iSup_norm (C.curry r)
  refine ⟨?_, fun r hr y => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : Icc a b => ⨆ y : Torus2, ‖f r y‖)
    rw [show (fun r : Icc a b => ⨆ y : Torus2, ‖f r y‖) =
      (fun r => ‖C.curry r‖) from funext (fun r => (hC r).symm)]
    exact C.curry.continuous.norm
  · rw [← hC ⟨r, hr⟩]
    exact ContinuousMap.norm_coe_le_norm (C.curry ⟨r, hr⟩) y

private theorem third_curvature_jet_continuous
    (S : YMHSetting n 𝔨 V) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (thirdLift B) (Icc a b ×ˢ univ)) :
    let F := fun r z => curvature S (B r) z 0 1
    Continuous (fun p : Icc a b × Torus2 => F p.1 p.2) ∧
      Continuous (fun p : Icc a b × Torus2 => covariantGradient S.bracket (B p.1) (F p.1) p.2) ∧
      Continuous (fun p : Icc a b × Torus2 => covariantHessian S.bracket (B p.1) (F p.1) p.2) := by
  let F (r : ℝ) (z : Torus2) := curvature S (B r) z 0 1
  let G (r : ℝ) := covariantGradient S.bracket (B r) (F r)
  let H (r : ℝ) := covariantHessian S.bracket (B r) (F r)
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (thirdLift F) (Icc a b ×ˢ univ) :=
    contDiffOn_curvature_torusLift S hab (m := (⊤ : ℕ∞)) (by simpa using hB) 0 1
  have hGi (i : Fin 2) :
      ContDiffOn ℝ (⊤ : ℕ∞) (thirdLift (fun r z => G r z i)) (Icc a b ×ˢ univ) :=
    contDiffOn_covD_torusLift S.bracket hab (m := (⊤ : ℕ∞)) hB (by simpa using hF) i
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) (thirdLift G) (Icc a b ×ˢ univ) := by
    apply contDiffOn_piLp'
    exact hGi
  have hH : ContDiffOn ℝ (⊤ : ℕ∞) (thirdLift H) (Icc a b ×ˢ univ) := by
    apply contDiffOn_piLp'
    intro i
    apply contDiffOn_piLp'
    intro j
    exact contDiffOn_covD_torusLift S.bracket hab (m := (⊤ : ℕ∞)) (u := fun r z => G r z i) hB
      (by simpa using hGi i) j
  exact ⟨continuous_torusLift_slab (f := F) hF.continuousOn,
    continuous_torusLift_slab (f := G) hG.continuousOn,
    continuous_torusLift_slab (f := H) hH.continuousOn⟩

private theorem integral_mono_subinterval {s a b t : ℝ} (hsa : s ≤ a) (hab : a ≤ b) (hbt : b ≤ t)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc s t)) (hn : ∀ r ∈ Icc s t, 0 ≤ f r) :
    (∫ r in a..b, f r) ≤ ∫ r in s..t, f r := by
  refine intervalIntegral.integral_mono_interval hsa hab hbt ?_
    (hf.intervalIntegrable_of_Icc (hsa.trans (hab.trans hbt)))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact hn r (Ioc_subset_Icc_self hr)

private theorem terminal_weighted_force_le_one {s a t N : ℝ}
    (hst : s < t) (hat : a < t) (hmid : (s + t) / 2 ≤ a)
    (hlen : t - a = (t - s) / (2 * (1 + N)))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc s t)) (hfn : ∀ r ∈ Icc s t, 0 ≤ f r)
    (hN : (∫ r in s..t, Real.sqrt (r - s) * f r) ^ 2 ≤ N) :
    (∫ r in a..t, Real.sqrt (r - a) * f r) ≤ 1 := by
  let d := t - s
  let δ := t - a
  let F (r : ℝ) := Real.sqrt (r - s) * f r
  let M := ∫ r in s..t, F r
  let k := Real.sqrt (2 * δ / d)
  have hd : 0 < d := sub_pos.mpr hst
  have hδ : 0 < δ := sub_pos.mpr hat
  have hsa : s ≤ a := by linarith
  have hN' : 0 ≤ N := (sq_nonneg M).trans hN
  have hden : 0 < 1 + N := by positivity
  have hM : 0 ≤ M := intervalIntegral.integral_nonneg hst.le (fun r hr =>
    mul_nonneg (Real.sqrt_nonneg _) (hfn r hr))
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hksq : k ^ 2 = 2 * δ / d := Real.sq_sqrt (by positivity)
  have hkM : k * M ≤ 1 := by
    apply (sq_le_sq₀ (mul_nonneg hk hM) (show (0 : ℝ) ≤ 1 by norm_num)).mp
    rw [mul_pow, hksq, one_pow]
    have heq : 2 * δ / d = 1 / (1 + N) := by
      change δ = d / (2 * (1 + N)) at hlen
      rw [hlen]
      field_simp [ne_of_gt hd, ne_of_gt hden]
    rw [heq]
    exact (div_mul_eq_mul_div _ _ _).trans_le
      ((div_le_iff₀ hden).mpr (by nlinarith only [hN]))
  have hScale (r : ℝ) (hr : r ∈ Icc a t) :
      Real.sqrt (r - a) ≤ k * Real.sqrt (r - s) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hk (Real.sqrt_nonneg _))).mp
    rw [mul_pow, hksq, Real.sq_sqrt (sub_nonneg.mpr hr.1),
      Real.sq_sqrt (sub_nonneg.mpr (hsa.trans hr.1))]
    calc
      _ ≤ δ := by dsimp only [δ]; linarith [hr.2]
      _ = (2 * δ / d) * (d / 2) := by field_simp [ne_of_gt hd]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [d]; linarith [hr.1]) (by positivity)
  have hF : ContinuousOn F (Icc s t) :=
    (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn.mul hf
  have hsub : Icc a t ⊆ Icc s t := Icc_subset_Icc_left hsa
  have hF' : ContinuousOn (fun r => Real.sqrt (r - a) * f r) (Icc a t) :=
    (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn.mul (hf.mono hsub)
  calc
    _ ≤ ∫ r in a..t, k * F r := by
      refine intervalIntegral.integral_mono_on hat.le (hF'.intervalIntegrable_of_Icc hat.le)
        (((hF.mono hsub).const_mul k).intervalIntegrable_of_Icc hat.le) (fun r hr => ?_)
      change _ ≤ k * (Real.sqrt (r - s) * f r)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hScale r hr) (hfn r (hsub hr))
    _ = k * ∫ r in a..t, F r := intervalIntegral.integral_const_mul _ _
    _ ≤ k * M := mul_le_mul_of_nonneg_left (integral_mono_subinterval hsa hat.le le_rfl hF
      (fun r hr => mul_nonneg (Real.sqrt_nonneg _) (hfn r hr))) hk
    _ ≤ 1 := hkM

private theorem terminal_linear_weighted_force_le_one {s a t N : ℝ}
    (hst : s < t) (hat : a < t) (hmid : (s + t) / 2 ≤ a)
    (hlen : t - a = (t - s) / (2 * (1 + N)))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc s t)) (hfn : ∀ r ∈ Icc s t, 0 ≤ f r)
    (hN : (∫ r in s..t, (r - s) * f r) ≤ N) :
    (∫ r in a..t, (r - a) * f r) ≤ 1 := by
  let d := t - s
  let δ := t - a
  let F (r : ℝ) := (r - s) * f r
  let M := ∫ r in s..t, F r
  let ratio := 2 * δ / d
  have hd : 0 < d := sub_pos.mpr hst
  have hδ : 0 < δ := sub_pos.mpr hat
  have hsa : s ≤ a := by linarith
  have hM : 0 ≤ M := intervalIntegral.integral_nonneg hst.le (fun r hr =>
    mul_nonneg (sub_nonneg.mpr hr.1) (hfn r hr))
  have hN' : 0 ≤ N := hM.trans hN
  have hden : 0 < 1 + N := by positivity
  have hRatio : 0 ≤ ratio := by dsimp only [ratio]; positivity
  have hRatioM : ratio * M ≤ 1 := by
    change δ = d / (2 * (1 + N)) at hlen
    dsimp only [ratio]
    rw [hlen]
    have hEq : 2 * (d / (2 * (1 + N))) / d = 1 / (1 + N) := by
      field_simp [ne_of_gt hd, ne_of_gt hden]
    rw [hEq, div_mul_eq_mul_div, one_mul]
    exact (div_le_iff₀ hden).mpr (by linarith only [hN])
  have hScale (r : ℝ) (hr : r ∈ Icc a t) : r - a ≤ ratio * (r - s) := calc
    _ ≤ δ := by dsimp only [δ]; linarith [hr.2]
    _ = ratio * (d / 2) := by dsimp only [ratio]; field_simp [ne_of_gt hd]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp only [d]; linarith [hr.1]) hRatio
  have hF : ContinuousOn F (Icc s t) := (continuousOn_id.sub continuousOn_const).mul hf
  have hsub : Icc a t ⊆ Icc s t := Icc_subset_Icc_left hsa
  have hF' : ContinuousOn (fun r => (r - a) * f r) (Icc a t) :=
    (continuousOn_id.sub continuousOn_const).mul (hf.mono hsub)
  calc
    _ ≤ ∫ r in a..t, ratio * F r := by
      refine intervalIntegral.integral_mono_on hat.le (hF'.intervalIntegrable_of_Icc hat.le)
        (((hF.mono hsub).const_mul ratio).intervalIntegrable_of_Icc hat.le) (fun r hr => ?_)
      change _ ≤ ratio * ((r - s) * f r)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hScale r hr) (hfn r (hsub hr))
    _ = ratio * ∫ r in a..t, F r := intervalIntegral.integral_const_mul _ _
    _ ≤ ratio * M := mul_le_mul_of_nonneg_left (integral_mono_subinterval hsa hat.le le_rfl hF
      (fun r hr => mul_nonneg (sub_nonneg.mpr hr.1) (hfn r hr))) hRatio
    _ ≤ 1 := hRatioM

private theorem flat_third_column_convolution {d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (x y : Torus2) :
    (∫ z, torusHeatKernel e (x - z) * torusHeatKernel d (z - y)) =
      torusHeatKernel (d + e) (x - y) := by
  rw [← integral_add_right_eq_self
    (fun z : Torus2 => torusHeatKernel e (x - z) * torusHeatKernel d (z - y)) y]
  calc
    _ = ∫ z, torusHeatKernel d z * torusHeatKernel e ((x - y) - z) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [add_sub_cancel_right, mul_comm]
      congr 1
      abel_nf
    _ = _ := integral_torusHeatKernel_mul_sub hd he (x - y)

private theorem terminal_zeroth_curvature_le_one {s a t N : ℝ}
    (hst : s < t) (hat : a < t) (hmid : (s + t) / 2 ≤ a)
    (hlen : t - a = (t - s) / (2 * (1 + N)))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc s t))
    (hN : (∫ r in s..t, (r - s) * (f r) ^ 2) ≤ N) :
    (∫ r in a..t, f r) ≤ 1 := by
  let d := t - s
  let δ := t - a
  let M := ∫ r in s..t, (r - s) * (f r) ^ 2
  let Q := ∫ r in a..t, (f r) ^ 2
  have hd : 0 < d := sub_pos.mpr hst
  have hδ : 0 < δ := sub_pos.mpr hat
  have hsa : s ≤ a := by linarith
  have hM : 0 ≤ M := intervalIntegral.integral_nonneg hst.le (fun r hr =>
    mul_nonneg (sub_nonneg.mpr hr.1) (sq_nonneg _))
  have hN' : 0 ≤ N := hM.trans hN
  have hden : 0 < 1 + N := by positivity
  have hsub : Icc a t ⊆ Icc s t := Icc_subset_Icc_left hsa
  have hF : ContinuousOn (fun r => (r - s) * (f r) ^ 2) (Icc s t) :=
    (continuousOn_id.sub continuousOn_const).mul (hf.pow 2)
  have hQ : IntervalIntegrable (fun r => (f r) ^ 2) volume a t :=
    ((hf.mono hsub).pow 2).intervalIntegrable_of_Icc hat.le
  have hQM : (d / 2) * Q ≤ M := calc
    _ = ∫ r in a..t, (d / 2) * (f r) ^ 2 := (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ r in a..t, (r - s) * (f r) ^ 2 :=
      intervalIntegral.integral_mono_on hat.le (hQ.const_mul _)
        ((hF.mono hsub).intervalIntegrable_of_Icc hat.le) (fun r hr =>
          mul_le_mul_of_nonneg_right (by dsimp only [d]; linarith [hr.1]) (sq_nonneg _))
    _ ≤ M := integral_mono_subinterval hsa hat.le le_rfl hF (fun r hr =>
      mul_nonneg (sub_nonneg.mpr hr.1) (sq_nonneg _))
  have hδQ : δ * Q ≤ 1 := calc
    _ = (2 * δ / d) * ((d / 2) * Q) := by field_simp [ne_of_gt hd]
    _ ≤ (2 * δ / d) * M := mul_le_mul_of_nonneg_left hQM (by positivity)
    _ = M / (1 + N) := by
      change δ = d / (2 * (1 + N)) at hlen
      rw [hlen]
      field_simp [ne_of_gt hd, ne_of_gt hden]
    _ ≤ 1 := (div_le_iff₀ hden).mpr (by linarith only [hN])
  have hYoung (v : ℝ) : v ≤ 1 / (2 * δ) + (δ / 2) * v ^ 2 := by
    have heq : 1 / (2 * δ) + (δ / 2) * v ^ 2 - v = (δ * v - 1) ^ 2 / (2 * δ) := by
      field_simp [ne_of_gt hδ]
      ring
    exact sub_nonneg.mp (heq.symm ▸ div_nonneg (sq_nonneg _) (by positivity))
  calc
    _ ≤ ∫ r in a..t, 1 / (2 * δ) + (δ / 2) * (f r) ^ 2 :=
      intervalIntegral.integral_mono_on hat.le ((hf.mono hsub).intervalIntegrable_of_Icc hat.le)
        (intervalIntegrable_const.add (hQ.const_mul _)) (fun r _ => hYoung (f r))
    _ = 1 / 2 + (δ / 2) * Q := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hQ.const_mul _),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
      change δ * (1 / (2 * δ)) + (δ / 2) * Q = _
      field_simp [ne_of_gt hδ]
    _ ≤ 1 := by nlinarith only [hδQ]

/-- The terminal window on which the third scalar derivative is localized.
Its three curvature contributions to the integrated rate are bounded. -/
theorem exists_terminal_window_thirdCovariantDerivative_rate_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    0 ≤ thirdTerminalCurvatureControl S act B s t ∧
    ∃ a : ℝ, (s + t) / 2 ≤ a ∧ a < t ∧
      t - a = (t - s) / (2 * (1 + thirdTerminalCurvatureControl S act B s t)) ∧
      (∫ r in a..t, curvatureHessianWindowRate S act B a r) ≤ 300 := by
  let F₀ (r : ℝ) (z : Torus2) := curvature S (B r) z 0 1
  let F₁ (r : ℝ) := covariantGradient S.bracket (B r) (F₀ r)
  let F₂ (r : ℝ) := covariantHessian S.bracket (B r) (F₀ r)
  let L := 2 * ‖act.toContinuousBilinearMap‖
  let c₀ (r : ℝ) := L * ⨆ z : Torus2, ‖F₀ r z‖
  let c₁ (r : ℝ) := L * ⨆ z : Torus2, ‖F₁ r z‖
  let c₂ (r : ℝ) := L * ⨆ z : Torus2, ‖F₂ r z‖
  let M₀ := L ^ 2 * weightedCurvature01L2Sq S B s t
  let M₁ := weightedCurvatureGradient01L1 S act B s t
  let M₂ := weightedCurvatureHessian01L1 S act B s t
  let N := thirdTerminalCurvatureControl S act B s t
  have hB' : ContDiffOn ℝ (⊤ : ℕ∞) (thirdLift B) (Icc s t ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨hs.trans_le hp.1.1, hp.1.2.trans ht⟩, hp.2⟩)
  obtain ⟨hF₀, hF₁, hF₂⟩ := third_curvature_jet_continuous S hst hB'
  obtain ⟨hf₀, _⟩ := third_sup_norm_continuous (f := F₀) hF₀
  obtain ⟨hf₁, hf₁'⟩ := third_sup_norm_continuous (f := F₁) hF₁
  obtain ⟨hf₂, hf₂'⟩ := third_sup_norm_continuous (f := F₂) hF₂
  have hM₀' : (∫ r in s..t, (r - s) * (c₀ r) ^ 2) = M₀ := by
    dsimp only [M₀, weightedCurvature01L2Sq]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    change (r - s) * (L * (⨆ z : Torus2, ‖F₀ r z‖)) ^ 2 =
      L ^ 2 * ((r - s) * (⨆ z : Torus2, ‖F₀ r z‖) ^ 2)
    ring
  have hM₀ : 0 ≤ M₀ := hM₀' ▸ intervalIntegral.integral_nonneg hst.le (fun r hr =>
    mul_nonneg (sub_nonneg.mpr hr.1) (sq_nonneg _))
  have hc₁ (r : ℝ) (hr : r ∈ Icc s t) : 0 ≤ c₁ r :=
    mul_nonneg (by dsimp only [L]; positivity) ((norm_nonneg _).trans (hf₁' r hr 0))
  have hc₂ (r : ℝ) (hr : r ∈ Icc s t) : 0 ≤ c₂ r :=
    mul_nonneg (by dsimp only [L]; positivity) ((norm_nonneg _).trans (hf₂' r hr 0))
  have hM₂ : 0 ≤ M₂ := intervalIntegral.integral_nonneg hst.le (fun r hr =>
    mul_nonneg (sub_nonneg.mpr hr.1) (hc₂ r hr))
  have hN : 0 ≤ N := add_nonneg hM₀ (add_nonneg (sq_nonneg _) hM₂)
  let d := t - s
  let δ := d / (2 * (1 + N))
  let a := t - δ
  have hd : 0 < d := sub_pos.mpr hst
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ' : δ ≤ d / 2 :=
    div_le_div_of_nonneg_left hd.le (by norm_num) (by linarith only [hN])
  have hmid : (s + t) / 2 ≤ a := by dsimp only [d] at hδ'; dsimp only [a]; linarith
  have hat : a < t := by dsimp only [a]; linarith
  have hsa : s ≤ a := by linarith
  have hLen : t - a = δ := by dsimp only [a]; ring
  refine ⟨hN, a, hmid, hat, hLen, ?_⟩
  have hCo₀ : M₀ ≤ N := le_add_of_nonneg_right (add_nonneg (sq_nonneg M₁) hM₂)
  have hCo₁ : M₁ ^ 2 ≤ N := by
    change M₁ ^ 2 ≤ M₀ + (M₁ ^ 2 + M₂)
    linarith only [hM₀, hM₂]
  have hCo₂ : M₂ ≤ N := by
    change M₂ ≤ M₀ + (M₁ ^ 2 + M₂)
    linarith only [hM₀, sq_nonneg M₁]
  have h₀ := terminal_zeroth_curvature_le_one hst hat hmid hLen (f := c₀)
    (hf₀.const_mul L) (hM₀'.trans_le hCo₀)
  have h₁ := terminal_weighted_force_le_one hst hat hmid hLen (f := c₁)
    (hf₁.const_mul L) hc₁ hCo₁
  have h₂ := terminal_linear_weighted_force_le_one hst hat hmid hLen (f := c₂)
    (hf₂.const_mul L) hc₂ hCo₂
  have hsub : Icc a t ⊆ Icc s t := Icc_subset_Icc_left hsa
  have hI₀ := ((hf₀.const_mul L).mono hsub).intervalIntegrable_of_Icc (μ := volume) hat.le
  have hI₁ : IntervalIntegrable (fun r => Real.sqrt (r - a) * c₁ r) volume a t :=
    (((Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn).mul
      ((hf₁.const_mul L).mono hsub)).intervalIntegrable_of_Icc hat.le
  have hI₂ : IntervalIntegrable (fun r => (r - a) * c₂ r) volume a t :=
    ((continuousOn_id.sub continuousOn_const).mul
      ((hf₂.const_mul L).mono hsub)).intervalIntegrable_of_Icc hat.le
  have heq (r : ℝ) : curvatureHessianWindowRate S act B a r =
      100 * (c₀ r + Real.sqrt (r - a) * c₁ r + (r - a) * c₂ r) := by
    dsimp only [curvatureHessianWindowRate, c₀, c₁, c₂, L, F₀, F₁, F₂]
    ring
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hI₀.add hI₁) hI₂,
    intervalIntegral.integral_add hI₀ hI₁]
  linarith only [h₀, h₁, h₂]

private theorem weighted_zeroth_curvature_prefix_le
    (S : YMHSetting n 𝔨 V)
    {s a t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hs : 0 < s) (hsa : s ≤ a) (hat : a ≤ t) (hst : s < t) (ht : t ≤ T) :
    weightedCurvature01L2Sq S B s a ≤ weightedCurvature01L2Sq S B s t := by
  let F (r : ℝ) (z : Torus2) := curvature S (B r) z 0 1
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (thirdLift B) (Icc s t ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨hs.trans_le hp.1.1, hp.1.2.trans ht⟩, hp.2⟩)
  obtain ⟨hf, _⟩ := third_sup_norm_continuous (f := F)
    (third_curvature_jet_continuous S hst hBs).1
  exact integral_mono_subinterval le_rfl hsa hat
    ((continuousOn_id.sub continuousOn_const).mul (hf.pow 2))
    (fun _ hr => mul_nonneg (sub_nonneg.mpr hr.1) (sq_nonneg _))

/-- Full-lag squared estimate for the third terminal derivative of the
actual scalar heat kernel. The curvature loss comes from the first gradient
at the start of a terminal window and two more covariant derivatives on it. -/
theorem exists_norm_covariantThirdDerivative_isCovHeatKernel_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (w : E),
      ‖covariantThirdDerivative act (B t) (fun z => p s y t z w) x‖ ^ 2 ≤
        C * (1 + thirdTerminalCurvatureControl S act B s t) ^ 3 * ‖w‖ ^ 2 *
          torusHeatKernel (t - s) (x - y) / (t - s) ^ 4 := by
  obtain ⟨C, hC, hFirst⟩ :=
    exists_norm_covariantGradient_isCovHeatKernel_sq_le_weightedCurvature01L2Sq
      (𝔨 := 𝔨) (V := V) (E := E) (n := n)
  refine ⟨16 * C * Real.exp 300, by positivity, ?_⟩
  intro S act hact hskew s t T B hB p hp hs hst ht hone y x w
  let d := t - s
  let M := thirdTerminalCurvatureControl S act B s t
  let A := 1 + M
  let K := torusHeatKernel d (x - y)
  let J := ‖covariantThirdDerivative act (B t) (fun z => p s y t z w) x‖ ^ 2
  have hd : 0 < d := sub_pos.mpr hst
  obtain ⟨hM, a, hmid, hat, hLen, hSmall⟩ :=
    exists_terminal_window_thirdCovariantDerivative_rate_le S act hB hs hst ht
  have hA : 0 < A := by dsimp only [A, M]; positivity
  have hsa : s < a := by linarith
  let e := a - s
  let δ := t - a
  have he : 0 < e := sub_pos.mpr hsa
  have hδ : 0 < δ := sub_pos.mpr hat
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (thirdLift B) (Icc a T ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨(hs.trans hsa).trans_le hp.1.1, hp.1.2⟩, hp.2⟩)
  let u (r : ℝ) (z : Torus2) := p s y r z w
  let g (r : ℝ) := covariantGradient act (B r) (u r)
  have hu : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a t) u :=
    isClassicalSolOn_isCovHeatKernel_column act hskew hs hsa hat ht hBa hp y w
  have hg : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a t) g :=
    isClassicalSolOn_covariantGradient_of_isYMFlowOn S act hact (hs.trans hsa) hat ht hB hu
  let L := ∫ r in a..t, curvatureHessianWindowRate S act B a r
  have hLoc : δ ^ 2 * J ≤ Real.exp L *
      (∫ z, torusHeatKernel δ (x - z) * ‖g a z‖ ^ 2) :=
    lag_sq_mul_norm_covariantHessianOneForm_sq_le S act hact hskew (hs.trans hsa) hat ht hB hg x
  have hPref := weighted_zeroth_curvature_prefix_le S hB hs hsa.le hat.le hst ht
  have hHessControl : 0 ≤ curvatureHessianWindowControl S act B s t :=
    (exists_terminal_window_curvatureHessian_rate_le S act hB hs hst ht).1
  have hFactor :
      1 + (2 * ‖act.toContinuousBilinearMap‖) ^ 2 * weightedCurvature01L2Sq S B s a ≤ A := by
    have h := mul_le_mul_of_nonneg_left hPref (sq_nonneg (2 * ‖act.toContinuousBilinearMap‖))
    dsimp only [A, M, thirdTerminalCurvatureControl]
    linarith only [h, hHessControl]
  let C' := 4 * C * A * ‖w‖ ^ 2 / d ^ 2
  have hC' : 0 ≤ C' := by dsimp only [C']; positivity
  have hPoint (z : Torus2) : ‖g a z‖ ^ 2 ≤ C' * torusHeatKernel e (z - y) := by
    have h := hFirst S act hact hskew hB hp hs hsa (hat.le.trans ht) (by linarith) y z w
    have hKz := (torusHeatKernel_pos he (z - y)).le
    have hehalf : d / 2 ≤ e := by dsimp only [d, e]; linarith
    have hDiv : (d / 2) ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ (by positivity) hehalf 2
    calc
      _ ≤ C * (1 + (2 * ‖act.toContinuousBilinearMap‖) ^ 2 *
          weightedCurvature01L2Sq S B s a) * ‖w‖ ^ 2 *
            torusHeatKernel e (z - y) / e ^ 2 := h
      _ ≤ C * A * ‖w‖ ^ 2 * torusHeatKernel e (z - y) / e ^ 2 := by gcongr
      _ ≤ C * A * ‖w‖ ^ 2 * torusHeatKernel e (z - y) / (d / 2) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hDiv
      _ = _ := by dsimp only [C']; field_simp [ne_of_gt hd]; ring
  have hgC : Continuous (g a) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice (f := g) hg.1 (left_mem_Icc.mpr hat.le)).continuous
  have hKδ : Continuous (fun z : Torus2 => torusHeatKernel δ (x - z)) :=
    (continuous_torusHeatKernel hδ).comp (continuous_const.sub continuous_id)
  have hKe : Continuous (fun z : Torus2 => torusHeatKernel e (z - y)) :=
    (continuous_torusHeatKernel he).comp (continuous_id.sub continuous_const)
  have hI : (∫ z, torusHeatKernel δ (x - z) * ‖g a z‖ ^ 2) ≤ C' * K := calc
    _ ≤ ∫ z, C' * (torusHeatKernel δ (x - z) * torusHeatKernel e (z - y)) := by
      refine integral_mono
        ((hKδ.mul (hgC.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
        (((hKδ.mul hKe).const_mul C').integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
      intro z
      change torusHeatKernel δ (x - z) * ‖g a z‖ ^ 2 ≤
        C' * (torusHeatKernel δ (x - z) * torusHeatKernel e (z - y))
      rw [mul_left_comm C']
      exact mul_le_mul_of_nonneg_left (hPoint z) (torusHeatKernel_pos hδ _).le
    _ = _ := by
      rw [integral_const_mul, flat_third_column_convolution he hδ x y,
        show e + δ = d by dsimp only [e, δ, d]; ring]
  have hBound : (d / (2 * A)) ^ 2 * J ≤ Real.exp 300 * (C' * K) := calc
    _ = δ ^ 2 * J := congrArg (fun l : ℝ => l ^ 2 * J) hLen.symm
    _ ≤ Real.exp L * (C' * K) := hLoc.trans (mul_le_mul_of_nonneg_left hI (Real.exp_nonneg L))
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hSmall)
      (mul_nonneg hC' (torusHeatKernel_pos hd _).le)
  change J ≤ 16 * C * Real.exp 300 * A ^ 3 * ‖w‖ ^ 2 * K / d ^ 4
  apply (le_div_iff₀ (pow_pos hd 4)).mpr
  calc
    J * d ^ 4 = 4 * A ^ 2 * d ^ 2 * ((d / (2 * A)) ^ 2 * J) := by
      field_simp [ne_of_gt hA]
      norm_num
    _ ≤ 4 * A ^ 2 * d ^ 2 * (Real.exp 300 * (C' * K)) :=
      mul_le_mul_of_nonneg_left hBound (by positivity)
    _ = _ := by dsimp only [C']; field_simp [ne_of_gt hd]; ring

/-- Gaussian bound for the third derivative on the positive scalar kernel
domain, with the order-three two-dimensional heat scaling. -/
theorem exists_norm_covariantThirdDerivative_isCovHeatKernel_le_gaussian :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (w : E),
      ‖covariantThirdDerivative act (B t) (fun z => p s y t z w) x‖ ≤
        C * (1 + thirdTerminalCurvatureControl S act B s t) *
          Real.sqrt (1 + thirdTerminalCurvatureControl S act B s t) * ‖w‖ *
          Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) / ((t - s) ^ 2 * Real.sqrt (t - s)) := by
  obtain ⟨C, hC, hThird⟩ := exists_norm_covariantThirdDerivative_isCovHeatKernel_sq_le
    (𝔨 := 𝔨) (V := V) (E := E) (n := n)
  obtain ⟨D, hD, hFlat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  refine ⟨Real.sqrt (C * D), Real.sqrt_pos.2 (mul_pos hC hD), ?_⟩
  intro S act hact hskew s t T B hB p hp hs hst ht hone y x w
  let d := t - s
  let A := 1 + thirdTerminalCurvatureControl S act B s t
  let Q := Real.exp (-(dist x y) ^ 2 / (16 * d))
  have hd : 0 < d := sub_pos.mpr hst
  have hM := (exists_terminal_window_thirdCovariantDerivative_rate_le S act hB hs hst ht).1
  have hA : 0 ≤ A := add_nonneg zero_le_one hM
  have hQ : Q ^ 2 = Real.exp (-‖x - y‖ ^ 2 / (8 * d)) := by
    dsimp only [Q]
    rw [pow_two, ← Real.exp_add, dist_eq_norm]
    congr 1
    field_simp [ne_of_gt hd]
    ring
  have hK : torusHeatKernel d (x - y) ≤ D * Q ^ 2 / d := by
    rw [hQ]
    exact hFlat hd hone (x - y)
  change _ ≤ Real.sqrt (C * D) * A * Real.sqrt A * ‖w‖ * Q / (d ^ 2 * Real.sqrt d)
  apply (sq_le_sq₀ (norm_nonneg _) (by dsimp only [Q]; positivity)).mp
  calc
    _ ≤ C * A ^ 3 * ‖w‖ ^ 2 * torusHeatKernel d (x - y) / d ^ 4 :=
      hThird S act hact hskew hB hp hs hst ht hone y x w
    _ ≤ C * A ^ 3 * ‖w‖ ^ 2 * (D * Q ^ 2 / d) / d ^ 4 := by gcongr
    _ = _ := by
      simp only [mul_pow, div_pow, Real.sq_sqrt (mul_nonneg hC.le hD.le),
        Real.sq_sqrt hA, Real.sq_sqrt hd.le]
      field_simp [ne_of_gt hd]

private theorem contDiff_terminal_operator_derivative
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔨}
    {m : ℕ∞ω} (hA : ContDiff ℝ m (A ∘ torusProj)) {K : Torus2 → E →L[ℝ] E}
    (hK : ContDiff ℝ (m + 1) (K ∘ torusProj)) (i : Fin 2) :
    ContDiff ℝ m ((covDTerminalKernel (kernelConnection act A i) i K) ∘ torusProj) := by
  let C := kernelConnection act A i
  let e : Fin 2 → ℝ := Pi.single i 1
  let L := ContinuousLinearMap.apply ℝ (E →L[ℝ] E) e
  have hC : ContDiff ℝ m (C ∘ torusProj) := by
    change ContDiff ℝ m ((fun z => act.toContinuousBilinearMap (A z i)) ∘ torusProj)
    exact act.toContinuousBilinearMap.contDiff.comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) i).contDiff.comp hA)
  have hPart : ContDiff ℝ m (torusPartial i K ∘ torusProj) := by
    have h := L.contDiff.comp (hK.fderiv_right (m := m) le_rfl)
    have hK₁ : ContDiff ℝ 1 (K ∘ torusProj) := hK.of_le (by simp)
    rw [show torusPartial i K ∘ torusProj = L ∘ fderiv ℝ (K ∘ torusProj) from
      funext (fun ξ => torusPartial_torusProj (hK₁.differentiable (by simp) ξ) i)]
    exact h
  exact hPart.add (((ContinuousLinearMap.compL ℝ E E E).contDiff.comp hC).clm_apply
    (hK.of_le (by simp)))

omit [FiniteDimensional ℝ 𝔨] in
private theorem third_terminal_operator_derivative_apply
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨) (i : Fin 2)
    {K : Torus2 → E →L[ℝ] E} (hK : ContDiff ℝ 1 (K ∘ torusProj))
    (x : Torus2) (w : E) :
    covDTerminalKernel (kernelConnection act A i) i K x w =
      covD act A i (fun z => K z w) x := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let L := ContinuousLinearMap.apply ℝ E w
  have hK' := (hK.differentiable (by simp) ξ).hasFDerivAt
  have h' := L.hasFDerivAt.comp ξ hK'
  change HasFDerivAt ((fun z => K z w) ∘ torusProj) _ ξ at h'
  change torusPartial i K (torusProj ξ) w + act (A (torusProj ξ) i) (K (torusProj ξ) w) =
    torusPartial i (fun z => K z w) (torusProj ξ) + act (A (torusProj ξ) i) (K (torusProj ξ) w)
  rw [torusPartial_torusProj hK'.differentiableAt, torusPartial_torusProj h'.differentiableAt,
    h'.fderiv]
  rfl

/-- Evaluating the third-order derivative operator gives the corresponding
coordinate of the vector-valued differentiated column. -/
theorem covariantThirdDerivativeKernel_apply_of_contDiff
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔨}
    (hA : ContDiff ℝ 2 (A ∘ torusProj)) {K : Torus2 → E →L[ℝ] E}
    (hK : ContDiff ℝ 3 (K ∘ torusProj)) (x : Torus2) (i j k : Fin 2) (w : E) :
    covariantThirdDerivativeKernel act A K x i j k w =
      covariantThirdDerivative act A (fun z => K z w) x i j k := by
  have hA₁ : ContDiff ℝ 1 (A ∘ torusProj) := hA.of_le one_le_two
  have hK₂ : ContDiff ℝ 2 (K ∘ torusProj) := hK.of_le (by norm_num)
  have hi := contDiff_terminal_operator_derivative act (m := 2) hA hK i
  have hij : ContDiff ℝ 1 ((fun z => covariantHessianKernel act A K z i j) ∘ torusProj) :=
    contDiff_terminal_operator_derivative act (m := 1) hA₁ hi j
  have hEval : (fun z => covariantHessianKernel act A K z i j w) =
      covD act A j (covD act A i (fun z => K z w)) := by
    funext z
    rw [covariantHessianKernel_apply_of_contDiff act hA₁ hK₂, covariantHessian_apply]
  rw [covariantThirdDerivativeKernel, third_terminal_operator_derivative_apply act A k hij,
    hEval, covariantThirdDerivative_apply]

/-- Operator-norm Gaussian estimate for each ordered third terminal
derivative of the actual scalar kernel. -/
theorem exists_norm_covariantThirdDerivativeKernel_isCovHeatKernel_le_gaussian :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (i j k : Fin 2),
      ‖covariantThirdDerivativeKernel act (B t) (p s y t) x i j k‖ ≤
        C * (1 + thirdTerminalCurvatureControl S act B s t) *
          Real.sqrt (1 + thirdTerminalCurvatureControl S act B s t) *
          Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) / ((t - s) ^ 2 * Real.sqrt (t - s)) := by
  obtain ⟨C, hC, h⟩ := exists_norm_covariantThirdDerivative_isCovHeatKernel_le_gaussian
    (𝔨 := 𝔨) (V := V) (E := E) (n := n)
  refine ⟨C, hC, ?_⟩
  intro S act hact hskew s t T B hB p hp hs hst ht hone y x i j k
  have hp' : IsFundamentalSolOn (fun r => covLap act (B r)) T p := hp
  have hK : ContDiff ℝ 3 (p s y t ∘ torusProj) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    exact (hp'.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
      (fun _ => ⟨hs, hst, ht⟩)).of_le (by simp)
  have hA : ContDiff ℝ 2 (B t ∘ torusProj) :=
    contDiff_torusLift_slice (hB.1.of_le (by simp)) ⟨hs.trans hst, ht⟩
  have hM := (exists_terminal_window_thirdCovariantDerivative_rate_le S act hB hs hst ht).1
  have hd : 0 < t - s := sub_pos.mpr hst
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
  rw [covariantThirdDerivativeKernel_apply_of_contDiff act hA hK]
  let J := covariantThirdDerivative act (B t) (fun z => p s y t z w) x
  calc
    _ ≤ ‖J i j‖ := PiLp.norm_apply_le (J i j) k
    _ ≤ ‖J i‖ := PiLp.norm_apply_le (J i) j
    _ ≤ ‖J‖ := PiLp.norm_apply_le J i
    _ ≤ C * (1 + thirdTerminalCurvatureControl S act B s t) *
          Real.sqrt (1 + thirdTerminalCurvatureControl S act B s t) * ‖w‖ *
          Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) / ((t - s) ^ 2 * Real.sqrt (t - s)) :=
      h S act hact hskew hB hp hs hst ht hone y x w
    _ = _ := by ring

end Proofs
end YangMillsGlobal
