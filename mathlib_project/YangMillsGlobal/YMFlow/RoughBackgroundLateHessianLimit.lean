/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantSmoothing
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantRemainder

public import YangMillsGlobal.Heat.CurvatureGradientLocalization
public import YangMillsGlobal.Heat.CurvatureKernelBounds
public import YangMillsGlobal.YMFlow.FlatHeat.TorusJet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.FlatHeat.CircleKernel
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import YangMillsGlobal.Heat.PositiveTimeKernel

import YangMillsGlobal.YMFlow.RoughBackgroundSmoothForcedEvolution
import YangMillsGlobal.YMFlow.RoughBackgroundTerminalHessianEnergy
public import YangMillsGlobal.Heat.HigherCurvatureKernelGradients
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # First covariant derivatives of the Duhamel integral on a time window -/

public section
open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace YangMillsGlobal
section Evaluation
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
noncomputable local instance : NormedSpace ℝ (torusC1Submodule W) :=
  instNormedSpaceTorusC1
private noncomputable def torusJetValueCLM : torusC1Submodule W →L[ℝ] C(Torus2, W) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (torusC1Submodule W).subtypeL
end Evaluation
section CovariantJet
variable {n : ℕ} {𝔨 E V : Type*}
  [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
noncomputable local instance windowDerivativeNormedAddCommGroup :
    NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] OneFormVal E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
noncomputable local instance windowDerivativeNormedSpace :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] OneFormVal E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)
noncomputable local instance windowDerivativeFieldNormedAddCommGroup :
    NormedAddCommGroup C(Torus2, (Fin 2 → ℝ) →L[ℝ] OneFormVal E) := inferInstance
noncomputable local instance windowDerivativeFieldNormedSpace :
    NormedSpace ℝ C(Torus2, (Fin 2 → ℝ) →L[ℝ] OneFormVal E) := inferInstance
noncomputable local instance windowJetNormedAddCommGroup :
    NormedAddCommGroup (torusC1Submodule (OneFormVal E)) :=
  AddSubgroupClass.normedAddCommGroup (torusC1Submodule (OneFormVal E))
noncomputable local instance windowJetNormedSpace :
    NormedSpace ℝ (torusC1Submodule (OneFormVal E)) :=
  Submodule.normedSpace (torusC1Submodule (OneFormVal E))
private noncomputable def covariantGradientAtJetCLM
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (Bt : Torus2 → OneFormVal 𝔨) (x : Torus2) :
    torusC1Submodule (OneFormVal E) →L[ℝ] OneFormVal (OneFormVal E) :=
  let φ := OneFormVal E
  let U := (ContinuousMap.evalCLM (R := ℝ) (M := φ) x).comp (torusJetValueCLM (W := φ))
  let D := (ContinuousMap.evalCLM (R := ℝ) (M := (Fin 2 → ℝ) →L[ℝ] φ) x).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (torusC1Submodule φ).subtypeL)
  let P (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  let L (i j : Fin 2) :=
    (P i).comp ((ContinuousLinearMap.apply ℝ φ (Pi.single j 1)).comp D) +
      (act (Bt x j)).toContinuousLinearMap.comp ((P i).comp U)
  let outer := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => φ)).symm.toContinuousLinearMap
  let inner := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => E)).symm.toContinuousLinearMap
  outer.comp (ContinuousLinearMap.pi fun i => inner.comp (ContinuousLinearMap.pi (L i)))
omit [FiniteDimensional ℝ 𝔨] in
private theorem covariantGradientAtJetCLM_apply
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (Bt : Torus2 → OneFormVal 𝔨)
    (J : torusC1Submodule (OneFormVal E)) (x : Torus2) :
    covariantGradientAtJetCLM act Bt x J = covariantGradientOneForm act Bt J.1.1 x := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  have h := P.hasFDerivAt.comp ξ (J.2 ξ)
  change HasFDerivAt ((fun y => J.1.1 y i) ∘ torusProj) _ ξ at h
  change P (J.1.2 (torusProj ξ) (Pi.single j 1)) +
    act (Bt (torusProj ξ) j) (J.1.1 (torusProj ξ) i) =
    covD act Bt j (fun y => J.1.1 y i) (torusProj ξ)
  rw [covD, torusPartial_torusProj h.differentiableAt, h.fderiv]
  rfl
theorem curvatureHeatGradientFactor_nonneg
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔨) {s t : ℝ} (hst : s ≤ t) :
    0 ≤ curvatureHeatGradientFactor S act B s t := by
  have h : 0 ≤ weightedCurvatureGradient01L1 S act B s t := by
    apply intervalIntegral.integral_nonneg hst
    intro r _
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by positivity) (Real.iSup_nonneg fun _ => norm_nonneg _))
  unfold curvatureHeatGradientFactor
  exact mul_nonneg (Real.exp_nonneg _) (by linarith only [h])
omit [FiniteDimensional ℝ E] in
private theorem norm_oneForm_le_of_component_bounds (v : OneFormVal E) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i, ‖v i‖ ≤ M) : ‖v‖ ≤ 2 * M := by
  rw [PiLp.norm_eq_of_L2, Real.sqrt_le_left (mul_nonneg (by norm_num) hM), Fin.sum_univ_two]
  have h0 := pow_le_pow_left₀ (norm_nonneg (v 0)) (h 0) 2
  have h1 := pow_le_pow_left₀ (norm_nonneg (v 1)) (h 1) 2
  nlinarith only [h0, h1, sq_nonneg M]
private theorem norm_covariantJet_le
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (Bt : Torus2 → OneFormVal 𝔨)
    (J : torusC1Submodule (OneFormVal E)) {A U D : ℝ} (hA : 0 ≤ A)
    (hU : 0 ≤ U) (hD : 0 ≤ D)
    (hBt : ∀ x, ‖Bt x‖ ≤ A)
    (hVal : ∀ x, ‖J.1.1 x‖ ≤ U)
    (hGrad : ∀ x, ‖covariantGradientOneForm act Bt J.1.1 x‖ ≤ D) :
    ‖J‖ ≤ 2 * (U + 2 * (D + ‖act.toContinuousBilinearMap‖ * A * U)) := by
  let L := ‖act.toContinuousBilinearMap‖ * A
  have hL : 0 ≤ L := mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hA
  have hC : ContDiff ℝ 1 (J.1.1 ∘ torusProj) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun ξ => (J.2 ξ).differentiableAt, ?_⟩
    rw [show fderiv ℝ (J.1.1 ∘ torusProj) = J.1.2 ∘ torusProj from
      funext fun ξ => (J.2 ξ).fderiv]
    exact J.1.2.continuous.comp torusProj_isOpenQuotientMap.continuous
  have hη (x : Torus2) (j : Fin 2) : ‖torusPartial j J.1.1 x‖ ≤ 2 * (D + L * U) := by
    apply norm_oneForm_le_of_component_bounds _ (add_nonneg hD (mul_nonneg hL hU))
    intro i
    have hCoord : torusPartial j (fun y => J.1.1 y i) x = (torusPartial j J.1.1 x) i := by
      obtain ⟨ξ, rfl⟩ := torusProj_surjective x
      let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
      have h := P.hasFDerivAt.comp ξ (J.2 ξ)
      change HasFDerivAt ((fun y => J.1.1 y i) ∘ torusProj) _ ξ at h
      rw [torusPartial_torusProj h.differentiableAt, h.fderiv,
        torusPartial_eq_torusC1Submodule_snd]
      rfl
    have hCov :
        ‖covD act Bt j (fun y => J.1.1 y i) x‖ ≤ D :=
      (PiLp.norm_apply_le (covariantGradientOneForm act Bt J.1.1 x i) j).trans
        ((PiLp.norm_apply_le (covariantGradientOneForm act Bt J.1.1 x) i).trans (hGrad x))
    have hB : ‖Bt x j‖ ≤ A := (PiLp.norm_apply_le (Bt x) j).trans (hBt x)
    have hV : ‖J.1.1 x i‖ ≤ U := (PiLp.norm_apply_le (J.1.1 x) i).trans (hVal x)
    have hAct : ‖act (Bt x j) (J.1.1 x i)‖ ≤ L * U := by
      rw [← act.toContinuousBilinearMap_apply]
      calc
        _ ≤ ‖act.toContinuousBilinearMap (Bt x j)‖ * ‖J.1.1 x i‖ :=
          (act.toContinuousBilinearMap (Bt x j)).le_opNorm _
        _ ≤ _ := mul_le_mul ((act.toContinuousBilinearMap.le_opNorm (Bt x j)).trans
            (mul_le_mul_of_nonneg_left hB (ContinuousLinearMap.opNorm_nonneg _))) hV
          (norm_nonneg _) hL
    rw [← hCoord]
    have hEq : torusPartial j (fun y => J.1.1 y i) x =
        covD act Bt j (fun y => J.1.1 y i) x - act (Bt x j) (J.1.1 x i) := by
      rw [covD, add_sub_cancel_right]
    rw [hEq]
    exact (norm_sub_le _ _).trans (add_le_add hCov hAct)
  have hJ : J = torusFirstJet J.1.1 hC := torusC1_ext_value fun _ => rfl
  rw [hJ]
  apply norm_torusFirstJet_le hC (add_nonneg hU
    (mul_nonneg (by norm_num) (add_nonneg hD (mul_nonneg hL hU))))
  · exact fun x => (hVal x).trans (le_add_of_nonneg_right (by positivity))
  · exact fun x j => (hη x j).trans (le_add_of_nonneg_left hU)
private theorem intervalIntegrable_of_norm_le_window {W : Type*}
    [NormedAddCommGroup W] {a t : ℝ} (hat : a < t) {f : ℝ → W} {b : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo a t)) (hb : IntervalIntegrable b volume a t)
    (h : ∀ s ∈ Ioo a t, ‖f s‖ ≤ b s) : IntervalIntegrable f volume a t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le] at hb ⊢
  exact hb.mono' (hf.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall h))
private theorem norm_intervalIntegral_le_of_norm_le_window {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {a t : ℝ} (hat : a < t)
    {f : ℝ → W} {b : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo a t)) (hb : IntervalIntegrable b volume a t)
    (h : ∀ s ∈ Ioo a t, ‖f s‖ ≤ b s) : ‖∫ s in a..t, f s‖ ≤ ∫ s in a..t, b s :=
  (intervalIntegral.norm_integral_le_integral_norm hat.le).trans
    (intervalIntegral.integral_mono_on_of_le_Ioo hat.le
      (intervalIntegrable_of_norm_le_window hat hf hb h).norm hb h)
/-- Direct first-jet transfer over an arbitrary source-time interval.
The kernel is only used at strictly positive source times and positive lags. -/
theorem exists_covariantCurvatureDuhamel_window_firstJet :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {a t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Icc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q → 0 ≤ a → a < t → t ≤ T → t ≤ 1 →
      ∀ (g : ℝ → C(Torus2, OneFormVal E)), ContinuousOn g (Ioo 0 t) →
        IntervalIntegrable (fun s => ‖g s‖) volume a t →
        IntervalIntegrable (fun s => ‖g s‖ / Real.sqrt (t - s)) volume a t →
        ∃ J : torusC1Submodule (OneFormVal E), ∀ x,
          J.1.1 x = (∫ s in a..t, ∫ y, q s y t x (g s y)) ∧
          covariantGradientOneForm act (B t) J.1.1 x =
            (∫ s in a..t, covariantCurvatureHeatGradientIntegral act (B t) q s t (g s) x) ∧
          ‖J.1.1 x‖ ≤ curvatureHeatGradientFactor S act B 0 t * (∫ s in a..t, ‖g s‖) ∧
          ‖covariantGradientOneForm act (B t) J.1.1 x‖ ≤
            C * curvatureHeatGradientFactor S act B 0 t *
              (∫ s in a..t, ‖g s‖ / Real.sqrt (t - s)) := by
  obtain ⟨C, hC, hK⟩ := exists_norm_covariantCurvatureHeatGradientIntegral_le
    (𝔨 := 𝔨) (E := E) (V := V) (n := n)
  refine ⟨C, hC, ?_⟩
  intro S act hAct hSkew a t T B hB q hq ha hat htT ht₁ g hgc hRaw hWeighted
  have ht := ha.trans_lt hat
  let M := curvatureHeatGradientFactor S act B 0 t
  have hM : 0 ≤ M := curvatureHeatGradientFactor_nonneg S act B ht.le
  have hCM : 0 ≤ C * M := mul_nonneg hC.le hM
  have hB₂ : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 t ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono (Set.prod_mono (Icc_subset_Icc_right htT) Subset.rfl)
  have hB' : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun s hs => hB.2 s (interior_mono Ioc_subset_Icc_self hs)⟩
  obtain ⟨H, hH⟩ := exists_continuous_covariantCurvatureHeatJet S act hq htT g hgc
  let Z (s : ℝ) : torusC1Submodule (OneFormVal E) :=
    if hs : s ∈ Ioo a t then H ⟨s, ha.trans_lt hs.1, hs.2⟩ else 0
  have hZ (s : ℝ) (hs : s ∈ Ioo a t) : Z s = H ⟨s, ha.trans_lt hs.1, hs.2⟩ := dite_eq_left hs
  have hZc : ContinuousOn Z (Ioo a t) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let i (s : Ioo a t) : Ioo (0 : ℝ) t := ⟨s, ha.trans_lt s.property.1, s.property.2⟩
    have hi : Continuous i := continuous_subtype_val.subtype_mk _
    exact (H.continuous.comp hi).congr fun s => (hZ s s.property).symm
  let f (s : ℝ) := ‖g s‖
  let f₁ (s : ℝ) := f s / Real.sqrt (t - s)
  have hVal (s : ℝ) (hs : s ∈ Ioo a t) (x : Torus2) : ‖(Z s).1.1 x‖ ≤ M * f s := by
    have hs₀ := ha.trans_lt hs.1
    rw [hZ s hs, (hH ⟨s, hs₀, hs.2⟩ x).1]
    have h := norm_integral_curvatureHeatKernel_apply_le S act hSkew hB' hq hs₀ hs.2 htT (g s) x
    exact h.trans
      (mul_le_mul_of_nonneg_right
        (curvatureHeatGradientFactor_le_initial S act hs₀.le hs.2 hB₂).2 (norm_nonneg _))
  have hGrad (s : ℝ) (hs : s ∈ Ioo a t) (x : Torus2) :
      ‖covariantGradientOneForm act (B t) (Z s).1.1 x‖ ≤ (C * M) * f₁ s := by
    have hs₀ := ha.trans_lt hs.1
    rw [hZ s hs, (hH ⟨s, hs₀, hs.2⟩ x).2]
    have h := hK S act hAct hSkew hB' hq hs₀ hs.2 htT
      ((sub_le_self _ hs₀.le).trans ht₁) (g s) x
    apply h.trans
    change C * curvatureHeatGradientFactor S act B s t * f s / Real.sqrt (t - s) ≤
      (C * M) * (f s / Real.sqrt (t - s))
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (curvatureHeatGradientFactor_le_initial S act hs₀.le hs.2 hB₂).1
        hC.le) (div_nonneg (norm_nonneg (g s)) (Real.sqrt_nonneg _))
  have hBc : Continuous (B t) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hB₂ ⟨ht.le, le_rfl⟩).continuous
  obtain ⟨A, hAb⟩ := isCompact_univ.exists_bound_of_continuousOn hBc.continuousOn
  have hA : 0 ≤ A := (norm_nonneg (B t 0)).trans (hAb 0 (mem_univ _))
  let D (s : ℝ) := 2 * (M * f s + 2 * ((C * M) * f₁ s +
    (‖act.toContinuousBilinearMap‖ * A) * (M * f s)))
  have hDI : IntervalIntegrable D volume a t := by
    have hValI := hRaw.const_mul M
    have hGradI := hWeighted.const_mul (C * M)
    exact (hValI.add ((hGradI.add (hValI.const_mul
      (‖act.toContinuousBilinearMap‖ * A))).const_mul 2)).const_mul 2
  have hZI : IntervalIntegrable Z volume a t :=
    intervalIntegrable_of_norm_le_window hat hZc hDI fun s hs =>
      norm_covariantJet_le act (B t) (Z s) hA (mul_nonneg hM (norm_nonneg _))
        (mul_nonneg hCM (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))
        (fun x => hAb x (mem_univ _)) (hVal s hs) (hGrad s hs)
  refine ⟨∫ s in a..t, Z s, ?_⟩
  intro x
  let L := (ContinuousMap.evalCLM (R := ℝ) (M := OneFormVal E) x).comp
    (torusJetValueCLM (W := OneFormVal E))
  let G := covariantGradientAtJetCLM act (B t) x
  have hVL : (∫ s in a..t, Z s).1.1 x = ∫ s in a..t, L (Z s) := by
    change L (∫ s in a..t, Z s) = _
    exact (L.intervalIntegral_comp_comm hZI).symm
  have hGL : covariantGradientOneForm act (B t) (∫ s in a..t, Z s).1.1 x =
      ∫ s in a..t, G (Z s) := by
    rw [← covariantGradientAtJetCLM_apply]
    exact (G.intervalIntegral_comp_comm hZI).symm
  refine ⟨hVL.trans (intervalIntegral.integral_congr_Ioo_of_le hat.le (fun s hs => ?_)),
    hGL.trans (intervalIntegral.integral_congr_Ioo_of_le hat.le (fun s hs => ?_)), ?_, ?_⟩
  · change (Z s).1.1 x = _
    rw [hZ s hs, (hH ⟨s, ha.trans_lt hs.1, hs.2⟩ x).1]
  · rw [covariantGradientAtJetCLM_apply, hZ s hs, (hH ⟨s, ha.trans_lt hs.1, hs.2⟩ x).2]
  · rw [hVL, ← intervalIntegral.integral_const_mul]
    exact norm_intervalIntegral_le_of_norm_le_window hat (L.continuous.comp_continuousOn hZc)
      (hRaw.const_mul M) fun s hs => hVal s hs x
  · rw [hGL, ← intervalIntegral.integral_const_mul]
    apply norm_intervalIntegral_le_of_norm_le_window hat (G.continuous.comp_continuousOn hZc)
      (hWeighted.const_mul (C * M))
    intro s hs
    change ‖covariantGradientAtJetCLM act (B t) x (Z s)‖ ≤ _
    rw [covariantGradientAtJetCLM_apply]
    exact hGrad s hs x
end CovariantJet
open Filter MeasureTheory Set
open scoped ContDiff Interval Topology
section WindowLinear
open Proofs
variable {n : ℕ} {𝔨 E V : Type*}
  [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
/-- Integrability of the actual curvature-kernel value on a compact source
window, with the positive-lag endpoints interpreted by interval integration. -/
theorem intervalIntegrable_covariantCurvatureHeat_window_apply
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a t T : ℝ} (ha : 0 ≤ a) (hat : a < t) (htT : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    (G : ℝ → C(Torus2, OneFormVal E)) (hG : ContinuousOn G (Ioo 0 t))
    (hGI : IntervalIntegrable (fun s => ‖G s‖) volume a t) (x : Torus2) :
    IntervalIntegrable (fun s => ∫ y, q s y t x (G s y)) volume a t := by
  let M := curvatureHeatGradientFactor S act B 0 t
  have hB₂ : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 t ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono (Set.prod_mono (Icc_subset_Icc_right htT) Subset.rfl)
  have hB' : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun s hs => hB.2 s (interior_mono Ioc_subset_Icc_self hs)⟩
  obtain ⟨H, hH⟩ := exists_continuous_covariantCurvatureHeatJet S act hq htT G hG
  have hC : ContinuousOn (fun s => ∫ y, q s y t x (G s y)) (Ioo a t) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let ι (s : Ioo a t) : Ioo 0 t := ⟨s, ha.trans_lt s.property.1, s.property.2⟩
    have hι : Continuous ι := continuous_subtype_val.subtype_mk _
    have hEval : Continuous (fun s : Ioo a t => (H (ι s)).1.1 x) :=
      ((torusJetValueCLM (W := OneFormVal E)).continuous.comp (H.continuous.comp hι)).eval
        continuous_const
    exact hEval.congr fun s => (hH (ι s) x).1
  apply intervalIntegrable_of_norm_le_window hat hC (hGI.const_mul M)
  intro s hs
  have hs₀ := ha.trans_lt hs.1
  refine (norm_integral_curvatureHeatKernel_apply_le S act hSkew hB' hq hs₀ hs.2 htT
    (G s) x).trans ?_
  exact mul_le_mul_of_nonneg_right
    (curvatureHeatGradientFactor_le_initial S act hs₀.le hs.2 hB₂).2 (norm_nonneg _)
/-- Difference of the genuine kernel integrals on a source-time window.
The spatial integration uses the actual continuous curvature kernel. -/
theorem covariantCurvatureDuhamel_window_apply_sub
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a t T : ℝ} (ha : 0 ≤ a) (hat : a < t) (htT : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    (G H : ℝ → C(Torus2, OneFormVal E)) (hG : ContinuousOn G (Ioo 0 t))
    (hH : ContinuousOn H (Ioo 0 t))
    (hGI : IntervalIntegrable (fun s => ‖G s‖) volume a t)
    (hHI : IntervalIntegrable (fun s => ‖H s‖) volume a t) (x : Torus2) :
    (∫ s in a..t, ∫ y, q s y t x ((G s - H s) y)) =
      (∫ s in a..t, ∫ y, q s y t x (G s y)) - (∫ s in a..t, ∫ y, q s y t x (H s y)) := by
  rw [← intervalIntegral.integral_sub
    (intervalIntegrable_covariantCurvatureHeat_window_apply S act hSkew ha hat htT hB hq G hG
      hGI x)
    (intervalIntegrable_covariantCurvatureHeat_window_apply S act hSkew ha hat htT hB hq H hH
      hHI x)]
  apply intervalIntegral.integral_congr_Ioo_of_le hat.le
  intro s hs
  have hs₀ := ha.trans_lt hs.1
  have hqC : Continuous (fun y => q s y t x) := by
    obtain ⟨z, rfl⟩ := torusProj_surjective x
    apply torusProj_isOpenQuotientMap.continuous_comp_iff.mp
    let r (v : Fin 2 → ℝ) := (s, v, t, z)
    have hr : Continuous r := continuous_const.prodMk (continuous_id.prodMk continuous_const)
    exact hq.1.continuousOn.comp_continuous hr
      (fun _ => show 0 < s ∧ s < t ∧ t ≤ T from ⟨hs₀, hs.2, htT⟩)
  have hGC : Continuous (fun y => q s y t x (G s y)) := hqC.clm_apply (G s).continuous
  have hHC : Continuous (fun y => q s y t x (H s y)) := hqC.clm_apply (H s).continuous
  simp only [ContinuousMap.sub_apply, map_sub]
  exact integral_sub (hGC.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hHC.integrable_of_hasCompactSupport (.of_compactSpace _))
end WindowLinear
section WindowValue
open Proofs
variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
/-- The value on a late Duhamel window uses the mass-one zeroth-order
majorant and only the exponential curvature factor. -/
theorem norm_covariantCurvatureDuhamel_window_value_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a t T : ℝ} (ha : 0 ≤ a) (hat : a < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    (hP : IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖)
      volume 0 t)
    (G : ℝ → C(Torus2, OneFormVal E)) (hG : IntervalIntegrable (fun s => ‖G s‖) volume a t)
    (x : Torus2) :
    ‖∫ s in a..t, ∫ y, q s y t x (G s y)‖ ≤
      Real.exp (∫ r in 0..t, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) *
        (∫ s in a..t, ‖G s‖) := by
  let P (r : ℝ) := ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖
  let A := Real.exp (∫ r in 0..t, P r)
  change ‖∫ s in a..t, ∫ y, q s y t x (G s y)‖ ≤ A * (∫ s in a..t, ‖G s‖)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le hat.le _ (hG.const_mul A)
  have hAE : Ioo a t =ᵐ[(volume : Measure ℝ)] Ioc a t := Ioo_ae_eq_Ioc
  filter_upwards [hAE] with s hsEq hs
  have hs' : s ∈ Ioo a t := hsEq.mpr hs
  have hs₀ : 0 < s := ha.trans_lt hs'.1
  have hspan : (∫ r in s..t, P r) ≤ ∫ r in 0..t, P r :=
    intervalIntegral.integral_mono_interval hs₀.le hs'.2.le le_rfl
      (Eventually.of_forall fun r => Real.iSup_nonneg fun z =>
        ContinuousLinearMap.opNorm_nonneg (curvatureHeatPotential S act (B r) z)) hP
  exact (norm_integral_curvatureHeatKernel_apply_le S act hSkew hB hq hs₀ hs'.2 ht (G s) x).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hspan) (norm_nonneg _))
end WindowValue
section WindowFactor
open Proofs
variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
/-- The initial-slab curvature factor is monotone in its terminal time.
The two continuity premises describe the actual integrands in this factor. -/
theorem curvatureHeatGradientFactor_le_final_of_continuousOn
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {t b : ℝ} (ht : 0 ≤ t) (htb : t ≤ b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hP : ContinuousOn (fun r => ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) (Icc 0 b))
    (hF : ContinuousOn (fun r => ⨆ z : Torus2, ‖covariantGradient S.bracket (B r)
      (fun y => curvature S (B r) y 0 1) z‖) (Icc 0 b)) :
    curvatureHeatGradientFactor S act B 0 t ≤ curvatureHeatGradientFactor S act B 0 b := by
  let P (r : ℝ) := ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖
  let W (r : ℝ) := Real.sqrt (r - 0) * (2 * ‖act.toContinuousBilinearMap‖ *
    ⨆ z : Torus2, ‖covariantGradient S.bracket (B r) (fun y => curvature S (B r) y 0 1) z‖)
  have hPc : ContinuousOn P (Icc 0 b) := hP
  have hP₀ (r : ℝ) : 0 ≤ P r :=
    Real.iSup_nonneg fun z =>
      ContinuousLinearMap.opNorm_nonneg (curvatureHeatPotential S act (B r) z)
  have hWc : ContinuousOn W (Icc 0 b) :=
    ((Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn).mul
      (hF.const_mul _)
  have hW₀ (r : ℝ) : 0 ≤ W r :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg
      (mul_nonneg zero_le_two (ContinuousLinearMap.opNorm_nonneg _))
      (Real.iSup_nonneg fun _ => norm_nonneg _))
  have hP' : (∫ r in 0..t, P r) ≤ ∫ r in 0..b, P r :=
    intervalIntegral.integral_mono_interval le_rfl ht htb (Eventually.of_forall hP₀)
      (hPc.intervalIntegrable_of_Icc (ht.trans htb))
  have hW' : (∫ r in 0..t, W r) ≤ ∫ r in 0..b, W r :=
    intervalIntegral.integral_mono_interval le_rfl ht htb (Eventually.of_forall hW₀)
      (hWc.intervalIntegrable_of_Icc (ht.trans htb))
  change Real.exp (2 * ∫ r in 0..t, P r) * (1 + ∫ r in 0..t, W r) ≤
    Real.exp (2 * ∫ r in 0..b, P r) * (1 + ∫ r in 0..b, W r)
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hP' zero_le_two))
    (add_le_add le_rfl hW') (add_nonneg zero_le_one
      (intervalIntegral.integral_nonneg ht (fun r _ => hW₀ r))) (Real.exp_nonneg _)
end WindowFactor
section ScalarLag
private theorem inv_sqrt_eq_neg_half_rpow {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x)⁻¹ = x ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg hx, Real.sqrt_eq_rpow]
theorem intervalIntegrable_invSqrt_window {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun r => (Real.sqrt (b - r))⁻¹) volume a b := by
  have h : IntervalIntegrable (fun r : ℝ => (Real.sqrt r)⁻¹) volume 0 (b - a) := by
    apply (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)).congr
    intro r hr
    rw [uIoc_of_le (sub_nonneg.mpr hab)] at hr
    exact (inv_sqrt_eq_neg_half_rpow hr.1.le).symm
  simpa only [sub_zero, sub_sub_cancel] using (h.comp_sub_left b).symm
theorem integral_invSqrt_window {a b : ℝ} (hab : a ≤ b) :
    (∫ r in a..b, (Real.sqrt (b - r))⁻¹) = 2 * Real.sqrt (b - a) := by
  rw [intervalIntegral.integral_comp_sub_left (fun r => (Real.sqrt r)⁻¹), sub_self]
  calc
    (∫ r in 0..(b - a), (Real.sqrt r)⁻¹) = ∫ r in 0..(b - a), r ^ (-(1 / 2 : ℝ)) :=
      intervalIntegral.integral_congr (fun r hr => by
        rw [uIcc_of_le (sub_nonneg.mpr hab)] at hr
        exact inv_sqrt_eq_neg_half_rpow hr.1)
    _ = _ := by
      rw [integral_rpow (Or.inl (by norm_num)),
        show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num),
        sub_zero, Real.sqrt_eq_rpow]
      ring
/-- A uniform force error bounds both its raw time integral and its
inverse-square-root weighted time integral on the closed window. -/
theorem intervalIntegrable_force_window_and_invSqrt_le {a b M : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hfM : ∀ s ∈ Icc a b, f s ≤ M) :
    IntervalIntegrable f volume a b ∧
      (∫ s in a..b, f s) ≤ M * (b - a) ∧
      IntervalIntegrable (fun s => f s / Real.sqrt (b - s)) volume a b ∧
      (∫ s in a..b, f s / Real.sqrt (b - s)) ≤ 2 * M * Real.sqrt (b - a) := by
  have hRaw : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have hInv := intervalIntegrable_invSqrt_window hab
  have hWeight : IntervalIntegrable (fun s => f s / Real.sqrt (b - s)) volume a b := by
    have h := hInv.mul_continuousOn (by rwa [uIcc_of_le hab])
    simpa only [div_eq_mul_inv, mul_comm] using h
  refine ⟨hRaw, ?_, hWeight, ?_⟩
  · have h : (∫ s in a..b, f s) ≤ ∫ _ in a..b, M :=
      intervalIntegral.integral_mono_on_of_le_Ioo hab hRaw intervalIntegrable_const
        (fun s hs => hfM s (Ioo_subset_Icc_self hs))
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
  · have h : (∫ s in a..b, f s / Real.sqrt (b - s)) ≤ ∫ s in a..b, M * (Real.sqrt (b - s))⁻¹ :=
      intervalIntegral.integral_mono_on_of_le_Ioo hab hWeight (hInv.const_mul M)
        (fun s hs => by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (hfM s (Ioo_subset_Icc_self hs))
            (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    rw [intervalIntegral.integral_const_mul, integral_invSqrt_window hab] at h
    exact h.trans_eq (by ring)
end ScalarLag
section FirstJetSubtraction
open Proofs
variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Subtraction of first covariant derivatives on the smooth spatial slices. -/
theorem covariantGradientOneForm_sub_of_contDiff
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤)
    {u v : Torus2 → OneFormVal E} (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (hv : ContDiff ℝ 1 (v ∘ torusProj)) (x : Torus2) :
    covariantGradientOneForm act A (fun y => u y - v y) x =
      covariantGradientOneForm act A u x - covariantGradientOneForm act A v x := by
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  have hu' : ContDiff ℝ 1 ((fun y => u y i) ∘ torusProj) := P.contDiff.comp hu
  have hv' : ContDiff ℝ 1 ((fun y => v y i) ∘ torusProj) := P.contDiff.comp hv
  change covD act A j (fun y => u y i - v y i) x =
    covD act A j (fun y => u y i) x - covD act A j (fun y => v y i) x
  exact congrFun (covD_sub_of_contDiff act A hu' hv' j) x
end FirstJetSubtraction
section WindowStability
open Proofs
variable {n : ℕ} {𝔨 E V : Type*}
  [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
/-- Uniform force errors control both the actual value and the first
covariant derivative of the curvature Duhamel response through
any terminal time on the positive window. -/
theorem exists_covariantCurvatureDuhamel_window_stability :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {a b t T : ℝ}, 0 ≤ a → a < t → t ≤ b → b ≤ T → b ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Icc 0 T) B →
      ContinuousOn (fun r => ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) (Icc 0 b) →
      ContinuousOn (fun r => ⨆ z : Torus2, ‖covariantGradient S.bracket (B r)
        (fun y => curvature S (B r) y 0 1) z‖) (Icc 0 b) →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q →
        ∀ (G H : ℝ → C(Torus2, OneFormVal E)), Continuous G → Continuous H →
        ∀ {δ : ℝ}, 0 ≤ δ → (∀ s ∈ Icc a b, ‖G s - H s‖ ≤ δ) →
        ∀ (J K : torusC1Submodule (OneFormVal E)),
          (∀ x, J.1.1 x = ∫ s in a..t, ∫ y, q s y t x (G s y)) →
          (∀ x, K.1.1 x = ∫ s in a..t, ∫ y, q s y t x (H s y)) →
          ∀ x, ‖J.1.1 x - K.1.1 x‖ ≤
              Real.exp (∫ r in 0..b, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) *
                (b - a) * δ ∧
            ‖covariantGradientOneForm act (B t) J.1.1 x -
              covariantGradientOneForm act (B t) K.1.1 x‖ ≤
                2 * C * curvatureHeatGradientFactor S act B 0 b * Real.sqrt (b - a) * δ := by
  obtain ⟨C, hC, hTransfer⟩ := exists_covariantCurvatureDuhamel_window_firstJet
    (𝔨 := 𝔨) (E := E) (V := V) (n := n)
  refine ⟨C, hC, ?_⟩
  intro S act hAct hSkew a b t T ha hat htb hbT hb₁ B hB hPc hFc q hq G H hG hH δ hδ hδU J K hJ hK x
  have ht : 0 < t := ha.trans_lt hat
  have hb : 0 < b := ht.trans_le htb
  have htT := htb.trans hbT
  let I (r : ℝ) := ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖
  let A := Real.exp (∫ r in 0..b, I r)
  let M := curvatureHeatGradientFactor S act B 0 b
  have hM : 0 ≤ M := curvatureHeatGradientFactor_nonneg S act B hb.le
  have hA : 0 ≤ A := Real.exp_nonneg _
  let P := fun s => G s - H s
  have hP : Continuous P := hG.sub hH
  have hδ' : ∀ s ∈ Icc a t, ‖P s‖ ≤ δ := fun s hs => hδU s ⟨hs.1, hs.2.trans htb⟩
  obtain ⟨hP₁, hPraw, hP₂, hPlag⟩ :=
    intervalIntegrable_force_window_and_invSqrt_le hat.le hP.norm.continuousOn hδ'
  have hGi : IntervalIntegrable (fun s => ‖G s‖) volume a t :=
    hG.norm.continuousOn.intervalIntegrable_of_Icc hat.le
  have hHi : IntervalIntegrable (fun s => ‖H s‖) volume a t :=
    hH.norm.continuousOn.intervalIntegrable_of_Icc hat.le
  obtain ⟨L, hL⟩ := hTransfer S act hAct hSkew hB hq ha hat htT (htb.trans hb₁) P
    hP.continuousOn hP₁ hP₂
  have hD (y : Torus2) : L.1.1 y = J.1.1 y - K.1.1 y := by
    rw [(hL y).1, hJ y, hK y]
    exact covariantCurvatureDuhamel_window_apply_sub S act hSkew ha hat htT hB hq
      G H hG.continuousOn hH.continuousOn hGi hHi y
  have hB' : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun r hr => hB.2 r (interior_mono Ioc_subset_Icc_self hr)⟩
  have hI₀ (r : ℝ) : 0 ≤ I r := Real.iSup_nonneg fun _ => ContinuousLinearMap.opNorm_nonneg _
  have hIt : IntervalIntegrable I volume 0 t :=
    (hPc.mono (Icc_subset_Icc_right htb)).intervalIntegrable_of_Icc ht.le
  have hIb : (∫ r in 0..t, I r) ≤ ∫ r in 0..b, I r :=
    intervalIntegral.integral_mono_interval le_rfl ht.le htb (Eventually.of_forall hI₀)
      (hPc.intervalIntegrable_of_Icc hb.le)
  have hRaw₀ : 0 ≤ ∫ s in a..t, ‖P s‖ :=
    intervalIntegral.integral_nonneg hat.le fun _ _ => norm_nonneg _
  have hLag₀ : 0 ≤ ∫ s in a..t, ‖P s‖ / Real.sqrt (t - s) :=
    intervalIntegral.integral_nonneg hat.le fun _ _ => by positivity
  have hV := norm_covariantCurvatureDuhamel_window_value_le S act hSkew ha hat htT hB' hq hIt P
    hP₁ x
  constructor
  · rw [← hD x, (hL x).1]
    calc
      _ ≤ _ := hV
      _ ≤ A * (∫ s in a..t, ‖P s‖) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hIb) hRaw₀
      _ ≤ A * (δ * (t - a)) := mul_le_mul_of_nonneg_left hPraw hA
      _ ≤ A * (δ * (b - a)) := by gcongr
      _ = _ := by dsimp only [A, I]; ring
  · have hDL : (L.1.1 : Torus2 → OneFormVal E) = fun y => J.1.1 y - K.1.1 y := funext hD
    have hDer := (hL x).2.2.2
    rw [hDL, covariantGradientOneForm_sub_of_contDiff act (B t)
      (contDiff_torusC1Value J) (contDiff_torusC1Value K)] at hDer
    have hMmono := curvatureHeatGradientFactor_le_final_of_continuousOn S act ht.le htb hPc hFc
    calc
      _ ≤ _ := hDer
      _ ≤ C * M * (∫ s in a..t, ‖P s‖ / Real.sqrt (t - s)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMmono hC.le) hLag₀
      _ ≤ C * M * (2 * δ * Real.sqrt (t - a)) :=
        mul_le_mul_of_nonneg_left hPlag (mul_nonneg hC.le hM)
      _ ≤ C * M * (2 * δ * Real.sqrt (b - a)) := by gcongr
      _ = _ := by dsimp only [M]; ring
end WindowStability
section TerminalBound
open Proofs
variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
/-- A uniform late-window bound for the terminal Hessian of the actual
smooth zero-data forced equation. The value and first jet enter with
separate curvature weights. -/
theorem norm_terminalCovariantHessian_forced_zero_le_of_bounds
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hAct : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u G : ℝ → Torus2 → OneFormVal E}
    (hu : ContDiffOn ℝ 4 (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
    (hu₀ : ∀ y, u a y = 0)
    (hG : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => G p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
    (hEq : ∀ s ∈ Ioo a b, ∀ y, HasDerivAt (fun r => u r y)
      (covLapCurv S act (B s) (u s) y + G s y) s)
    {m₀ m₁ m₂ U₀ U₁ G₁ : ℝ}
    (hF₀ : ∀ s ∈ Icc a b, ∀ y, ‖curvature S (B s) y 0 1‖ ≤ m₀)
    (hF₁ : ∀ s ∈ Icc a b, ∀ y (i j d : Fin 2),
      ‖covD S.bracket (B s) d (fun z => curvature S (B s) z i j) y‖ ≤ m₁)
    (hF₂ : ∀ s ∈ Icc a b, ∀ y (i j d e : Fin 2),
      ‖covD S.bracket (B s) e (covD S.bracket (B s) d (fun z => curvature S (B s) z i j)) y‖ ≤ m₂)
    (hU₀ : ∀ s ∈ Icc a b, ∀ y, ‖u s y‖ ≤ U₀)
    (hU₁ : ∀ s ∈ Icc a b, ∀ y, ‖covariantGradientOneForm act (B s) (u s) y‖ ≤ U₁)
    (hG₁ : ∀ s ∈ Icc a b, ∀ y, ‖covariantGradientOneForm act (B s) (G s) y‖ ≤ G₁)
    (x : Torus2) :
    ‖covariantHessianOneForm act (B b) (u b) x‖ ≤
      Real.exp (96 * ‖act.toContinuousBilinearMap‖ * m₀ * (b - a)) *
        (128 * ‖act.toContinuousBilinearMap‖ * (3 * m₁ * U₁ + m₂ * U₀) * (b - a) +
          24 * G₁ * Real.sqrt (b - a)) := by
  obtain ⟨F, R, H, hPaths, hEnergy⟩ :=
    exists_terminalCovariantHessian_bound_forced_zero S act hAct hSkew ha hab hb hB hu hu₀ hG hEq
  let N (s : ℝ) : ℝ := ∑ j : Fin 2, ‖H j s‖
  let L (s : ℝ) := ‖R s‖ + N s / Real.sqrt (2 * (b - s))
  let c₀ := 96 * ‖act.toContinuousBilinearMap‖ * m₀
  let r₀ := 32 * ‖act.toContinuousBilinearMap‖ * (3 * m₁ * U₁ + m₂ * U₀)
  let g₀ := 2 * G₁
  let h := b - a
  let y₀ : Torus2 := torusProj 0
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hm₀ := (norm_nonneg _).trans (hF₀ a haI y₀)
  have hm₁ := (norm_nonneg _).trans (hF₁ a haI y₀ 0 1 0)
  have hm₂ := (norm_nonneg _).trans (hF₂ a haI y₀ 0 1 0 0)
  have hU₀' := (norm_nonneg _).trans (hU₀ a haI y₀)
  have hU₁' := (norm_nonneg _).trans (hU₁ a haI y₀)
  have hG₁' := (norm_nonneg _).trans (hG₁ a haI y₀)
  have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; positivity
  have hr₀ : 0 ≤ r₀ := by dsimp only [r₀]; positivity
  have hg₀ : 0 ≤ g₀ := by dsimp only [g₀]; positivity
  have hh : 0 ≤ h := sub_nonneg.mpr hab.le
  have hsqrt := Real.sqrt_nonneg h
  have hsqrtSq := Real.sq_sqrt hh
  have hF (s : ℝ) (hs : s ∈ Icc a b) : ‖F s‖ ≤ m₀ := by
    apply (ContinuousMap.norm_le _ hm₀).2
    intro y
    rw [(hPaths s hs y).1]
    exact hF₀ s hs y
  have hR (s : ℝ) (hs : s ∈ Icc a b) : ‖R s‖ ≤ r₀ := by
    apply (ContinuousMap.norm_le _ hr₀).2
    intro y
    rw [(hPaths s hs y).2.1]
    refine (norm_covariantHessianCurvatureForce_le S act (B s) (u s) y
      (hF₁ s hs y) (hF₂ s hs y)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (hU₁ s hs y) (by positivity))
        (mul_le_mul_of_nonneg_left (hU₀ s hs y) hm₂)) (by positivity)
  have hN₀ (s : ℝ) : 0 ≤ N s := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hN (s : ℝ) (hs : s ∈ Icc a b) : N s ≤ g₀ := by
    have hH (j : Fin 2) : ‖H j s‖ ≤ G₁ := by
      apply (ContinuousMap.norm_le _ hG₁').2
      intro y
      rw [(hPaths s hs y).2.2 j, norm_covariantHessianForceFlux_eq]
      exact hG₁ s hs y
    dsimp only [N, g₀]
    rw [Fin.sum_univ_two]
    exact (add_le_add (hH 0) (hH 1)).trans_eq (by ring)
  have hIC : (∫ s in a..b, 96 * ‖act.toContinuousBilinearMap‖ * ‖F s‖) ≤ c₀ * h := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, show h = |b - a| by exact (abs_of_nonneg hh).symm]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [uIoc_of_le hab.le] at hs
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hF s (Ioc_subset_Icc_self hs)) (by positivity)
  have hIN : (∫ s in a..b, N s ^ 2) ≤ g₀ ^ 2 * h := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, show h = |b - a| by exact (abs_of_nonneg hh).symm]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [uIoc_of_le hab.le] at hs
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hN₀ s) (hN s (Ioc_subset_Icc_self hs)) 2
  have hLag : IntervalIntegrable (fun s : ℝ => (Real.sqrt (b - s))⁻¹) volume a b :=
    intervalIntegrable_invSqrt_window hab.le
  have hIL : ‖∫ s in a..b, L s‖ ≤ r₀ * h + 2 * g₀ * Real.sqrt h := by
    have hDom : ∀ s ∈ Ioc a b, ‖L s‖ ≤ r₀ + g₀ * (Real.sqrt (b - s))⁻¹ := by
      intro s hs
      have hNs := hN s (Ioc_subset_Icc_self hs)
      have hInv : (Real.sqrt (2 * (b - s)))⁻¹ ≤ (Real.sqrt (b - s))⁻¹ := by
        by_cases heq : s = b
        · simp [heq]
        have hpos := sub_pos.mpr (lt_of_le_of_ne hs.2 heq)
        exact (inv_le_inv₀
          (Real.sqrt_pos.2 (mul_pos (by norm_num) hpos)) (Real.sqrt_pos.2 hpos)).2
          (Real.sqrt_le_sqrt (by linarith))
      rw [Real.norm_of_nonneg (by dsimp only [L]; positivity)]
      dsimp only [L]
      rw [div_eq_mul_inv]
      exact add_le_add (hR s (Ioc_subset_Icc_self hs))
        (mul_le_mul hNs hInv (inv_nonneg.mpr (Real.sqrt_nonneg _)) hg₀)
    have hConst : IntervalIntegrable (fun _ : ℝ => r₀) volume a b := intervalIntegrable_const
    calc
      _ ≤ ∫ s in a..b, r₀ + g₀ * (Real.sqrt (b - s))⁻¹ :=
        intervalIntegral.norm_integral_le_of_norm_le hab.le (Eventually.of_forall hDom)
          (hConst.add (hLag.const_mul g₀))
      _ = _ := by
        rw [intervalIntegral.integral_add hConst (hLag.const_mul g₀),
          intervalIntegral.integral_const_mul g₀ (fun s => (Real.sqrt (b - s))⁻¹),
          integral_invSqrt_window hab.le, intervalIntegral.integral_const, smul_eq_mul]
        dsimp only [h]
        ring
  have hILsq : (∫ s in a..b, L s) ^ 2 ≤ (r₀ * h + 2 * g₀ * Real.sqrt h) ^ 2 := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) hIL 2
    simpa only [Real.norm_eq_abs, sq_abs] using hp
  have hCore : 4 * (∫ s in a..b, N s ^ 2) + 8 * (∫ s in a..b, L s) ^ 2 ≤
      (4 * r₀ * h + 12 * g₀ * Real.sqrt h) ^ 2 := calc
    _ ≤ 4 * (g₀ ^ 2 * h) + 8 * (r₀ * h + 2 * g₀ * Real.sqrt h) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hIN (by norm_num))
        (mul_le_mul_of_nonneg_left hILsq (by norm_num))
    _ ≤ _ := by
      have hgh : g₀ ^ 2 * h = (g₀ * Real.sqrt h) ^ 2 :=
        (congrArg (fun a : ℝ => g₀ ^ 2 * a) hsqrtSq.symm).trans (mul_pow _ _ _).symm
      rw [hgh]
      have hr : 0 ≤ r₀ * h := by positivity
      have hg : 0 ≤ g₀ * Real.sqrt h := by positivity
      nlinarith only [sq_nonneg (r₀ * h), sq_nonneg (g₀ * Real.sqrt h),
        mul_nonneg hr hg]
  have hExp : Real.exp (2 * ∫ s in a..b, 96 * ‖act.toContinuousBilinearMap‖ * ‖F s‖) ≤
      Real.exp (c₀ * h) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hIC])
  have hEnd := hEnergy x
  change ‖covariantHessianOneForm act (B b) (u b) x‖ ^ 2 ≤
    Real.exp (2 * ∫ s in a..b, 96 * ‖act.toContinuousBilinearMap‖ * ‖F s‖) *
      (4 * (∫ s in a..b, N s ^ 2) + 8 * (∫ s in a..b, L s) ^ 2) at hEnd
  have hCore₀ : 0 ≤ 4 * (∫ s in a..b, N s ^ 2) + 8 * (∫ s in a..b, L s) ^ 2 :=
    add_nonneg (mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg hab.le (fun s _ => sq_nonneg _))) (by positivity)
  have hSq := hEnd.trans (mul_le_mul hExp hCore hCore₀ (sq_nonneg _))
  rw [← mul_pow] at hSq
  have hLe := (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ Real.exp (c₀ * h) *
      (4 * r₀ * h + 12 * g₀ * Real.sqrt h) by positivity)).mp hSq
  convert hLe using 1
  dsimp only [c₀, r₀, g₀, h]
  ring
end TerminalBound
section Subtraction
open Proofs
variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E]
/-- Subtracting two smooth positive-time fields subtracts their actual
covariant Hessians in the physical one-form carrier. -/
theorem covariantHessianOneForm_sub_of_contDiff
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} {u v : Torus2 → OneFormVal E}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (hv : ContDiff ℝ 2 (v ∘ torusProj)) (x : Torus2) :
    covariantHessianOneForm act A (fun y => u y - v y) x =
      covariantHessianOneForm act A u x - covariantHessianOneForm act A v x := by
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro k
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  have hu' : ContDiff ℝ 2 ((fun y => u y i) ∘ torusProj) := P.contDiff.comp hu
  have hv' : ContDiff ℝ 2 ((fun y => v y i) ∘ torusProj) := P.contDiff.comp hv
  let D (f : Torus2 → OneFormVal E) (y : Torus2) := covariantGradientOneForm act A f y i j
  have huD : ContDiff ℝ 1 (D u ∘ torusProj) :=
    contDiff_covD_comp_torusProj act hA (by norm_num; exact hu') j
  have hvD : ContDiff ℝ 1 (D v ∘ torusProj) :=
    contDiff_covD_comp_torusProj act hA (by norm_num; exact hv') j
  have hD : D (fun y => u y - v y) = D u - D v := by
    funext y
    dsimp only [D]
    rw [covariantGradientOneForm_sub_of_contDiff act A (hu.of_le (by norm_num))
      (hv.of_le (by norm_num))]
    rfl
  change covD act A k (D (fun y => u y - v y)) x =
    covD act A k (D u) x - covD act A k (D v) x
  rw [hD]
  exact congrFun (covD_sub_of_contDiff act A huD hvD k) x
variable {n : ℕ} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
/-- Linearity of the exact curvature-coupled generator on spatial C²
fields, used to apply the terminal estimate to smooth force errors. -/
theorem covLapCurv_sub_of_spatialContDiff (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} {u v : Torus2 → OneFormVal E}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (hv : ContDiff ℝ 2 (v ∘ torusProj)) (x : Torus2) :
    covLapCurv S act A (fun y => u y - v y) x =
      covLapCurv S act A u x - covLapCurv S act A v x := by
  apply PiLp.ext
  intro i
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  have hUi : ContDiff ℝ 2 ((fun y => u y i) ∘ torusProj) := P.contDiff.comp hu
  have hVi : ContDiff ℝ 2 ((fun y => v y i) ∘ torusProj) := P.contDiff.comp hv
  have hi := congrFun (covLap_sub_of_contDiff act hA hUi hVi) x
  change covLap act A (fun y => u y i - v y i) x =
    covLap act A (fun y => u y i) x - covLap act A (fun y => v y i) x at hi
  simp only [covLapCurv, PiLp.add_apply, PiLp.sub_apply, ← curvatureHeatPotential_apply]
  change covLap act A (fun y => u y i - v y i) x +
    curvatureHeatPotential S act A x (u x - v x) i =
    (covLap act A (fun y => u y i) x + curvatureHeatPotential S act A x (u x) i) -
      (covLap act A (fun y => v y i) x + curvatureHeatPotential S act A x (v x) i)
  rw [hi, map_sub, PiLp.sub_apply]
  abel
end Subtraction
section TerminalStability
open Proofs
variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
/-- Uniform errors in the values, first jets and force first jets of
actual smooth zero-data forced solutions control their terminal
Hessians. This estimate uses only the positive slab. -/
theorem norm_terminalCovariantHessian_difference_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hAct : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u v G H : ℝ → Torus2 → OneFormVal E}
    (hu : ContDiffOn ℝ 4 (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
    (hv : ContDiffOn ℝ 4 (fun p : ℝ × (Fin 2 → ℝ) => v p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
    (hu₀ : ∀ y, u a y = 0) (hv₀ : ∀ y, v a y = 0)
    (hG : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => G p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
    (hH : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => H p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
    (huEq : ∀ s ∈ Ioo a b, ∀ y, HasDerivAt (fun r => u r y)
      (covLapCurv S act (B s) (u s) y + G s y) s)
    (hvEq : ∀ s ∈ Ioo a b, ∀ y, HasDerivAt (fun r => v r y)
      (covLapCurv S act (B s) (v s) y + H s y) s)
    {m₀ m₁ m₂ U₀ U₁ G₁ : ℝ}
    (hF₀ : ∀ s ∈ Icc a b, ∀ y, ‖curvature S (B s) y 0 1‖ ≤ m₀)
    (hF₁ : ∀ s ∈ Icc a b, ∀ y (i j d : Fin 2),
      ‖covD S.bracket (B s) d (fun z => curvature S (B s) z i j) y‖ ≤ m₁)
    (hF₂ : ∀ s ∈ Icc a b, ∀ y (i j d e : Fin 2),
      ‖covD S.bracket (B s) e (covD S.bracket (B s) d (fun z => curvature S (B s) z i j)) y‖ ≤ m₂)
    (hU₀ : ∀ s ∈ Icc a b, ∀ y, ‖u s y - v s y‖ ≤ U₀)
    (hU₁ : ∀ s ∈ Icc a b, ∀ y,
      ‖covariantGradientOneForm act (B s) (u s) y -
        covariantGradientOneForm act (B s) (v s) y‖ ≤ U₁)
    (hG₁ : ∀ s ∈ Icc a b, ∀ y,
      ‖covariantGradientOneForm act (B s) (G s) y -
        covariantGradientOneForm act (B s) (H s) y‖ ≤ G₁)
    (x : Torus2) :
    ‖covariantHessianOneForm act (B b) (u b) x -
        covariantHessianOneForm act (B b) (v b) x‖ ≤
      Real.exp (96 * ‖act.toContinuousBilinearMap‖ * m₀ * (b - a)) *
        (128 * ‖act.toContinuousBilinearMap‖ * (3 * m₁ * U₁ + m₂ * U₀) * (b - a) +
          24 * G₁ * Real.sqrt (b - a)) := by
  let w (s : ℝ) (y : Torus2) := u s y - v s y
  let K (s : ℝ) (y : Torus2) := G s y - H s y
  have hBD (s : ℝ) (hs : s ∈ Icc a b) : ContDiff ℝ 1 (B s ∘ torusProj) :=
    contDiff_torusLift_slice (hB.1.of_le (by simp)) ⟨ha.trans_le hs.1, hs.2.trans hb⟩
  have hSliceU (s : ℝ) (hs : s ∈ Icc a b) : ContDiff ℝ 2 (u s ∘ torusProj) :=
    contDiff_torusLift_slice (hu.of_le (by norm_num)) hs
  have hSliceV (s : ℝ) (hs : s ∈ Icc a b) : ContDiff ℝ 2 (v s ∘ torusProj) :=
    contDiff_torusLift_slice (hv.of_le (by norm_num)) hs
  have hSliceG (s : ℝ) (hs : s ∈ Icc a b) : ContDiff ℝ 1 (G s ∘ torusProj) :=
    contDiff_torusLift_slice (hG.of_le (by norm_num)) hs
  have hSliceH (s : ℝ) (hs : s ∈ Icc a b) : ContDiff ℝ 1 (H s ∘ torusProj) :=
    contDiff_torusLift_slice (hH.of_le (by norm_num)) hs
  have hEqW (s : ℝ) (hs : s ∈ Ioo a b) (y : Torus2) :
      HasDerivAt (fun r => w r y) (covLapCurv S act (B s) (w s) y + K s y) s := by
    have hs' := Ioo_subset_Icc_self hs
    refine ((huEq s hs y).sub (hvEq s hs y)).congr_deriv ?_
    dsimp only [w, K]
    rw [covLapCurv_sub_of_spatialContDiff S act (hBD s hs') (hSliceU s hs') (hSliceV s hs')]
    abel
  have hJ (s : ℝ) (hs : s ∈ Icc a b) (y : Torus2) :
      ‖covariantGradientOneForm act (B s) (w s) y‖ ≤ U₁ := by
    dsimp only [w]
    rw [covariantGradientOneForm_sub_of_contDiff act (B s)
      ((hSliceU s hs).of_le (by norm_num)) ((hSliceV s hs).of_le (by norm_num))]
    exact hU₁ s hs y
  have hL (s : ℝ) (hs : s ∈ Icc a b) (y : Torus2) :
      ‖covariantGradientOneForm act (B s) (K s) y‖ ≤ G₁ := by
    dsimp only [K]
    rw [covariantGradientOneForm_sub_of_contDiff act (B s) (hSliceG s hs) (hSliceH s hs)]
    exact hG₁ s hs y
  have hEnergy := norm_terminalCovariantHessian_forced_zero_le_of_bounds S act hAct hSkew
    ha hab hb hB (u := w) (G := K) (hu.sub hv)
    (fun y => by simp [w, hu₀ y, hv₀ y]) (hG.sub hH) hEqW hF₀ hF₁ hF₂ hU₀ hJ hL x
  have hbb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  dsimp only [w] at hEnergy
  rwa [covariantHessianOneForm_sub_of_contDiff act (hBD b hbb)
    (hSliceU b hbb) (hSliceV b hbb)] at hEnergy
/-- The genuine terminal Hessians of a smooth forced approximating
sequence are Cauchy in the spatial supremum norm when values, first
covariant derivatives and first covariant force derivatives converge
uniformly on the slab. -/
theorem exists_terminalCovariantHessian_tendsto_of_smooth_forced
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hAct : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u G : ℕ → ℝ → Torus2 → OneFormVal E}
    (hu : ∀ k, ContDiffOn ℝ 4 (fun p : ℝ × (Fin 2 → ℝ) => u k p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hu₀ : ∀ k y, u k a y = 0)
    (hG : ∀ k, ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => G k p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hEq : ∀ k s, s ∈ Ioo a b → ∀ y, HasDerivAt (fun r => u k r y)
      (covLapCurv S act (B s) (u k s) y + G k s y) s)
    {m₀ m₁ m₂ : ℝ}
    (hF₀ : ∀ s ∈ Icc a b, ∀ y, ‖curvature S (B s) y 0 1‖ ≤ m₀)
    (hF₁ : ∀ s ∈ Icc a b, ∀ y (i j d : Fin 2),
      ‖covD S.bracket (B s) d (fun z => curvature S (B s) z i j) y‖ ≤ m₁)
    (hF₂ : ∀ s ∈ Icc a b, ∀ y (i j d e : Fin 2),
      ‖covD S.bracket (B s) e (covD S.bracket (B s) d (fun z => curvature S (B s) z i j)) y‖ ≤ m₂)
    {e : ℕ → ℝ} (he₀ : Tendsto e atTop (𝓝 0))
    (hErr : ∀ k l N : ℕ, N ≤ k → N ≤ l → ∀ s ∈ Icc a b, ∀ y,
      ‖u k s y - u l s y‖ ≤ e N ∧
        ‖covariantGradientOneForm act (B s) (u k s) y -
          covariantGradientOneForm act (B s) (u l s) y‖ ≤ e N ∧
        ‖covariantGradientOneForm act (B s) (G k s) y -
          covariantGradientOneForm act (B s) (G l s) y‖ ≤ e N) :
    ∃ Q : ℕ → C(Torus2, OneFormVal (OneFormVal (OneFormVal E))),
      ∃ Q₀ : C(Torus2, OneFormVal (OneFormVal (OneFormVal E))),
        (∀ k x, Q k x = covariantHessianOneForm act (B b) (u k b) x) ∧
          Tendsto Q atTop (𝓝 Q₀) := by
  have hB₃ : ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) := (hB.1.of_le (by simp)).mono
    (Set.prod_mono (fun _ hs => ⟨ha.trans_le hs.1, hs.2.trans hb⟩) Subset.rfl)
  have hbb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hQc (k : ℕ) : Continuous (covariantHessianOneForm act (B b) (u k b)) := by
    have h : ContDiff ℝ 2 (covariantHessianOneForm act (B b) (u k b) ∘ torusProj) :=
      contDiff_torusLift_slice (f := fun s => covariantHessianOneForm act (B s) (u k s))
        (contDiffOn_covariantHessianOneForm_torusLift_two act hab hB₃ (hu k)) hbb
    exact torusProj_isOpenQuotientMap.continuous_comp_iff.mp h.continuous
  let Q (k : ℕ) : C(Torus2, OneFormVal (OneFormVal (OneFormVal E))) := ⟨_, hQc k⟩
  let C := Real.exp (96 * ‖act.toContinuousBilinearMap‖ * m₀ * (b - a)) *
    (128 * ‖act.toContinuousBilinearMap‖ * (3 * m₁ + m₂) * (b - a) + 24 * Real.sqrt (b - a))
  have hc : ∀ k l N : ℕ, N ≤ k → N ≤ l → dist (Q k) (Q l) ≤ C * e N := by
    intro k l N hk hl
    have hN (x : Torus2) := norm_terminalCovariantHessian_difference_le S act hAct hSkew
      ha hab hb hB (hu k) (hu l) (hu₀ k) (hu₀ l) (hG k) (hG l) (hEq k) (hEq l) hF₀ hF₁ hF₂
      (fun s hs y => (hErr k l N hk hl s hs y).1)
      (fun s hs y => (hErr k l N hk hl s hs y).2.1)
      (fun s hs y => (hErr k l N hk hl s hs y).2.2) x
    have hPoint (x : Torus2) : ‖(Q k - Q l) x‖ ≤ C * e N := by
      exact (hN x).trans_eq (by dsimp only [C]; ring)
    rw [dist_eq_norm]
    exact (ContinuousMap.norm_le _ ((norm_nonneg _).trans (hPoint (torusProj 0)))).mpr hPoint
  have hCauchy : CauchySeq Q := cauchySeq_of_le_tendsto_0 _ hc
    (by simpa only [mul_zero] using tendsto_const_nhds.mul he₀)
  obtain ⟨Q₀, hLim⟩ := cauchySeq_tendsto_of_complete hCauchy
  exact ⟨Q, Q₀, fun _ _ => rfl, hLim⟩
end TerminalStability

section Graph

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def ordinaryJetFromCovariant
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : C(Torus2, OneFormVal 𝔤))
    (f : C(Torus2, E)) (Q : Fin 2 → C(Torus2, E)) :
    C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) :=
  ∑ j,
    let L := ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) E (ContinuousLinearMap.proj j)
    L.compLeftContinuous ℝ Torus2
      (Q j - ⟨fun x => act (B x j) (f x), Continuous.clm_apply
        (act.toContinuousBilinearMap.continuous.comp
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp B.continuous))
        f.continuous⟩)

private theorem ordinaryJetFromCovariant_apply
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : C(Torus2, OneFormVal 𝔤))
    (f : C(Torus2, E)) (Q : Fin 2 → C(Torus2, E)) (x : Torus2) (z : Fin 2 → ℝ) :
    ordinaryJetFromCovariant act B f Q x z = ∑ j, z j • (Q j x - act (B x j) (f x)) := by
  rw [ordinaryJetFromCovariant, ContinuousMap.sum_apply, sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

private theorem hasFDerivAt_ordinaryJetFromCovariant
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : C(Torus2, OneFormVal 𝔤))
    (f : C(Torus2, E)) (Q : Fin 2 → C(Torus2, E))
    (hf : Differentiable ℝ (f ∘ torusProj))
    (hQ : ∀ j x, Q j x = covD act B j f x) (y : Fin 2 → ℝ) :
    HasFDerivAt (f ∘ torusProj) (ordinaryJetFromCovariant act B f Q (torusProj y)) y := by
  have hEq : ordinaryJetFromCovariant act B f Q (torusProj y) = fderiv ℝ (f ∘ torusProj) y := by
    rw [← torusSpatialDerivative_torusProj (hf y)]
    apply ContinuousLinearMap.ext
    intro z
    rw [ordinaryJetFromCovariant_apply]
    simp only [hQ, covD, add_sub_cancel_right, torusSpatialDerivative, sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  rw [hEq]
  exact (hf y).hasFDerivAt

private theorem tendstoUniformly_lift_of_tendsto_torusMap {W : Type*} [PseudoMetricSpace W]
    {f : ℕ → C(Torus2, W)} {g : C(Torus2, W)} (h : Tendsto f atTop (𝓝 g)) :
    TendstoUniformly (fun n => f n ∘ torusProj) (g ∘ torusProj) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn x
  exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (torusProj x)) (by rwa [dist_comm])

private theorem tendsto_ordinaryJetFromCovariant
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : C(Torus2, OneFormVal 𝔤))
    (f : ℕ → C(Torus2, E)) (Q : ℕ → Fin 2 → C(Torus2, E))
    {g : C(Torus2, E)} {R : Fin 2 → C(Torus2, E)}
    (hf : Tendsto f atTop (𝓝 g)) (hR : ∀ j, Tendsto (fun n => Q n j) atTop (𝓝 (R j))) :
    Tendsto (fun n => ordinaryJetFromCovariant act B (f n) (Q n)) atTop
      (𝓝 (ordinaryJetFromCovariant act B g R)) := by
  unfold ordinaryJetFromCovariant
  apply tendsto_finsetSum
  intro j _
  let L₀ := ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) E (ContinuousLinearMap.proj j)
  let L := L₀.compLeftContinuous ℝ Torus2
  let A (x : Torus2) := act.toContinuousBilinearMap (B x j)
  have hA : Continuous A := act.toContinuousBilinearMap.continuous.comp
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp B.continuous)
  let K (φ : C(Torus2, E)) : C(Torus2, E) :=
    ⟨fun x => A x (φ x), hA.clm_apply φ.continuous⟩
  have hK : Continuous K := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (hA.comp continuous_snd).clm_apply (continuous_fst.eval continuous_snd)
  have hKl : Tendsto (fun n => K (f n)) atTop (𝓝 (K g)) := (hK.tendsto g).comp hf
  have hSub : Tendsto (fun n => Q n j - K (f n)) atTop (𝓝 (R j - K g)) :=
    (hR j).sub hKl
  change Tendsto (fun n => L (Q n j - K (f n))) atTop (𝓝 (L (R j - K g)))
  exact (L.continuous.tendsto _).comp hSub

private theorem hasFDerivAt_ordinaryJetFromCovariant_of_tendsto
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : C(Torus2, OneFormVal 𝔤))
    (f : ℕ → C(Torus2, E)) (Q : ℕ → Fin 2 → C(Torus2, E))
    (hC : ∀ n, Differentiable ℝ (f n ∘ torusProj))
    (hQ : ∀ n (j : Fin 2) x, Q n j x = covD act B j (f n) x)
    {g : C(Torus2, E)} {R : Fin 2 → C(Torus2, E)}
    (hf : Tendsto f atTop (𝓝 g)) (hR : ∀ j, Tendsto (fun n => Q n j) atTop (𝓝 (R j))) :
    ∀ y, HasFDerivAt (g ∘ torusProj) (ordinaryJetFromCovariant act B g R (torusProj y)) y := by
  have hD := tendsto_ordinaryJetFromCovariant act B f Q hf hR
  have hD' := tendstoUniformly_lift_of_tendsto_torusMap hD
  have hF := tendstoUniformly_lift_of_tendsto_torusMap hf
  exact hasFDerivAt_of_tendstoUniformly hD'
    (fun n => hasFDerivAt_ordinaryJetFromCovariant act B (f n) (Q n) (hC n) (hQ n))
    (fun y => hF.tendsto_at y)

private theorem covD_eq_of_ordinaryJetFromCovariant_mem
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : C(Torus2, OneFormVal 𝔤))
    (g : C(Torus2, E)) (R : Fin 2 → C(Torus2, E))
    (hmem : (g, ordinaryJetFromCovariant act B g R) ∈ torusC1Submodule E)
    (j : Fin 2) (x : Torus2) : covD act B j g x = R j x := by
  let J : torusC1Submodule E := ⟨(g, ordinaryJetFromCovariant act B g R), hmem⟩
  have hD : torusPartial j g x = ordinaryJetFromCovariant act B g R x (Pi.single j 1) :=
    torusPartial_eq_torusC1Submodule_snd J j x
  rw [covD, hD, ordinaryJetFromCovariant_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

/-- For a fixed continuous connection the graph of its spatial covariant
derivatives is closed in the supremum norms of value and derivative. -/
theorem exists_torusFirstJet_of_tendsto_covariant
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : C(Torus2, OneFormVal 𝔤))
    (f : ℕ → C(Torus2, E)) (Q : ℕ → Fin 2 → C(Torus2, E))
    (hC : ∀ n, Differentiable ℝ (f n ∘ torusProj))
    (hQ : ∀ n (j : Fin 2) x, Q n j x = covD act B j (f n) x)
    {g : C(Torus2, E)} {R : Fin 2 → C(Torus2, E)}
    (hf : Tendsto f atTop (𝓝 g)) (hR : ∀ j, Tendsto (fun n => Q n j) atTop (𝓝 (R j))) :
    ∃ J : torusC1Submodule E, J.1.1 = g ∧ ∀ j x, covD act B j g x = R j x := by
  have hmem : (g, ordinaryJetFromCovariant act B g R) ∈ torusC1Submodule E :=
    hasFDerivAt_ordinaryJetFromCovariant_of_tendsto act B f Q hC hQ hf hR
  exact ⟨⟨(g, ordinaryJetFromCovariant act B g R), hmem⟩, rfl,
    covD_eq_of_ordinaryJetFromCovariant_mem act B g R hmem⟩

end Graph

section Hessian

open Proofs

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual covariant Hessian is the uniform limit of covariant
Hessians when the intervening first covariant derivatives converge
uniformly. The background is fixed at the terminal spatial slice. -/
theorem covariantHessianOneForm_eq_of_tendsto_firstJet
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B : C(Torus2, OneFormVal 𝔤)}
    (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (u : ℕ → (Torus2 → OneFormVal E)) (hu : ∀ n, ContDiff ℝ 2 (u n ∘ torusProj))
    (A : ℕ → C(Torus2, OneFormVal (OneFormVal E)))
    (Q : ℕ → C(Torus2, OneFormVal (OneFormVal (OneFormVal E))))
    (hA : ∀ n x, A n x = covariantGradientOneForm act B (u n) x)
    (hQ : ∀ n x, Q n x = covariantHessianOneForm act B (u n) x)
    {v : Torus2 → OneFormVal E}
    {A₀ : C(Torus2, OneFormVal (OneFormVal E))}
    {Q₀ : C(Torus2, OneFormVal (OneFormVal (OneFormVal E)))}
    (hA₀ : ∀ x, A₀ x = covariantGradientOneForm act B v x)
    (hAT : Tendsto A atTop (𝓝 A₀)) (hQT : Tendsto Q atTop (𝓝 Q₀)) :
    ∀ x, Q₀ x = covariantHessianOneForm act B v x := by
  intro x
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  let PA : OneFormVal (OneFormVal E) →L[ℝ] E :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) j).comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => OneFormVal E) i)
  let PQ (k : Fin 2) : OneFormVal (OneFormVal (OneFormVal E)) →L[ℝ] E :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) k).comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => OneFormVal E) j).comp
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => OneFormVal (OneFormVal E)) i))
  let U := PA.compLeftContinuous ℝ Torus2
  let V (k : Fin 2) := (PQ k).compLeftContinuous ℝ Torus2
  have hAj (n : ℕ) : (U (A n) : Torus2 → E) =
      fun y => covariantGradientOneForm act B (u n) y i j := by
    funext y
    change A n y i j = _
    rw [hA n y]
  have hD (n : ℕ) : Differentiable ℝ (U (A n) ∘ torusProj) := by
    rw [hAj n]
    have hn : ContDiff ℝ 2 ((fun y => u n y i) ∘ torusProj) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp (hu n)
    have h := contDiff_covD_comp_torusProj act hB (by norm_num; exact hn) j
    exact h.differentiable (by norm_num)
  have hQj (n : ℕ) (k : Fin 2) (y : Torus2) :
      V k (Q n) y = covD act B k (U (A n)) y := by
    change Q n y i j k = _
    rw [hQ n y, hAj n, covariantHessianOneForm_apply]
  obtain ⟨_, _, hLim⟩ := exists_torusFirstJet_of_tendsto_covariant act B
    (fun n => U (A n)) (fun n k => V k (Q n)) hD hQj
    (U.continuous.continuousAt.tendsto.comp hAT)
    (fun k => (V k).continuous.continuousAt.tendsto.comp hQT)
  apply PiLp.ext
  intro k
  have hU₀ : (U A₀ : Torus2 → E) = fun y => covariantGradientOneForm act B v y i j := by
    funext y
    change A₀ y i j = _
    rw [hA₀ y]
  have h := hLim k x
  rw [hU₀] at h
  exact h.symm


end Hessian

section SmoothForcedKernel

variable {n : ℕ} {𝔨 E V : Type*}
  [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem continuousOn_torusValuePath_of_lift {W : Type*} [TopologicalSpace W]
    {a b : ℝ} {u : ℝ → C(Torus2, W)}
    (h : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2)) (Icc a b ×ˢ univ)) :
    ContinuousOn u (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact ContinuousMap.continuous_of_continuous_uncurry _ (continuous_torusLift_slab
    (f := fun r => u r) h)

/-- A smooth approximation of the forcing graph yields an actual
smooth zero-datum forced solution, whose value agrees with the given
curvature kernel on every positive terminal slice of the source window. -/
theorem exists_smooth_forcedCovLapCurvSlab_kernel_approx
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    (G : C(Icc a b, torusC1Submodule (OneFormVal E))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : ℝ → torusC1Submodule (OneFormVal E), ∃ u : ℝ → C(Torus2, OneFormVal E),
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => (F p.1).1.1 (torusProj p.2)) ∧
      (∀ s : Icc a b, ‖F s - G s‖ < δ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2)) (Icc a b ×ˢ univ) ∧
      u a = 0 ∧
      (∀ s ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x)
        (covLapCurv S act (B s) (u s) x + (F s).1.1 x) s) ∧
      ∀ t ∈ Ioc a b, ∀ x, u t x = ∫ s in a..t, ∫ y, q s y t x ((F s).1.1 y) := by
  obtain ⟨F, hF, hClose⟩ := exists_jointSmooth_torusFirstJet_approx_on_slab hab G hδ
  have hB' := hB.1.mono
    (Set.prod_mono (fun _ hs => ⟨ha.le.trans hs.1, hs.2.trans hb⟩) Subset.rfl :
      Icc a b ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc 0 T ×ˢ univ)
  obtain ⟨u, P, hu, h₀, _, hEq⟩ := exists_smooth_forcedCovLapCurvSlab_zero S act hab hB'
    (G := fun r => (F r).1.1) hF.contDiffOn
  have huC : ContinuousOn u (Icc a b) := continuousOn_torusValuePath_of_lift hu.continuousOn
  have hFValueC : ContinuousOn (fun r => (F r).1.1) (Icc a b) :=
    continuousOn_torusValuePath_of_lift hF.continuous.continuousOn
  have hu₂ (s : ℝ) (hs : s ∈ Icc a b) : ContDiff ℝ 2 (u s ∘ torusProj) :=
    contDiff_torusLift_slice (f := fun r x => u r x) (hu.of_le (by simp)) hs
  have hP (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt u (P s) s :=
    (hEq s (Ioo_subset_Icc_self hs)).1.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  refine ⟨F, u, hF, hClose, hu, h₀, ?_, ?_⟩
  · intro s hs x
    have hEval :=
      (ContinuousMap.evalCLM (R := ℝ) (M := OneFormVal E) x).hasFDerivAt (x := u s)
    have h := hEval.comp_hasDerivAt s (hP s hs)
    exact h.congr_deriv ((hEq s (Ioo_subset_Icc_self hs)).2 x)
  · intro t ht x
    have hSub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have h := covariantCurvature_variationOfConstants S act hSkew ha ht.1 (ht.2.trans hb)
      hB hq u (fun s => (F s).1.1) (huC.mono hSub) (hFValueC.mono hSub)
      (fun s hs => hu₂ s (hSub (Ioo_subset_Icc_self hs)))
      (fun s hs => ?_) x
    · simpa only [h₀, ContinuousMap.zero_apply, map_zero, integral_zero, zero_add] using h
    · have hs' : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
      refine ⟨P s - (F s).1.1, ?_, fun y => ?_⟩
      · rw [sub_add_cancel]
        exact hP s hs'
      · rw [ContinuousMap.sub_apply, (hEq s (Ioo_subset_Icc_self hs')).2 y, add_sub_cancel_right]

end SmoothForcedKernel

section LateHessianLimit

open Proofs

variable {n : ℕ} {𝔨 E V : Type*}
  [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ E] in
theorem norm_torusJetValue_sub_le
    (J K : torusC1Submodule (OneFormVal E)) : ‖J.1.1 - K.1.1‖ ≤ ‖J - K‖ := by
  change ‖(J - K).1.1‖ ≤ max ‖(J - K).1.1‖ ‖(J - K).1.2‖
  exact le_max_left _ _

theorem norm_covariantGradientAtJet_sub_le
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨) (x : Torus2)
    (J K : torusC1Submodule (OneFormVal E)) :
    ‖covariantGradientOneForm act A J.1.1 x - covariantGradientOneForm act A K.1.1 x‖ ≤
      4 * (1 + ‖act.toContinuousBilinearMap‖ * ‖A x‖) * ‖J - K‖ := by
  let L := J - K
  let m := (1 + ‖act.toContinuousBilinearMap‖ * ‖A x‖) * ‖L‖
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hOp := covariantGradientAtJetCLM_apply act A L x
  rw [← covariantGradientAtJetCLM_apply act A J, ← covariantGradientAtJetCLM_apply act A K,
    ← map_sub]
  suffices h : ‖covariantGradientAtJetCLM act A x L‖ ≤ 4 * m by
    exact h.trans_eq (by dsimp only [m, L]; ring_nf; rfl)
  rw [hOp, show 4 * m = 2 * (2 * m) by ring]
  apply norm_oneForm_le_of_component_bounds _ (mul_nonneg zero_le_two hm)
  intro i
  apply norm_oneForm_le_of_component_bounds _ hm
  intro j
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  have hPart : torusPartial j (fun y => L.1.1 y i) x = P (L.1.2 x (Pi.single j 1)) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have h := P.hasFDerivAt.comp ξ (L.2 ξ)
    change HasFDerivAt ((fun y => L.1.1 y i) ∘ torusProj) _ ξ at h
    rw [torusPartial_torusProj h.differentiableAt, h.fderiv]
    rfl
  have hUnit : ‖(Pi.single j 1 : Fin 2 → ℝ)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    by_cases hk : k = j <;> simp [hk]
  have h₁ : ‖P (L.1.2 x (Pi.single j 1))‖ ≤ ‖L‖ := by
    calc
      _ ≤ ‖L.1.2 x (Pi.single j 1)‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖L.1.2 x‖ * ‖(Pi.single j 1 : Fin 2 → ℝ)‖ := (L.1.2 x).le_opNorm _
      _ ≤ ‖L.1.2 x‖ := mul_le_of_le_one_right (norm_nonneg _) hUnit
      _ ≤ ‖L‖ := (L.1.2.norm_coe_le_norm x).trans (le_max_right _ _)
  have h₂ : ‖act (A x j) (L.1.1 x i)‖ ≤ (‖act.toContinuousBilinearMap‖ * ‖A x‖) * ‖L‖ :=
    (act.toContinuousBilinearMap.le_opNorm₂ (A x j) (L.1.1 x i)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ j)
          (ContinuousLinearMap.opNorm_nonneg _))
        ((PiLp.norm_apply_le _ i).trans ((L.1.1.norm_coe_le_norm x).trans (le_max_left _ _)))
        (norm_nonneg _) (by positivity))
  change ‖covD act A j (fun y => L.1.1 y i) x‖ ≤ m
  rw [covD, hPart]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by dsimp only [m]; ring))

theorem continuous_covariantGradientOneForm_of_lift
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔨} (hA : Continuous A)
    {u : Torus2 → OneFormVal E} (hu : ContDiff ℝ 1 (u ∘ torusProj)) :
    Continuous (covariantGradientOneForm act A u) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  let R := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) j
  have hU : ContDiff ℝ 1 ((fun y => u y i) ∘ torusProj) := P.contDiff.comp hu
  change Continuous (fun x => covD act A j (fun y => u y i) x)
  exact (continuous_torusPartial hU j).add
    ((act.toContinuousBilinearMap.continuous.comp (R.continuous.comp hA)).clm_apply
      (continuous_of_continuous_comp_torusProj hU.continuous))

/-- The terminal Hessian of the genuine late Duhamel integral is the
uniform limit of the Hessians of actual smooth forced solutions.
The input force need only be continuous in the spatial first-jet norm. -/
theorem exists_covariantCurvatureDuhamel_window_hessian_limit
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hAct : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hbT : b ≤ T) (hb₁ : b ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Icc 0 T) B)
    (hPc : ContinuousOn (fun r => ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) (Icc 0 b))
    (hFc : ContinuousOn (fun r => ⨆ z : Torus2, ‖covariantGradient S.bracket (B r)
      (fun y => curvature S (B r) y 0 1) z‖) (Icc 0 b))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    {m₀ m₁ m₂ : ℝ}
    (hF₀ : ∀ s ∈ Icc a b, ∀ y, ‖curvature S (B s) y 0 1‖ ≤ m₀)
    (hF₁ : ∀ s ∈ Icc a b, ∀ y (i j d : Fin 2),
      ‖covD S.bracket (B s) d (fun z => curvature S (B s) z i j) y‖ ≤ m₁)
    (hF₂ : ∀ s ∈ Icc a b, ∀ y (i j d e : Fin 2),
      ‖covD S.bracket (B s) e (covD S.bracket (B s) d (fun z => curvature S (B s) z i j)) y‖ ≤ m₂)
    (G : C(Icc a b, torusC1Submodule (OneFormVal E))) :
    ∃ J : torusC1Submodule (OneFormVal E),
      ∃ Q : C(Torus2, OneFormVal (OneFormVal (OneFormVal E))),
        (∀ x, J.1.1 x = ∫ s in a..b, ∫ y,
          q s y b x ((IccExtend hab.le (fun r : Icc a b => (G r).1.1) s) y)) ∧
        ∀ x, Q x = covariantHessianOneForm act (B b) J.1.1 x := by
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by dsimp only [ε]; positivity
  have hεL : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hεM {k N : ℕ} (hk : N ≤ k) : ε k ≤ ε N := by
    dsimp only [ε]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hk 1)
  choose F u hFs hFG hus hu₀ hEq hUK using (fun k =>
    exists_smooth_forcedCovLapCurvSlab_kernel_approx S act hSkew ha hab hbT hB hq G (hε k))
  let AF (k : ℕ) (r : ℝ) : C(Torus2, OneFormVal E) :=
    IccExtend hab.le (fun s : Icc a b => (F k s).1.1) r
  let AG (r : ℝ) : C(Torus2, OneFormVal E) :=
    IccExtend hab.le (fun s : Icc a b => (G s).1.1) r
  have hAF (k : ℕ) : Continuous (AF k) :=
    (continuousOn_torusValuePath_of_lift (u := fun r => (F k r).1.1)
      (a := a) (b := b) (hFs k).continuous.continuousOn).domRestrict.Icc_extend'
  have hAG : Continuous AG :=
    ((torusJetValueCLM (W := OneFormVal E)).continuous.comp G.continuous).Icc_extend'
  have hAFe (k : ℕ) (s : ℝ) (hs : s ∈ Icc a b) : AF k s = (F k s).1.1 :=
    IccExtend_of_mem hab.le _ hs
  have hAGe (s : Icc a b) : AG s = (G s).1.1 := IccExtend_of_mem hab.le _ s.property
  have hFGe (k : ℕ) (s : ℝ) (hs : s ∈ Icc a b) : ‖AF k s - AG s‖ ≤ ε k := by
    rw [hAFe k s hs, hAGe ⟨s, hs⟩]
    exact (norm_torusJetValue_sub_le _ _).trans (hFG k ⟨s, hs⟩).le
  have hUK' (k : ℕ) (t : ℝ) (ht : t ∈ Ioc a b) (x : Torus2) :
      u k t x = ∫ s in a..t, ∫ y, q s y t x (AF k s y) := by
    rw [hUK k t ht x]
    apply intervalIntegral.integral_congr_Ioo_of_le ht.1.le
    intro s hs
    exact congrArg (fun g : C(Torus2, OneFormVal E) => ∫ y, q s y t x (g y))
      (hAFe k s ⟨hs.1.le, hs.2.le.trans ht.2⟩).symm
  have hu₁ (k : ℕ) (s : ℝ) (hs : s ∈ Icc a b) : ContDiff ℝ 1 (u k s ∘ torusProj) :=
    contDiff_torusLift_slice (f := fun r x => u k r x) ((hus k).of_le (by simp)) hs
  let JF (k : ℕ) (s : Icc a b) := torusFirstJet (u k s) (hu₁ k s s.property)
  obtain ⟨C, hC, hStab⟩ := exists_covariantCurvatureDuhamel_window_stability
    (𝔨 := 𝔨) (E := E) (V := V) (n := n)
  let P := Real.exp (∫ r in 0..b, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖)
  let M := curvatureHeatGradientFactor S act B 0 b
  let C₀ := P * (b - a)
  let C₁ := 2 * C * M * Real.sqrt (b - a)
  have hM : 0 ≤ M := curvatureHeatGradientFactor_nonneg S act B (ha.trans hab).le
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀, P]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hB' : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun r hr => hB.2 r (interior_mono Ioc_subset_Icc_self hr)⟩
  have hBS : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2)) (Icc a b ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono
      (Set.prod_mono (fun _ hs => ⟨ha.le.trans hs.1, hs.2.trans hbT⟩) Subset.rfl)
  obtain ⟨A, hA, hBA⟩ := exists_bound_torusLift_slab hBS.continuousOn
  let Cg := 4 * (1 + ‖act.toContinuousBilinearMap‖ * A)
  let D := C₀ + C₁ + Cg
  have hCg : 0 ≤ Cg := by dsimp only [Cg]; positivity
  have hη : Tendsto (fun N => D * (2 * ε N)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.mul hεL)
  have hFGsub (k l N : ℕ) (hk : N ≤ k) (hl : N ≤ l) (s : Icc a b) :
      ‖F k s - F l s‖ ≤ 2 * ε N := by
    calc
      _ ≤ ‖F k s - G s‖ + ‖G s - F l s‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε N + ε N :=
        add_le_add ((hFG k s).le.trans (hεM hk))
          ((norm_sub_rev (G s) (F l s)).trans_le ((hFG l s).le.trans (hεM hl)))
      _ = _ := (two_mul _).symm
  have hError (k l N : ℕ) (hk : N ≤ k) (hl : N ≤ l) (s : ℝ) (hs : s ∈ Icc a b) (y : Torus2) :
      ‖u k s y - u l s y‖ ≤ D * (2 * ε N) ∧
        ‖covariantGradientOneForm act (B s) (u k s) y -
          covariantGradientOneForm act (B s) (u l s) y‖ ≤ D * (2 * ε N) ∧
        ‖covariantGradientOneForm act (B s) ((F k s).1.1) y -
          covariantGradientOneForm act (B s) ((F l s).1.1) y‖ ≤ D * (2 * ε N) := by
    have hε₀ : 0 ≤ 2 * ε N := by positivity
    have hfg : ‖covariantGradientOneForm act (B s) (F k s).1.1 y -
        covariantGradientOneForm act (B s) (F l s).1.1 y‖ ≤ Cg * (2 * ε N) :=
      (norm_covariantGradientAtJet_sub_le act (B s) y (F k s) (F l s)).trans
        (mul_le_mul (by dsimp only [Cg]; gcongr; exact hBA s hs y)
          (hFGsub k l N hk hl ⟨s, hs⟩) (norm_nonneg _) hCg)
    suffices h : ‖u k s y - u l s y‖ ≤ D * (2 * ε N) ∧
        ‖covariantGradientOneForm act (B s) (u k s) y -
          covariantGradientOneForm act (B s) (u l s) y‖ ≤ D * (2 * ε N) from
      ⟨h.1, h.2, hfg.trans (mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith) hε₀)⟩
    rcases eq_or_lt_of_le hs.1 with heq | hlt
    · subst s
      simp only [hu₀, sub_self, norm_zero, and_self]
      exact mul_nonneg (by dsimp only [D]; positivity) hε₀
    · have hs' : s ∈ Ioc a b := ⟨hlt, hs.2⟩
      have h := hStab S act hAct hSkew ha.le hlt hs.2 hbT hb₁ hB hPc hFc hq
        (AF k) (AF l) (hAF k) (hAF l) hε₀
        (fun r hr => by
          rw [hAFe k r hr, hAFe l r hr]
          exact (norm_torusJetValue_sub_le _ _).trans (hFGsub k l N hk hl ⟨r, hr⟩))
        (JF k ⟨s, hs⟩) (JF l ⟨s, hs⟩) (hUK' k s hs') (hUK' l s hs') y
      exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith) hε₀),
        h.2.trans (mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith) hε₀)⟩
  obtain ⟨Q, Q₀, hQ, hQL⟩ := exists_terminalCovariantHessian_tendsto_of_smooth_forced
    S act hAct hSkew ha hab hbT hB'
    (u := fun k s y => u k s y) (G := fun k s y => (F k s).1.1 y)
    (fun k => (hus k).of_le (by simp))
    (fun k y => by simp [hu₀])
    (fun k => ((hFs k).of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).contDiffOn)
    hEq hF₀ hF₁ hF₂ hη hError
  obtain ⟨_, _, hJet⟩ := exists_covariantCurvatureDuhamel_window_firstJet
    (𝔨 := 𝔨) (E := E) (V := V) (n := n)
  have hAGi : IntervalIntegrable (fun s => ‖AG s‖) volume a b :=
    hAG.norm.continuousOn.intervalIntegrable_of_Icc hab.le
  obtain ⟨A₀, hA₀n⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn
    hAG.norm.continuousOn
  obtain ⟨_, _, hAGi', _⟩ := intervalIntegrable_force_window_and_invSqrt_le hab.le
    hAG.norm.continuousOn
    (fun s hs => (le_abs_self ‖AG s‖).trans (hA₀n s hs))
  obtain ⟨J, hJ⟩ := hJet S act hAct hSkew hB hq ha.le hab hbT hb₁ AG hAG.continuousOn hAGi hAGi'
  have hbb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hB₁ := contDiff_torusLift_slice (f := B) hBS hbb
  let B₁ : C(Torus2, OneFormVal 𝔨) := ⟨B b, continuous_of_continuous_comp_torusProj hB₁.continuous⟩
  let A (k : ℕ) : C(Torus2, OneFormVal (OneFormVal E)) :=
    ⟨_, continuous_covariantGradientOneForm_of_lift act B₁.continuous (hu₁ k b hbb)⟩
  let A₁ : C(Torus2, OneFormVal (OneFormVal E)) :=
    ⟨_, continuous_covariantGradientOneForm_of_lift act B₁.continuous (contDiff_torusC1Value J)⟩
  have hAD (k : ℕ) : dist (A k) A₁ ≤ C₁ * ε k := by
    rw [dist_eq_norm]
    apply (ContinuousMap.norm_le _ (mul_nonneg hC₁ (hε k).le)).mpr
    intro x
    exact (hStab S act hAct hSkew ha.le hab le_rfl hbT hb₁ hB hPc hFc hq
      (AF k) AG (hAF k) hAG (hε k).le (hFGe k)
      (JF k ⟨b, hbb⟩) J (hUK' k b ⟨hab, le_rfl⟩) (fun y => (hJ y).1) x).2
  have hAL : Tendsto A atTop (𝓝 A₁) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    have hLe : Tendsto (fun k => C₁ * ε k) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hεL
    exact (hLe.eventually (gt_mem_nhds hδ)).mono fun k hk => (hAD k).trans_lt hk
  refine ⟨J, Q₀, fun x => (hJ x).1, ?_⟩
  exact covariantHessianOneForm_eq_of_tendsto_firstJet act (B := B₁) hB₁ (fun k => u k b)
    (fun k => contDiff_torusLift_slice (f := fun r x => u k r x) ((hus k).of_le (by simp)) hbb)
    A Q (fun _ _ => rfl) hQ (fun _ => rfl) hAL hQL

end LateHessianLimit

end YangMillsGlobal

end
