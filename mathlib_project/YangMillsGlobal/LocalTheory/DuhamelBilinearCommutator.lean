/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.IsParabolicC10On
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import YangMillsGlobal.Analysis.TorusC1
import YangMillsGlobal.Heat.CovariantSchauder
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughCoefficientBounds
import YangMillsGlobal.Heat.SlabSmoothApproximation
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.DuhamelCommutator
import YangMillsGlobal.LocalTheory.FrozenCutoffDuhamel
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothForcedEvolution
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Integral identity and trace for the bilinear Duhamel commutator

The frozen-cutoff bilinear commutator has an integral representation and a zero initial trace
uniformly in space, as in `Yang-Mills_Global.tex`, L8736–8772.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V E₁ E₂ E₃ : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [FiniteDimensional ℝ E₃]

private theorem continuousOn_cutoff_slab_of_lift
    {E : Type*} [TopologicalSpace E] {I : Set ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2)) (I ×ˢ univ)) :
    ContinuousOn (Function.uncurry f) (I ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_torusLift_slab hf).comp
    (((continuous_fst.comp continuous_subtype_val).subtype_mk (fun z => z.property.1)).prodMk
      (continuous_snd.comp continuous_subtype_val))

private theorem parabolic_cutoff_slice_contDiff_two
    (act : 𝔤 →ₗ[ℝ] E₁ →ₗ[ℝ] E₁)
    {T s : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {G : ℝ → Torus2 → E₁}
    (hs : s ∈ Ioc 0 T) (hB : ContDiff ℝ 1 (B s ∘ torusProj))
    (hG : IsParabolicC10On act B T G) :
    ContDiff ℝ 2 (G s ∘ torusProj) := by
  have hBc := continuous_of_continuous_comp_torusProj hB.continuous
  have h₀ : ContDiff ℝ 1 (G s ∘ torusProj) :=
    parabolic_word_slice_contDiff_one act hs hBc hG (w := []) (by decide)
  let P (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h₁ (i : Fin 2) : ContDiff ℝ 1 (torusPartial i (G s) ∘ torusProj) := by
    have hd : ContDiff ℝ 1 (covD act (B s) i (G s) ∘ torusProj) :=
      parabolic_word_slice_contDiff_one act hs hBc hG (w := [some i]) (by simp [parabolicOrder])
    have hc := ((act.toContinuousBilinearMap.comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i)).contDiff.comp hB).clm_apply h₀
    convert hd.sub hc using 1
    funext x
    simp [Function.comp_def, covD, LinearMap.toContinuousBilinearMap_apply]
  have hD : (fun x => ∑ i : Fin 2, (P i).smulRight (torusPartial i (G s) (torusProj x))) =
      fderiv ℝ (G s ∘ torusProj) := by
    funext x
    exact torusSpatialDerivative_torusProj (h₀.differentiable (by decide) x)
  rw [show (2 : ℕ∞ω) = 1 + 1 by decide, contDiff_succ_iff_fderiv]
  refine ⟨h₀.differentiable (by decide), by simp, ?_⟩
  rw [← hD]
  exact ContDiff.sum fun i _ => (ContinuousLinearMap.smulRightL ℝ
    (Fin 2 → ℝ) E₁ (P i)).contDiff.comp (h₁ i)

private theorem exists_cutoff_continuousMap_path
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a < b) {f d : ℝ → Torus2 → E}
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hd : ContinuousOn (Function.uncurry d) (Icc a b ×ˢ univ))
    (hder : ∀ s ∈ Ioo a b, ∀ y, HasDerivAt (fun t => f t y) (d s y) s) :
    ∃ u v : ℝ → C(Torus2, E), Continuous u ∧
      (∀ s ∈ Icc a b, ∀ y, u s y = f s y ∧ v s y = d s y) ∧
      ∀ s ∈ Ioo a b, HasDerivAt u (v s) s := by
  let lift (g : ℝ → Torus2 → E) (hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ univ)) :
      C(Icc a b × Torus2, E) :=
    ⟨_, hg.comp_continuous (continuous_subtype_val.prodMap continuous_id)
      (fun z => ⟨z.1.property, mem_univ _⟩)⟩
  let u := IccExtend hab.le (lift f hf).curry
  let v := IccExtend hab.le (lift d hd).curry
  have hu : Continuous u := (lift f hf).curry.continuous.Icc_extend'
  have hv : Continuous v := (lift d hd).curry.continuous.Icc_extend'
  have hval (s : ℝ) (hs : s ∈ Icc a b) (y : Torus2) : u s y = f s y ∧ v s y = d s y := by
    dsimp only [u, v]
    rw [IccExtend_of_mem _ _ hs, IccExtend_of_mem _ _ hs]
    exact ⟨rfl, rfl⟩
  refine ⟨u, v, hu, hval, fun s hs => ?_⟩
  have hPrim := intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable a s)
    hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
  refine (hPrim.const_add (u a)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  ext y
  let ev : C(Torus2, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ y
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le
    (ev.continuous.comp hu).continuousOn (f' := fun q => ev (v q)) (fun q hq => by
      have hq' : q ∈ Ioo a b := ⟨hq.1, hq.2.trans ht.2⟩
      change HasDerivAt (fun z => u z y) (v q y) q
      rw [(hval q (Ioo_subset_Icc_self hq') y).2]
      exact (hder q hq' y).congr_of_eventuallyEq
        (Filter.Eventually.mono (Icc_mem_nhds hq'.1 hq'.2) fun z hz => (hval z hz y).1))
    ((ev.continuous.comp hv).intervalIntegrable a t)
  rw [ev.intervalIntegral_comp_comm (hv.intervalIntegrable a t)] at hFTC
  change ev (∫ q in a..t, v q) = u t y - u a y at hFTC
  change u t y = u a y + ev (∫ q in a..t, v q)
  rw [hFTC]
  abel

private theorem exists_cutoff_smooth_heat_path
    (act : 𝔤 →ₗ[ℝ] E₂ →ₗ[ℝ] E₂)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤} {f : ℝ → Torus2 → E₂}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc a b ×ˢ univ))
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
      (Icc a b ×ˢ univ)) :
    ∃ u v : ℝ → C(Torus2, E₂),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
        (Icc a b ×ˢ univ) ∧ u a = 0 ∧ ContinuousOn v (Icc a b) ∧
      ∀ s ∈ Ioo a b, HasDerivAt u (v s) s ∧
        ∀ y, v s y = covLap act (B s) (u s) y + f s y := by
  let A := act.toContinuousBilinearMap
  let D (j : Fin 2) (s : ℝ) := covLapFirstOrder A (B s) j
  let c (s : ℝ) := covLapDivergencePotential A (B s)
  have hD (j : Fin 2) := contDiffOn_covLapFirstOrder_lift A hB j
  have hc : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => c z.1 (torusProj z.2)) (Icc a b ×ˢ univ) := by
    rw [contDiffOn_infty]
    intro k
    have hZ := contDiffOn_covLapZerothOrder_lift A hab (m := (k : ℕ∞ω))
      (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp hB) k.succ)
    have hd (j : Fin 2) := contDiffOn_torusPartial_lift (f := D j) hab (m := (k : ℕ∞ω))
      (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp (hD j)) k.succ) j
    simpa only [c, D, covLapDivergencePotential, Fin.sum_univ_two] using hZ.sub ((hd 0).add (hd 1))
  obtain ⟨u, v, hu, hzero, hv, hEq⟩ :=
    exists_smooth_forcedDivergenceHeatSlab_zero hab D c f hD hc hf
  refine ⟨u, v, hu, hzero, hv, fun s hs => ?_⟩
  obtain ⟨hv', heq⟩ := hEq s (Ioo_subset_Icc_self hs)
  refine ⟨hv'.hasDerivAt (Icc_mem_nhds hs.1 hs.2), fun x => ?_⟩
  rw [heq x]
  apply congrArg (fun z : E₂ => z + f s x)
  have hAct : (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap = act := by
    ext X y
    exact act.toContinuousBilinearMap_apply X y
  have hBs : ContDiff ℝ 1 (B s ∘ torusProj) :=
    (contDiff_torusLift_slice hB (Ioo_subset_Icc_self hs)).of_le (by simp)
  have hus : ContDiff ℝ 2 (u s ∘ torusProj) :=
    (contDiff_torusLift_slice (f := fun t y => u t y) hu (Ioo_subset_Icc_self hs)).of_le (by simp)
  simpa only [torusDivergenceHeatOperator, D, c, covLapDivergencePotential, sub_add_cancel,
    Finset.sum_add_distrib, add_assoc, hAct] using (covLap_eq_sum_torusPartial_add A hBs hus x).symm

private theorem continuousOn_cutoff_map_eval
    {E : Type*} [NormedAddCommGroup E] {I : Set ℝ} {u : ℝ → C(Torus2, E)}
    (hu : ContinuousOn u I) :
    ContinuousOn (fun z : ℝ × Torus2 => u z.1 z.2) (I ×ˢ univ) :=
  continuous_eval.comp_continuousOn
    ((hu.comp (continuous_fst.continuousOn (s := I ×ˢ (univ : Set Torus2)))
      (fun _ hz => hz.1)).prodMk continuous_snd.continuousOn)

private theorem continuousOn_cutoff_map_path
    {E : Type*} [NormedAddCommGroup E] {I : Set ℝ} {u : ℝ → C(Torus2, E)}
    (hu : ContinuousOn (fun z : ℝ × Torus2 => u z.1 z.2) (I ×ˢ univ)) :
    ContinuousOn u I := by
  rw [continuousOn_iff_continuous_domRestrict]
  let U : C(I × Torus2, E) := ⟨_, hu.comp_continuous
    (continuous_subtype_val.prodMap continuous_id) (fun z => ⟨z.1.property, mem_univ _⟩)⟩
  have h : I.domRestrict u = U.curry := by
    funext s
    ext y
    rfl
  rw [h]
  exact U.curry.continuous

private theorem cutoff_bilinear_smooth_path_identity
    (S : YMHSetting n 𝔤 V) (act₁ : 𝔤 →ₗ[ℝ] E₁ →ₗ[ℝ] E₁)
    (act₂ : 𝔤 →ₗ[ℝ] E₂ →ₗ[ℝ] E₂) (act₃ : 𝔤 →ₗ[ℝ] E₃ →ₗ[ℝ] E₃)
    (hSkew : ∀ X u v, inner ℝ (act₃ X u) v = -inner ℝ u (act₃ X v))
    (Q : E₁ →L[ℝ] E₂ →L[ℝ] E₃)
    (hQ : ∀ X u v, act₃ X (Q u v) = Q (act₁ X u) v + Q u (act₂ X v))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E₃ →L[ℝ] E₃} (hp : IsCovHeatKernel act₃ T B p)
    {G : ℝ → Torus2 → E₁} (hG : IsParabolicC10On act₁ B T G)
    {f : ℝ → Torus2 → E₂} (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    {u v : ℝ → C(Torus2, E₂)}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Icc a b ×ˢ univ))
    (hzero : u a = 0) (hv : ContinuousOn v (Icc a b))
    (hEq : ∀ s ∈ Ioo a b, HasDerivAt u (v s) s ∧
      ∀ y, v s y = covLap act₂ (B s) (u s) y + f s y)
    (x : Torus2) :
    let R (s : ℝ) (y : Torus2) :=
      -Q (derivWithin (fun t => G t y) (Ioc 0 T) s - covLap act₁ (B s) (G s) y) (u s y) +
        (2 : ℝ) • ∑ i : Fin 2, Q (covD act₁ (B s) i (G s) y) (covD act₂ (B s) i (u s) y)
    ContinuousOn (Function.uncurry R) (Icc a b ×ˢ univ) ∧
      Q (G b x) (u b x) = ∫ s in a..b, ∫ y, p s y b x (Q (G s y) (f s y) - R s y) := by
  intro R
  have hsub : Icc a b ⊆ Ioc 0 T := fun _ hs => ⟨ha.trans_le hs.1, hs.2.trans hb⟩
  have hB' := hB.1.mono (prod_mono_left hsub)
  let d (s : ℝ) (y : Torus2) := derivWithin (fun t => G t y) (Ioc 0 T) s
  have hWord (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) :=
    (hG w hw).1.mono (prod_mono_left hsub)
  have hGc : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ univ) := hWord [] (by decide)
  have hd : ContinuousOn (Function.uncurry d) (Icc a b ×ˢ univ) := hWord [none] (by decide)
  have huc := continuousOn_cutoff_slab_of_lift (f := fun s y => u s y) hu.continuousOn
  have hvc := continuousOn_cutoff_map_eval hv
  have hLap : ContinuousOn (fun z : ℝ × Torus2 => covLap act₁ (B z.1) (G z.1) z.2)
      (Icc a b ×ˢ univ) := by
    apply continuousOn_finsetSum
    intro i _
    exact hWord [some i, some i] (by simp [parabolicOrder])
  have hGrad (i : Fin 2) : ContinuousOn
      (fun z : ℝ × Torus2 => covD act₂ (B z.1) i (u z.1) z.2) (Icc a b ×ˢ univ) :=
    continuousOn_cutoff_slab_of_lift (f := fun s => covD act₂ (B s) i (u s))
      ((contDiffOn_covD_torusLift act₂ hab (m := 0) (u := fun s y => u s y)
        (hB'.of_le (by simp)) (hu.of_le (by simp)) i).continuousOn)
  have hR : ContinuousOn (Function.uncurry R) (Icc a b ×ˢ univ) :=
    ((Q.continuous.comp_continuousOn (hd.sub hLap)).clm_apply huc).neg.add
      (continuousOn_const.smul (continuousOn_finsetSum _ fun i _ =>
        (Q.continuous.comp_continuousOn (hWord [some i] (by simp [parabolicOrder]))).clm_apply
          (hGrad i)))
  have hGt (s : ℝ) (hs : s ∈ Ioo a b) (y : Torus2) :
      HasDerivAt (fun t => G t y) (d s y) s := by
    have hn := mem_of_superset (Ioo_mem_nhds (ha.trans hs.1) (hs.2.trans_le hb)) Ioo_subset_Ioc_self
    dsimp only [d]
    rw [derivWithin_of_mem_nhds hn]
    exact (((hG [] (by decide)).2.1 (by decide) s (hsub (Ioo_subset_Icc_self hs))
      y).differentiableAt hn).hasDerivAt
  let L (s : ℝ) (y : Torus2) := Q (G s y) (u s y)
  let L' (s : ℝ) (y : Torus2) := Q (G s y) (v s y) + Q (d s y) (u s y)
  have hUt (s : ℝ) (hs : s ∈ Ioo a b) (y : Torus2) :
      HasDerivAt (fun t => u t y) (v s y) s := by
    let ev : C(Torus2, E₂) →L[ℝ] E₂ := ContinuousMap.evalCLM ℝ y
    exact ev.hasFDerivAt.comp_hasDerivAt s (hEq s hs).1
  have hLt (s : ℝ) (hs : s ∈ Ioo a b) (y : Torus2) :
      HasDerivAt (fun t => L t y) (L' s y) s := by
    simpa [L, L'] using (Q.hasFDerivAt_of_bilinear
      (hGt s hs y).hasFDerivAt (hUt s hs y).hasFDerivAt).hasDerivAt
  obtain ⟨w, w', hw, hval, hder⟩ := exists_cutoff_continuousMap_path hab (f := L) (d := L')
    ((Q.continuous.comp_continuousOn hGc).clm_apply huc)
    (((Q.continuous.comp_continuousOn hGc).clm_apply hvc).add
      ((Q.continuous.comp_continuousOn hd).clm_apply huc))
    hLt
  have hBs (s : ℝ) (hs : s ∈ Ioo a b) : ContDiff ℝ 1 (B s ∘ torusProj) :=
    (contDiff_torusLift_slice hB' (Ioo_subset_Icc_self hs)).of_le (by simp)
  have hG₂ (s : ℝ) (hs : s ∈ Ioo a b) :=
    parabolic_cutoff_slice_contDiff_two act₁ (hsub (Ioo_subset_Icc_self hs)) (hBs s hs) hG
  have hu₂ (s : ℝ) (hs : s ∈ Ioo a b) : ContDiff ℝ 2 (u s ∘ torusProj) :=
    (contDiff_torusLift_slice (f := fun t y => u t y) hu (Ioo_subset_Icc_self hs)).of_le (by simp)
  have hwval (s : ℝ) (hs : s ∈ Icc a b) : (w s : Torus2 → E₃) = L s :=
    funext fun y => (hval s hs y).1
  have hw₂ (s : ℝ) (hs : s ∈ Ioo a b) : ContDiff ℝ 2 (w s ∘ torusProj) := by
    rw [hwval s (Ioo_subset_Icc_self hs)]
    exact (Q.contDiff.comp (hG₂ s hs)).clm_apply (hu₂ s hs)
  have hwEq (s : ℝ) (hs : s ∈ Ioo a b) : ∃ z : C(Torus2, E₃), HasDerivAt w z s ∧
      ∀ y, z y = covLap act₃ (B s) (w s) y + (Q (G s y) (f s y) - R s y) := by
    refine ⟨w' s, hder s hs, fun y => ?_⟩
    rw [(hval s (Ioo_subset_Icc_self hs) y).2, hwval s (Ioo_subset_Icc_self hs)]
    have h := hasDerivAt_bilin_heat act₁ act₂ act₃ Q hQ (hBs s hs) (hG₂ s hs) (hu₂ s hs)
      (hGt s hs y) (hUt s hs y)
    rw [(hEq s hs).2 y, add_sub_cancel_left] at h
    convert (hLt s hs y).unique h using 1
    simp only [L, R, d]
    abel
  have hrep := eq_integral_isCovHeatKernel_add_duhamel_of_hasDerivAt S act₃ hSkew ha hab hb hB hp
    (f := fun s y => Q (G s y) (f s y) - R s y)
    (((Q.continuous.comp_continuousOn hGc).clm_apply hf).sub hR) w hw.continuousOn hw₂ hwEq x
  have hwa (y : Torus2) : w a y = 0 := by
    rw [(hval a ⟨le_rfl, hab.le⟩ y).1]
    simp [L, hzero]
  refine ⟨hR, ?_⟩
  simpa only [(hval b ⟨hab.le, le_rfl⟩ x).1, L, hwa, map_zero, integral_zero, zero_add] using hrep

private theorem cutoff_intervalIntegral_eq_setIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) :
    (∫ s in a..b, f s) = ∫ s in Ioo a b, f s := by
  rw [intervalIntegral.integral_of_le hab, restrict_Ioo_eq_restrict_Ioc]

private theorem cutoff_intervalIntegral_eq_of_initial_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {f : ℝ → E} (hf : ∀ s ≤ a, f s = 0) :
    (∫ s in a..b, f s) = ∫ s in (0 : ℝ)..b, f s := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le (ha.trans hab)]
  symm
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc_left ha) (fun s hs => hf s (le_of_not_gt fun h => hs.2 ⟨h, hs.1.2⟩))

private theorem cutoff_heat_product_majorant
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E₃ →ₗ[ℝ] E₃)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {r T : ℝ} (hr : r ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E₃ →L[ℝ] E₃} (hp : IsCovHeatKernel act T B p)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 r)) (hg₀ : ∀ s ∈ Ioo 0 r, 0 ≤ g s)
    (x : Torus2) :
    let μ := (volume.restrict (Ioo 0 r)).prod (volume : Measure Torus2)
    let D := fun z : ℝ × Torus2 => torusHeatKernel (r - z.1) (x - z.2) * g z.1
    Integrable D μ ∧ (∫ z, D z ∂μ) = ∫ s in Ioo 0 r, g s ∧
      (∀ z : ℝ × Torus2, z.1 ∈ Ioo 0 r → ∀ v : E₃, ‖v‖ ≤ g z.1 →
        ‖p z.1 z.2 r x v‖ ≤ D z) ∧
      ContinuousOn (fun z : ℝ × Torus2 => p z.1 z.2 r x) (Ioo 0 r ×ˢ univ) := by
  intro μ D
  let k (z : ℝ × Torus2) := torusHeatKernel (r - z.1) (x - z.2)
  have hk : ContinuousOn k (Ioo 0 r ×ˢ univ) :=
    (continuousOn_cutoff_slab_of_lift contDiffOn_torusHeatKernel_lift.continuousOn).comp
      (((continuous_const.sub continuous_fst).prodMk
        (continuous_const.sub continuous_snd)).continuousOn)
      (fun _ hz => ⟨sub_pos.mpr hz.1.2, mem_univ _⟩)
  have hμ : μ = (volume : Measure (ℝ × Torus2)).restrict (Ioo 0 r ×ˢ univ) := by
    simp only [μ, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  have hMeas : AEStronglyMeasurable D μ :=
    (show AEStronglyMeasurable k μ by
      rw [hμ]
      exact hk.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)).mul
        hg.aestronglyMeasurable.comp_fst
  have hSlice (s : ℝ) (hs : s ∈ Ioo 0 r) :
      Integrable (fun y => D (s, y)) ∧ (∫ y, D (s, y)) = g s := by
    have hc := hk.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨hs, mem_univ y⟩)
    refine ⟨(hc.mul (continuous_const (y := g s))).integrable_of_hasCompactSupport
      (.of_compactSpace _), ?_⟩
    change (∫ y, torusHeatKernel (r - s) (x - y) * g s) = _
    rw [integral_mul_const, integral_sub_left_eq_self, integral_torusHeatKernel (sub_pos.mpr hs.2),
      one_mul]
  have hAE := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := 0) (b := r))
  have hD : Integrable D μ := (integrable_prod_iff hMeas).mpr
    ⟨hAE.mono fun s hs => (hSlice s hs).1, hg.congr (hAE.mono fun s hs => by
      rw [← (hSlice s hs).2]
      exact (integral_congr_ae (Eventually.of_forall fun y => Real.norm_of_nonneg
        (mul_nonneg (torusHeatKernel_pos (sub_pos.mpr hs.2) (x - y)).le (hg₀ s hs)))).symm)⟩
  refine ⟨hD, (integral_prod D hD).trans (integral_congr_ae (hAE.mono fun s hs =>
    (hSlice s hs).2)), ?_, ?_⟩
  · intro z hz v hv
    have hB₁ (s : ℝ) (hs : s ∈ Ioo z.1 r) : ContDiff ℝ 1 (B s ∘ torusProj) :=
      (contDiff_torusLift_slice hB.1 ⟨hz.1.trans hs.1, hs.2.le.trans hr⟩).of_le (by simp)
    exact ((p z.1 z.2 r x).le_opNorm v).trans
      (mul_le_mul (norm_isCovHeatKernel_le_torusHeatKernel_of_skew act hSkew hp hz.1 hz.2 hr
        hB₁ z.2 x) hv (norm_nonneg _) (torusHeatKernel_pos (sub_pos.mpr hz.2) _).le)
  · obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    let q (z : ℝ × (Fin 2 → ℝ)) := (z.1, z.2, r, ξ)
    have hq : Continuous q := continuous_fst.prodMk
      (continuous_snd.prodMk (continuous_const.prodMk continuous_const))
    exact continuousOn_cutoff_slab_of_lift (f := fun s y => p s y r (torusProj ξ))
      (hp.1.continuousOn.comp (hq.continuousOn (s := Ioo 0 r ×ˢ univ))
        (fun _ hz => ⟨hz.1.1, hz.1.2, hr⟩))

private theorem tendsto_cutoff_heat_path_and_covD
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E₂ →ₗ[ℝ] E₂)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {r t₀ T M L U : ℝ} (hr : 0 < r) (hrT : r ≤ T) (hM : 0 < M) (hL : 0 ≤ L) (hU : 0 ≤ U)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E₂ →L[ℝ] E₂} (hp : IsCovHeatKernel act T B p)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) {F : ℕ → ℝ → Torus2 → E₂}
    (hF : ∀ k, ContinuousOn (Function.uncurry (F k)) (Ioo 0 r ×ˢ univ))
    (hFU : ∀ k s, s ∈ Ioo 0 r → ∀ y, ‖F k s y‖ ≤ U)
    (hlim : ∀ s ∈ Ioo 0 r, ∀ δ > 0, ∀ᶠ k in atTop, ∀ y, ‖F k s y‖ ≤ δ)
    (hgrad : ∀ s ∈ Ioo 0 r, ∀ (g : C(Torus2, E₂)) (x : Torus2),
      ‖covariantGradient act (B r) (fun z => ∫ y, p s y r z (g y)) x‖ ≤
        L * ‖g‖ / Real.sqrt (r - s)) (i : Fin 2) (x : Torus2) :
    let ψ (k : ℕ) (x : Torus2) := ∫ s in (0 : ℝ)..r, ∫ y,
      p s y r x (χ (M ^ 2 * (t₀ - s)) • F k s y)
    Tendsto (fun k => ψ k x) atTop (𝓝 0) ∧
      Tendsto (fun k => covD act (B r) i (ψ k) x) atTop (𝓝 0) := by
  intro ψ
  let μ := (volume : Measure ℝ).restrict (Ioo 0 r)
  let c (s : ℝ) := χ (M ^ 2 * (t₀ - s))
  let d (s : ℝ) := (r - s) ^ (-(1 / 2 : ℝ)) * c s
  let J (k : ℕ) (s : ℝ) (x : Torus2) := ∫ y, p s y r x (c s • F k s y)
  let D (k : ℕ) (s : ℝ) := covD act (B r) i (J k s) x
  have hRow (k : ℕ) (s : ℝ) (hs : s ∈ Ioo 0 r) (e : ℝ) (he : 0 ≤ e)
      (h : ∀ y, ‖F k s y‖ ≤ e) (y : Torus2) :
      ‖J k s y‖ ≤ e ∧ ‖covD act (B r) i (J k s) y‖ ≤ (L * d s) * e := by
    let g : C(Torus2, E₂) := ⟨fun y => c s • F k s y, continuous_const.smul
      ((hF k).comp_continuous (continuous_const.prodMk continuous_id)
        (fun y => ⟨hs, mem_univ y⟩))⟩
    obtain ⟨hc₀, hc₁⟩ := cutoff_norm_mem_Icc hχ (M ^ 2 * (t₀ - s))
    have hg : ‖g‖ ≤ c s * e := (ContinuousMap.norm_le _ (mul_nonneg hc₀ he)).mpr fun y => by
      change ‖c s • F k s y‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg hc₀]
      exact mul_le_mul_of_nonneg_left (h y) hc₀
    refine ⟨(integrable_and_norm_integral_covHeatKernel_apply_le S act hSkew hB hp
      hs.1 hs.2 hrT g y).2.trans (hg.trans (mul_le_of_le_one_left he hc₁)), ?_⟩
    refine (PiLp.norm_apply_le (covariantGradient act (B r) (J k s) y) i).trans
      ((hgrad s hs g y).trans ?_)
    calc
      _ ≤ L * (c s * e) / Real.sqrt (r - s) := by gcongr
      _ = _ := by
        dsimp only [d]
        rw [Real.rpow_neg (sub_nonneg.mpr hs.2.le), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
        ring
  have hDI : Integrable d μ :=
    (weighted_cutoff_gradient_integral hχ hM hr le_rfl zero_le_one t₀).1
  have hGrad (k : ℕ) := covD_heat_time_integral act le_rfl hrT
    (continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hB.1 ⟨hr, hrT⟩).continuous) hp
    ((hχ.1.continuous.comp (by fun_prop : Continuous (fun z : ℝ × Torus2 =>
      M ^ 2 * (t₀ - z.1)))).continuousOn.smul (hF k))
    (fun _ => U) (fun s => (L * d s) * U) (integrableOn_const (measure_Ioo_lt_top.ne))
    ((hDI.const_mul L).mul_const U) i (fun s hs => hRow k s hs U hU (hFU k s hs))
  have hψ (k : ℕ) : ψ k = fun y => ∫ s, J k s y ∂μ :=
    funext fun y => cutoff_intervalIntegral_eq_setIntegral hr.le _
  have hGradEq (k : ℕ) : covD act (B r) i (ψ k) x = ∫ s, D k s ∂μ := by
    rw [hψ]
    exact (hGrad k).2.2 x
  have hAE := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := 0) (b := r))
  have hPt (s : ℝ) (hs : s ∈ Ioo 0 r) :
      Tendsto (fun k => J k s x) atTop (𝓝 0) ∧ Tendsto (fun k => D k s) atTop (𝓝 0) := by
    refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr ?_, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
    · refine tendsto_order.2 ⟨fun e he => Eventually.of_forall fun k =>
        he.trans_le (norm_nonneg _), fun e he => ?_⟩
      exact (hlim s hs (e / 2) (by positivity)).mono fun k hk =>
        (hRow k s hs _ (by positivity) hk x).1.trans_lt (by linarith)
    · refine tendsto_order.2 ⟨fun e he => Eventually.of_forall fun k =>
        he.trans_le (norm_nonneg _), fun e he => ?_⟩
      let δ := e / (|L * d s| + 1)
      have hδ : 0 < δ := by dsimp [δ]; positivity
      refine (hlim s hs δ hδ).mono fun k hk => (hRow k s hs δ hδ.le hk x).2.trans_lt ?_
      calc
        _ ≤ |L * d s| * δ := mul_le_mul_of_nonneg_right (le_abs_self _) hδ.le
        _ = |L * d s| * e / (|L * d s| + 1) := by dsimp [δ]; ring
        _ < e := (div_lt_iff₀ (by positivity)).2 (by nlinarith)
  have hzero : (∫ _ : ℝ, (0 : E₂) ∂μ) = 0 := integral_zero _ _
  refine ⟨?_, ?_⟩
  · rw [← hzero]
    simp only [hψ]
    exact tendsto_integral_filter_of_dominated_convergence (fun _ => U)
      (Eventually.of_forall fun k => ((hGrad k).1 x).aestronglyMeasurable)
      (Eventually.of_forall fun k => hAE.mono fun s hs => (hRow k s hs U hU (hFU k s hs) x).1)
      (integrableOn_const (measure_Ioo_lt_top.ne)) (hAE.mono fun s hs => (hPt s hs).1)
  · rw [← hzero]
    simp only [hGradEq]
    exact tendsto_integral_filter_of_dominated_convergence (fun s => (L * d s) * U)
      (Eventually.of_forall fun k => ((hGrad k).2.1 x).aestronglyMeasurable)
      (Eventually.of_forall fun k => hAE.mono fun s hs => (hRow k s hs U hU (hFU k s hs) x).2)
      ((hDI.const_mul L).mul_const U) (hAE.mono fun s hs => (hPt s hs).2)

private theorem cutoff_zero_start_commutator_on_slab
    (S : YMHSetting n 𝔤 V) (act₁ : 𝔤 →ₗ[ℝ] E₁ →ₗ[ℝ] E₁)
    (act₂ : 𝔤 →ₗ[ℝ] E₂ →ₗ[ℝ] E₂) (act₃ : 𝔤 →ₗ[ℝ] E₃ →ₗ[ℝ] E₃)
    (hSkew₂ : ∀ X u v, inner ℝ (act₂ X u) v = -inner ℝ u (act₂ X v))
    (hSkew₃ : ∀ X u v, inner ℝ (act₃ X u) v = -inner ℝ u (act₃ X v))
    (Q : E₁ →L[ℝ] E₂ →L[ℝ] E₃)
    (hQ : ∀ X u v, act₃ X (Q u v) = Q (act₁ X u) v + Q u (act₂ X v))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p₂ : ℝ → Torus2 → ℝ → Torus2 → E₂ →L[ℝ] E₂}
    (hp₂ : IsCovHeatKernel act₂ T B p₂)
    {p₃ : ℝ → Torus2 → ℝ → Torus2 → E₃ →L[ℝ] E₃}
    (hp₃ : IsCovHeatKernel act₃ T B p₃)
    {G : ℝ → Torus2 → E₁} (hG : IsParabolicC10On act₁ B T G)
    {f : ℝ → Torus2 → E₂} (hf : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2)) (Icc a b ×ˢ univ))
    (hf₀ : ∀ s ≤ a, ∀ y, f s y = 0) :
    let ψ (r : ℝ) (x : Torus2) := ∫ s in (0 : ℝ)..r, ∫ y, p₂ s y r x (f s y)
    let R (s : ℝ) (y : Torus2) :=
      -Q (derivWithin (fun t => G t y) (Ioc 0 T) s - covLap act₁ (B s) (G s) y) (ψ s y) +
        (2 : ℝ) • ∑ i : Fin 2, Q (covD act₁ (B s) i (G s) y) (covD act₂ (B s) i (ψ s) y)
    ContinuousOn (Function.uncurry R) (Ioc 0 b ×ˢ univ) ∧
      ∀ r ∈ Ioc a b, ∀ x, Q (G r x) (ψ r x) = ∫ s in (0 : ℝ)..r, ∫ y,
        p₃ s y r x (Q (G s y) (f s y) - R s y) := by
  intro ψ R
  have hsub : Icc a b ⊆ Ioc 0 T := fun _ hs => ⟨ha.trans_le hs.1, hs.2.trans hb⟩
  obtain ⟨u, v, hu, hu₀, hv, hEq⟩ := exists_cutoff_smooth_heat_path act₂ hab
    (hB.1.mono (prod_mono_left hsub)) hf
  have huc := continuousOn_cutoff_map_path
    (continuousOn_cutoff_slab_of_lift (f := fun t y => u t y) hu.continuousOn)
  have hfc := continuousOn_cutoff_slab_of_lift hf.continuousOn
  have hψ₀ (r : ℝ) (hr : r ≤ a) : ψ r = 0 := by
    funext x
    change (∫ s in (0 : ℝ)..r, ∫ y, p₂ s y r x (f s y)) = 0
    calc
      _ = ∫ _ in (0 : ℝ)..r, (0 : E₂) := by
        apply intervalIntegral.integral_congr
        intro s hs
        have hsa := hs.2.trans (max_le ha.le hr)
        simp only [hf₀ s hsa, map_zero, integral_zero]
      _ = _ := intervalIntegral.integral_zero
  have hR₀ (s : ℝ) (hs : s ≤ a) : R s = 0 := by
    funext y
    simp [R, hψ₀ s hs, covD, torusPartial]
  have hearly (r : ℝ) (hr : a ≤ r) (x : Torus2) :
      (∫ s in a..r, ∫ y, p₂ s y r x (f s y)) = ψ r x :=
    cutoff_intervalIntegral_eq_of_initial_zero ha.le hr
      (fun s hs => by simp only [hf₀ s hs, map_zero, integral_zero])
  have hVal (r : ℝ) (hr : r ∈ Icc a b) : (u r : Torus2 → E₂) = ψ r := by
    rcases hr.1.eq_or_lt with he | he
    · subst r
      rw [hu₀, hψ₀ a le_rfl]
      rfl
    ext x
    have hrep := eq_integral_isCovHeatKernel_add_duhamel_of_hasDerivAt S act₂ hSkew₂ ha he
      (hr.2.trans hb) hB hp₂ (hfc.mono (prod_mono_left (Icc_subset_Icc_right hr.2))) u
      (huc.mono (Icc_subset_Icc_right hr.2)) (fun s hs => by
        exact (contDiff_torusLift_slice (f := fun t y => u t y) hu
          ⟨hs.1.le, hs.2.le.trans hr.2⟩).of_le (by simp))
      (fun s hs => ⟨v s, hEq s ⟨hs.1, hs.2.trans_le hr.2⟩⟩) x
    simpa only [hu₀, ContinuousMap.zero_apply, map_zero, integral_zero, zero_add,
      hearly r he.le x] using hrep
  let R' (s : ℝ) (y : Torus2) :=
    -Q (derivWithin (fun t => G t y) (Ioc 0 T) s - covLap act₁ (B s) (G s) y) (u s y) +
      (2 : ℝ) • ∑ i : Fin 2, Q (covD act₁ (B s) i (G s) y) (covD act₂ (B s) i (u s) y)
  have hRVal (s : ℝ) (hs : s ∈ Icc a b) : R' s = R s := by
    simp only [R', R, hVal s hs]
  have hBilin {r : ℝ} (hr : r ∈ Ioc a b) (x : Torus2) :=
    cutoff_bilinear_smooth_path_identity S act₁ act₂ act₃ hSkew₃ Q hQ ha hr.1
      (hr.2.trans hb) hB hp₃ hG (hfc.mono (prod_mono_left (Icc_subset_Icc_right hr.2)))
      (hu.mono (prod_mono_left (Icc_subset_Icc_right hr.2))) hu₀
      (hv.mono (Icc_subset_Icc_right hr.2)) (fun s hs => hEq s ⟨hs.1, hs.2.trans_le hr.2⟩) x
  have hRCont : ContinuousOn (Function.uncurry R) (Icc a b ×ˢ univ) :=
    (hBilin ⟨hab, le_rfl⟩ 0).1.congr (fun z hz => congrFun (hRVal z.1 hz.1).symm z.2)
  refine ⟨?_, fun r hr x => ?_⟩
  · have h₀ : ContinuousOn (Function.uncurry R) (Iic a ×ˢ univ) :=
      continuousOn_const.congr (fun z hz => congrFun (hR₀ z.1 hz.1) z.2)
    exact ((continuousOn_union_iff_of_isClosed (isClosed_Icc.prod isClosed_univ)
      (isClosed_Iic.prod isClosed_univ)).mpr ⟨hRCont, h₀⟩).mono (fun z hz => by
        by_cases h : z.1 ≤ a
        · exact Or.inr ⟨h, mem_univ _⟩
        · exact Or.inl ⟨⟨le_of_not_ge h, hz.1.2⟩, mem_univ _⟩)
  · rw [← congrFun (hVal r ⟨hr.1.le, hr.2⟩) x, (hBilin hr x).2]
    refine (intervalIntegral.integral_congr_Ioo_of_le hr.1.le (fun s hs => ?_)).trans
      (cutoff_intervalIntegral_eq_of_initial_zero ha.le hr.1.le (fun s hs => ?_))
    · change (∫ y, p₃ s y r x (Q (G s y) (f s y) - R' s y)) = _
      rw [hRVal s ⟨hs.1.le, hs.2.le.trans hr.2⟩]
    · simp only [hf₀ s hs, hR₀ s hs, Pi.zero_apply, map_zero, sub_zero, integral_zero]

private theorem exists_smooth_cutoff_forcing_approximation
    {t b : ℝ} (hb : 0 < b) (hbt : b ≤ t) {H : ℝ → Torus2 → E₂} {A : ℝ} (hA₀ : 0 ≤ A)
    (hH : ContinuousOn (Function.uncurry H) (Ioc 0 t ×ˢ univ))
    (hA : ∀ s ∈ Ioc 0 t, ∀ y, ‖H s y‖ ≤ A) :
    ∃ (a : ℕ → ℝ) (F : ℕ → ℝ → Torus2 → E₂),
      (∀ k, 0 < a k ∧ a k < b) ∧ Tendsto a atTop (𝓝 0) ∧
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => F k z.1 (torusProj z.2))) ∧
      (∀ k s, s ≤ a k → ∀ y, F k s y = 0) ∧
      (∀ k s, s ∈ Ioc 0 t → ∀ y, ‖F k s y‖ ≤ A + 1) ∧
      ∀ s ∈ Ioc 0 t, ∀ δ > 0, ∀ᶠ k in atTop, ∀ y, ‖F k s y - H s y‖ ≤ δ := by
  let ε (k : ℕ) : ℝ := 1 / (k + 1)
  let a (k : ℕ) := b * ε k / 2
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hε₁ (k : ℕ) : ε k ≤ 1 := by
    dsimp only [ε]
    exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have halim : Tendsto a atTop (𝓝 0) := by
    simpa [a] using (tendsto_const_nhds.mul hεlim).div_const (2 : ℝ)
  have ha (k : ℕ) : 0 < a k := by dsimp [a]; positivity
  have hab (k : ℕ) : a k < b := by
    dsimp only [a]
    linarith [mul_le_of_le_one_right hb.le (hε₁ k)]
  have hSlab (k : ℕ) : Icc (a k) t ⊆ Ioc 0 t :=
    fun _ hs => ⟨(ha k).trans_le hs.1, hs.2⟩
  choose G _ hGs hGa using fun k => exists_smooth_lift_uniform_approx_on_Icc_slab
    (a k) t ((hab k).le.trans hbt) (hH.mono (prod_mono_left (hSlab k))) (hε k)
  let F (k : ℕ) (s : ℝ) (y : Torus2) :=
    Real.smoothTransition ((s - a k) / a k) • G k (s, y)
  have hF₀ (k : ℕ) (s : ℝ) (hs : s ≤ a k) (y : Torus2) : F k s y = 0 := by
    simp [F, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hs) (ha k).le)]
  refine ⟨a, F, fun k => ⟨ha k, hab k⟩, halim, ?_, hF₀, ?_, ?_⟩
  · intro k
    exact (Real.smoothTransition.contDiff.comp (by fun_prop)).smul (hGs k)
  · intro k s hs y
    by_cases h : s ≤ a k
    · rw [hF₀ k s h, norm_zero]
      positivity
    dsimp only [F]
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    have hClose : ‖G k (s, y) - H s y‖ ≤ ε k := hGa k (s, y) ⟨le_of_not_ge h, hs.2⟩
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
      ((norm_le_norm_sub_add _ (H s y)).trans (by
        linarith [hClose, hA s hs y, hε₁ k]))
  · intro s hs δ hδ
    filter_upwards [halim.eventually_lt_const (half_pos hs.1),
      hεlim.eventually_lt_const hδ] with k hk hδk y
    have ht : 1 ≤ (s - a k) / a k := (le_div_iff₀ (ha k)).2 (by linarith)
    dsimp only [F]
    rw [Real.smoothTransition.one_of_one_le ht, one_smul]
    exact (hGa k (s, y) ⟨by linarith [ha k], hs.2⟩).trans hδk.le

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E₂] in
private theorem covD_cutoff_sub
    (act : 𝔤 →ₗ[ℝ] E₂ →ₗ[ℝ] E₂) (A : Torus2 → OneFormVal 𝔤) {f g : Torus2 → E₂}
    (hf : Differentiable ℝ (f ∘ torusProj)) (hg : Differentiable ℝ (g ∘ torusProj))
    (i : Fin 2) (x : Torus2) :
    covD act A i (f - g) x = covD act A i f x - covD act A i g x := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have h : HasFDerivAt ((f - g) ∘ torusProj) _ ξ := (hf ξ).hasFDerivAt.sub (hg ξ).hasFDerivAt
  simp only [covD, Pi.sub_apply, map_sub]
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj (hf ξ),
    torusPartial_torusProj (hg ξ), h.fderiv]
  simp only [sub_apply]
  abel

private theorem cutoff_heat_path_sub
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E₂ →ₗ[ℝ] E₂)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {r T : ℝ} (hr₀ : 0 ≤ r) (hr : r ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E₂ →L[ℝ] E₂} (hp : IsCovHeatKernel act T B p)
    {f g : ℝ → Torus2 → E₂}
    (hf : ContinuousOn (Function.uncurry f) (Ioo 0 r ×ˢ univ))
    (hg : ContinuousOn (Function.uncurry g) (Ioo 0 r ×ˢ univ))
    {A : ℝ} (hA : ∀ s ∈ Ioo 0 r, ∀ y, ‖f s y‖ ≤ A ∧ ‖g s y‖ ≤ A) :
    let P (h : ℝ → Torus2 → E₂) (x : Torus2) := ∫ s in (0 : ℝ)..r, ∫ y, p s y r x (h s y)
    P (f - g) = P f - P g := by
  intro P
  ext x
  let J (h : ℝ → Torus2 → E₂) (s : ℝ) := ∫ y, p s y r x (h s y)
  have hI (h : ℝ → Torus2 → E₂) (hc : ContinuousOn (Function.uncurry h) (Ioo 0 r ×ˢ univ))
      (hb : ∀ s ∈ Ioo 0 r, ∀ y, ‖h s y‖ ≤ A) : IntegrableOn (J h) (Ioo 0 r) :=
    (integrableOn_heat_action S act hSkew le_rfl hr hB hp hc (m := fun _ => A)
      (integrableOn_const (measure_Ioo_lt_top.ne)) hb x).1
  change (∫ s in (0 : ℝ)..r, J (f - g) s) =
    (∫ s in (0 : ℝ)..r, J f s) - ∫ s in (0 : ℝ)..r, J g s
  simp only [cutoff_intervalIntegral_eq_setIntegral hr₀]
  rw [← integral_sub (hI f hf (fun s hs y => (hA s hs y).1))
    (hI g hg (fun s hs y => (hA s hs y).2))]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hRow (h : ℝ → Torus2 → E₂)
      (hc : ContinuousOn (Function.uncurry h) (Ioo 0 r ×ˢ univ)) :
      Integrable (fun y => p s y r x (h s y)) :=
    (integrable_and_norm_integral_covHeatKernel_apply_le S act hSkew hB hp hs.1 hs.2 hr
      ⟨h s, hc.comp_continuous (continuous_const.prodMk continuous_id)
        (fun y => ⟨hs, mem_univ y⟩)⟩ x).1
  simp only [J, Pi.sub_apply, map_sub, integral_sub (hRow f hf) (hRow g hg)]

private theorem cutoff_heat_product_convergence
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E₃ →ₗ[ℝ] E₃)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {r T : ℝ} (hr : r ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E₃ →L[ℝ] E₃} (hp : IsCovHeatKernel act T B p)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 r)) (hg₀ : ∀ s ∈ Ioo 0 r, 0 ≤ g s)
    {f : ℕ → ℝ → Torus2 → E₃} {F : ℝ → Torus2 → E₃}
    (hf : ∀ k, ContinuousOn (Function.uncurry (f k)) (Ioo 0 r ×ˢ univ))
    (hfg : ∀ k s, s ∈ Ioo 0 r → ∀ y, ‖f k s y‖ ≤ g s)
    (hlim : ∀ s ∈ Ioo 0 r, ∀ y, Tendsto (fun k => f k s y) atTop (𝓝 (F s y)))
    (x : Torus2) :
    let μ := (volume.restrict (Ioo 0 r)).prod (volume : Measure Torus2)
    let J (u : ℝ → Torus2 → E₃) (z : ℝ × Torus2) := p z.1 z.2 r x (u z.1 z.2)
    (∀ k, Integrable (J (f k)) μ) ∧ Integrable (J F) μ ∧
      Tendsto (fun k => ∫ z, J (f k) z ∂μ) atTop (𝓝 (∫ z, J F z ∂μ)) ∧
      ‖∫ z, J F z ∂μ‖ ≤ ∫ s in Ioo 0 r, g s := by
  intro μ J
  obtain ⟨hD, hInt, hBound, hK⟩ := cutoff_heat_product_majorant S act hSkew hr hB hp hg hg₀ x
  have hμ : μ = (volume : Measure (ℝ × Torus2)).restrict (Ioo 0 r ×ˢ univ) := by
    simp only [μ, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  have hAE : ∀ᵐ z ∂μ, z ∈ Ioo 0 r ×ˢ (univ : Set Torus2) := by
    rw [hμ]
    exact ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
  have hMeas (k : ℕ) : AEStronglyMeasurable (J (f k)) μ := by
    rw [hμ]
    exact (hK.clm_apply (hf k)).aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have hBl (k : ℕ) := hAE.mono fun z hz => hBound z hz.1 _ (hfg k z.1 hz.1 z.2)
  have hJl : ∀ᵐ z ∂μ, Tendsto (fun k => J (f k) z) atTop (𝓝 (J F z)) :=
    hAE.mono fun z hz => (p z.1 z.2 r x).continuous.continuousAt.tendsto.comp
      (hlim z.1 hz.1 z.2)
  have hMF := aestronglyMeasurable_of_tendsto_ae atTop hMeas hJl
  have hBF := hAE.mono fun z hz => hBound z hz.1 _
    (le_of_tendsto' ((hlim z.1 hz.1 z.2).norm) (fun k => hfg k z.1 hz.1 z.2))
  exact ⟨fun k => hD.mono' (hMeas k) (hBl k), hD.mono' hMF hBF,
    tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hMeas)
      (Eventually.of_forall hBl) hD hJl, (norm_integral_le_of_norm_le hD hBF).trans hInt.le⟩

/-- Internal (L8744–8752, L8764–8772). Use `hasDerivAt_bilin_heat` and positive-slab
variation of constants on zero-start truncations. The frozen-cutoff value and gradient
bounds give an integrable majorant for the source and a zero trace for the difference. -/
theorem frozenCutoffDuhamel_bilinear_commutator_eq_integral
    (S : YMHSetting n 𝔤 V) (act₁ : 𝔤 →ₗ[ℝ] E₁ →ₗ[ℝ] E₁)
    (act₂ : 𝔤 →ₗ[ℝ] E₂ →ₗ[ℝ] E₂) (act₃ : 𝔤 →ₗ[ℝ] E₃ →ₗ[ℝ] E₃)
    (hLie₂ : ∀ X Y v,
      act₂ (S.bracket X Y) v = act₂ X (act₂ Y v) - act₂ Y (act₂ X v))
    (hSkew₂ : ∀ X u v, inner ℝ (act₂ X u) v = -inner ℝ u (act₂ X v))
    (hSkew₃ : ∀ X u v, inner ℝ (act₃ X u) v = -inner ℝ u (act₃ X v))
    (Q : E₁ →L[ℝ] E₂ →L[ℝ] E₃)
    (hQ : ∀ X u v, act₃ X (Q u v) = Q (act₁ X u) v + Q u (act₂ X v))
    {T t₀ M η : ℝ} (ht₀ : t₀ ∈ Ioc 0 T) (hT : T ≤ 1 / 128)
    (hM : 0 < M) (hη : -2 < η)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p₂ : ℝ → Torus2 → ℝ → Torus2 → E₂ →L[ℝ] E₂}
    (hp₂ : IsCovHeatKernel act₂ T B p₂)
    {p₃ : ℝ → Torus2 → ℝ → Torus2 → E₃ →L[ℝ] E₃}
    (hp₃ : IsCovHeatKernel act₃ T B p₃)
    (hF : curvNorm S B (fun s => curvature S (B s)) 0 T 0 < ⊤)
    {G : ℝ → Torus2 → E₁} (hG : IsParabolicC10On act₁ B T G)
    {H : ℝ → Torus2 → E₂} (hH : ContinuousOn (Function.uncurry H) (Ioc 0 T ×ˢ univ))
    {A K U W : ℝ}
    (hA : ∀ s ∈ Ioc 0 T, ∀ y, ‖H s y‖ ≤ A)
    (hV : ∀ s ∈ Ioc 0 T, ∀ y, ‖G s y‖ ≤ K * s ^ (η / 2))
    (hU : ∀ s ∈ Ioc 0 T, ∀ y,
      ‖derivWithin (fun r => G r y) (Ioc 0 T) s - covLap act₁ (B s) (G s) y‖ ≤
        U * s ^ (η / 2))
    (hW : ∀ s ∈ Ioc 0 T, ∀ y i, ‖covD act₁ (B s) i (G s) y‖ ≤ W * s ^ (η / 2)) :
    let c : ℝ → ℝ := fun s => χ (M ^ 2 * (t₀ - s))
    let ψ : ℝ → Torus2 → E₂ := fun r x =>
      ∫ s in (0 : ℝ)..r, ∫ y, p₂ s y r x (c s • H s y)
    let φ : ℝ → Torus2 → E₃ := fun r x =>
      ∫ s in (0 : ℝ)..r, ∫ y, p₃ s y r x (c s • Q (G s y) (H s y))
    let R : ℝ → Torus2 → E₃ := fun s y =>
      -Q (derivWithin (fun r => G r y) (Ioc 0 T) s - covLap act₁ (B s) (G s) y) (ψ s y) +
        (2 : ℝ) • ∑ i : Fin 2, Q (covD act₁ (B s) i (G s) y) (covD act₂ (B s) i (ψ s) y)
    (∀ r ∈ Ioc 0 t₀, ∀ x,
      IntegrableOn (fun z : ℝ × Torus2 => p₃ z.1 z.2 r x (R z.1 z.2)) (Ioo 0 r ×ˢ univ) ∧
      φ r x - Q (G r x) (ψ r x) = ∫ s in (0 : ℝ)..r, ∫ y, p₃ s y r x (R s y)) ∧
    Tendsto (fun r => ⨆ x : Torus2, ‖φ r x - Q (G r x) (ψ r x)‖ₑ)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
  intro c ψ φ R
  have hA₀ := (norm_nonneg _).trans (hA t₀ ht₀ 0)
  have hsub : Ioc 0 t₀ ⊆ Ioc 0 T := fun _ hs => ⟨hs.1, hs.2.trans ht₀.2⟩
  have hw₀ := Real.rpow_pos_of_pos ht₀.1 (η / 2)
  have hK₀ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hV t₀ ht₀ 0)) hw₀
  have hU₀ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hU t₀ ht₀ 0)) hw₀
  have hW₀ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hW t₀ ht₀ 0 0)) hw₀
  have hc : ContDiff ℝ (⊤ : ℕ∞) c := hχ.1.comp (by fun_prop)
  have hGc : ContinuousOn (Function.uncurry G) (Ioc 0 t₀ ×ˢ univ) :=
    (hG [] (by decide)).1.mono (prod_mono_left hsub)
  obtain ⟨a, F, ha, halim, hFs, hF₀, hFA', hFlim'⟩ :=
    exists_smooth_cutoff_forcing_approximation ht₀.1 ht₀.2 hA₀ hH hA
  have hFA (k : ℕ) (s : ℝ) (hs : s ∈ Ioc 0 t₀) := hFA' k s (hsub hs)
  have hFlim (s : ℝ) (hs : s ∈ Ioc 0 t₀) := hFlim' s (hsub hs)
  have hFc (k : ℕ) : Continuous (Function.uncurry (F k)) :=
    continuousOn_univ.mp (by
      rw [← univ_prod_univ]
      exact continuousOn_cutoff_slab_of_lift (hFs k).continuous.continuousOn)
  let P (f : ℝ → Torus2 → E₂) (r : ℝ) (x : Torus2) :=
    ∫ s in (0 : ℝ)..r, ∫ y, p₂ s y r x (c s • f s y)
  let residual (u : ℝ → Torus2 → E₂) (s : ℝ) (y : Torus2) :=
    -Q (derivWithin (fun t => G t y) (Ioc 0 T) s - covLap act₁ (B s) (G s) y) (u s y) +
      (2 : ℝ) • ∑ i : Fin 2, Q (covD act₁ (B s) i (G s) y) (covD act₂ (B s) i (u s) y)
  let ψk (k : ℕ) := P (F k)
  let Rk (k : ℕ) := residual (ψk k)
  let q (f : ℝ → Torus2 → E₂) (s : ℝ) (y : Torus2) := Q (G s y) (c s • f s y)
  have hχ₁ (s : ℝ) (z : E₂) : ‖c s • z‖ ≤ ‖z‖ := by
    have hs := cutoff_norm_mem_Icc hχ (M ^ 2 * (t₀ - s))
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  -- The smooth forcings vanish before their respective slab start times.
  have hOn (k : ℕ) :
      ContinuousOn (Function.uncurry (Rk k)) (Ioc 0 t₀ ×ˢ univ) ∧
      ∀ r ∈ Ioc (a k) t₀, ∀ x, Q (G r x) (ψk k r x) = ∫ s in (0 : ℝ)..r, ∫ y,
        p₃ s y r x (q (F k) s y - Rk k s y) :=
    cutoff_zero_start_commutator_on_slab S act₁ act₂ act₃ hSkew₂ hSkew₃ Q hQ
      (ha k).1 (ha k).2 ht₀.2 hB hp₂ hp₃ hG (f := fun s y => c s • F k s y)
      ((hc.comp contDiff_fst).smul (hFs k)).contDiffOn
      (fun s hs y => by rw [hF₀ k s hs y, smul_zero])
  obtain ⟨C, hC, hC2⟩ := exists_frozenCutoffDuhamel_value_covD_bounds S act₂ hLie₂ hSkew₂
  have hEst := hC2 hχ hM ht₀ hT hB hp₂ hF hA₀ hH hA
  have hEstk (k : ℕ) := hC2 hχ hM ht₀ hT hB hp₂ hF (show 0 ≤ A + 1 by positivity)
    (hFc k).continuousOn (hFA' k)
  let N := curvNorm S B (fun s => curvature S (B s)) 0 T 0
  obtain ⟨D, hD, hGradient⟩ := exists_norm_covariantGradient_integral_covHeatKernel_le
    (n := n) (𝔤 := 𝔤) (V := V) (E := E₂)
  let L := D * (1 + 2 * ‖act₂.toContinuousBilinearMap‖ * N.toReal)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hGrad (r : ℝ) (hr : r ∈ Ioc 0 t₀) (s : ℝ) (hs : s ∈ Ioo 0 r)
      (g : C(Torus2, E₂)) (x : Torus2) :
      ‖covariantGradient act₂ (B r) (fun z => ∫ y, p₂ s y r z (g y)) x‖ ≤
        L * ‖g‖ / Real.sqrt (r - s) := by
    have hrT := (hsub hr).2
    have hLag : r - s ≤ 1 := by linarith [hs.1]
    have hN := (ENNReal.ofReal_le_iff_le_toReal hF.ne).mp
      (ofReal_sqrt_weightedCurvature01L2Sq_le_curvNorm S B hs.1.le hs.2.le hrT)
    refine (hGradient S act₂ hLie₂ hSkew₂ hB hp₂ hs.1 hs.2 hrT hLag g x).trans ?_
    dsimp only [L]
    gcongr
  -- Estimate the heat action and its covariant derivative on the forcing differences.
  have hConv (r : ℝ) (hr : r ∈ Ioc 0 t₀) (i : Fin 2) (x : Torus2) :
      Tendsto (fun k => ψk k r x) atTop (𝓝 (ψ r x)) ∧
      Tendsto (fun k => covD act₂ (B r) i (ψk k r) x) atTop
        (𝓝 (covD act₂ (B r) i (ψ r) x)) := by
    have hrs : Ioo 0 r ⊆ Ioc 0 t₀ := fun _ hs => ⟨hs.1, hs.2.le.trans hr.2⟩
    have hH' := hH.mono (prod_mono_left (hrs.trans hsub))
    have hF' (k : ℕ) :
        ContinuousOn (Function.uncurry (F k - H)) (Ioo 0 r ×ˢ univ) :=
      (hFc k).continuousOn.sub hH'
    have hsmall (k : ℕ) (s : ℝ) (hs : s ∈ Ioo 0 r) (y : Torus2) :
        ‖(F k - H) s y‖ ≤ (A + 1) + A :=
      (norm_sub_le _ _).trans (add_le_add (hFA k s (hrs hs) y) (hA s (hsub (hrs hs)) y))
    have h := tendsto_cutoff_heat_path_and_covD S act₂ hSkew₂ (t₀ := t₀) hr.1
      (hsub hr).2 hM hL (by positivity : 0 ≤ (A + 1) + A) hB hp₂ hχ hF' hsmall
      (fun s hs => hFlim s (hrs hs)) (hGrad r hr) i x
    have hEq (k : ℕ) : P (F k - H) r = ψk k r - ψ r := by
      have hcc := (hc.continuous.comp (continuous_fst : Continuous (Prod.fst : ℝ × Torus2 → ℝ)))
      have hh := cutoff_heat_path_sub S act₂ hSkew₂ hr.1.le (hsub hr).2 hB hp₂
        (f := fun s y => c s • F k s y) (g := fun s y => c s • H s y)
        (hcc.continuousOn.smul (hFc k).continuousOn) (hcc.continuousOn.smul hH')
        (A := A + 1) (fun s hs y => ⟨(hχ₁ s _).trans (hFA k s (hrs hs) y),
          (hχ₁ s _).trans ((hA s (hsub (hrs hs)) y).trans (by linarith))⟩)
      simpa only [P, ψk, ψ, Pi.sub_apply, smul_sub] using hh
    change Tendsto (fun k => P (F k - H) r x) atTop (𝓝 0) ∧
      Tendsto (fun k => covD act₂ (B r) i (P (F k - H) r) x) atTop (𝓝 0) at h
    refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr ?_, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    · simpa only [hEq, Pi.sub_apply, norm_zero] using h.1.norm
    · have hCovEq (k : ℕ) : covD act₂ (B r) i (P (F k - H) r) x =
          covD act₂ (B r) i (ψk k r) x - covD act₂ (B r) i (ψ r) x := by
        rw [hEq]
        exact covD_cutoff_sub act₂ (B r) (hEstk k r hr).1 (hEst r hr).1 i x
      simpa only [hCovEq, norm_zero] using h.2.norm
  have hQl (s : ℝ) (hs : s ∈ Ioc 0 t₀) (y : Torus2) :
      Tendsto (fun k => q (F k) s y) atTop (𝓝 (q H s y)) := by
    have hf : Tendsto (fun k => F k s y) atTop (𝓝 (H s y)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine tendsto_order.2 ⟨fun e he => Eventually.of_forall fun k =>
        he.trans_le (norm_nonneg _), fun e he => ?_⟩
      exact (hFlim s hs (e / 2) (by positivity)).mono fun k hk => (hk y).trans_lt (by linarith)
    exact (Q (G s y)).continuous.continuousAt.tendsto.comp (tendsto_const_nhds.smul hf)
  have hRl (s : ℝ) (hs : s ∈ Ioc 0 t₀) (y : Torus2) :
      Tendsto (fun k => Rk k s y) atTop (𝓝 (R s y)) := by
    dsimp only [Rk, residual, R]
    refine ((-Q (derivWithin (fun t => G t y) (Ioc 0 T) s -
      covLap act₁ (B s) (G s) y)).continuous.continuousAt.tendsto.comp
      (hConv s hs 0 y).1).add (tendsto_const_nhds.smul (tendsto_finsetSum _ fun i _ => ?_))
    exact (Q (covD act₁ (B s) i (G s) y)).continuous.continuousAt.tendsto.comp (hConv s hs i y).2
  let V₀ := (A + 1) * t₀
  let V₁ := C * (A + 1) * M⁻¹ * (1 + N.toReal)
  have hV₀ : 0 ≤ V₀ := mul_nonneg (by positivity) ht₀.1.le
  have hV₁ : 0 ≤ V₁ := by dsimp [V₁]; positivity
  have hRV (k : ℕ) (s : ℝ) (hs : s ∈ Ioc 0 t₀) (y : Torus2) :
      ‖ψk k s y‖ ≤ V₀ ∧ ∀ i, ‖covD act₂ (B s) i (ψk k s) y‖ ≤ V₁ := by
    refine ⟨((hEstk k s hs).2.1 y).trans (mul_le_mul_of_nonneg_left
      ((min_le_left _ _).trans hs.2) (by positivity)), fun i => ?_⟩
    have h := (hEstk k s hs).2.2.1 i y
    have hN : ENNReal.ofReal (1 + N.toReal) = 1 + N := by
      rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal hF.ne]
    change ‖covD act₂ (B s) i (ψk k s) y‖ₑ ≤
      ENNReal.ofReal (C * (A + 1) * min (Real.sqrt s) M⁻¹) * (1 + N) at h
    rw [← ofReal_norm, ← hN, ← ENNReal.ofReal_mul (by positivity)] at h
    apply ((ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp h).trans
    rw [ENNReal.toReal_ofReal (by positivity)]
    dsimp only [V₁]
    gcongr
    exact min_le_right _ _
  let CQ := ‖Q‖ * K * (A + 1)
  let CR := ‖Q‖ * (U * V₀ + 4 * W * V₁)
  have hCQ : 0 ≤ CQ := by dsimp [CQ]; positivity
  have hCR : 0 ≤ CR := by dsimp [CR]; positivity
  have hQB (k : ℕ) (s : ℝ) (hs : s ∈ Ioc 0 t₀) (y : Torus2) :
      ‖q (F k) s y‖ ≤ CQ * s ^ (η / 2) := by
    calc
      _ ≤ ‖Q‖ * ‖G s y‖ * ‖c s • F k s y‖ := Q.le_opNorm₂ _ _
      _ ≤ ‖Q‖ * (K * s ^ (η / 2)) * (A + 1) := by
        have hw := Real.rpow_nonneg hs.1.le (η / 2)
        gcongr
        · exact hV s (hsub hs) y
        · exact (hχ₁ s _).trans (hFA k s hs y)
      _ = _ := by dsimp [CQ]; ring
  have hRB (k : ℕ) (s : ℝ) (hs : s ∈ Ioc 0 t₀) (y : Torus2) :
      ‖Rk k s y‖ ≤ CR * s ^ (η / 2) := by
    let w := s ^ (η / 2)
    have hw : 0 ≤ w := Real.rpow_nonneg hs.1.le _
    have hD (i : Fin 2) : ‖Q (covD act₁ (B s) i (G s) y) (covD act₂ (B s) i (ψk k s) y)‖ ≤
        ‖Q‖ * (W * w) * V₁ := (Q.le_opNorm₂ _ _).trans (by
      gcongr
      · exact hW s (hsub hs) y i
      · exact (hRV k s hs y).2 i)
    let d := derivWithin (fun t => G t y) (Ioc 0 T) s - covLap act₁ (B s) (G s) y
    have hd : ‖Q d (ψk k s y)‖ ≤ ‖Q‖ * (U * w) * V₀ := (Q.le_opNorm₂ _ _).trans (by
      gcongr
      · exact hU s (hsub hs) y
      · exact (hRV k s hs y).1)
    refine (norm_add_le _ _).trans ?_
    simp only [norm_neg, Fin.sum_univ_two, norm_smul,
      Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    calc
      _ ≤ ‖Q‖ * (U * w) * V₀ + 2 * (‖Q‖ * (W * w) * V₁ + ‖Q‖ * (W * w) * V₁) :=
        add_le_add hd (mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (add_le_add (hD 0) (hD 1))) (by norm_num))
      _ = _ := by dsimp [CR, w]; ring
  have hpow : -1 < η / 2 := by linarith
  have hInt (r : ℝ) (C : ℝ) : IntegrableOn (fun s => C * s ^ (η / 2)) (Ioo 0 r) :=
    IntegrableOn.mono_set ((intervalIntegral.intervalIntegrable_rpow'
      (a := 0) (b := r) hpow).1.const_mul C) Ioo_subset_Ioc_self
  -- Both source terms converge in the kernel integral on the product measure.
  have hIdentity (r : ℝ) (hr : r ∈ Ioc 0 t₀) (x : Torus2) :
      IntegrableOn (fun z : ℝ × Torus2 => p₃ z.1 z.2 r x (R z.1 z.2)) (Ioo 0 r ×ˢ univ) ∧
      φ r x - Q (G r x) (ψ r x) = ∫ s in (0 : ℝ)..r, ∫ y, p₃ s y r x (R s y) ∧
      ‖φ r x - Q (G r x) (ψ r x)‖ ≤ ∫ s in Ioo 0 r, CR * s ^ (η / 2) := by
    let μ := (volume.restrict (Ioo 0 r)).prod (volume : Measure Torus2)
    let J (f : ℝ → Torus2 → E₃) (z : ℝ × Torus2) := p₃ z.1 z.2 r x (f z.1 z.2)
    have hrs : Ioo 0 r ⊆ Ioc 0 t₀ := fun _ hs => ⟨hs.1, hs.2.le.trans hr.2⟩
    have hQc (k : ℕ) : ContinuousOn (Function.uncurry (q (F k))) (Ioo 0 r ×ˢ univ) :=
      (Q.continuous.comp_continuousOn (hGc.mono (prod_mono_left hrs))).clm_apply
        ((hc.continuous.comp continuous_fst).continuousOn.smul (hFc k).continuousOn)
    obtain ⟨hQkI, hQI, hQT, _⟩ := cutoff_heat_product_convergence S act₃ hSkew₃ (hsub hr).2
      hB hp₃ (hInt r CQ) (fun s hs => mul_nonneg hCQ (Real.rpow_nonneg hs.1.le _))
      hQc (fun k s hs => hQB k s (hrs hs)) (fun s hs => hQl s (hrs hs)) x
    obtain ⟨hRkI, hRI, hRT, hRN⟩ := cutoff_heat_product_convergence S act₃ hSkew₃ (hsub hr).2
      hB hp₃ (hInt r CR) (fun s hs => mul_nonneg hCR (Real.rpow_nonneg hs.1.le _))
      (fun k => (hOn k).1.mono (prod_mono_left hrs))
      (fun k s hs => hRB k s (hrs hs)) (fun s hs => hRl s (hrs hs)) x
    have hIter (f : ℝ → Torus2 → E₃) (hf : Integrable (J f) μ) :
        (∫ s in (0 : ℝ)..r, ∫ y, p₃ s y r x (f s y)) = ∫ z, J f z ∂μ := by
      rw [cutoff_intervalIntegral_eq_setIntegral hr.1.le]
      exact (integral_prod _ hf).symm
    have hφ : φ r x = ∫ z, J (q H) z ∂μ := by
      simpa only [φ, q, map_smul] using hIter (q H) hQI
    have hEq : Q (G r x) (ψ r x) = (∫ z, J (q H) z ∂μ) - ∫ z, J R z ∂μ := by
      refine tendsto_nhds_unique_of_eventuallyEq
        ((Q (G r x)).continuous.continuousAt.tendsto.comp (hConv r hr 0 x).1) (hQT.sub hRT) ?_
      filter_upwards [halim.eventually_lt_const hr.1] with k hk
      have hlin : J (q (F k) - Rk k) = J (q (F k)) - J (Rk k) := by
        ext z
        simp only [J, Pi.sub_apply, map_sub]
      change Q (G r x) (ψk k r x) = _
      rw [(hOn k).2 r ⟨hk, hr.2⟩ x]
      change (∫ s in (0 : ℝ)..r, ∫ y, p₃ s y r x ((q (F k) - Rk k) s y)) = _
      rw [hIter _ (hlin ▸ (hQkI k).sub (hRkI k)), hlin]
      exact integral_sub (hQkI k) (hRkI k)
    have hDiff : φ r x - Q (G r x) (ψ r x) = ∫ z, J R z ∂μ := by
      rw [hφ, hEq]
      abel
    refine ⟨?_, hDiff.trans (hIter R hRI).symm, hDiff ▸ hRN⟩
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
    exact hRI
  refine ⟨fun r hr x => ⟨(hIdentity r hr x).1, (hIdentity r hr x).2.1⟩, ?_⟩
  -- The residual bound is independent of the terminal point, so it controls the supremum.
  have he : 0 < η / 2 + 1 := by linarith
  have hzero := Real.zero_rpow he.ne'
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (CR * (r ^ (η / 2 + 1) / (η / 2 + 1))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 (η / 2 + 1) (.inr he.le)).div_const
      (η / 2 + 1)).const_mul CR
    have hReal : Tendsto (fun r : ℝ => CR * (r ^ (η / 2 + 1) / (η / 2 + 1))) (𝓝 0) (𝓝 0) := by
      simpa only [hzero, zero_div, mul_zero] using h.tendsto
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.tendsto_ofReal hReal).mono_left (y := 𝓝[>] (0 : ℝ)) nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT ht₀.1] with r hr
  refine iSup_le fun x => ?_
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  apply (hIdentity r ⟨hr.1, hr.2.le⟩ x).2.2.trans_eq
  rw [← cutoff_intervalIntegral_eq_setIntegral hr.1.le, intervalIntegral.integral_const_mul,
    integral_rpow (.inl hpow), hzero, sub_zero]

private theorem dyadicDuhamel_eq_zero_of_forcing_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ) (M : ℝ)
    (F : ℝ → Torus2 → E) {t T : ℝ} (ht : t ≤ T) (x : Torus2)
    (hF : ∀ s ∈ Ioc 0 T, ∀ y, F s y = 0) : dyadicDuhamel p χ M F t x = 0 := by
  unfold dyadicDuhamel
  calc
    _ = ∫ _ : ℝ × Torus2 in Ioo 0 t ×ˢ (univ : Set Torus2), (0 : E) := by
      refine setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun z hz => ?_
      rw [hF z.1 ⟨hz.1.1, hz.1.2.le.trans ht⟩ z.2, map_zero]
    _ = 0 := integral_zero _ _

private theorem norm_le_toReal_mul_rpow_of_weighted_enorm_le
    {E : Type*} [NormedAddCommGroup E] {v : E} {s η : ℝ} {A : ℝ≥0∞} (hs : 0 < s)
    (hA : A ≠ ⊤) (h : ENNReal.ofReal (s ^ (-η / 2)) * ‖v‖ₑ ≤ A) :
    ‖v‖ ≤ A.toReal * s ^ (η / 2) := by
  have hw := Real.rpow_pos_of_pos hs (-η / 2)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hw.le] at h
  have hr := (ENNReal.ofReal_le_iff_le_toReal hA).mp h
  have hinv : s ^ (-η / 2) * s ^ (η / 2) = 1 := by
    rw [← Real.rpow_add hs, show -η / 2 + η / 2 = 0 by ring, Real.rpow_zero]
  calc
    ‖v‖ = (s ^ (-η / 2) * ‖v‖) * s ^ (η / 2) := by
      rw [mul_comm (s ^ (-η / 2)) ‖v‖, mul_assoc, hinv, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hs.le _)

/-- Internal (L8743–8772). Generic form of `kernel:lem-commutator-integral` on three spaces with an
explicit `0 ≤ C₀`; the frozen Y form is derived from it. -/
theorem weighted_dyadicDuhamel_bilinear_commutator_core (S : YMHSetting n 𝔤 V)
    (act₁ : 𝔤 →ₗ[ℝ] E₁ →ₗ[ℝ] E₁) (act₂ : 𝔤 →ₗ[ℝ] E₂ →ₗ[ℝ] E₂)
    (act₃ : 𝔤 →ₗ[ℝ] E₃ →ₗ[ℝ] E₃)
    (hSkew₁ : ∀ X u v, inner ℝ (act₁ X u) v = -inner ℝ u (act₁ X v))
    (hLie₂ : ∀ X Y v,
      act₂ (S.bracket X Y) v = act₂ X (act₂ Y v) - act₂ Y (act₂ X v))
    (hSkew₂ : ∀ X u v, inner ℝ (act₂ X u) v = -inner ℝ u (act₂ X v))
    (hSkew₃ : ∀ X u v, inner ℝ (act₃ X u) v = -inner ℝ u (act₃ X v))
    (Q : E₁ →L[ℝ] E₂ →L[ℝ] E₃)
    (hQ : ∀ X u v, act₃ X (Q u v) = Q (act₁ X u) v + Q u (act₂ X v))
    (η : ℝ) (hη : -2 < η) (hη₀ : η ≤ 0) (χ : ℝ → ℝ) (hχ : χ ∈ dyadicCutoffClass) :
    ∃ C : ℝ, 0 < C ∧
        ∀ {C₀ ϰ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p₂ : ℝ → Torus2 → ℝ → Torus2 → E₂ →L[ℝ] E₂}
          {p₃ : ℝ → Torus2 → ℝ → Torus2 → E₃ →L[ℝ] E₃}
          {G : ℝ → Torus2 → E₁} {H : ℝ → Torus2 → E₂} {j : ℕ}, 0 ≤ C₀ →
          0 < T → T ≤ 1 / 128 → IsYMFlowOn S (Ioc 0 T) B →
          IsCovHeatKernel act₂ T B p₂ → IsCovHeatKernel act₃ T B p₃ →
          lossFactor S C₀ ϰ T B < ⊤ →
          IsParabolicC10On act₁ B T G →
          ContinuousOn (Function.uncurry H) (Ioc 0 T ×ˢ univ) →
          (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖H t x‖ₑ) < ⊤ →
          (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
            ENNReal.ofReal (t ^ (-η / 2)) *
              ‖dyadicDuhamel p₃ χ ((2 : ℝ) ^ j) (fun s y => Q (G s y) (H s y)) t x -
                Q (G t x) (dyadicDuhamel p₂ χ ((2 : ℝ) ^ j) H t x)‖ₑ) ≤
            ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
              (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-4 : ℝ)) *
                (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
                  ENNReal.ofReal (t ^ (-η / 2)) *
                    ‖derivWithin (fun s => G s x) (Ioc 0 T) t - covLap act₁ (B t) (G t) x‖ₑ) +
                ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-3 : ℝ)) * ∑ i : Fin 2,
                  (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
                    ENNReal.ofReal (t ^ (-η / 2)) * ‖covD act₁ (B t) i (G t) x‖ₑ)) *
              (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖H t x‖ₑ) := by
  obtain ⟨D, hD, hCutoff⟩ := exists_frozenCutoffDuhamel_value_covD_bounds S act₂ hLie₂ hSkew₂
  obtain ⟨J, hJ, hWindow⟩ := exists_rpow_neg_mul_integral_rpow_window_le (c := 16) hη
  let C := J * (‖Q‖ + 1) * (16 + 2 * D)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro C₀ ϰ T B p₂ p₃ G H j hC₀ hT hT₁ hB hp₂ hp₃ hΛ hG hH hHfin
  let M : ℝ := (2 : ℝ) ^ j
  have hM : 0 < M := by dsimp [M]; positivity
  let Λ := lossFactor S C₀ ϰ T B
  let d (s : ℝ) (y : Torus2) :=
    derivWithin (fun r => G r y) (Ioc 0 T) s - covLap act₁ (B s) (G s) y
  let Aₑ := ⨆ s ∈ Ioc (0 : ℝ) T, ⨆ y : Torus2, ‖H s y‖ₑ
  let Uₑ := ⨆ s ∈ Ioc (0 : ℝ) T, ⨆ y : Torus2, ENNReal.ofReal (s ^ (-η / 2)) * ‖d s y‖ₑ
  let Wₑ (i : Fin 2) :=
    ⨆ s ∈ Ioc (0 : ℝ) T, ⨆ y : Torus2,
      ENNReal.ofReal (s ^ (-η / 2)) * ‖covD act₁ (B s) i (G s) y‖ₑ
  let Wsum := ∑ i : Fin 2, Wₑ i
  let Z := ENNReal.ofReal (M ^ (-4 : ℝ)) * Uₑ + ENNReal.ofReal (M ^ (-3 : ℝ)) * Wsum
  change (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, _) ≤ ENNReal.ofReal C * Λ * Z * Aₑ
  have hSup (f : ℝ → Torus2 → ℝ≥0∞) {s : ℝ} (hs : s ∈ Ioc 0 T) (y : Torus2) :
      f s y ≤ ⨆ r ∈ Ioc (0 : ℝ) T, ⨆ z : Torus2, f r z :=
    le_iSup_of_le s (le_iSup_of_le hs (le_iSup (f s) y))
  -- Handle zero forcing and infinite weighted suprema before taking real values.
  by_cases hAₑ : Aₑ = 0
  · have hHz (s : ℝ) (hs : s ∈ Ioc 0 T) (y : Torus2) : H s y = 0 := by
      have h := hSup (fun r z => ‖H r z‖ₑ) hs y
      rw [show (⨆ r ∈ Ioc (0 : ℝ) T, ⨆ z : Torus2, ‖H r z‖ₑ) = 0 from hAₑ] at h
      exact enorm_eq_zero.mp (le_antisymm h bot_le)
    refine iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
    change ENNReal.ofReal (t ^ (-η / 2)) *
      ‖dyadicDuhamel p₃ χ M (fun s y => Q (G s y) (H s y)) t x -
        Q (G t x) (dyadicDuhamel p₂ χ M H t x)‖ₑ ≤ _
    have hQz (s : ℝ) (hs : s ∈ Ioc 0 T) (y : Torus2) : Q (G s y) (H s y) = 0 := by
      rw [hHz s hs y, map_zero]
    simp only [dyadicDuhamel_eq_zero_of_forcing_eq_zero p₃ χ M _ ht.2 x hQz,
      dyadicDuhamel_eq_zero_of_forcing_eq_zero p₂ χ M H ht.2 x hHz, map_zero, sub_zero,
      enorm_zero, hAₑ, mul_zero, le_refl]
  have hΛ₁ : 1 ≤ Λ := one_le_lossFactor S hC₀ ϰ T B
  by_cases hZ : Z = ⊤
  · rw [hZ, ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr hC).ne'
      (zero_lt_one.trans_le hΛ₁).ne'), ENNReal.top_mul hAₑ]
    exact le_top
  have hFinite {a b : ℝ≥0∞} (ha : a ≠ 0) (h : a * b ≤ Z) : b ≠ ⊤ := by
    intro hb
    exact hZ (top_unique (by simpa only [hb, ENNReal.mul_top ha] using h))
  have hUₑ : Uₑ ≠ ⊤ :=
    hFinite (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hM _)).ne' le_self_add
  have hWsum : Wsum ≠ ⊤ :=
    hFinite (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hM _)).ne' le_add_self
  have hWi (i : Fin 2) : Wₑ i ≤ Wsum :=
    Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)
  have hWfin (i : Fin 2) : Wₑ i ≠ ⊤ :=
    ((hWi i).trans_lt (lt_top_iff_ne_top.mpr hWsum)).ne
  have hAfin : Aₑ ≠ ⊤ := hHfin.ne
  let A := Aₑ.toReal
  let U := Uₑ.toReal
  let W := Wsum.toReal
  let L := Λ.toReal
  have hA : ∀ s ∈ Ioc 0 T, ∀ y, ‖H s y‖ ≤ A := by
    intro s hs y
    apply (ENNReal.ofReal_le_iff_le_toReal hAfin).mp
    rw [ofReal_norm]
    exact hSup (fun r z => ‖H r z‖ₑ) hs y
  have hU : ∀ s ∈ Ioc 0 T, ∀ y, ‖d s y‖ ≤ U * s ^ (η / 2) :=
    fun _ hs y => norm_le_toReal_mul_rpow_of_weighted_enorm_le hs.1 hUₑ
      (hSup (fun r z => ENNReal.ofReal (r ^ (-η / 2)) * ‖d r z‖ₑ) hs y)
  have hWcomponent (s : ℝ) (hs : s ∈ Ioc 0 T) (y : Torus2) (i : Fin 2) :
      ‖covD act₁ (B s) i (G s) y‖ ≤ (Wₑ i).toReal * s ^ (η / 2) :=
    norm_le_toReal_mul_rpow_of_weighted_enorm_le hs.1 (hWfin i)
      (hSup (fun r z => ENNReal.ofReal (r ^ (-η / 2)) * ‖covD act₁ (B r) i (G r) z‖ₑ) hs y)
  have hW : ∀ s ∈ Ioc 0 T, ∀ y i, ‖covD act₁ (B s) i (G s) y‖ ≤ W * s ^ (η / 2) :=
    fun s hs y i => (hWcomponent s hs y i).trans
      (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hWsum (hWi i))
        (Real.rpow_nonneg hs.1.le _))
  obtain ⟨K, hK, hV⟩ := exists_norm_le_rpow_of_weighted_heat_residual S act₁ hSkew₁ hT
    (hT₁.trans (by norm_num)) hη hη₀ hB hG hU hW
  have hL : 1 ≤ L := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hΛ.ne hΛ₁
  let F := fun s => curvature S (B s)
  let N := curvNorm S B F 0 T 0
  have hNΛ : 1 + N ≤ Λ := by
    let P := 1 + curvNorm S B F 0 T 100 +
      ENNReal.ofReal (T ^ ((1 - roughDataWeightOf ϰ) / 2)) *
        curvNorm S B (fun s x i k => (s ^ (-(1 - roughDataWeightOf ϰ) / 2)) • F s x i k) 0 T 1
    have hP : 1 ≤ P := le_self_add.trans le_self_add
    calc
      1 + N ≤ P := (add_le_add (le_refl 1) (curvNorm_mono_k S B F 0 T (Nat.zero_le 100))).trans
        le_self_add
      _ ≤ P ^ (100 : ℕ) := le_self_pow₀ hP (by decide)
      _ ≤ Λ := by
        change P ^ (100 : ℕ) ≤ gronwallFactor C₀ F 0 T * P ^ (100 : ℕ)
        exact le_mul_of_one_le_left bot_le (one_le_gronwallFactor hC₀ F 0 T)
  have hN : N < ⊤ := (le_add_self.trans hNΛ).trans_lt hΛ
  have hLreal : ENNReal.ofReal L = Λ := ENNReal.ofReal_toReal hΛ.ne
  have hA₀ : 0 ≤ A := ENNReal.toReal_nonneg
  have hU₀ : 0 ≤ U := ENNReal.toReal_nonneg
  have hW₀ : 0 ≤ W := ENNReal.toReal_nonneg
  have hL₀ : 0 ≤ L := ENNReal.toReal_nonneg
  refine iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
  have hsub : Ioo 0 t ⊆ Ioc 0 T := fun _ hs => ⟨hs.1, hs.2.le.trans ht.2⟩
  have hpow : -1 < η / 2 := by linarith
  let ψ (r : ℝ) (y : Torus2) :=
    ∫ s in (0 : ℝ)..r, ∫ z, p₂ s z r y (χ (M ^ 2 * (t - s)) • H s z)
  let φ (r : ℝ) (y : Torus2) :=
    ∫ s in (0 : ℝ)..r, ∫ z, p₃ s z r y (χ (M ^ 2 * (t - s)) • Q (G s z) (H s z))
  let R (s : ℝ) (y : Torus2) :=
    -Q (d s y) (ψ s y) +
      (2 : ℝ) • ∑ i : Fin 2, Q (covD act₁ (B s) i (G s) y) (covD act₂ (B s) i (ψ s) y)
  have hIt₂ : dyadicDuhamel p₂ χ M H t x = ψ t x := by
    dsimp only [ψ]
    rw [cutoff_intervalIntegral_eq_setIntegral ht.1.le]
    exact dyadicDuhamel_eq_iterated_integral_of_integrable_majorant S act₂ hSkew₂ ht.2 hM
      (integrableOn_const (by simp [Real.volume_Ioc] : volume (Ioc 0 T) ≠ ⊤))
      (fun _ _ => hA₀) hB hp₂ hχ (hH.mono (prod_mono_left hsub))
      (fun s hs y => hA s (hsub hs) y) x
  have hIt₃ : dyadicDuhamel p₃ χ M (fun s y => Q (G s y) (H s y)) t x = φ t x := by
    dsimp only [φ]
    rw [cutoff_intervalIntegral_eq_setIntegral ht.1.le]
    have hGc := (hG [] (by decide)).1
    exact dyadicDuhamel_eq_iterated_integral_of_integrable_majorant S act₃ hSkew₃ ht.2 hM
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) hpow).1.const_mul
        (‖Q‖ * K * A)) (fun s hs => by have := Real.rpow_nonneg hs.1.le (η / 2); positivity)
      hB hp₃ hχ ((Q.continuous.comp_continuousOn hGc).clm_apply hH |>.mono
        (prod_mono_left hsub))
      (fun s hs y => calc
        _ ≤ ‖Q‖ * ‖G s y‖ * ‖H s y‖ := Q.le_opNorm₂ _ _
        _ ≤ ‖Q‖ * (K * s ^ (η / 2)) * A := mul_le_mul
          (mul_le_mul_of_nonneg_left (hV s (hsub hs) y) (norm_nonneg Q))
          (hA s (hsub hs) y) (norm_nonneg (H s y))
          (mul_nonneg (norm_nonneg Q) (mul_nonneg hK (Real.rpow_nonneg hs.1.le _)))
        _ = _ := by ring) x
  have hIdentity := (frozenCutoffDuhamel_bilinear_commutator_eq_integral S act₁ act₂ act₃
    hLie₂ hSkew₂ hSkew₃ Q hQ ht hT₁ hM hη hχ hB hp₂ hp₃ hN hG hH hA hV hU hW).1
      t ⟨ht.1, le_rfl⟩ x
  change _ ∧ φ t x - Q (G t x) (ψ t x) = ∫ s in (0 : ℝ)..t, ∫ y, p₃ s y t x (R s y)
    at hIdentity
  have hEst := hCutoff hχ hM ht hT₁ hB hp₂ hN hA₀ hH hA
  -- The residual vanishes before the cutoff window. Inside it, bound the two terms separately.
  let V₀ := A * (16 / M ^ 2)
  let V₁ := D * A * M⁻¹ * L
  let J₀ := ‖Q‖ * (U * V₀ + 2 * W * V₁)
  let I := Ioc (max 0 (t - 16 / M ^ 2)) t
  let g := I.indicator (fun s => J₀ * s ^ (η / 2))
  have hR (s : ℝ) (hs : s ∈ Ioo 0 t) (y : Torus2) : ‖R s y‖ ≤ g s := by
    have hs' : s ∈ Ioc 0 t := Ioo_subset_Ioc_self hs
    have hw : 0 ≤ s ^ (η / 2) := Real.rpow_nonneg hs.1.le _
    by_cases hmem : s ∈ I
    · rw [show g s = J₀ * s ^ (η / 2) from indicator_of_mem hmem _]
      have hψ : ‖ψ s y‖ ≤ V₀ :=
        ((hEst s hs').2.1 y).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hA₀)
      have hGrad (i : Fin 2) : ‖covD act₂ (B s) i (ψ s) y‖ ≤ V₁ := by
        have h := ((hEst s hs').2.2.1 i y).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (show
            D * A * min (Real.sqrt s) M⁻¹ ≤ D * A * M⁻¹ by
              gcongr
              exact min_le_right _ _)) hNΛ)
        rw [← hLreal, ← ENNReal.ofReal_mul (by positivity)] at h
        exact (ENNReal.ofReal_le_ofReal_iff (by dsimp [V₁]; positivity)).mp
          (by simpa only [ofReal_norm] using h)
      have hFirst : ‖Q (d s y) (ψ s y)‖ ≤ ‖Q‖ * (U * s ^ (η / 2)) * V₀ :=
        (Q.le_opNorm₂ _ _).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (hU s (hsub hs) y) (norm_nonneg Q))
          hψ (norm_nonneg (ψ s y)) (by positivity))
      have hSecond : ‖∑ i : Fin 2, Q (covD act₁ (B s) i (G s) y)
          (covD act₂ (B s) i (ψ s) y)‖ ≤
            ∑ i : Fin 2, ‖Q‖ * (s ^ (η / 2) * V₁) * (Wₑ i).toReal := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        calc
          _ ≤ ‖Q‖ * ‖covD act₁ (B s) i (G s) y‖ * ‖covD act₂ (B s) i (ψ s) y‖ :=
            Q.le_opNorm₂ _ _
          _ ≤ ‖Q‖ * ((Wₑ i).toReal * s ^ (η / 2)) * V₁ := mul_le_mul
            (mul_le_mul_of_nonneg_left (hWcomponent s (hsub hs) y i) (norm_nonneg Q))
            (hGrad i) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hsum : (∑ i : Fin 2, (Wₑ i).toReal) = W :=
        (ENNReal.toReal_sum fun i _ => hWfin i).symm
      rw [← Finset.mul_sum, hsum] at hSecond
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      refine (add_le_add hFirst (mul_le_mul_of_nonneg_left hSecond (by norm_num))).trans_eq ?_
      dsimp only [J₀]
      ring
    · have hstart : s ≤ t - 16 / M ^ 2 := by
        have hle : s ≤ max 0 (t - 16 / M ^ 2) := le_of_not_gt fun h => hmem ⟨h, hs.2.le⟩
        exact (le_max_iff.mp hle).resolve_left hs.1.not_ge
      have hz : ψ s = 0 := (hEst s hs').2.2.2 hstart
      simp [R, hz, g, indicator_of_notMem hmem, covD, torusPartial]
  obtain ⟨hwi, hwin⟩ := hWindow M t
  have hg : IntegrableOn g (Ioo 0 t) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 (hwi.const_mul J₀)).integrableOn
  have hg₀ : ∀ s ∈ Ioo 0 t, 0 ≤ g s := fun s hs => (norm_nonneg _).trans (hR s hs x)
  -- The flat kernel has row mass one, so only the time majorant remains.
  obtain ⟨hmajorant, hmass, hpoint, _⟩ :=
    cutoff_heat_product_majorant S act₃ hSkew₃ ht.2 hB hp₃ hg hg₀ x
  have hInt := hIdentity.1
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at hInt
  have hBound : ‖φ t x - Q (G t x) (ψ t x)‖ ≤ ∫ s in Ioo 0 t, g s := by
    rw [hIdentity.2, cutoff_intervalIntegral_eq_setIntegral ht.1.le, ← integral_prod _ hInt,
      ← hmass]
    apply norm_integral_le_of_norm_le hmajorant
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
    exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono
      fun z hz => hpoint z hz.1 _ (hR z.1 hz.1 z.2)
  have hgInt : (∫ s in Ioo 0 t, g s) = J₀ * (∫ s in I, s ^ (η / 2)) := by
    rw [restrict_Ioo_eq_restrict_Ioc, show g = I.indicator _ from rfl,
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr
        (Ioc_subset_Ioc_left (le_max_left _ _)), integral_const_mul]
  have hscale (k : ℕ) : M ^ (-(k : ℝ)) = (M ^ k)⁻¹ := by
    rw [Real.rpow_neg hM.le, Real.rpow_natCast]
  have hRate : J₀ * (J / M ^ 2) ≤ C * L *
      (M ^ (-4 : ℝ) * U + M ^ (-3 : ℝ) * W) * A := by
    have hQ₀ := norm_nonneg Q
    have h₄ : M ^ (-4 : ℝ) = (M ^ 4)⁻¹ := by exact_mod_cast hscale 4
    have h₃ : M ^ (-3 : ℝ) = (M ^ 3)⁻¹ := by exact_mod_cast hscale 3
    calc
      J₀ * (J / M ^ 2) =
          J * ‖Q‖ * (16 * (M ^ (-4 : ℝ) * U) + 2 * D * L * (M ^ (-3 : ℝ) * W)) * A := by
        rw [h₄, h₃]
        dsimp only [J₀, V₀, V₁]
        field_simp
      _ ≤ J * (‖Q‖ + 1) * (L * (16 + 2 * D) * (M ^ (-4 : ℝ) * U) +
          L * (16 + 2 * D) * (M ^ (-3 : ℝ) * W)) * A := by
        have h₁ : 16 ≤ L * (16 + 2 * D) := by nlinarith [mul_nonneg hL₀ hD.le]
        have h₂ : 2 * D * L ≤ L * (16 + 2 * D) := by nlinarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hJ.le)
          (add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity))
            (mul_le_mul_of_nonneg_right h₂ (by positivity))) (by positivity) (by positivity)) hA₀
      _ = _ := by dsimp only [C]; ring
  change ENNReal.ofReal (t ^ (-η / 2)) *
    ‖dyadicDuhamel p₃ χ M (fun s y => Q (G s y) (H s y)) t x -
      Q (G t x) (dyadicDuhamel p₂ χ M H t x)‖ₑ ≤ ENNReal.ofReal C * Λ * Z * Aₑ
  rw [hIt₂, hIt₃, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
  have hFinal : ENNReal.ofReal (C * L * (M ^ (-4 : ℝ) * U + M ^ (-3 : ℝ) * W) * A) =
      ENNReal.ofReal C * Λ * Z * Aₑ := by
    simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ C * L *
        (M ^ (-4 : ℝ) * U + M ^ (-3 : ℝ) * W)),
      ENNReal.ofReal_mul (mul_nonneg hC.le hL₀), ENNReal.ofReal_mul hC.le,
      ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hM.le _) hU₀)
        (mul_nonneg (Real.rpow_nonneg hM.le _) hW₀),
      ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _), hLreal, U, W, A,
      ENNReal.ofReal_toReal hUₑ, ENNReal.ofReal_toReal hWsum, ENNReal.ofReal_toReal hAfin, Z]
  rw [← hFinal]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ t ^ (-η / 2) * (∫ s in Ioo 0 t, g s) :=
      mul_le_mul_of_nonneg_left hBound (Real.rpow_nonneg ht.1.le _)
    _ = J₀ * (t ^ (-η / 2) * (∫ s in I, s ^ (η / 2))) := by rw [hgInt]; ring
    _ ≤ J₀ * (J / M ^ 2) := mul_le_mul_of_nonneg_left hwin (by dsimp [J₀, V₀, V₁]; positivity)
    _ ≤ _ := hRate

end YangMillsGlobal.Proofs

end
