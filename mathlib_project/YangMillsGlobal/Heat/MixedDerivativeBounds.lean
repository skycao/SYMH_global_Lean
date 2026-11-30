/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.ParabolicOrder
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.BackwardKernelEquation
public import YangMillsGlobal.Heat.CurvatureKernelBounds
public import YangMillsGlobal.LocalTheory.SchauderInterfaces

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.Compact
import YangMillsGlobal.Heat.BackwardWordEnergy
import YangMillsGlobal.Heat.CurvatureKernelRowEnergy
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherBackwardKernelWords
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.KernelSpaceTimeWords
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughStartCurvatureSup
import YangMillsGlobal.LocalTheory.CurvaturePointwise
import YangMillsGlobal.LocalTheory.SpaceTimeWordCalculus
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison

/-! # Quantitative spatial derivative energy for covariant heat kernels

Also the mixed kernel rows: their composition from one-sided Gaussians, and the bare mixed
row bounds for the curved and the curvature-free direct-sum kernels at every order
(TeX L8402–8404, L8440–8513).
-/

public section

namespace YangMillsGlobal.Proofs

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {𝔨 E V : Type*} {n : ℕ}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable abbrev liftField {W : Type*} (f : ℝ → Torus2 → W)
    (v : ℝ × (Fin 2 → ℝ)) : W :=
  f v.1 (torusProj v.2)

private theorem continuous_kernel_pair
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T s t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    Continuous (fun v : Torus2 × Torus2 => p s v.1 t v.2) := by
  apply (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  exact continuousOn_univ.mp (hp.1.continuousOn.comp
    (continuous_const.prodMk (continuous_fst.prodMk
      (continuous_const.prodMk continuous_snd))).continuousOn
    (fun _ _ => ⟨hs, hst, ht⟩))

private theorem column_classical_of_composition
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T s a b : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p) (hs : 0 < s) (hsa : s < a) (hab : a < b) (hb : b ≤ T)
    (y : Torus2) (w : W)
    (hcomp : ∀ t ∈ Ioc a b, ∀ x, p s y t x = ∫ z, (p a z t x).comp (p s y a z)) :
    IsClassicalSolOn L (Icc a b) (fun t x => p s y t x w) := by
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  let f (z : Torus2) := p s (torusProj η) a z w
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj) :=
    (ContinuousLinearMap.apply ℝ W w).contDiff.comp
      (hp.1.comp_contDiff
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
        (fun _ => ⟨hs, hsa, hab.le.trans hb⟩))
  obtain ⟨u, hu, _, huRep⟩ := hp.2 a ⟨hs.trans hsa, hab.trans_le hb⟩ f hφ
  have hColumn :
      ContDiffOn ℝ (⊤ : ℕ∞) (liftField (fun t x => p s (torusProj η) t x w))
        (Icc a b ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ W w).contDiff.comp_contDiffOn
      (hp.1.comp (contDiff_const.prodMk
        (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))).contDiffOn
        (fun _ hv => ⟨hs, hsa.trans_le hv.1.1, hv.1.2.trans hb⟩))
  refine ⟨hColumn, ?_⟩
  have hEq : EqOn u (fun t x => p s (torusProj η) t x w) (Ioo a b) := by
    intro t ht
    funext x
    change u t x = p s (torusProj η) t x w
    rw [huRep t ⟨ht.1, ht.2.le.trans hb⟩ x, hcomp t ⟨ht.1, ht.2.le⟩ x]
    have hLeft : Continuous (fun z => p a z t x) :=
      (continuous_kernel_pair hp (hs.trans hsa) ht.1 (ht.2.le.trans hb)).comp
        (continuous_id.prodMk continuous_const)
    have hRight : Continuous (fun z => p s (torusProj η) a z) :=
      (continuous_kernel_pair hp hs hsa (hab.le.trans hb)).comp
        (continuous_const.prodMk continuous_id)
    have hInt : Integrable (fun z => (p a z t x).comp (p s (torusProj η) a z)) volume :=
      (hLeft.clm_comp hRight).integrable_of_hasCompactSupport (.of_compactSpace _)
    simpa only [f, ContinuousLinearMap.comp_apply] using
      (ContinuousLinearMap.integral_apply hInt w).symm
  intro t ht x
  rw [interior_Icc] at ht
  have huD := hu.2 t (by rw [interior_Icc]; exact ⟨ht.1, ht.2.trans_le hb⟩) x
  rw [hEq ht] at huD
  have hNear : ∀ᶠ r in 𝓝 t, r ∈ Ioo a b := Ioo_mem_nhds ht.1 ht.2
  exact huD.congr_of_eventuallyEq (hNear.mono fun r hr => congrFun (hEq hr).symm x)

private theorem integral_torusHeatKernel_column_sq {d : ℝ} (hd : 0 < d) (y : Torus2) :
    (∫ x, torusHeatKernel d (x - y) ^ 2) = torusHeatKernel (2 * d) 0 := by
  rw [integral_sub_right_eq_self (fun x : Torus2 => torusHeatKernel d x ^ 2) y,
    ← integral_neg_eq_self (fun x : Torus2 => torusHeatKernel d x ^ 2) volume]
  simpa only [zero_sub] using integral_torusHeatKernel_sub_sq hd 0

private theorem integral_norm_sq_column_apply_le
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Q : Torus2 → W →L[ℝ] W} {c d : ℝ} (hd : 0 < d) (hQ : Continuous Q)
    (y : Torus2) (w : W) (h : ∀ x, ‖Q x‖ ≤ c * torusHeatKernel d (x - y)) :
    (∫ x, ‖Q x w‖ ^ 2) ≤ c ^ 2 * (‖w‖ ^ 2 * torusHeatKernel (2 * d) 0) := by
  have hFlat : Continuous (fun x => torusHeatKernel d (x - y)) :=
    (continuous_torusHeatKernel hd).comp (continuous_id.sub continuous_const)
  calc
    _ ≤ ∫ x, (c ^ 2 * ‖w‖ ^ 2) * torusHeatKernel d (x - y) ^ 2 := by
      refine integral_mono
        (((hQ.clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport
          (.of_compactSpace _))
        (((hFlat.pow 2).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
      intro x
      calc
        _ ≤ ((c * torusHeatKernel d (x - y)) * ‖w‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            (((Q x).le_opNorm w).trans (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _))) 2
        _ = _ := by simp only [mul_pow]; ring
    _ = _ := by rw [integral_const_mul, integral_torusHeatKernel_column_sq hd, mul_assoc]

private theorem unit_backward_heat (r : ℝ) (x : Torus2) :
    HasDerivAt (fun _ : ℝ => (1 : ℝ)) (-flatLap (fun _ : Torus2 => (1 : ℝ)) x) r := by
  simpa [flatLap, torusPartial] using hasDerivAt_const r (1 : ℝ)

/-- Terminal derivative energy of an actual scalar covariant kernel column on a
strictly later closed slab. The initial column is estimated with the sharp flat
diagonal at twice its positive lag from the source. -/
theorem integral_covD_sq_isCovHeatKernel_column_le
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T s a b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun v : ℝ × (Fin 2 → ℝ) => B v.1 (torusProj v.2))
      (Icc s T ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) (hs : 0 < s) (hsa : s < a) (hab : a < b) (hb : b ≤ T)
    (y : Torus2) (w : E) :
    (∫ x, ‖p s y b x w‖ ^ 2) +
      2 * (∫ r in a..b, ∫ x, ∑ j : Fin 2,
        ‖covD act (B r) j (fun z => p s y r z w) x‖ ^ 2) ≤
      ‖w‖ ^ 2 * torusHeatKernel (2 * (a - s)) 0 := by
  let u (r : ℝ) (x : Torus2) := p s y r x w
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (liftField B) (Icc a T ×ˢ univ) :=
    hB.mono (fun _ hv => ⟨⟨hsa.le.trans hv.1.1, hv.1.2⟩, hv.2⟩)
  have hu : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a b) u :=
    column_classical_of_composition hp hs hsa hab hb y w
      (fun r hr x => isCovHeatKernel_comp act hskew hp hs hsa hr.1 (hr.2.trans hb) hBa y x)
  have hBab : ContDiffOn ℝ 1 (liftField B) (Icc a b ×ˢ univ) :=
    (hBa.of_le (by simp)).mono (fun _ hv => ⟨Icc_subset_Icc_right hb hv.1, hv.2⟩)
  have hE := integral_weighted_norm_sq_add_integral_covD_sq_eq act hskew hab hBab hu
    (K := fun _ _ => 1) contDiffOn_const (fun r _ => unit_backward_heat r)
  have hcont : Continuous (fun x => p s y a x) :=
    (continuous_kernel_pair hp hs hsa (hab.le.trans hb)).comp
      (continuous_const.prodMk continuous_id)
  have hBslice (r : ℝ) (hr : r ∈ Ioo s a) : ContDiff ℝ 1 (B r ∘ torusProj) :=
    contDiff_torusLift_slice (hB.of_le (by simp))
      ⟨hr.1.le, hr.2.le.trans (hab.le.trans hb)⟩
  have hinit := integral_norm_sq_column_apply_le (sub_pos.mpr hsa) hcont y w (c := 1)
    (fun x => by
      simpa only [one_mul] using (norm_isCovHeatKernel_le_torusHeatKernel_of_skew
        act hskew hp hs hsa (hab.le.trans hb) hBslice y x))
  simp only [u, one_mul] at hE
  simp only [one_pow, one_mul] at hinit
  exact hE.le.trans hinit

private theorem continuous_column_potential (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {s b : ℝ} (hsb : s < b)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ 1 (liftField B) (Icc s b ×ˢ univ)) :
    Continuous (fun p : Icc s b × Torus2 => curvatureHeatPotential S act (B p.1) p.2) := by
  have hF (i j : Fin 2) :
      Continuous (fun p : Icc s b × Torus2 => curvature S (B p.1) p.2 i j) := by
    apply continuous_torusLift_slab (f := fun r x => curvature S (B r) x i j)
    have hc (k : Fin 2) :
        ContDiffOn ℝ 1 (liftField (fun r x => B r x k)) (Icc s b ×ˢ univ) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) k).contDiff.comp_contDiffOn hB
    have hp (i j : Fin 2) := contDiffOn_torusPartial_lift (f := fun r x => B r x j)
      hsb (m := 0) (by simpa only [zero_add] using hc j) i
    exact ((hp i j).continuousOn.sub (hp j i).continuousOn).add
      ((S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
        (hc i).continuousOn).clm_apply (hc j).continuousOn)
  change Continuous (fun p : Icc s b × Torus2 =>
    (2 : ℝ) • curvatureHeatAction act (curvature S (B p.1) p.2))
  exact ((curvatureHeatAction act).continuous.comp
    (continuous_pi fun i => continuous_pi (hF i))).const_smul (2 : ℝ)

private theorem exp_add_adjacent_sq {s a b : ℝ} (hsa : s ≤ a) (hab : a ≤ b)
    {κ : ℝ → ℝ} (hκ : ContinuousOn κ (Icc s b)) :
    Real.exp (2 * ∫ r in a..b, κ r) * (Real.exp (∫ r in s..a, κ r)) ^ 2 =
      Real.exp (2 * ∫ r in s..b, κ r) := by
  have hAdd := intervalIntegral.integral_add_adjacent_intervals
    ((hκ.mono (Icc_subset_Icc_right hab)).intervalIntegrable_of_Icc (μ := volume) hsa)
    ((hκ.mono (Icc_subset_Icc_left hsa)).intervalIntegrable_of_Icc (μ := volume) hab)
  rw [pow_two, ← Real.exp_add, ← Real.exp_add]
  congr 1
  linarith

section

-- Supply the operator normed group directly for elaboration with the default Lean options.
private noncomputable local instance kernelColumnOperatorNormedAddCommGroup :
    NormedAddCommGroup (OneFormVal E →L[ℝ] OneFormVal E) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- Terminal derivative energy for an actual curvature-coupled kernel column.
The full curvature factor combines its propagation up to the initial column
with that along the later slab. -/
theorem integral_covD_sq_isCovHeatKernelCurv_column_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T s a b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun v : ℝ × (Fin 2 → ℝ) => B v.1 (torusProj v.2))
      (Ioc 0 T ×ˢ univ))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (hs : 0 < s) (hsa : s < a) (hab : a < b) (hb : b ≤ T)
    (y : Torus2) (w : OneFormVal E) :
    (∫ x, ‖q s y b x w‖ ^ 2) +
      2 * (∫ r in a..b, ∫ x, ∑ i : Fin 2, ∑ j : Fin 2,
        ‖covD act (B r) j (fun z => q s y r z w i) x‖ ^ 2) ≤
      Real.exp (2 * ∫ r in s..b, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) *
        (‖w‖ ^ 2 * torusHeatKernel (2 * (a - s)) 0) := by
  let u (r : ℝ) (x : Torus2) := q s y r x w
  let R (r : ℝ) (x : Torus2) := curvatureHeatPotential S act (B r) x
  let κ (r : ℝ) := ⨆ z : Torus2, ‖R r z‖
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (liftField B) (Icc a T ×ˢ univ) :=
    hB.mono (fun _ hv => ⟨⟨(hs.trans hsa).trans_le hv.1.1, hv.1.2⟩, hv.2⟩)
  have hB₁ : ContDiffOn ℝ 1 (liftField B) (Ioc 0 T ×ˢ univ) := hB.of_le (by simp)
  have hBslab {c : ℝ} (hc : s ≤ c) :
      ContDiffOn ℝ 1 (liftField B) (Icc c b ×ˢ univ) :=
    hB₁.mono (fun _ hv => ⟨⟨hs.trans_le (hc.trans hv.1.1), hv.1.2.trans hb⟩, hv.2⟩)
  have hu : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a b) u :=
    column_classical_of_composition hq hs hsa hab hb y w
      (fun r hr x => isCovHeatKernelCurv_comp S act hskew hq hs hsa hr.1 (hr.2.trans hb) hBa y x)
  have hOperator :
      (fun r (f : Torus2 → OneFormVal E) x => covLapOneForm act (B r) f x + R r x (f x)) =
        fun r => covLapCurv S act (B r) := by
    funext r f x
    dsimp only [R]
    rw [curvatureHeatPotential_apply, covLapCurv]
  have hU : IsClassicalSolOn
      (fun r (f : Torus2 → OneFormVal E) x => covLapOneForm act (B r) f x + R r x (f x))
      (Icc a b) u := by
    rw [hOperator]
    exact hu
  have hE := integral_weighted_oneForm_norm_sq_add_covD_sq_le act hskew hab
    (hBslab hsa.le) (continuous_column_potential S act hab (hBslab hsa.le)) hU
    (K := fun _ _ => 1) contDiffOn_const (fun r _ => unit_backward_heat r)
    (fun _ _ _ => zero_le_one)
  have hcont : Continuous (fun x => q s y a x) :=
    (continuous_kernel_pair hq hs hsa (hab.le.trans hb)).comp
      (continuous_const.prodMk continuous_id)
  have hinit := integral_norm_sq_column_apply_le (sub_pos.mpr hsa) hcont y w
    (fun x => norm_isCovHeatKernelCurv_le_torusHeatKernel S act hskew hB₁ hq hs hsa
      (hab.le.trans hb) y x)
  let H : C(Icc s b × Torus2, OneFormVal E →L[ℝ] OneFormVal E) :=
    ⟨_, continuous_column_potential S act (hsa.trans hab) (hBslab le_rfl)⟩
  have hκ : ContinuousOn κ (Icc s b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : Icc s b => κ r)
    have hNorm (r : Icc s b) : κ r = ‖H.curry r‖ :=
      (ContinuousMap.norm_eq_iSup_norm (H.curry r)).symm
    simp only [hNorm]
    exact H.curry.continuous.norm
  simp only [one_mul, u] at hE
  have h := hE.trans (mul_le_mul_of_nonneg_left hinit (Real.exp_nonneg (2 * ∫ r in a..b, κ r)))
  have hFactor := exp_add_adjacent_sq hsa.le hab.le hκ
  change Real.exp (2 * ∫ r in a..b, κ r) * (Real.exp (∫ r in s..a, κ r)) ^ 2 = _ at hFactor
  change _ ≤ Real.exp (2 * ∫ r in a..b, κ r) *
    ((Real.exp (∫ r in s..a, κ r)) ^ 2 * (‖w‖ ^ 2 * torusHeatKernel (2 * (a - s)) 0)) at h
  rwa [← mul_assoc, hFactor] at h

end

private theorem midpoint_sum_energy_le {s t A B J : ℝ} (hst : s < t) (h₁ : t - s ≤ 1)
    (hJ : 0 ≤ J) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {C : ℝ} (hC : ∀ d : ℝ, 0 < d → d ≤ 1 → torusHeatKernel (2 * d) 0 ≤ C / d)
    {D₁ D₂ : ℝ}
    (h₁D : 2 * D₁ ≤ J * (A * torusHeatKernel (2 * ((s + t) / 2 - s)) 0))
    (h₂D : 2 * D₂ ≤ J * (B * torusHeatKernel (2 * (t - (s + t) / 2)) 0)) :
    D₁ + D₂ ≤ J * (C * (A + B) / (t - s)) := by
  let δ := (t - s) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ₁ : δ ≤ 1 := by dsimp [δ]; linarith
  have hleft : (s + t) / 2 - s = δ := by dsimp [δ]; ring
  have hright : t - (s + t) / 2 = δ := by dsimp [δ]; ring
  rw [hleft] at h₁D
  rw [hright] at h₂D
  have hsum := add_le_add
    (h₁D.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hC δ hδ hδ₁) hA) hJ))
    (h₂D.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hC δ hδ hδ₁) hB) hJ))
  have hrewrite : J * (A * (C / δ)) + J * (B * (C / δ)) =
      2 * (J * (C * (A + B) / (t - s))) := by
    dsimp [δ]
    field_simp [ne_of_gt (sub_pos.mpr hst)]
  rw [hrewrite] at hsum
  linarith only [hsum]

/-- The integrated terminal and source derivative energies of the scalar
covariant kernel are bounded by a universal constant divided by the lag.
Each derivative is integrated on the half interval far from its singular
endpoint. -/
theorem exists_integral_covD_sq_isCovHeatKernel_column_and_adjoint_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨},
      ContDiffOn ℝ (⊤ : ℕ∞) (fun v : ℝ × (Fin 2 → ℝ) => B v.1 (torusProj v.2))
        (Icc s T ×ˢ univ) →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (v w : E),
      (∫ r in ((s + t) / 2)..t, ∫ z, ∑ j : Fin 2,
        ‖covD act (B r) j (fun h => p s y r h v) z‖ ^ 2) +
        (∫ r in s..((s + t) / 2), ∫ z, ∑ j : Fin 2,
          ‖covD act (B r) j (fun h => (p r h t x).adjoint w) z‖ ^ 2) ≤
        C * (‖v‖ ^ 2 + ‖w‖ ^ 2) / (t - s) := by
  obtain ⟨C, hC, hFlat⟩ := exists_torusHeatKernel_two_mul_zero_le_div
  refine ⟨C, hC, ?_⟩
  intro act hskew T s t B hB p hp hs hst ht hlag y x v w
  let a := (s + t) / 2
  have hsa : s < a := by dsimp [a]; linarith
  have hat : a < t := by dsimp [a]; linarith
  have hCol := integral_covD_sq_isCovHeatKernel_column_le act hskew
    hB hp hs hsa hat ht y v
  have hRow := integral_covD_sq_isCovHeatKernel_adjoint_le act hskew hB hp hs hsa hat ht x w
  let G (r : ℝ) := ∫ z, ∑ j : Fin 2,
    ‖covD act (B r) j (fun h => (p r h t x).adjoint w) z‖ ^ 2
  change _ + 2 * (∫ η in 0..(a - s), G (a - η)) ≤ _ at hRow
  rw [intervalIntegral.integral_comp_sub_left, sub_sub_cancel, sub_zero] at hRow
  have hColD := (le_add_of_nonneg_left (integral_nonneg (fun z =>
      sq_nonneg ‖p s y t z v‖))).trans hCol
  have hRowD := (le_add_of_nonneg_left (integral_nonneg (fun z =>
      sq_nonneg ‖(p s z t x).adjoint w‖))).trans hRow
  simpa only [one_mul, a, G] using
    midpoint_sum_energy_le hst hlag (J := 1) zero_le_one (sq_nonneg ‖v‖) (sq_nonneg ‖w‖)
      hFlat (by simpa only [one_mul] using hColD) (by simpa only [one_mul] using hRowD)

/-- The two first derivative energies of the actual adjoint-carrier curvature
kernel scale as the inverse lag, with the square of the full curvature loss. -/
theorem exists_integral_covD_sq_isCovHeatKernelCurv_bracket_column_and_adjoint_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V)
      {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔨 →L[ℝ] OneFormVal 𝔨},
      IsCovHeatKernelCurv S S.bracket T B q →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (v w : OneFormVal 𝔨),
      (∫ r in ((s + t) / 2)..t, ∫ z, ∑ i : Fin 2, ∑ j : Fin 2,
        ‖covD S.bracket (B r) j (fun h => q s y r h v i) z‖ ^ 2) +
        (∫ r in s..((s + t) / 2), ∫ z, ∑ i : Fin 2, ∑ j : Fin 2,
          ‖covD S.bracket (B r) j (fun h => (q r h t x).adjoint w i) z‖ ^ 2) ≤
        Real.exp (2 * ∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S S.bracket (B r) z‖) *
          (C * (‖v‖ ^ 2 + ‖w‖ ^ 2) / (t - s)) := by
  obtain ⟨C, hC, hFlat⟩ := exists_torusHeatKernel_two_mul_zero_le_div
  refine ⟨C, hC, ?_⟩
  intro S T s t B hB q hq hs hst ht hlag y x v w
  let a := (s + t) / 2
  let κ (r : ℝ) := ⨆ z : Torus2, ‖curvatureHeatPotential S S.bracket (B r) z‖
  have hsa : s < a := by dsimp [a]; linarith
  have hat : a < t := by dsimp [a]; linarith
  have hCol := integral_covD_sq_isCovHeatKernelCurv_column_le S S.bracket S.inner_bracket_left
    hB.1 hq hs hsa hat ht y v
  have hRow := integral_covD_sq_isCovHeatKernelCurv_bracket_adjoint_le S hB hq hs hsa hat ht x w
  let G (r : ℝ) := ∫ z, ∑ i : Fin 2, ∑ j : Fin 2,
    ‖covD S.bracket (B r) j (fun h => (q r h t x).adjoint w i) z‖ ^ 2
  change _ + 2 * (∫ η in 0..(a - s), G (a - η)) ≤ _ at hRow
  rw [intervalIntegral.integral_comp_sub_left, sub_sub_cancel, sub_zero] at hRow
  have hColD := (le_add_of_nonneg_left (integral_nonneg (fun z =>
      sq_nonneg ‖q s y t z v‖))).trans hCol
  have hRowD := (le_add_of_nonneg_left (integral_nonneg (fun z =>
      sq_nonneg ‖(q s z t x).adjoint w‖))).trans hRow
  exact midpoint_sum_energy_le hst hlag (Real.exp_nonneg (2 * ∫ r in s..t, κ r))
    (sq_nonneg ‖v‖) (sq_nonneg ‖w‖) hFlat hColD hRowD

section MixedRowsFromOneSided

open scoped ENNReal

variable {𝔤 : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]

/-- TeX L4873–4909 and L8498–8513. Combine one-sided Gaussian estimates with
the exact midpoint identity at `r = (s + t) / 2`, splitting the interval loss at the midpoint.
The midpoint integral halves the Gaussian rate. -/
theorem mixedKernelRow_le_of_oneSided_gaussians_of_le_two
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {C₀ D₁ D₂ c : ℝ} (h₀ : 0 ≤ C₀) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hc : 0 < c)
    (k m d : ℕ) (hd : d ≤ 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ} {K : OperatorKernel E},
      IsYMFlowOn S (Ioc 0 T) B → IsPositiveGapSmooth K T →
      (∀ {a b r : ℝ}, 0 < a → a < b → b < r → r ≤ T →
        ∀ x y : Torus2, K a y r x = ∫ z, (K b z r x).comp (K a y b z)) →
      (∀ {a b : ℝ}, 0 < a → a < b → b ≤ T → b - a ≤ 1 →
        ∀ (w : List (Option (Fin 2))), parabolicOrder w = k → ∀ y x : Torus2,
          ‖mixedKernelRow act B K T w [] 0 a y b x‖ₑ ≤
            mixedLagGaussianBound S B T C₀ D₁ c a b k 0 y x) →
      (∀ {a b : ℝ}, 0 < a → a < b → b ≤ T → b - a ≤ 1 →
        ∀ (v : List (Fin 2)), v.length = m → ∀ y x : Torus2,
          ‖mixedKernelRow act B K T [] v d a y b x‖ₑ ≤
            mixedLagGaussianBound S B T C₀ D₂ c a b 0 (m + 2 * d) y x) →
      ∀ {s t : ℝ}, 0 < s → s < t → t ≤ T → t - s ≤ 2 →
        ∀ (w : List (Option (Fin 2))) (v : List (Fin 2)), parabolicOrder w = k → v.length = m →
        ∀ y x : Torus2,
          ‖mixedKernelRow act B K T w v d s y t x‖ₑ ≤
            mixedLagGaussianBound S B T C₀ D (c / 2) s t k (m + 2 * d) y x := by
  -- Gronwall splitting holds for every real coefficient.
  have _ := h₀
  obtain ⟨C, hC, hgaussian⟩ := integral_gaussian_mul_gaussian_half_le (half_pos hc)
  let p := m + 2 * d
  let β : ℝ := -((k : ℝ) + 2) / 2
  let γ : ℝ := -(p : ℝ) / 2
  let scale : ℝ := C * ((1 / 2 : ℝ) ^ β * (1 / 2 : ℝ) ^ γ * 2)
  have hscalePos : 0 < scale := by dsimp only [scale]; positivity
  refine ⟨D₁ * D₂ * scale, by positivity, ?_⟩
  intro B T K hB hK hcomp hterm hsource s t hs hst ht hlag w v hw hv y x
  let r := (s + t) / 2
  let τ := t - s
  have hτ : 0 < τ := sub_pos.mpr hst
  have hhalf : 0 < τ / 2 := by positivity
  have hsr : s < r := by dsimp only [r]; linarith
  have hrt : r < t := by dsimp only [r]; linarith
  have hrs : r - s = τ / 2 := by dsimp only [r, τ]; ring
  have htr : t - r = τ / 2 := by dsimp only [r, τ]; ring
  have hhalflag : τ / 2 ≤ 1 := by linarith only [hlag, hτ]
  let F (j : ℕ) : ℝ≥0∞ := 1 + curvNorm S B (fun a => curvature S (B a)) 0 T j
  let P := F (max k p)
  let G (a b : ℝ) := gronwallFactor C₀ (fun u => curvature S (B u)) a b
  have hF {j : ℕ} (hj : j ≤ max k p) : F j ≤ P :=
    add_le_add_right (curvNorm_mono_k S B _ 0 T hj) 1
  have hG : G s r * G r t = G s t :=
    gronwallFactor_mul_split C₀ _ hsr.le hrt.le
  let g (u v : Torus2) := Real.exp (-(c * dist u v ^ 2 / (τ / 2)))
  let e := Real.exp (-(c / 2 * dist x y ^ 2 / τ))
  let a₁ := (τ / 2) ^ β
  let a₂ := (min s (τ / 2)) ^ γ * (τ / 2)⁻¹
  have ha₁ : 0 ≤ a₁ := Real.rpow_nonneg hhalf.le _
  have ha₂ : 0 ≤ a₂ := by
    exact mul_nonneg (Real.rpow_nonneg (le_min hs.le hhalf.le) _) (inv_nonneg.mpr hhalf.le)
  let A₁ := ENNReal.ofReal D₁ * G r t * P ^ k * ENNReal.ofReal a₁
  let A₂ := ENNReal.ofReal D₂ * G s r * P ^ p * ENNReal.ofReal a₂
  let L (z : Torus2) := mixedKernelRow act B K T w [] 0 r z t x
  let R (z : Torus2) := mixedKernelRow act B K T [] v d s y r z
  have hL (z : Torus2) : ‖L z‖ₑ ≤ A₁ * ENNReal.ofReal (g x z) := by
    refine (hterm (hs.trans hsr) hrt ht (htr ▸ hhalflag) w hw z x).trans ?_
    simp only [mixedLagGaussianBound, Nat.max_zero, Nat.add_zero, Nat.cast_zero, neg_zero,
      zero_div, Real.rpow_zero, one_mul, htr]
    change ENNReal.ofReal D₁ * G r t * F k ^ k * ENNReal.ofReal (a₁ * g x z) ≤ _
    rw [ENNReal.ofReal_mul ha₁, ← mul_assoc]
    exact mul_le_mul_left
      (mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' (hF (le_max_left k p)) k) _) _) _
  have hR (z : Torus2) : ‖R z‖ₑ ≤ A₂ * ENNReal.ofReal (g z y) := by
    refine (hsource hs hsr (hrt.le.trans ht) (hrs ▸ hhalflag) v hv y z).trans ?_
    simp only [mixedLagGaussianBound, Nat.zero_max, Nat.zero_add, Nat.cast_zero, hrs,
      show -((0 : ℝ) + 2) / 2 = -1 by norm_num, Real.rpow_neg_one]
    change ENNReal.ofReal D₂ * G s r * F p ^ p * ENNReal.ofReal (a₂ * g z y) ≤ _
    rw [ENNReal.ofReal_mul ha₂, ← mul_assoc]
    exact mul_le_mul_left
      (mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' (hF (le_max_right k p)) p) _) _) _
  have hmid := (mixedKernelRow_eq_integral_midpoint act hB.1 hK hcomp hs hsr hrt ht w v hd y x).2
  change mixedKernelRow act B K T w v d s y t x = ∫ z, (L z).comp (R z) at hmid
  let f (z : Torus2) := g x z * g z y
  have hf : Continuous f := by dsimp only [f, g]; fun_prop
  have hfnonneg (z : Torus2) : 0 ≤ f z := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hfint : Integrable f := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hfe := ofReal_integral_eq_lintegral_ofReal hfint (ae_of_all _ hfnonneg)
  have hconv : (∫ z, f z) ≤ C * τ * e := by
    have hgScale (q : ℝ) : (c / 2) * q ^ 2 / (τ / 2 / 2) = c * q ^ 2 / (τ / 2) := by
      field_simp [hτ.ne']
    have heScale :
        (c / 2 / 2) * dist x y ^ 2 / (τ / 2) = (c / 2) * dist x y ^ 2 / τ := by
      field_simp [hτ.ne']
    have h : (∫ z, f z) ≤ C * (τ / 2) * e := by
      simpa only [f, g, e, hgScale, heScale] using hgaussian hhalf hhalflag x y
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hτ]) hC.le) (Real.exp_nonneg _))
  have hbound (z : Torus2) : ‖(L z).comp (R z)‖ₑ ≤ (A₁ * A₂) * ENNReal.ofReal (f z) := by
    calc
      _ ≤ ‖L z‖ₑ * ‖R z‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal ((L z).opNorm_comp_le (R z))
      _ ≤ (A₁ * ENNReal.ofReal (g x z)) * (A₂ * ENNReal.ofReal (g z y)) :=
        mul_le_mul' (hL z) (hR z)
      _ = _ := by
        dsimp only [f]
        rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
        ac_rfl
  -- The half-lag costs a factor of two in the source cutoff and in the inverse lag.
  have hmin : (1 / 2 : ℝ) * min s τ ≤ min s (τ / 2) := by
    apply le_min
    · linarith only [min_le_left s τ, hs]
    · linarith only [min_le_right s τ]
  have hminPos : 0 < min s τ := lt_min hs hτ
  have hγ : γ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)
  have hcut : (min s (τ / 2)) ^ γ ≤ (1 / 2 : ℝ) ^ γ * (min s τ) ^ γ := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hminPos.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hmin hγ
  have hpow : a₁ = (1 / 2 : ℝ) ^ β * τ ^ β := by
    dsimp only [a₁]
    rw [show τ / 2 = 1 / 2 * τ by ring, Real.mul_rpow (by norm_num) hτ.le]
  have hinv : (τ / 2)⁻¹ * τ = 2 := by field_simp
  have hscale : a₁ * a₂ * (C * τ * e) ≤ scale * ((min s τ) ^ γ * τ ^ β * e) := by
    calc
      _ = (C * a₁ * (min s (τ / 2)) ^ γ) * ((τ / 2)⁻¹ * τ) * e := by
        dsimp only [a₂]
        ring
      _ ≤ (C * ((1 / 2 : ℝ) ^ β * τ ^ β) * ((1 / 2 : ℝ) ^ γ * (min s τ) ^ γ)) *
          2 * e := by
        rw [hpow, hinv]
        gcongr
      _ = _ := by dsimp only [scale]; ring
  calc
    ‖mixedKernelRow act B K T w v d s y t x‖ₑ ≤ ∫⁻ z, ‖(L z).comp (R z)‖ₑ := by
      rw [hmid]
      exact enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ z, (A₁ * A₂) * ENNReal.ofReal (f z) := lintegral_mono hbound
    _ = (A₁ * A₂) * ENNReal.ofReal (∫ z, f z) := by
      rw [lintegral_const_mul _ hf.measurable.ennreal_ofReal, ← hfe]
    _ ≤ (A₁ * A₂) * ENNReal.ofReal (C * τ * e) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal hconv) _
    _ = (G s t * P ^ (k + p)) *
        (ENNReal.ofReal D₁ * ENNReal.ofReal D₂ * ENNReal.ofReal (a₁ * a₂ * (C * τ * e))) := by
      dsimp only [A₁, A₂]
      rw [← hG, pow_add P k p, ENNReal.ofReal_mul (mul_nonneg ha₁ ha₂),
        ENNReal.ofReal_mul ha₁]
      ac_rfl
    _ ≤ (G s t * P ^ (k + p)) *
        (ENNReal.ofReal D₁ * ENNReal.ofReal D₂ *
          ENNReal.ofReal (scale * ((min s τ) ^ γ * τ ^ β * e))) :=
      mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal hscale) _) _
    _ = _ := by
      change _ = ENNReal.ofReal (D₁ * D₂ * scale) * G s t * P ^ (k + p) *
        ENNReal.ofReal ((min s τ) ^ γ * τ ^ β * e)
      rw [ENNReal.ofReal_mul hscalePos.le, ENNReal.ofReal_mul (mul_nonneg hD₁.le hD₂.le),
        ENNReal.ofReal_mul hD₁.le]
      ac_rfl

/-- The midpoint bound restricted to gaps at most one. -/
theorem mixedKernelRow_le_of_oneSided_gaussians
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {C₀ D₁ D₂ c : ℝ} (h₀ : 0 ≤ C₀) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hc : 0 < c)
    (k m d : ℕ) (hd : d ≤ 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ} {K : OperatorKernel E},
      IsYMFlowOn S (Ioc 0 T) B → IsPositiveGapSmooth K T →
      (∀ {a b r : ℝ}, 0 < a → a < b → b < r → r ≤ T →
        ∀ x y : Torus2, K a y r x = ∫ z, (K b z r x).comp (K a y b z)) →
      (∀ {a b : ℝ}, 0 < a → a < b → b ≤ T → b - a ≤ 1 →
        ∀ (w : List (Option (Fin 2))), parabolicOrder w = k → ∀ y x : Torus2,
          ‖mixedKernelRow act B K T w [] 0 a y b x‖ₑ ≤
            mixedLagGaussianBound S B T C₀ D₁ c a b k 0 y x) →
      (∀ {a b : ℝ}, 0 < a → a < b → b ≤ T → b - a ≤ 1 →
        ∀ (v : List (Fin 2)), v.length = m → ∀ y x : Torus2,
          ‖mixedKernelRow act B K T [] v d a y b x‖ₑ ≤
            mixedLagGaussianBound S B T C₀ D₂ c a b 0 (m + 2 * d) y x) →
      ∀ {s t : ℝ}, 0 < s → s < t → t ≤ T → t - s ≤ 1 →
        ∀ (w : List (Option (Fin 2))) (v : List (Fin 2)), parabolicOrder w = k → v.length = m →
        ∀ y x : Torus2,
          ‖mixedKernelRow act B K T w v d s y t x‖ₑ ≤
            mixedLagGaussianBound S B T C₀ D (c / 2) s t k (m + 2 * d) y x := by
  obtain ⟨D, hD, h⟩ :=
    mixedKernelRow_le_of_oneSided_gaussians_of_le_two S act h₀ hD₁ hD₂ hc k m d hd
  refine ⟨D, hD, ?_⟩
  intro B T K hB hK hcomp hterm hsource s t hs hst ht hlag
  exact h hB hK hcomp hterm hsource hs hst ht (hlag.trans (by norm_num))

end MixedRowsFromOneSided

section MixedBareRowsAssembly

open scoped ENNReal

variable {𝔤 : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]

private theorem bareRow_gaussian_mono_rate (S : YMHSetting n 𝔤 V)
    (B : SchauderCylinderField (OneFormVal 𝔤)) {T C₀ C c c' s t : ℝ} (hc : c' ≤ c)
    (hs : 0 < s) (hst : s < t) (k m : ℕ) (y x : Torus2) :
    mixedLagGaussianBound S B T C₀ C c s t k m y x ≤
      mixedLagGaussianBound S B T C₀ C c' s t k m y x := by
  have h := (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (sq_nonneg (dist x y))) (sub_nonneg.mpr hst.le))))
  unfold mixedLagGaussianBound
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left h (mul_nonneg
    (Real.rpow_nonneg (le_min hs.le (sub_nonneg.mpr hst.le)) _)
    (Real.rpow_nonneg (sub_nonneg.mpr hst.le) _))

private theorem bareRow_gaussian_rescale (S : YMHSetting n 𝔤 V) (k m d : ℕ) (hd : d ≤ 1)
    {C₀ C c : ℝ} (h₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) :
    ∃ D : ℝ, 0 < D ∧ ∀ {T s t N : ℝ} {B : SchauderCylinderField (OneFormVal 𝔤)},
      0 < N → 0 < s → s < t → t ≤ T →
      (64 : ℝ)⁻¹ * (N ^ 2)⁻¹ ≤ t - s → t - s ≤ 64 * (N ^ 2)⁻¹ →
      ∀ y x : Torus2, mixedLagGaussianBound S B T C₀ C c s t k (m + 2 * d) y x ≤
        mixedRowLoss S B T C₀ D k m d * mixedRowScale (c / 64) N s k m d y x := by
  let α : ℝ := -((k : ℝ) + 2) / 2
  let β : ℝ := -((m + 2 * d : ℕ) : ℝ) / 2
  let R : ℝ := ((64 : ℝ)⁻¹) ^ β * ((64 : ℝ)⁻¹) ^ α
  have hR : 0 < R := by dsimp only [R]; positivity
  refine ⟨C * R, by positivity, ?_⟩
  intro T s t N B hN hs hst ht hlo hhi y x
  let u : ℝ := (N ^ 2)⁻¹
  let τ : ℝ := t - s
  let P := 1 + curvNorm S B (fun r => curvature S (B r)) 0 T (max k (m + 2 * d))
  let G a b := gronwallFactor C₀ (fun r => curvature S (B r)) a b
  let e := Real.exp (-(c * dist x y ^ 2 / τ))
  let e' := Real.exp (-(c / 64 * N ^ 2 * dist x y ^ 2))
  have hu : 0 < u := by dsimp only [u]; positivity
  have hτ : 0 < τ := sub_pos.mpr hst
  have hmin : (64 : ℝ)⁻¹ * min s u ≤ min s τ := by
    apply le_min
    · exact (mul_le_of_le_one_left (le_min hs.le hu.le) (by norm_num)).trans (min_le_left _ _)
    · exact (mul_le_mul_of_nonneg_left (min_le_right s u) (by norm_num)).trans hlo
  have hβ : β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
  have hα : α ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
  have hsrc := Real.rpow_le_rpow_of_nonpos (by positivity) hmin hβ
  rw [Real.mul_rpow (by norm_num) (le_min hs.le hu.le)] at hsrc
  have hterm := Real.rpow_le_rpow_of_nonpos (by positivity) hlo hα
  rw [Real.mul_rpow (by norm_num) hu.le] at hterm
  have hpow : u ^ α = N ^ (k + 2) := by
    dsimp only [u, α]
    rw [show N ^ (2 : ℕ) = N ^ (2 : ℝ) by norm_cast, ← Real.rpow_neg_one (N ^ (2 : ℝ)),
      ← Real.rpow_mul hN.le 2 (-1), ← Real.rpow_mul hN.le, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [hpow] at hterm
  have he : e ≤ e' := by
    apply Real.exp_le_exp.mpr (neg_le_neg ?_)
    apply (le_div_iff₀ hτ).mpr
    calc
      c / 64 * N ^ 2 * dist x y ^ 2 * τ ≤
          c / 64 * N ^ 2 * dist x y ^ 2 * (64 * u) :=
        mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = c * dist x y ^ 2 := by dsimp only [u]; field_simp
  have hscale : (min s τ) ^ β * τ ^ α * e ≤ R * ((min s u) ^ β * N ^ (k + 2) * e') := by
    calc
      _ ≤ (((64 : ℝ)⁻¹) ^ β * (min s u) ^ β) *
          (((64 : ℝ)⁻¹) ^ α * N ^ (k + 2)) * e' := by gcongr
      _ = _ := by dsimp only [R]; ring
  have hbeta : β = (if d = 0 then -(m : ℝ) else -((m : ℝ) + 2)) / 2 := by
    have h : d = 0 ∨ d = 1 := by omega
    rcases h with rfl | rfl <;> simp [β]
  have hG : G s t ≤ G 0 T := gronwallFactor_mono_interval h₀ _ hs.le ht
  have hP : P ^ (k + m + 2 * d) ≤ P ^ (k + m + 2 * d + 2) :=
    pow_le_pow_right₀ le_self_add (by omega)
  simp only [mixedLagGaussianBound, mixedRowLoss, mixedRowScale]
  rw [show k + (m + 2 * d) = k + m + 2 * d by omega, ← hbeta]
  change ENNReal.ofReal C * G s t * P ^ (k + m + 2 * d) *
      ENNReal.ofReal ((min s τ) ^ β * τ ^ α * e) ≤
    ENNReal.ofReal (C * R) * G 0 T * P ^ (k + m + 2 * d + 2) *
      ENNReal.ofReal ((min s u) ^ β * N ^ (k + 2) * e')
  calc
    _ ≤ ENNReal.ofReal C * G 0 T * P ^ (k + m + 2 * d + 2) *
        ENNReal.ofReal (R * ((min s u) ^ β * N ^ (k + 2) * e')) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hG) hP) (ENNReal.ofReal_le_ofReal hscale)
    _ = _ := by rw [ENNReal.ofReal_mul hR.le, ENNReal.ofReal_mul hC.le]; ac_rfl

private theorem bareRow_invSqrt_pow {s : ℝ} (hs : 0 < s) (j : ℕ) :
    (Real.sqrt s)⁻¹ ^ j = s ^ (-(j : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs.le, ← Real.rpow_mul_natCast hs.le]
  congr 1
  ring

private theorem bareRow_ofReal_listSum {A : Type*} (l : List A) (f : A → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    ENNReal.ofReal (l.map f).sum = (l.map fun a => ENNReal.ofReal (f a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl : 0 ≤ (l.map f).sum := List.sum_nonneg fun _ h => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
      exact hf u
    simp only [List.map_cons, List.sum_cons, ENNReal.ofReal_add (hf a) hl, ih]

private theorem bareRow_curvature_words (S : YMHSetting n 𝔤 V) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T s δ : ℝ} {B : SchauderCylinderField (OneFormVal 𝔤)},
      0 < T → T ≤ 1 / 128 → IsYMFlowOn S (Ioc 0 T) B → s ≤ T → 0 < δ → δ ≤ s →
      ∀ y : Torus2, ENNReal.ofReal (((covariantDerivativeWords j).map fun w =>
        ‖covariantDerivativeWord S.bracket (B s) (fun z => curvature S (B s) z 0 1) w y‖).sum) ≤
        ENNReal.ofReal C * (1 + curvNorm S B (fun r => curvature S (B r)) 0 T j) ^ (j + 2) *
          ENNReal.ofReal ((Real.sqrt δ)⁻¹ ^ (j + 2)) := by
  cases j with
  | zero =>
    refine ⟨2, by norm_num, ?_⟩
    intro T s δ B _ _ hB hsT hδ hδs y
    let G r := curvature S (B r)
    let M := curvNorm S B G 0 T 0
    have hs := hδ.trans_le hδs
    have hbound := (ofReal_mul_norm_curvature_le_two_mul_curvNorm_of_isYMFlowOn
      S hB ⟨hs, hsT⟩ y).trans (mul_le_mul_right
        (curvNorm_mono_interval S B G (by positivity : 0 ≤ s / 2) hsT 0) 2)
    have hM : M ≤ (1 + M) ^ 2 := calc
      _ ≤ (1 + M) ^ (1 : ℕ) := by rw [pow_one]; exact le_add_of_nonneg_left zero_le
      _ ≤ _ := pow_le_pow_right₀ le_self_add (by decide)
    simp only [covariantDerivativeWords, covariantDerivativeWord, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, zero_add, inv_pow, Real.sq_sqrt hδ.le,
      ENNReal.ofReal_ofNat]
    change ENNReal.ofReal ‖G s y 0 1‖ ≤ 2 * (1 + M) ^ 2 * ENNReal.ofReal δ⁻¹
    calc
      _ = ENNReal.ofReal (s * ‖G s y 0 1‖) * ENNReal.ofReal s⁻¹ := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hs.le (norm_nonneg _))]
        congr 1
        field_simp
      _ ≤ _ := mul_le_mul' (hbound.trans (mul_le_mul_right hM 2))
        (ENNReal.ofReal_le_ofReal (inv_anti₀ hδ hδs))
  | succ j =>
    obtain ⟨C, hC⟩ := curvature_pointwise_in_time_bound_succ S j
    refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
    intro T s δ B hT hsmall hB hsT hδ hδs y
    let G r := curvature S (B r)
    let M := curvNorm S B G 0 T (j + 1)
    have hs := hδ.trans_le hδs
    have hdeg : 0 ≤ (1 : ℝ) + ((j + 1 : ℕ) : ℝ) / 2 := by positivity
    have hscale := Real.rpow_le_rpow_of_nonpos hδ hδs (neg_nonpos.mpr hdeg)
    have hpow : -((↑(j + 1 + 2) : ℝ)) / 2 = -(1 + ((j + 1 : ℕ) : ℝ) / 2) := by
      push_cast
      ring
    have hM₀ : curvNorm S B G 0 T 0 ≤ 1 + M :=
      (curvNorm_mono_k S B G 0 T (Nat.zero_le (j + 1))).trans (le_add_of_nonneg_left zero_le)
    have hMj : 1 + curvNorm S B G 0 T (j + 1 - 1) ≤ 1 + M :=
      add_le_add_right (curvNorm_mono_k S B G 0 T (Nat.sub_le _ _)) 1
    rw [bareRow_ofReal_listSum _ _ (fun _ => norm_nonneg _), bareRow_invSqrt_pow hδ, hpow]
    calc
      _ ≤ ((covariantDerivativeWords (j + 1)).map fun w =>
          ⨆ z : Torus2, ENNReal.ofReal (twoFormNorm (twoFormDerivativeWord S B G w s z))).sum := by
        apply List.sum_le_sum
        intro w _
        rw [← twoFormNorm_twoFormDerivativeWord_curvature S B w s y]
        exact le_iSup (fun z : Torus2 =>
          ENNReal.ofReal (twoFormNorm (twoFormDerivativeWord S B G w s z))) y
      _ ≤ _ := (hC hT hsmall hB ⟨hs, hsT⟩).trans (by
        have hL : ENNReal.ofReal C * curvNorm S B G 0 T 0 *
            (1 + curvNorm S B G 0 T (j + 1 - 1)) ^ (j + 1) ≤
              ENNReal.ofReal (max 1 C) * (1 + M) ^ (j + 1 + 2) := by
          calc
            _ ≤ ENNReal.ofReal (max 1 C) * (1 + M) * (1 + M) ^ (j + 1) :=
              mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) hM₀)
                (pow_le_pow_left' hMj _)
            _ = ENNReal.ofReal (max 1 C) * (1 + M) ^ (1 + (j + 1)) := by
              rw [pow_add (1 + M) 1 (j + 1), pow_one, mul_assoc]
            _ ≤ _ := mul_le_mul_right (pow_le_pow_right₀ le_self_add (by omega)) _
        exact mul_le_mul' hL (ENNReal.ofReal_le_ofReal hscale))

private abbrev BareKernelValid (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℝ → SchauderCylinderField (OneFormVal 𝔤) → OperatorKernel E → Prop

private abbrev BareTerminalGaussians (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (valid : BareKernelValid (𝔤 := 𝔤) E) (C₀ c : ℝ) :=
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {B : SchauderCylinderField (OneFormVal 𝔤)} {T s t : ℝ}
    {K : OperatorKernel E}, IsYMFlowOn S (Ioc 0 T) B → valid T B K →
    0 < s → s < t → t ≤ T → t - s ≤ 1 →
    ∀ (w : List (Option (Fin 2))), parabolicOrder w = k → ∀ y x : Torus2,
      ‖mixedKernelRow act B K T w [] 0 s y t x‖ₑ ≤ mixedLagGaussianBound S B T C₀ C c s t k 0 y x

private abbrev BareSpatialGaussians (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (valid : BareKernelValid (𝔤 := 𝔤) E) (C₀ c : ℝ) :=
  ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {B : SchauderCylinderField (OneFormVal 𝔤)} {T s t : ℝ}
    {K : OperatorKernel E}, IsYMFlowOn S (Ioc 0 T) B → valid T B K →
    0 < s → s < t → t ≤ T → t - s ≤ 1 →
    ∀ (v : List (Fin 2)), v.length = m → ∀ y x : Torus2,
      ‖mixedKernelRow act B K T [] v 0 s y t x‖ₑ ≤ mixedLagGaussianBound S B T C₀ C c s t 0 m y x

private abbrev BareSourceTime (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (valid : BareKernelValid (𝔤 := 𝔤) E) :=
  ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {B : SchauderCylinderField (OneFormVal 𝔤)} {T s t : ℝ}
    {K : OperatorKernel E}, IsYMFlowOn S (Ioc 0 T) B → valid T B K →
    0 < s → s < t → t ≤ T → ∀ (v : List (Fin 2)), v.length = m → ∀ y x : Torus2,
      let F := fun j => ((covariantDerivativeWords j).map fun w =>
        ‖covariantDerivativeWord S.bracket (B s) (fun y => curvature S (B s) y 0 1) w y‖).sum
      let W := fun j => ((covariantDerivativeWords j).map fun w =>
        ‖mixedKernelRow act B K T [] w 0 s y t x‖).sum
      ‖mixedKernelRow act B K T [] v 1 s y t x‖ ≤ C *
        (W (m + 2) + ∑ j ∈ Finset.range (m + 1), F j * W (m - j))

private theorem bareRow_source_gaussian (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (valid : BareKernelValid (𝔤 := 𝔤) E) {C₀ c : ℝ}
    (hspatial : BareSpatialGaussians S act valid C₀ c) (htime : BareSourceTime S act valid)
    (m d : ℕ) (hd : d ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : SchauderCylinderField (OneFormVal 𝔤)} {T s t : ℝ}
      {K : OperatorKernel E}, 0 < T → T ≤ 1 / 128 → IsYMFlowOn S (Ioc 0 T) B → valid T B K →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (v : List (Fin 2)), v.length = m →
      ∀ y x : Torus2, ‖mixedKernelRow act B K T [] v d s y t x‖ₑ ≤
        mixedLagGaussianBound S B T C₀ C c s t 0 (m + 2 * d) y x := by
  by_cases hz : d = 0
  · subst d
    obtain ⟨C, hC, h⟩ := hspatial m
    exact ⟨C, hC, fun _ _ hB hK hs hst ht hl v hv y x => by
      simpa only [mul_zero, add_zero] using h hB hK hs hst ht hl v hv y x⟩
  have hd' : d = 1 := by omega
  subst d
  simp only [mul_one]
  choose C hC hW using hspatial
  choose Q hQ hF using bareRow_curvature_words S
  obtain ⟨D, hD, htime⟩ := htime m
  let A j := C j * ((covariantDerivativeWords j).length : ℝ)
  let L := A (m + 2) + 1 + ∑ j ∈ Finset.range (m + 1), Q j * A (m - j)
  have hA j : 0 ≤ A j := mul_nonneg (hC j).le (Nat.cast_nonneg _)
  have hL : 0 < L := add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (hA _) zero_lt_one)
    (Finset.sum_nonneg fun j _ => mul_nonneg (hQ j).le (hA _))
  refine ⟨D * L, mul_pos hD hL, ?_⟩
  intro B T s t K hT hsmall hB hK hs hst ht hl v hv y x
  let τ := t - s
  let δ := min s τ
  let R := (Real.sqrt δ)⁻¹
  let e := τ⁻¹ * Real.exp (-(c * dist x y ^ 2 / τ))
  let M j := 1 + curvNorm S B (fun r => curvature S (B r)) 0 T j
  let P := M (m + 2)
  let G := gronwallFactor C₀ (fun r => curvature S (B r)) s t
  let F j := ((covariantDerivativeWords j).map fun w =>
    ‖covariantDerivativeWord S.bracket (B s) (fun z => curvature S (B s) z 0 1) w y‖).sum
  let W j := ((covariantDerivativeWords j).map fun w =>
    ‖mixedKernelRow act B K T [] w 0 s y t x‖).sum
  have hδ : 0 < δ := lt_min hs (sub_pos.mpr hst)
  have hτ : 0 < τ := sub_pos.mpr hst
  have hR : 0 < R := by dsimp only [R]; positivity
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hM (j : ℕ) (hj : j ≤ m + 2) : M j ≤ P :=
    add_le_add_right (curvNorm_mono_k S B _ 0 T hj) 1
  have hW' j (hj : j ≤ m + 2) : ENNReal.ofReal (W j) ≤
      ENNReal.ofReal (A j) * G * P ^ j * ENNReal.ofReal (R ^ j * e) := by
    rw [bareRow_ofReal_listSum _ _ (fun _ => norm_nonneg _)]
    let b := ENNReal.ofReal (C j) * G * P ^ j * ENNReal.ofReal (R ^ j * e)
    calc
      _ ≤ ((covariantDerivativeWords j).map fun _ => b).sum := by
        apply List.sum_le_sum
        intro w hw
        rw [ofReal_norm]
        refine (hW j hB hK hs hst ht hl w (mem_covariantDerivativeWords_iff.mp hw) y x).trans ?_
        simp only [mixedLagGaussianBound, zero_max, zero_add, Nat.cast_zero, zero_add,
          show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
        rw [show (min s (t - s)) ^ (-(j : ℝ) / 2) = R ^ j
          from (bareRow_invSqrt_pow hδ j).symm, mul_assoc (R ^ j)]
        exact mul_le_mul' (mul_le_mul_right (pow_le_pow_left' (hM j hj) _) _) le_rfl
      _ = _ := by
        simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, A, b,
          ENNReal.ofReal_mul (hC j).le, ENNReal.ofReal_natCast]
        ac_rfl
  have hF' j (hj : j ≤ m + 2) : ENNReal.ofReal (F j) ≤
      ENNReal.ofReal (Q j) * P ^ (j + 2) * ENNReal.ofReal (R ^ (j + 2)) :=
    (hF j hT hsmall hB (hst.le.trans ht) hδ (min_le_left _ _) y).trans
      (mul_le_mul' (mul_le_mul_right (pow_le_pow_left' (hM j hj) _) _) le_rfl)
  let U := G * P ^ (m + 2) * ENNReal.ofReal (R ^ (m + 2) * e)
  have hprod j (hj : j ∈ Finset.range (m + 1)) :
      ENNReal.ofReal (F j * W (m - j)) ≤ ENNReal.ofReal (Q j * A (m - j)) * U := by
    have hjm : j ≤ m := by simpa using Finset.mem_range.mp hj
    have hdeg : j + 2 + (m - j) = m + 2 := by omega
    rw [ENNReal.ofReal_mul (List.sum_nonneg (by simp) : 0 ≤ F j)]
    refine (mul_le_mul' (hF' j (by omega)) (hW' (m - j) (by omega))).trans_eq ?_
    dsimp only [U]
    rw [ENNReal.ofReal_mul (hQ j).le, ← hdeg, pow_add P (j + 2) (m - j),
      pow_add R (j + 2) (m - j), ENNReal.ofReal_mul (pow_nonneg hR.le (m - j)),
      ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hR.le (j + 2)) (pow_nonneg hR.le (m - j))),
      ENNReal.ofReal_mul (pow_nonneg hR.le (j + 2))]
    ac_rfl
  have hFn j : 0 ≤ F j := List.sum_nonneg (by simp)
  have hWn j : 0 ≤ W j := List.sum_nonneg (by simp)
  have hsum : ENNReal.ofReal (∑ j ∈ Finset.range (m + 1), F j * W (m - j)) ≤
      ENNReal.ofReal (∑ j ∈ Finset.range (m + 1), Q j * A (m - j)) * U := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hFn j) (hWn _)),
      ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hQ j).le (hA _)), Finset.sum_mul]
    exact Finset.sum_le_sum hprod
  have hWtop : ENNReal.ofReal (W (m + 2)) ≤ ENNReal.ofReal (A (m + 2) + 1) * U := by
    have h : ENNReal.ofReal (W (m + 2)) ≤ ENNReal.ofReal (A (m + 2)) * U := by
      simpa only [U, mul_assoc] using hW' (m + 2) le_rfl
    exact h.trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)) U)
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (htime hB hK hs hst ht v hv y x)).trans ?_
  change ENNReal.ofReal (D * (W (m + 2) + ∑ j ∈ Finset.range (m + 1), F j * W (m - j))) ≤ _
  rw [ENNReal.ofReal_mul hD.le, ENNReal.ofReal_add (hWn _) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (hFn j) (hWn _))]
  refine (mul_le_mul_right (add_le_add hWtop hsum) _).trans_eq ?_
  simp only [mixedLagGaussianBound, zero_max, zero_add, Nat.cast_zero, zero_add,
    show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, mul_assoc]
  rw [show (min s (t - s)) ^ (-((↑(m + 2) : ℝ)) / 2) = R ^ (m + 2)
    from (bareRow_invSqrt_pow hδ (m + 2)).symm, ← add_mul,
      ← ENNReal.ofReal_add (add_nonneg (hA _) zero_le_one)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hQ j).le (hA _)), ENNReal.ofReal_mul hD.le]
  dsimp only [L, U, G, P, M, e, τ]
  ac_rfl

private abbrev BareKernelComposition {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : OperatorKernel F) (T : ℝ) :=
  ∀ {a b r : ℝ}, 0 < a → a < b → b < r → r ≤ T →
    ∀ x y : Torus2, K a y r x = ∫ z, (K b z r x).comp (K a y b z)

private theorem bareRow_component (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (valid : BareKernelValid (𝔤 := 𝔤) E) {C₀ c₁ c₂ c : ℝ}
    (h₀ : 0 ≤ C₀) (hc : 0 < c) (hc₁ : c ≤ c₁) (hc₂ : c ≤ c₂)
    (hterminal : BareTerminalGaussians S act valid C₀ c₁)
    (hspatial : BareSpatialGaussians S act valid C₀ c₂) (htime : BareSourceTime S act valid)
    (hkernel : ∀ {T B K}, IsYMFlowOn S (Ioc 0 T) B → valid T B K →
      IsPositiveGapSmooth K T ∧ BareKernelComposition K T) :
    MixedBareRows S act valid C₀ (c / 2 / 64) := by
  intro k m d hd
  obtain ⟨C₁, hC₁, hterminal⟩ := hterminal k
  obtain ⟨C₂, hC₂, hsource⟩ := bareRow_source_gaussian S act valid hspatial htime m d hd
  obtain ⟨D, hD, hmix⟩ := mixedKernelRow_le_of_oneSided_gaussians S act h₀ hC₁ hC₂ hc k m d hd
  obtain ⟨R, hR, hscale⟩ := bareRow_gaussian_rescale S k m d hd h₀ hD (half_pos hc)
  refine ⟨R, hR, ?_⟩
  intro T s t N B K hT hsmall hB hK hN hs hst ht hlo hhi w v hw hv y x
  have hlag : t - s ≤ 1 := by linarith
  have ⟨hKS, hcomp⟩ := hkernel hB hK
  refine (hmix hB hKS hcomp ?_ ?_ hs hst ht hlag w v hw hv y x).trans
    (hscale (B := B) hN hs hst ht hlo hhi y x)
  · intro a b ha hab hb hl u hu z ξ
    exact (hterminal hB hK ha hab hb hl u hu z ξ).trans
      (bareRow_gaussian_mono_rate S B hc₁ ha hab k 0 z ξ)
  · intro a b ha hab hb hl u hu z ξ
    exact (hsource hT hsmall hB hK ha hab hb hl u hu z ξ).trans
      (bareRow_gaussian_mono_rate S B hc₂ ha hab 0 (m + 2 * d) z ξ)

private theorem bareRow_scalar_composition (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} {B : SchauderCylinderField (OneFormVal 𝔤)} {K : OperatorKernel E}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hK : IsCovHeatKernel act T B K) :
    BareKernelComposition K T := by
  intro a b r ha hab hbr hr x y
  exact isCovHeatKernel_comp act hskew hK ha hab hbr hr
    (hB.1.mono fun _ hu => ⟨⟨(ha.trans hab).trans_le hu.1.1, hu.1.2⟩, hu.2⟩) y x

-- Supply the operator normed groups directly, as above, to keep elaboration within the default
-- limits. Both are the global instance `ContinuousLinearMap.toNormedAddCommGroup`.
private noncomputable local instance bareRow_oneFormOperatorNormedAddCommGroup :
    NormedAddCommGroup (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup

private noncomputable local instance bareRow_noiseOperatorNormedAddCommGroup :
    NormedAddCommGroup (NoiseSpace 𝔤 V →L[ℝ] NoiseSpace 𝔤 V) :=
  ContinuousLinearMap.toNormedAddCommGroup

private noncomputable abbrev bareRow_blockMap :
    ((OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) × (V →L[ℝ] V)) →L[ℝ]
      NoiseSpace 𝔤 V →L[ℝ] NoiseSpace 𝔤 V :=
  let A := OneFormVal 𝔤
  let Y := NoiseSpace 𝔤 V
  let P := WithLp.prodContinuousLinearEquiv 2 ℝ A V
  ((ContinuousLinearMap.compL ℝ Y (A × V) Y) P.symm.toContinuousLinearMap).comp
    (((ContinuousLinearMap.compL ℝ Y (A × V) (A × V)).flip P.toContinuousLinearMap).comp
      (ContinuousLinearMap.prodMapL ℝ A A V V))

private noncomputable abbrev bareRow_lift {F : Type*} (f : ℝ → Torus2 → F) (p : ℝ × (Fin 2 → ℝ)) :=
  f p.1 (torusProj p.2)

omit [FiniteDimensional ℝ 𝔤] in
private theorem bareRow_letter_formula {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (act : 𝔤 →ₗ[ℝ] F →ₗ[ℝ] F) {T : ℝ} {I : Set ℝ}
    {B : SchauderCylinderField (OneFormVal 𝔤)} {f : ℝ → Torus2 → F}
    (hsub : I ⊆ Ioc 0 T) (hnear : ∀ t ∈ I, I ∈ 𝓝[Ioc 0 T] t)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (bareRow_lift f) (I ×ˢ univ))
    (a : Option (Fin 2)) {t : ℝ} (ht : t ∈ I) (ξ : Fin 2 → ℝ) :
    spaceTimeDerivativeWord act B T f [a] t (torusProj ξ) =
      fderivWithin ℝ (bareRow_lift f) (I ×ˢ univ) (t, ξ)
        (a.elim (1, 0) fun i => (0, Pi.single i 1)) +
      (a.elim 0 fun i => act (B t (torusProj ξ) i) (f t (torusProj ξ))) := by
  have hd := (hf.differentiableOn (by simp) (t, ξ) ⟨ht, mem_univ ξ⟩).hasFDerivWithinAt
  cases a with
  | none =>
    have hline : HasDerivAt (fun u : ℝ => (u, ξ)) (1, 0) t :=
      HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t ξ)
    have h := hd.comp_hasDerivWithinAt t hline.hasDerivWithinAt
      (fun _ hu => show (_, ξ) ∈ I ×ˢ univ from ⟨hu, mem_univ ξ⟩)
    simpa only [spaceTimeDerivativeWord, Option.elim_none, add_zero,
      Function.comp_def, bareRow_lift] using
      (h.mono_of_mem_nhdsWithin (hnear t ht)).derivWithin (uniqueDiffOn_Ioc 0 T t (hsub ht))
  | some i =>
    have h := hd.comp_hasFDerivAt ξ (hasFDerivAt_prodMk_right (𝕜 := ℝ) t ξ)
      (Eventually.of_forall (fun z => show (t, z) ∈ I ×ˢ univ from ⟨ht, mem_univ z⟩))
    change HasFDerivAt (f t ∘ torusProj) _ ξ at h
    simp only [spaceTimeDerivativeWord, Option.elim_some, covD]
    rw [torusPartial_torusProj h.differentiableAt, h.fderiv]
    rfl

private theorem bareRow_word_smooth {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (act : 𝔤 →ₗ[ℝ] F →ₗ[ℝ] F) {T : ℝ} {I : Set ℝ}
    {B : SchauderCylinderField (OneFormVal 𝔤)} {f : ℝ → Torus2 → F}
    (hI : UniqueDiffOn ℝ I) (hsub : I ⊆ Ioc 0 T) (hnear : ∀ t ∈ I, I ∈ 𝓝[Ioc 0 T] t)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (bareRow_lift B) (I ×ˢ univ))
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (bareRow_lift f) (I ×ˢ univ))
    (w : List (Option (Fin 2))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (bareRow_lift (spaceTimeDerivativeWord act B T f w)) (I ×ˢ univ) := by
  induction w with
  | nil => exact hf
  | cons a w ih =>
    let u := spaceTimeDerivativeWord act B T f w
    let v : ℝ × (Fin 2 → ℝ) := a.elim (1, 0) fun i => (0, Pi.single i 1)
    have hD := (ContinuousLinearMap.apply ℝ F v).contDiff.comp_contDiffOn
      (ih.fderivWithin (m := (⊤ : ℕ∞)) (hI.prod uniqueDiffOn_univ) (by simp))
    have hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
        a.elim 0 fun i => act (B p.1 (torusProj p.2) i) (u p.1 (torusProj p.2))) (I ×ˢ univ) := by
      cases a with
      | none => exact contDiffOn_const
      | some i => exact ((act.toContinuousBilinearMap.contDiff.comp_contDiffOn
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn hB))).clm_apply ih
    apply (hD.add hA).congr
    rintro ⟨t, ξ⟩ ht
    cases a with
    | none => exact bareRow_letter_formula act (B := B) hsub hnear ih none ht.1 ξ
    | some i => exact bareRow_letter_formula act (B := B) hsub hnear ih (some i) ht.1 ξ

private theorem bareRow_fderiv_block {A F₁ F₂ F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : (F₁ × F₂) →L[ℝ] F) {f₁ : A → F₁} {f₂ : A → F₂} {f : A → F} {J : Set A} {q : A}
    (heq : EqOn f (fun p => D (f₁ p, f₂ p)) J) (hq : q ∈ J) (hJ : UniqueDiffWithinAt ℝ J q)
    (h₁ : DifferentiableWithinAt ℝ f₁ J q) (h₂ : DifferentiableWithinAt ℝ f₂ J q) (v : A) :
    fderivWithin ℝ f J q v = D (fderivWithin ℝ f₁ J q v, fderivWithin ℝ f₂ J q v) := by
  have hD := D.hasFDerivAt.comp_hasFDerivWithinAt q
    (h₁.hasFDerivWithinAt.prodMk h₂.hasFDerivWithinAt)
  rw [(hD.congr heq (heq hq)).fderivWithin hJ]
  rfl

private theorem bareRow_word_block (act : 𝔤 →ₗ[ℝ] (NoiseSpace 𝔤 V →L[ℝ] NoiseSpace 𝔤 V) →ₗ[ℝ]
      (NoiseSpace 𝔤 V →L[ℝ] NoiseSpace 𝔤 V))
    (act₁ : 𝔤 →ₗ[ℝ] (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) →ₗ[ℝ] (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤))
    (act₂ : 𝔤 →ₗ[ℝ] (V →L[ℝ] V) →ₗ[ℝ] (V →L[ℝ] V))
    (hact : ∀ X A C, act X (yEndSum A C) = yEndSum (act₁ X A) (act₂ X C))
    {T : ℝ} {I : Set ℝ} {B : SchauderCylinderField (OneFormVal 𝔤)}
    {f : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} {g : ℝ → Torus2 → V →L[ℝ] V}
    (hI : UniqueDiffOn ℝ I) (hsub : I ⊆ Ioc 0 T) (hnear : ∀ t ∈ I, I ∈ 𝓝[Ioc 0 T] t)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (bareRow_lift B) (I ×ˢ univ))
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (bareRow_lift f) (I ×ˢ univ))
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (bareRow_lift g) (I ×ˢ univ)) (w : List (Option (Fin 2))) :
    ∀ t ∈ I, ∀ ξ : Torus2,
      spaceTimeDerivativeWord act B T (fun t z => yEndSum (f t z) (g t z)) w t ξ =
        yEndSum (spaceTimeDerivativeWord act₁ B T f w t ξ)
          (spaceTimeDerivativeWord act₂ B T g w t ξ) := by
  induction w with
  | nil => exact fun _ _ _ => rfl
  | cons a w ih =>
    let D := bareRow_blockMap (𝔤 := 𝔤) (V := V)
    let f₁ := spaceTimeDerivativeWord act₁ B T f w
    let g₁ := spaceTimeDerivativeWord act₂ B T g w
    let u := spaceTimeDerivativeWord act B T (fun t z => yEndSum (f t z) (g t z)) w
    intro t ht z
    obtain ⟨ξ, rfl⟩ := torusProj_surjective z
    let q := (t, ξ)
    have hfw := bareRow_word_smooth act₁ hI hsub hnear hB hf w
    have hgw := bareRow_word_smooth act₂ hI hsub hnear hB hg w
    have heq : EqOn (bareRow_lift u) (fun p => D (bareRow_lift f₁ p, bareRow_lift g₁ p))
        (I ×ˢ univ) := fun p hp => ih p.1 hp.1 (torusProj p.2)
    have hD : ContDiff ℝ (⊤ : ℕ∞) D := ContinuousLinearMap.contDiff (𝕜 := ℝ)
      (E := (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) × (V →L[ℝ] V))
      (F := NoiseSpace 𝔤 V →L[ℝ] NoiseSpace 𝔤 V) D
    have hu : ContDiffOn ℝ (⊤ : ℕ∞) (bareRow_lift u) (I ×ˢ univ) :=
      (hD.comp_contDiffOn (hfw.prodMk hgw)).congr heq
    have hq : q ∈ I ×ˢ univ := ⟨ht, mem_univ _⟩
    have hdu := bareRow_fderiv_block
      (F₁ := OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (F₂ := V →L[ℝ] V)
      (F := NoiseSpace 𝔤 V →L[ℝ] NoiseSpace 𝔤 V) D heq hq
      ((hI.prod uniqueDiffOn_univ) _ hq) (hfw.differentiableOn (by simp) _ hq)
      (hgw.differentiableOn (by simp) _ hq)
    have hletter (l : Option (Fin 2)) :
        spaceTimeDerivativeWord act B T u [l] t (torusProj ξ) =
          D (spaceTimeDerivativeWord act₁ B T f₁ [l] t (torusProj ξ),
            spaceTimeDerivativeWord act₂ B T g₁ [l] t (torusProj ξ)) := by
      rw [bareRow_letter_formula act hsub hnear hu l ht ξ,
        bareRow_letter_formula act₁ hsub hnear hfw l ht ξ,
        bareRow_letter_formula act₂ hsub hnear hgw l ht ξ, hdu]
      cases l with
      | none => simp only [Option.elim_none, add_zero]; rfl
      | some i =>
        simp only [Option.elim_some]
        have h : act (B t (torusProj ξ) i) (u t (torusProj ξ)) = D
            (act₁ (B t (torusProj ξ) i) (f₁ t (torusProj ξ)),
              act₂ (B t (torusProj ξ) i) (g₁ t (torusProj ξ))) :=
          (congrArg (act (B t (torusProj ξ) i)) (ih t ht (torusProj ξ))).trans (hact _ _ _)
        rw [h]
        exact (D.map_add _ _).symm
    cases a with
    | none => exact hletter none
    | some i => exact hletter (some i)

private theorem bareRow_integral_block
    {f : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} {g : Torus2 → V →L[ℝ] V}
    (hf : Integrable f) (hg : Integrable g) :
    (∫ z, yEndSum (f z) (g z)) = yEndSum (∫ z, f z) (∫ z, g z) := by
  let D := bareRow_blockMap (𝔤 := 𝔤) (V := V)
  change (∫ z, D (f z, g z)) = D (∫ z, f z, ∫ z, g z)
  calc
    _ = D (∫ z, (f z, g z)) := ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ)
      (E := (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) × (V →L[ℝ] V))
      (Fₗ := NoiseSpace 𝔤 V →L[ℝ] NoiseSpace 𝔤 V) D (hf.prodMk hg)
    _ = _ := congrArg D (integral_pair hf hg)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem bareRow_block_comp
    (a b : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (p q : V →L[ℝ] V) :
    (yEndSum a p).comp (yEndSum b q) = yEndSum (a.comp b) (p.comp q) := by
  ext u
  rfl

private theorem bareRow_integrable_comp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {K : OperatorKernel F} {T l r u : ℝ} (hK : IsPositiveGapSmooth K T)
    (hl : 0 < l) (hlr : l < r) (hru : r < u) (hu : u ≤ T) (y x : Torus2) :
    Integrable (fun z : Torus2 => (K r z u x).comp (K l y r z)) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  have hf : Continuous (fun z : Fin 2 → ℝ => (r, z, u, ξ)) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have hg : Continuous (fun z : Fin 2 → ℝ => (l, η, r, z)) :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hleft : Continuous (fun z : Torus2 => K r z u (torusProj ξ)) :=
    continuous_of_continuous_comp_torusProj (hK.continuousOn.comp_continuous hf
      (fun _ => ⟨hl.trans hlr, hru, hu⟩))
  have hright : Continuous (fun z : Torus2 => K l (torusProj η) r z) :=
    continuous_of_continuous_comp_torusProj (hK.continuousOn.comp_continuous hg
      (fun _ => ⟨hl, hlr, hru.le.trans hu⟩))
  exact (hleft.clm_comp hright).integrable_of_hasCompactSupport (.of_compactSpace _)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem bareRow_smooth_block {T : ℝ}
    {a : OperatorKernel (OneFormVal 𝔤)} {b : OperatorKernel V}
    (ha : IsPositiveGapSmooth a T) (hb : IsPositiveGapSmooth b T) :
    IsPositiveGapSmooth (yKernel a b) T := by
  let D := bareRow_blockMap (𝔤 := 𝔤) (V := V)
  let I := {p : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) |
    0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T}
  let f (p : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)) :=
    a p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2)
  let g (p : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)) :=
    b p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2)
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f I := ha
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g I := hb
  have hD : ContDiff ℝ (⊤ : ℕ∞) D := ContinuousLinearMap.contDiff (𝕜 := ℝ)
    (E := (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) × (V →L[ℝ] V))
    (F := NoiseSpace 𝔤 V →L[ℝ] NoiseSpace 𝔤 V) D
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun p => D (f p, g p)) I
  exact hD.comp_contDiffOn (hf.prodMk hg)

private theorem bareRow_composition_block {T : ℝ}
    {a : OperatorKernel (OneFormVal 𝔤)} {b : OperatorKernel V}
    (ha : IsPositiveGapSmooth a T) (hb : IsPositiveGapSmooth b T)
    (hca : BareKernelComposition a T) (hcb : BareKernelComposition b T) :
    BareKernelComposition (yKernel a b) T := by
  intro l r u hl hlr hru hu x y
  let f (z : Torus2) := (a r z u x).comp (a l y r z)
  let g (z : Torus2) := (b r z u x).comp (b l y r z)
  have hia : Integrable f := bareRow_integrable_comp ha hl hlr hru hu y x
  have hib : Integrable g := bareRow_integrable_comp hb hl hlr hru hu y x
  have hea : a l y u x = ∫ z, f z := hca hl hlr hru hu x y
  have heb : b l y u x = ∫ z, g z := hcb hl hlr hru hu x y
  have hcomp (z : Torus2) : (yKernel a b r z u x).comp (yKernel a b l y r z) =
      yEndSum (f z) (g z) := bareRow_block_comp (a r z u x) (a l y r z) (b r z u x) (b l y r z)
  change yEndSum (a l y u x) (b l y u x) = ∫ z, (yKernel a b r z u x).comp (yKernel a b l y r z)
  rw [hea, heb, ← bareRow_integral_block hia hib]
  exact integral_congr_ae (Eventually.of_forall fun z => (hcomp z).symm)

private theorem bareRow_terminal_block (S : YMHSetting n 𝔤 V)
    {B : SchauderCylinderField (OneFormVal 𝔤)} {T r t : ℝ}
    {a : OperatorKernel (OneFormVal 𝔤)} {b : OperatorKernel V}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (ha : IsPositiveGapSmooth a T) (hb : IsPositiveGapSmooth b T)
    (hr : 0 < r) (hrt : r < t) (ht : t ≤ T) (w : List (Option (Fin 2))) (z x : Torus2) :
    mixedKernelRow (yAct S) B (yKernel a b) T w [] 0 r z t x =
      yEndSum (mixedKernelRow (oneFormAct S.bracket) B a T w [] 0 r z t x)
        (mixedKernelRow ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B b T w [] 0 r z t x) := by
  let A := oneFormAct S.bracket
  let C := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  obtain ⟨η, rfl⟩ := torusProj_surjective z
  have hmap : MapsTo (fun p : ℝ × (Fin 2 → ℝ) => (r, η, p.1, p.2))
      (Ioc r T ×ˢ univ) {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T} :=
    fun _ hp => ⟨hr, hp.1.1, hp.1.2⟩
  have hline : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => (r, η, p.1, p.2)) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have hsub : Ioc r T ⊆ Ioc 0 T := fun _ h => ⟨hr.trans h.1, h.2⟩
  have hnear u (hu : u ∈ Ioc r T) : Ioc r T ∈ 𝓝[Ioc 0 T] u :=
    mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hu.1)) (fun _ h => ⟨h.2, h.1.2⟩)
  exact bareRow_word_block (kernelTerminalAction (yAct S)) (kernelTerminalAction A)
    (kernelTerminalAction C) (fun X F G => by ext u; rfl)
    (uniqueDiffOn_Ioc r T) hsub hnear (hB.1.mono (prod_mono_left hsub))
    (ha.comp hline.contDiffOn hmap) (hb.comp hline.contDiffOn hmap) w t ⟨hrt, ht⟩ x

private theorem bareRow_source_block (S : YMHSetting n 𝔤 V)
    {B : SchauderCylinderField (OneFormVal 𝔤)} {T s r : ℝ}
    {a : OperatorKernel (OneFormVal 𝔤)} {b : OperatorKernel V}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (ha : IsPositiveGapSmooth a T) (hb : IsPositiveGapSmooth b T)
    (hs : 0 < s) (hsr : s < r) (hrT : r ≤ T) (v : List (Fin 2)) (d : ℕ) (y z : Torus2) :
    mixedKernelRow (yAct S) B (yKernel a b) T [] v d s y r z =
      yEndSum (mixedKernelRow (oneFormAct S.bracket) B a T [] v d s y r z)
        (mixedKernelRow ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B b T [] v d s y r z) := by
  let A := oneFormAct S.bracket
  let C := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  obtain ⟨η, rfl⟩ := torusProj_surjective z
  have hmap : MapsTo (fun p : ℝ × (Fin 2 → ℝ) => (p.1, p.2, r, η))
      (Ioo 0 r ×ˢ univ) {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T} :=
    fun _ hp => ⟨hp.1.1, hp.1.2, hrT⟩
  have hline : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => (p.1, p.2, r, η)) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hsub : Ioo 0 r ⊆ Ioc 0 T := fun _ h => ⟨h.1, h.2.le.trans hrT⟩
  have hnear u (hu : u ∈ Ioo 0 r) : Ioo 0 r ∈ 𝓝[Ioc 0 T] u :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hu)
  exact bareRow_word_block (kernelSourceAction (yAct S)) (kernelSourceAction A)
    (kernelSourceAction C) (fun X F G => by ext u; rfl)
    (uniqueDiffOn_Ioo 0 r) hsub hnear (hB.1.mono (prod_mono_left hsub))
    (ha.comp hline.contDiffOn hmap) (hb.comp hline.contDiffOn hmap)
    (List.replicate d none ++ v.map some) s ⟨hs, hsr⟩ y

private theorem bareRow_mixed_block (S : YMHSetting n 𝔤 V)
    {B : SchauderCylinderField (OneFormVal 𝔤)} {T s t : ℝ}
    {a : OperatorKernel (OneFormVal 𝔤)} {b : OperatorKernel V}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    (ha : IsPositiveGapSmooth a T) (hb : IsPositiveGapSmooth b T)
    (hca : BareKernelComposition a T) (hcb : BareKernelComposition b T)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (w : List (Option (Fin 2))) (v : List (Fin 2)) {d : ℕ} (hd : d ≤ 1) (y x : Torus2) :
    mixedKernelRow (yAct S) B (yKernel a b) T w v d s y t x =
      yEndSum (mixedKernelRow (oneFormAct S.bracket) B a T w v d s y t x)
        (mixedKernelRow ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B b T w v d s y t x) := by
  let A := oneFormAct S.bracket
  let C := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  have hY := bareRow_smooth_block ha hb
  have hcomp : BareKernelComposition (yKernel a b) T := bareRow_composition_block ha hb hca hcb
  let r := (s + t) / 2
  have hsr : s < r := by dsimp only [r]; linarith
  have hrt : r < t := by dsimp only [r]; linarith
  have hr := hs.trans hsr
  have hrT := hrt.le.trans ht
  obtain ⟨hia, hea⟩ := mixedKernelRow_eq_integral_midpoint A hB.1 ha hca hs hsr hrt ht w v hd y x
  obtain ⟨hib, heb⟩ := mixedKernelRow_eq_integral_midpoint C hB.1 hb hcb hs hsr hrt ht w v hd y x
  rw [(mixedKernelRow_eq_integral_midpoint (yAct S) hB.1 hY hcomp hs hsr hrt ht w v hd y x).2,
    hea, heb, ← bareRow_integral_block hia hib]
  simp only [fun z => bareRow_terminal_block S hB ha hb hr hrt ht w z x,
    fun z => bareRow_source_block S hB ha hb hs hsr hrT v d y z, bareRow_block_comp, A, C]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem bareRow_enorm_block_le
    (a : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (b : V →L[ℝ] V) :
    ‖yEndSum a b‖ₑ ≤ ‖a‖ₑ + ‖b‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _)
    (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  let M := ‖a‖ + ‖b‖
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro z
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg z))).mp
  have hValue : ‖yEndSum a b z‖ ^ 2 = ‖a z.fst‖ ^ 2 + ‖b z.snd‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  rw [hValue, mul_pow, WithLp.prod_norm_sq_eq_of_L2 z, mul_add, ← mul_pow, ← mul_pow]
  refine add_le_add ?_ ?_ <;> apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  · exact (a.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg b))
      (norm_nonneg _))
  · exact (b.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg a))
      (norm_nonneg _))

private theorem bareRow_join (S : YMHSetting n 𝔤 V)
    (valid₁ : BareKernelValid (𝔤 := 𝔤) (OneFormVal 𝔤)) (valid₂ : BareKernelValid (𝔤 := 𝔤) V)
    {C₀ c : ℝ}
    (h₁ : MixedBareRows S (oneFormAct S.bracket) valid₁ C₀ c)
    (h₂ : MixedBareRows S ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) valid₂ C₀ c)
    (hkernel₁ : ∀ {T B K}, IsYMFlowOn S (Ioc 0 T) B → valid₁ T B K →
      IsPositiveGapSmooth K T ∧ BareKernelComposition K T)
    (hkernel₂ : ∀ {T B K}, IsYMFlowOn S (Ioc 0 T) B → valid₂ T B K →
      IsPositiveGapSmooth K T ∧ BareKernelComposition K T) :
    MixedBareRows S (yAct S) (fun T B K => ∃ a b, valid₁ T B a ∧ valid₂ T B b ∧ K = yKernel a b)
      C₀ c := by
  intro k m d hd
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ k m d hd
  obtain ⟨C₂, hC₂, h₂⟩ := h₂ k m d hd
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  intro T s t N B K hT hsmall hB hK hN hs hst ht hlo hhi w v hw hv y x
  obtain ⟨a, b, ha, hb, rfl⟩ := hK
  obtain ⟨hsa, hca⟩ := hkernel₁ hB ha
  obtain ⟨hsb, hcb⟩ := hkernel₂ hB hb
  rw [bareRow_mixed_block S hB hsa hsb hca hcb hs hst ht w v hd y x]
  refine (bareRow_enorm_block_le _ _).trans ((add_le_add
    (h₁ hT hsmall hB ha hN hs hst ht hlo hhi w v hw hv y x)
    (h₂ hT hsmall hB hb hN hs hst ht hlo hhi w v hw hv y x)).trans_eq ?_)
  simp only [mixedRowLoss, ENNReal.ofReal_add hC₁.le hC₂.le, add_mul]

private theorem bareRow_assemble (S : YMHSetting n 𝔤 V)
    (valid : BareKernelValid (𝔤 := 𝔤) (OneFormVal 𝔤))
    (hterminal : ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ c : ℝ, 0 < c ∧
      BareTerminalGaussians S (oneFormAct S.bracket) valid C₀ c)
    (hsource : ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ c : ℝ, 0 < c ∧
      BareSpatialGaussians S (oneFormAct S.bracket) valid C₀ c)
    (htime : BareSourceTime S (oneFormAct S.bracket) valid)
    (hkernel : ∀ {T B K}, IsYMFlowOn S (Ioc 0 T) B → valid T B K →
      IsPositiveGapSmooth K T ∧ BareKernelComposition K T) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c : ℝ, 0 < c ∧ MixedBareRows S (yAct S) (fun T B K =>
      ∃ a b, valid T B a ∧
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B b ∧ K = yKernel a b)
      C₀ c := by
  let A := oneFormAct S.bracket
  let C := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  have hskew : ∀ X u v, inner ℝ (C X u) v = -inner ℝ u (C X v) := S.inner_rhoStar_left
  filter_upwards [hterminal, hsource,
    exists_isCovHeatKernel_terminalSpaceTimeWord_gaussian S C S.ρStar_act hskew,
    exists_isCovHeatKernel_sourceWord_gaussian S C S.ρStar_act hskew] with C₀ h₁ h₂ h₃ h₄
  obtain ⟨h₀, c₁, hc₁, h₁⟩ := h₁
  obtain ⟨-, c₂, hc₂, h₂⟩ := h₂
  obtain ⟨-, c₃, hc₃, h₃⟩ := h₃
  obtain ⟨-, c₄, hc₄, h₄⟩ := h₄
  let c := min (min c₁ c₂) (min c₃ c₄)
  have hc : 0 < c := lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄)
  have hkernel₂ {T B K} (hB : IsYMFlowOn S (Ioc 0 T) B) (hK : IsCovHeatKernel C T B K) :
      IsPositiveGapSmooth K T ∧ BareKernelComposition K T :=
    ⟨hK.1, bareRow_scalar_composition S C hskew hB hK⟩
  refine ⟨c / 2 / 64, by positivity,
    bareRow_join S valid (IsCovHeatKernel C) ?_ ?_ hkernel hkernel₂⟩
  · exact bareRow_component S A valid h₀ hc
      ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
      h₁ h₂ htime hkernel
  · exact bareRow_component S C (IsCovHeatKernel C) h₀ hc
      ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
      h₃ h₄ (norm_mixedKernelRow_sourceTime_le S C S.ρStar_act hskew) hkernel₂

/-- TeX L8402–8404 and L8440–8513. Use the scalar Laplacian for the first block as well,
while retaining the curvature terms contributed by commutation. -/
theorem curvatureFreeKernel_mixedBareRows (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c : ℝ, 0 < c ∧
      MixedBareRows S (yAct S) (fun T B K =>
        ∃ (p' : OperatorKernel (OneFormVal 𝔤)) (p : OperatorKernel V),
          IsCovHeatKernel (oneFormAct S.bracket) T B p' ∧
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p ∧ K = yKernel p' p)
        C₀ c := by
  let A := oneFormAct S.bracket
  have hLie := oneFormAct_bracket S S.bracket S.bracket_act
  have hskew := oneFormAct_skew S.bracket S.inner_bracket_left
  refine bareRow_assemble S (IsCovHeatKernel A)
    (exists_isCovHeatKernel_terminalSpaceTimeWord_gaussian S A hLie hskew)
    (exists_isCovHeatKernel_sourceWord_gaussian S A hLie hskew) ?_ ?_
  · intro m
    obtain ⟨C, hC, hbound⟩ := norm_mixedKernelRow_oneForm_sourceTime_le S m
    exact ⟨C, hC, hbound false⟩
  · intro T B K hB hK
    exact ⟨hK.1, bareRow_scalar_composition S A hskew hB hK⟩

/-- TeX L8462–8513. Glue the curved one-form and scalar components after midpoint
composition, source time differentiation, and rescaling the lag window. -/
theorem curvedKernel_mixedBareRows (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c : ℝ, 0 < c ∧
      MixedBareRows S (yAct S) (fun T B K =>
        ∃ (q : OperatorKernel (OneFormVal 𝔤)) (p : OperatorKernel V),
          IsCovHeatKernelCurv S S.bracket T B q ∧
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p ∧ K = yKernel q p)
        C₀ c := by
  refine bareRow_assemble S (IsCovHeatKernelCurv S S.bracket)
    (exists_isCovHeatKernelCurv_terminalSpaceTimeWord_gaussian S)
    (exists_isCovHeatKernelCurv_sourceWord_gaussian S) ?_ ?_
  · intro m
    obtain ⟨C, hC, hbound⟩ := norm_mixedKernelRow_oneForm_sourceTime_le S m
    exact ⟨C, hC, hbound true⟩
  · intro T B K hB hK
    exact ⟨hK.1, fun ha hab hbr hr x y =>
      isCovHeatKernelCurv_bracket_comp S hB hK ha hab hbr hr y x⟩

end MixedBareRowsAssembly

end YangMillsGlobal.Proofs
