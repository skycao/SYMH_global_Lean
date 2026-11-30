/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

import Mathlib.Tactic.FinCases
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.FlowCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import YangMillsGlobal.YMFlow.RoughBackgroundClassical
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module
public import Mathlib.Analysis.Normed.Module.Basic
public import YangMillsGlobal.Analysis.TorusC1
import YangMillsGlobal.Heat.PositiveTimeKernel
public import Mathlib.Topology.ContinuousMap.Compact
public import YangMillsGlobal.YMFlow.RoughBackgroundRegularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import YangMillsGlobal.YMFlow.RoughBackgroundPositiveRegularity
import YangMillsGlobal.YMFlow.AdmissibleTimeScale
import YangMillsGlobal.YMFlow.FlatHeat.TorusSmoothing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.Order.ProjIcc

/-! # The zero trace of the weighted rough second jet

Restarting the differentiated equation on the final half-window gives a
small drift contribution and a bound in terms of the same weighted first jet.
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff Topology Interval

namespace YangMillsGlobal

section CoefficientBounds

section CoefficientCalculus

variable {n : ℕ} {𝔤 V : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable local instance deturckDriftEndGroup :
    NormedAddCommGroup (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance deturckDriftEndSpace :
    NormedSpace ℝ (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

private noncomputable def deturckValueDriftLinear (S : YMHSetting n 𝔤 V) (k : Fin 2) :
    OneFormVal 𝔤 →L[ℝ] (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  LinearMap.toContinuousLinearMap
    { toFun := deturckValueDrift S k
      map_add' := by
        intro u v
        apply ContinuousLinearMap.ext
        intro w
        apply PiLp.ext
        intro i
        simp only [add_apply, PiLp.add_apply, deturckValueDrift_apply, map_add,
          LinearMap.add_apply, smul_add, Finset.sum_add_distrib]
        by_cases hi : i = k
        · simp only [hi, ite_true]
          abel
        · simp only [hi, ite_false, sub_zero]
      map_smul' := by
        intro c v
        apply ContinuousLinearMap.ext
        intro w
        apply PiLp.ext
        intro i
        simp only [smul_apply, PiLp.smul_apply, deturckValueDrift_apply, map_smul,
          LinearMap.smul_apply, smul_sub, ← Finset.smul_sum]
        rw [smul_comm (2 : ℝ) c]
        by_cases hi : i = k
        · simp only [hi, ite_true, RingHom.id_apply]
        · simp only [hi, ite_false, smul_zero, RingHom.id_apply] }

theorem fderiv_deturckValueDrift_apply
    (S : YMHSetting n 𝔤 V) (k : Fin 2) (v w : OneFormVal 𝔤) :
    fderiv ℝ (deturckValueDrift S k) v w = deturckValueDrift S k w := by
  change fderiv ℝ (deturckValueDriftLinear S k) v w = deturckValueDriftLinear S k w
  rw [(deturckValueDriftLinear S k).hasFDerivAt.fderiv]

theorem exists_norm_deturckValueDrift_le (S : YMHSetting n 𝔤 V) (k : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : OneFormVal 𝔤, ‖deturckValueDrift S k v‖ ≤ C * ‖v‖ :=
  ⟨‖deturckValueDriftLinear S k‖, (deturckValueDriftLinear S k).opNorm_nonneg,
    (deturckValueDriftLinear S k).le_opNorm⟩

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable local instance backgroundPotentialEndGroup :
    NormedAddCommGroup (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance backgroundPotentialEndSpace :
    NormedSpace ℝ (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

abbrev BackgroundPotentialInput (𝔤 : Type*)
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] :=
  (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) × OneFormVal 𝔤 × OneFormVal 𝔤

noncomputable local instance backgroundPotentialInputTopology :
    TopologicalSpace (BackgroundPotentialInput 𝔤) :=
  let m : MetricSpace (BackgroundPotentialInput 𝔤) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

noncomputable local instance backgroundPotentialScaledInputTopology :
    TopologicalSpace (ℝ × BackgroundPotentialInput 𝔤) :=
  let m : MetricSpace (ℝ × BackgroundPotentialInput 𝔤) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private theorem contDiff_two_backgroundPotentialValue (S : YMHSetting n 𝔤 V) :
    ContDiff ℝ 2 (backgroundPotentialValue S) := by
  let F := OneFormVal 𝔤
  let A := (F →L[ℝ] F) × F × F
  let P (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hu : ContDiff ℝ 2 (fun a : A => a.2.2) := contDiff_snd.comp contDiff_snd
  have hB : ContDiff ℝ 2 (fun a : A => a.2.1) := contDiff_fst.comp contDiff_snd
  have hU (j : Fin 2) : ContDiff ℝ 2 (fun a : A => a.2.2 j) := (P j).contDiff.comp hu
  have hB' (j : Fin 2) : ContDiff ℝ 2 (fun a : A => a.2.1 j) := (P j).contDiff.comp hB
  have hBr {f g : A → 𝔤} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
      ContDiff ℝ 2 (fun a => S.bracket (f a) (g a)) :=
    (S.bracket.toContinuousBilinearMap.contDiff.comp hf).clm_apply hg
  have hPoly (i : Fin 2) : ContDiff ℝ 2 (fun a : A => ∑ j,
    ((2 : ℝ) • S.bracket (a.2.2 j) (S.bracket (a.2.1 j) (a.2.2 i)) -
      S.bracket (a.2.2 j) (S.bracket (a.2.1 i) (a.2.2 j)) +
      S.bracket (a.2.2 j) (S.bracket (a.2.2 j) (a.2.2 i)))) := by
    apply ContDiff.sum (s := Finset.univ)
    intro j _
    exact (((hBr (hU j) (hBr (hB' j) (hU i))).const_smul (2 : ℝ)).sub
      (hBr (hU j) (hBr (hB' i) (hU j)))).add (hBr (hU j) (hBr (hU j) (hU i)))
  exact (contDiff_fst.clm_apply hu).add
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.contDiff.comp
      (contDiff_pi.mpr hPoly))

private noncomputable def scaledBackgroundPotential (S : YMHSetting n 𝔤 V)
    (z : ℝ × BackgroundPotentialInput 𝔤) : OneFormVal 𝔤 :=
  backgroundPotentialValue S z.2 + (z.1 - 1) • (z.2.1 z.2.2.2)

private theorem scaledBackgroundPotential_smul (S : YMHSetting n 𝔤 V)
    (r : ℝ) (p : BackgroundPotentialInput 𝔤) :
    scaledBackgroundPotential S (r, r • p) = (r ^ 3) • backgroundPotentialValue S p := by
  apply PiLp.ext
  intro i
  simp only [scaledBackgroundPotential, backgroundPotentialValue, Prod.smul_fst, Prod.smul_snd,
    smul_apply, PiLp.add_apply, PiLp.smul_apply,
    LinearMap.smul_apply, map_smul, smul_smul, Finset.smul_sum, smul_add, smul_sub]
  rw [add_right_comm]
  congr 1
  · module
  · apply Finset.sum_congr rfl
    intro j _
    module

/-- The actual potential is quadratic and cubic. On a bounded rescaled
ball its derivative therefore grows by at most the inverse square
of the scaling factor. -/
theorem exists_norm_fderiv_backgroundPotentialValue_scaled_le
    (S : YMHSetting n 𝔤 V) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r p q, 0 < r → r ≤ 1 → ‖r • p‖ ≤ R →
      r ^ 2 * ‖fderiv ℝ (backgroundPotentialValue S) p q‖ ≤ C * ‖q‖ := by
  have hP := contDiff_two_backgroundPotentialValue S
  have hQ : ContDiff ℝ 2 (fun z : ℝ × BackgroundPotentialInput 𝔤 => z.2.1 z.2.2.2) :=
    (contDiff_fst.comp contDiff_snd).clm_apply (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have hScaled : ContDiff ℝ 2 (scaledBackgroundPotential S) :=
    (hP.comp contDiff_snd).add ((contDiff_fst.sub contDiff_const).smul hQ)
  let K := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : BackgroundPotentialInput 𝔤) R
  have hK : IsCompact K := by
    let : FiniteDimensional ℝ (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
      ContinuousLinearMap.finiteDimensional
    let : ProperSpace (BackgroundPotentialInput 𝔤) := FiniteDimensional.proper ℝ _
    exact isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn
    (hScaled.continuous_fderiv (by norm_num)).continuousOn
  let C := max 0 C₀
  refine ⟨C, le_max_left _ _, ?_⟩
  intro r p q hr hr₁ hp
  have hz : (r, r • p) ∈ K := by
    refine ⟨⟨hr.le, hr₁⟩, ?_⟩
    exact Metric.mem_closedBall.2 ((dist_zero_right (r • p)).trans_le hp)
  let L : BackgroundPotentialInput 𝔤 →L[ℝ] BackgroundPotentialInput 𝔤 :=
    r • ContinuousLinearMap.id ℝ (BackgroundPotentialInput 𝔤)
  let D := fderiv ℝ (scaledBackgroundPotential S) (r, r • p)
  let J := (0 : BackgroundPotentialInput 𝔤 →L[ℝ] ℝ).prod L
  have hConst : HasFDerivAt (fun _ : BackgroundPotentialInput 𝔤 => r)
      (0 : BackgroundPotentialInput 𝔤 →L[ℝ] ℝ) p := hasFDerivAt_const (𝕜 := ℝ) r p
  have hLinear : HasFDerivAt (fun q : BackgroundPotentialInput 𝔤 => r • q) L p := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) p).const_smul r
    exact h
  have hInput : HasFDerivAt (fun p : BackgroundPotentialInput 𝔤 => (r, r • p)) J p :=
    hConst.prodMk hLinear
  have hOuter : HasFDerivAt (scaledBackgroundPotential S) D (r, r • p) :=
    (hScaled.differentiable (by norm_num) (r, r • p)).hasFDerivAt
  have hLeft : HasFDerivAt
      (fun p : BackgroundPotentialInput 𝔤 => scaledBackgroundPotential S (r, r • p))
      (D.comp J) p := by
    have hComp := hOuter.comp p hInput
    exact hComp
  have hEq : (fun p : BackgroundPotentialInput 𝔤 => scaledBackgroundPotential S (r, r • p)) =
      fun p => r ^ 3 • backgroundPotentialValue S p := funext (scaledBackgroundPotential_smul S r)
  rw [hEq] at hLeft
  have hRight := ((hP.differentiable (by norm_num) p).hasFDerivAt.const_smul (r ^ 3))
  have hSame := DFunLike.congr_fun (hLeft.unique hRight) q
  change D (0, r • q) = r ^ 3 • fderiv ℝ (backgroundPotentialValue S) p q at hSame
  have hD : ‖D‖ ≤ C := (hC₀ _ hz).trans (le_max_right _ _)
  have hNorm : ‖((0 : ℝ), r • q)‖ = r * ‖q‖ := by
    rw [Prod.norm_def, norm_zero, norm_smul, Real.norm_of_nonneg hr.le,
      max_eq_right (mul_nonneg hr.le (norm_nonneg _))]
  apply (mul_le_mul_iff_right₀ hr).mp
  calc
    _ = ‖(r ^ 3) • fderiv ℝ (backgroundPotentialValue S) p q‖ := by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le _)]
      ring
    _ = ‖D (0, r • q)‖ := congrArg norm hSame.symm
    _ ≤ ‖D‖ * ‖((0 : ℝ), r • q)‖ := D.le_opNorm _
    _ ≤ _ := by
      rw [hNorm, mul_left_comm ‖D‖ r]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD (norm_nonneg q)) hr.le

/-- Recover the derivative of the actual drift from its value on a smooth
background slice and the spatial first jet of the perturbation. -/
theorem torusPartial_backgroundDriftField
    (S : YMHSetting n 𝔤 V) (k i : Fin 2)
    (B : Torus2 → OneFormVal 𝔤) (J : torusC1Submodule (OneFormVal 𝔤))
    (hD : ContDiff ℝ 1 ((covLapCurvFirstOrder S.bracket.toContinuousBilinearMap B k) ∘ torusProj))
    (x : Torus2) :
    torusPartial i (backgroundDriftField S B J.1.1 k) x =
      torusPartial i (covLapCurvFirstOrder S.bracket.toContinuousBilinearMap B k) x +
        deturckValueDrift S k (torusPartial i J.1.1 x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let L := deturckValueDriftLinear S k
  let D := covLapCurvFirstOrder S.bracket.toContinuousBilinearMap B k
  have hD' : DifferentiableAt ℝ (D ∘ torusProj) y := hD.differentiable (by simp) y
  have hL := L.hasFDerivAt.comp y (J.2 y)
  have h := hD'.hasFDerivAt.add hL
  change HasFDerivAt (backgroundDriftField S B J.1.1 k ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv,
    torusPartial_torusProj hD', torusPartial_eq_torusC1Submodule_snd]
  rfl

/-- Recover the derivative of the actual potential by the chain rule on the
same perturbation jet and background curvature slice. -/
theorem torusPartial_backgroundPotentialField
    (S : YMHSetting n 𝔤 V) (i : Fin 2)
    (B : Torus2 → OneFormVal 𝔤) (J : torusC1Submodule (OneFormVal 𝔤))
    (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (hC : ContDiff ℝ 1 (covLapCurvZerothOrder S S.bracket.toContinuousBilinearMap B ∘ torusProj))
    (x : Torus2) :
    let C := covLapCurvZerothOrder S S.bracket.toContinuousBilinearMap B
    torusPartial i (backgroundPotentialField S B J.1.1) x =
      fderiv ℝ (backgroundPotentialValue S) (C x, B x, J.1.1 x)
        (torusPartial i C x, torusPartial i B x, torusPartial i J.1.1 x) := by
  intro C
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hC' : DifferentiableAt ℝ (C ∘ torusProj) y := hC.differentiable (by simp) y
  have hB' : DifferentiableAt ℝ (B ∘ torusProj) y := hB.differentiable (by simp) y
  have hPair := hC'.hasFDerivAt.prodMk (hB'.hasFDerivAt.prodMk (J.2 y))
  have hP : DifferentiableAt ℝ (backgroundPotentialValue S)
      (C (torusProj y), B (torusProj y), J.1.1 (torusProj y)) :=
    (contDiff_two_backgroundPotentialValue S).differentiable (by simp) _
  have h := hP.hasFDerivAt.comp y hPair
  change HasFDerivAt (backgroundPotentialField S B J.1.1 ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv, torusPartial_torusProj hC',
    torusPartial_torusProj hB', torusPartial_eq_torusC1Submodule_snd]
  rfl
end CoefficientCalculus

section SmoothSlabBounds

/-- The values and spatial first derivatives of a jointly continuously
differentiable lifted field have a common bound on a closed torus slab. -/
theorem exists_norm_torusSlab_value_and_partial_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a < b) {f : ℝ → Torus2 → E}
    (hf : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : Torus2,
      ‖f t x‖ ≤ C ∧ ∀ j : Fin 2, ‖torusPartial j (f t) x‖ ≤ C := by
  let J := torusC1SlabOfContDiffOn hab hf
  refine ⟨‖J‖, norm_nonneg J, ?_⟩
  intro t ht x
  let z : Icc a b := ⟨t, ht⟩
  have hVal : ((J z).1.1 : Torus2 → E) = f t :=
    funext (torusC1SlabOfContDiffOn_apply hab hf z)
  have hNorm : ‖J z‖ ≤ ‖J‖ := J.norm_coe_le_norm z
  have hFst : ‖(J z).1.1‖ ≤ ‖J z‖ := le_max_left _ _
  have hSnd : ‖(J z).1.2‖ ≤ ‖J z‖ := le_max_right _ _
  rw [← hVal]
  refine ⟨((J z).1.1.norm_coe_le_norm x).trans (hFst.trans hNorm), fun j => ?_⟩
  rw [torusPartial_eq_torusC1Submodule_snd]
  have h := ((J z).1.2 x).le_opNorm (Pi.single j (1 : ℝ))
  rw [Pi.norm_single, norm_one, mul_one] at h
  exact h.trans (((J z).1.2.norm_coe_le_norm x).trans (hSnd.trans hNorm))
end SmoothSlabBounds

section WeightedFirstJetBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- The weighted norm of the actual first jet bounds its value and each
coordinate derivative with the corresponding time weights. -/
theorem pointwise_le_of_norm_roughJetWeight_le [CompleteSpace E] {γ t M : ℝ} (ht : 0 ≤ t)
    (J : torusC1Submodule E) (h : ‖roughJetWeight γ t J‖ ≤ M) (x : Torus2) :
    t ^ γ * ‖J.1.1 x‖ ≤ M ∧
      ∀ i : Fin 2, t ^ (γ + 1 / 2) * ‖torusPartial i J.1.1 x‖ ≤ M := by
  let U := roughJetWeight γ t J
  have hValue : ‖U.1 x‖ ≤ M :=
    (U.1.norm_coe_le_norm x).trans ((le_max_left ‖U.1‖ ‖U.2‖).trans h)
  have hGrad (i : Fin 2) : ‖U.2 x (Pi.single i 1)‖ ≤ M := by
    have hI := (U.2 x).le_opNorm (Pi.single i (1 : ℝ))
    rw [Pi.norm_single, norm_one, mul_one] at hI
    exact hI.trans ((U.2.norm_coe_le_norm x).trans ((le_max_right ‖U.1‖ ‖U.2‖).trans h))
  constructor
  · change ‖(t ^ γ) • J.1.1 x‖ ≤ M at hValue
    simpa only [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht γ)] using hValue
  · intro i
    have hi := hGrad i
    change ‖(t ^ (γ + 1 / 2)) • (J.1.2 x (Pi.single i 1))‖ ≤ M at hi
    simpa only [torusPartial_eq_torusC1Submodule_snd, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg ht (γ + 1 / 2))] using hi
end WeightedFirstJetBounds

section DifferentiatedCoefficientBounds

/-- Differentiating the drift and potential feeds the second-jet restart
with the critical power. The background-only part of the potential gains
one power of time. -/
theorem differentiatedCoefficient_le_rpow
    {s κ m B L C D driftBackground driftValue potential : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (hm : 0 ≤ m) (hB : 0 ≤ B) (hL : 0 ≤ L) (hC : 0 ≤ C) (hD₀ : 0 ≤ D)
    (hD : D ≤ m * s ^ (-((1 + κ) / 2)))
    (hBackground : driftBackground ≤ B * D) (hValue : driftValue ≤ L * D ^ 2)
    (hPotential : s ^ κ * potential ≤ C * (B + D)) :
    driftBackground + driftValue + potential ≤
      (B * m + L * m ^ 2 + C * (B * s + m)) * s ^ (-(1 + κ)) := by
  let p := s ^ (-((1 + κ) / 2))
  let q := s ^ (-(1 + κ))
  let r := s ^ (-κ)
  have hr : 0 ≤ r := Real.rpow_nonneg hs.le _
  have hpq : p ≤ q :=
    Real.rpow_le_rpow_of_exponent_ge hs hs₁ (by linarith only [hκ])
  have hSq : p ^ 2 = q := by
    dsimp only [p, q]
    rw [pow_two, ← Real.rpow_add hs]
    exact congrArg (fun z : ℝ => s ^ z) (by ring)
  have hGo : s * q = r := by
    dsimp only [q, r]
    calc
      _ = s ^ (1 : ℝ) * s ^ (-(1 + κ)) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hs]
        exact congrArg (fun z : ℝ => s ^ z) (by ring)
  have hPr : p * r ≤ q := by
    dsimp only [p, r, q]
    rw [← Real.rpow_add hs]
    exact Real.rpow_le_rpow_of_exponent_ge hs hs₁ (by linarith only [hκ₁])
  have hG : driftBackground ≤ (B * m) * q := by
    calc
      _ ≤ B * (m * p) := hBackground.trans (mul_le_mul_of_nonneg_left hD hB)
      _ ≤ B * (m * q) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpq hm) hB
      _ = _ := by ring
  have hL' : driftValue ≤ (L * m ^ 2) * q := by
    calc
      _ ≤ L * (m * p) ^ 2 := hValue.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD₀ hD 2) hL)
      _ = _ := by rw [mul_pow, hSq, mul_assoc]
  have hC' : potential ≤ C * (B * s + m) * q := by
    have hInv : r * s ^ κ = 1 := by
      dsimp only [r]
      rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]
    calc
      _ = r * (s ^ κ * potential) := by rw [← mul_assoc, hInv, one_mul]
      _ ≤ r * (C * (B + m * p)) := mul_le_mul_of_nonneg_left
        (hPotential.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hD) hC)) hr
      _ = C * (B * r + m * (p * r)) := by ring
      _ ≤ C * (B * r + m * q) := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hPr hm)) hC
      _ = _ := by rw [← hGo]; ring
  calc
    _ ≤ (B * m) * q + (L * m ^ 2) * q + C * (B * s + m) * q :=
      add_le_add (add_le_add hG hL') hC'
    _ = _ := by dsimp only [q]; ring
end DifferentiatedCoefficientBounds

section BackgroundWindowInputs

open Set
open scoped ContDiff

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "E" => OneFormVal 𝔤
local notation "End" => (E →L[ℝ] E)

noncomputable local instance roughSecondJetWindowEndomorphismNorm : NormedAddCommGroup End :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance roughSecondJetWindowEndomorphismNormedSpace : NormedSpace ℝ End :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

private theorem rpow_mul_le_unweight {s a z M : ℝ} (hs : 0 < s)
    (hz : s ^ a * z ≤ M) : z ≤ M * s ^ (-a) := by
  have he : s ^ a * s ^ (-a) = 1 := by rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
  calc
    z = (s ^ a * z) * s ^ (-a) := by rw [mul_comm (s ^ a) z, mul_assoc, he, mul_one]
    _ ≤ M * s ^ (-a) := mul_le_mul_of_nonneg_right hz (Real.rpow_nonneg hs.le _)

/-- The actual background-relative force, differentiated once, has a bounded
drift and a lower-order residual with the weights of the half-time restart. -/
theorem exists_background_firstJet_window_inputs
    (S : YMHSetting n 𝔤 V) {κ T : ℝ} (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (hT : 0 < T) (hT₁ : T ≤ 1) {B : ℝ → Torus2 → E}
    (hB : IsYMFlowOn S (Icc 0 T) B) :
    ∃ b L : ℝ, 0 ≤ b ∧ 0 ≤ L ∧ ∀ M : ℝ, 0 ≤ M →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Ioc (0 : ℝ) T, ∀ J : torusC1Submodule E,
        ‖roughJetWeight (κ / 2) s J‖ ≤ M →
        ∀ x : Torus2,
          (∀ j : Fin 2, ‖backgroundDriftField S (B s) J.1.1 j x‖ ≤
            b + L * M * s ^ (-(κ / 2))) ∧
          ∀ i : Fin 2,
            ‖(∑ j : Fin 2, (torusPartial i (backgroundDriftField S (B s) J.1.1 j) x)
                (torusPartial j J.1.1 x)) +
              torusPartial i (backgroundPotentialField S (B s) J.1.1) x‖ ≤
                K * s ^ (-(1 + κ)) := by
  let act := S.bracket.toContinuousBilinearMap
  let D (j : Fin 2) (s : ℝ) := covLapCurvFirstOrder act (B s) j
  let A (s : ℝ) := covLapCurvZerothOrder S act (B s)
  have hB₁ : ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ) := hB.1.of_le (by simp)
  have hD₁ (j : Fin 2) : ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => D j z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ) := contDiffOn_covLapCurvFirstOrder_lift act hB₁ j
  have hA₁ : ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => A z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ) := contDiffOn_covLapCurvZerothOrder_lift S act hT (hB.1.of_le (by simp))
  obtain ⟨bB, hbB, hBoundB⟩ := exists_norm_torusSlab_value_and_partial_le hT hB₁
  obtain ⟨bA, hbA, hBoundA⟩ := exists_norm_torusSlab_value_and_partial_le hT hA₁
  have hex (j : Fin 2) := exists_norm_torusSlab_value_and_partial_le hT (hD₁ j)
  choose bD hbD hBoundD using hex
  have heL (j : Fin 2) := exists_norm_deturckValueDrift_le S j
  choose L' hL' hBoundL using heL
  let b := bB + bA + bD 0 + bD 1
  let L := L' 0 + L' 1
  have hb : 0 ≤ b := add_nonneg (add_nonneg (add_nonneg hbB hbA) (hbD 0)) (hbD 1)
  have hL : 0 ≤ L := add_nonneg (hL' 0) (hL' 1)
  have hbB' : bB ≤ b := by dsimp only [b]; linarith [hbD 0, hbD 1]
  have hbA' : bA ≤ b := by dsimp only [b]; linarith [hbD 0, hbD 1]
  have hIndex (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> decide
  have hbD' (j : Fin 2) : bD j ≤ b := by
    rcases hIndex j with rfl | rfl <;> dsimp only [b] <;> linarith [hbD 0, hbD 1]
  have hL'' (j : Fin 2) : L' j ≤ L := by
    rcases hIndex j with rfl | rfl <;> dsimp only [L] <;> linarith [hL' 0, hL' 1]
  have hLB (j : Fin 2) (u : E) : ‖deturckValueDrift S j u‖ ≤ L * ‖u‖ :=
    (hBoundL j u).trans (mul_le_mul_of_nonneg_right (hL'' j) (norm_nonneg _))
  refine ⟨b, L, hb, hL, ?_⟩
  intro M hM
  obtain ⟨C, hC, hPotential⟩ := exists_norm_fderiv_backgroundPotentialValue_scaled_le S (b + M)
  let K := (2 * b) * M + (2 * L) * M ^ 2 + C * (2 * b + M)
  refine ⟨K, by positivity, ?_⟩
  intro s hs J hJ x
  have hs' : s ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self hs
  have hs₁ : s ≤ 1 := hs.2.trans hT₁
  have hW := pointwise_le_of_norm_roughJetWeight_le hs.1.le J hJ x
  refine ⟨fun j => ?_, fun i => ?_⟩
  · rw [backgroundDriftField]
    have hD := ((hBoundD j s hs' x).1).trans (hbD' j)
    calc
      _ ≤ ‖D j s x‖ + ‖deturckValueDrift S j (J.1.1 x)‖ := norm_add_le _ _
      _ ≤ b + L * (M * s ^ (-(κ / 2))) := add_le_add hD
        ((hLB j _).trans (mul_le_mul_of_nonneg_left (rpow_mul_le_unweight hs.1 hW.1) hL))
      _ = _ := by rw [mul_assoc]
  · let g j := torusPartial j J.1.1 x
    let N := max ‖g 0‖ ‖g 1‖
    have hN₀ : 0 ≤ N := (norm_nonneg _).trans (le_max_left _ _)
    have hg (j : Fin 2) : ‖g j‖ ≤ N := by
      rcases hIndex j with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hgP (j : Fin 2) : ‖g j‖ ≤ M * s ^ (-((1 + κ) / 2)) := by
      have hExp : κ / 2 + 1 / 2 = (1 + κ) / 2 := by ring
      exact rpow_mul_le_unweight hs.1 (by rw [← hExp]; exact hW.2 j)
    have hN : N ≤ M * s ^ (-((1 + κ) / 2)) := max_le (hgP 0) (hgP 1)
    have hFirst (j : Fin 2) : ‖torusPartial i (backgroundDriftField S (B s) J.1.1 j) x‖ ≤
        b + L * N := by
      rw [torusPartial_backgroundDriftField S j i (B s) J
        (contDiff_torus_slice (f := D j) (hD₁ j) hs') x]
      exact (norm_add_le _ _).trans (add_le_add
        (((hBoundD j s hs' x).2 i).trans (hbD' j))
        ((hLB j _).trans (mul_le_mul_of_nonneg_left (hg i) hL)))
    have hTerm (j : Fin 2) : ‖(torusPartial i (backgroundDriftField S (B s) J.1.1 j) x) (g j)‖
        ≤ (b + L * N) * N :=
      ((torusPartial i (backgroundDriftField S (B s) J.1.1 j) x).le_opNorm _).trans
        (mul_le_mul (hFirst j) (hg j) (norm_nonneg _) (by positivity))
    let p : BackgroundPotentialInput 𝔤 := (A s x, B s x, J.1.1 x)
    let q : BackgroundPotentialInput 𝔤 := (torusPartial i (A s) x, torusPartial i (B s) x, g i)
    let r := s ^ (κ / 2)
    have hr : 0 < r := Real.rpow_pos_of_pos hs.1 _
    have hr₁ : r ≤ 1 := Real.rpow_le_one hs.1.le hs₁ (by positivity)
    have hP : ‖r • p‖ ≤ b + M := by
      simp only [p, Prod.smul_mk, Prod.norm_def, norm_smul, Real.norm_of_nonneg hr.le, max_le_iff]
      refine ⟨?_, ?_, hW.1.trans (le_add_of_nonneg_left hb)⟩
      · exact (mul_le_of_le_one_left (norm_nonneg _) hr₁).trans
          (((hBoundA s hs' x).1.trans hbA').trans (le_add_of_nonneg_right hM))
      · exact (mul_le_of_le_one_left (norm_nonneg _) hr₁).trans
          (((hBoundB s hs' x).1.trans hbB').trans (le_add_of_nonneg_right hM))
    have hQ : ‖q‖ ≤ 2 * b + N := by
      simp only [q, Prod.norm_def, max_le_iff]
      exact ⟨(((hBoundA s hs' x).2 i).trans hbA').trans (by linarith),
        (((hBoundB s hs' x).2 i).trans hbB').trans (by linarith),
        (hg i).trans (le_add_of_nonneg_left (by positivity))⟩
    have hSq : r ^ 2 = s ^ κ := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.1.le]
      congr 1
      norm_num
    have hPot : s ^ κ * ‖torusPartial i (backgroundPotentialField S (B s) J.1.1) x‖ ≤
        C * (2 * b + N) := by
      rw [torusPartial_backgroundPotentialField S i (B s) J
        (contDiff_torus_slice (f := B) hB₁ hs') (contDiff_torus_slice (f := A) hA₁ hs') x, ← hSq]
      exact (hPotential r p q hr hr₁ hP).trans (mul_le_mul_of_nonneg_left hQ hC)
    have hScalar := differentiatedCoefficient_le_rpow hs.1 hs₁ hκ hκ₁ hM
      (mul_nonneg zero_le_two hb) (mul_nonneg zero_le_two hL) hC hN₀ hN le_rfl le_rfl hPot
    calc
      _ ≤ (∑ j : Fin 2, ‖(torusPartial i (backgroundDriftField S (B s) J.1.1 j) x) (g j)‖) +
          ‖torusPartial i (backgroundPotentialField S (B s) J.1.1) x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
      _ ≤ 2 * b * N + (2 * L) * N ^ 2 +
          ‖torusPartial i (backgroundPotentialField S (B s) J.1.1) x‖ := by
        apply add_le_add _ le_rfl
        rw [Fin.sum_univ_two]
        calc
          _ ≤ (b + L * N) * N + (b + L * N) * N := add_le_add (hTerm 0) (hTerm 1)
          _ = _ := by ring
      _ ≤ _ := hScalar.trans (mul_le_mul_of_nonneg_right
        (by
          dsimp only [K]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_of_le_one_right (by positivity) hs₁) le_rfl) hC))
        (Real.rpow_nonneg hs.1.le _))

end BackgroundWindowInputs
end CoefficientBounds

section HalfWindowRestart

section RestartEstimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance roughSecondJetRestartSpace :
    NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1

/-- A known restarted first-jet path with value forcing bounded by the jet
has a quantitative terminal smoothing bound on a short slab. The smallness
condition is on the coefficient times the square root of the slab length. -/
theorem exists_norm_firstJet_terminal_le_of_value_restart :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {T L N : ℝ} (hT : 0 < T) (_hT₁ : T ≤ 1) (_hL : 0 ≤ L) (_hN : 0 ≤ N),
        C * T ^ (1 / 2 : ℝ) * L ≤ 1 / 2 →
        ∀ (J : C(Icc (0 : ℝ) T, torusC1Submodule E))
          (F : C(Icc (0 : ℝ) T, C(Torus2, E))),
          (∀ s : Icc (0 : ℝ) T, ‖F s‖ ≤ L * ‖J s‖ + N) →
          (∀ t : Icc (0 : ℝ) T,
            (J t).1.1 = flatHeatOperator t (J ⟨0, le_rfl, hT.le⟩).1.1 +
              ∫ s in 0..(t : ℝ), flatHeatOperator ((t : ℝ) - s) (IccExtend hT.le F s)) →
          T ^ (1 / 2 : ℝ) * ‖J ⟨T, hT.le, le_rfl⟩‖ ≤
            2 * C * (‖(J ⟨0, le_rfl, hT.le⟩).1.1‖ + T * N) := by
  obtain ⟨A, hA, hHeat⟩ := exists_norm_flatHeatSmoothing_le E
  obtain ⟨B, hB, hVol⟩ := exists_norm_volterraIntegral_le
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  let C := max (1 + A) ((1 + A) * B)
  have hC : 0 ≤ C := (by positivity : 0 ≤ 1 + A).trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro T L N hT hT₁ hL hN hSmall J F hF hMild
  let I := Icc (0 : ℝ) T
  let o : I := ⟨0, le_rfl, hT.le⟩
  let U : C(I, ℝ) := ⟨fun t => (t : ℝ) ^ (1 / 2 : ℝ) * ‖J t‖,
    ((Real.continuous_rpow_const (by norm_num)).comp continuous_subtype_val).mul J.continuous.norm⟩
  let Z := ‖U‖
  let P := L * Z + N * T ^ (1 / 2 : ℝ)
  have hZ : 0 ≤ Z := norm_nonneg U
  have hP : 0 ≤ P := add_nonneg (mul_nonneg hL hZ) (mul_nonneg hN (Real.rpow_nonneg hT.le _))
  have hWt (t : I) : (t : ℝ) ^ (1 / 2 : ℝ) * ‖J t‖ ≤ Z :=
    (le_abs_self (U t)).trans (U.norm_coe_le_norm t)
  have hScale (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) :
      ‖flatHeatSmoothing E r‖ ≤ (1 + A) * r ^ (-(1 / 2 : ℝ)) := by
    have hPow := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr₁
      (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
    apply (hHeat r hr).trans
    rw [add_mul, one_mul, neg_div]
    exact add_le_add hPow le_rfl
  have hIntegrand (t : I) (ht : 0 < (t : ℝ)) :
      ‖∫ s in (0 : ℝ)..(t : ℝ),
          flatHeatSmoothing E ((t : ℝ) - s) (IccExtend hT.le F s)‖ ≤ ((1 + A) * P) * B := by
    let H (s : ℝ) := flatHeatSmoothing E ((t : ℝ) - s) (IccExtend hT.le F s)
    have hH : ContinuousOn H (Ioo 0 (t : ℝ)) :=
      ((continuousOn_flatHeatSmoothing E).comp (continuousOn_const.sub continuousOn_id)
        (show MapsTo (fun s : ℝ => (t : ℝ) - s) (Ioo 0 (t : ℝ)) (Ioi 0) from
          fun _ hs => sub_pos.mpr hs.2)).clm_apply (F.continuous.Icc_extend').continuousOn
    have hHN (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) (t : ℝ)) :
        ‖H s‖ ≤ ((1 + A) * P) * (s ^ (-(1 / 2 : ℝ)) * ((t : ℝ) - s) ^ (-(1 / 2 : ℝ))) := by
      let p : I := ⟨s, hs.1.le, hs.2.le.trans t.2.2⟩
      have hLag : 0 < (t : ℝ) - s := sub_pos.mpr hs.2
      have hProd : s ^ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hs.1, add_neg_cancel, Real.rpow_zero]
      have hS : 0 ≤ s ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hs.1.le _
      have hJ : ‖J p‖ ≤ Z * s ^ (-(1 / 2 : ℝ)) := by
        have h := mul_le_mul_of_nonneg_right (hWt p) hS
        convert h using 1
        change ‖J p‖ = (s ^ (1 / 2 : ℝ) * ‖J p‖) * s ^ (-(1 / 2 : ℝ))
        rw [mul_right_comm, hProd, one_mul]
      have hOne : 1 ≤ T ^ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ)) := by
        calc
          1 = s ^ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ)) := hProd.symm
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hs.1.le p.2.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)) hS
      have hSource : ‖IccExtend hT.le F s‖ ≤ P * s ^ (-(1 / 2 : ℝ)) := by
        rw [IccExtend_of_mem hT.le F p.2]
        apply (hF p).trans
        rw [show P * s ^ (-(1 / 2 : ℝ)) = L * (Z * s ^ (-(1 / 2 : ℝ))) +
            N * (T ^ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ))) by dsimp only [P]; ring]
        exact add_le_add (mul_le_mul_of_nonneg_left hJ hL)
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hOne hN)
      calc
        ‖H s‖ ≤ ‖flatHeatSmoothing E ((t : ℝ) - s)‖ * ‖IccExtend hT.le F s‖ :=
          (flatHeatSmoothing E ((t : ℝ) - s)).le_opNorm _
        _ ≤ ((1 + A) * ((t : ℝ) - s) ^ (-(1 / 2 : ℝ))) *
            (P * s ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul (hScale _ hLag ((sub_le_self _ hs.1.le).trans (t.2.2.trans hT₁)))
            hSource (norm_nonneg _) (mul_nonneg (by positivity) (Real.rpow_nonneg hLag.le _))
        _ = _ := by ring
    have hBound := (hVol ht hH hHN).2
    simpa only [show (1 : ℝ) - 1 / 2 - 1 / 2 = 0 by norm_num,
      Real.rpow_zero, mul_one] using hBound
  have hAll (t : I) : (t : ℝ) ^ (1 / 2 : ℝ) * ‖J t‖ ≤
      C * ‖(J o).1.1‖ + C * T ^ (1 / 2 : ℝ) * P := by
    rcases t.2.1.eq_or_lt with ht | ht
    · simp only [← ht, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), zero_mul]
      positivity
    have hJT := firstJet_eq_flatHeatC1_add_integral_of_value_restart
      hT.le J F o t t.2.1 (by simpa only [o, Subtype.coe_mk, sub_zero] using hMild t)
    have hFree : flatHeatC1 (t : ℝ) (J o) = flatHeatSmoothing E t (J o).1.1 := by
      apply torusC1ValueCLM_injective (E := E)
      simp only [torusC1ValueCLM_apply, flatHeatC1_value, flatHeatSmoothing_value ht]
    simp only [o, sub_zero] at hJT
    rw [hFree] at hJT
    have hPow : 0 ≤ (t : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht.le _
    have hMul : (t : ℝ) ^ (1 / 2 : ℝ) * (t : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
    have hNfree : ‖flatHeatSmoothing E t (J o).1.1‖ ≤
        (1 + A) * (t : ℝ) ^ (-(1 / 2 : ℝ)) * ‖(J o).1.1‖ :=
      ((flatHeatSmoothing E t).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hScale _ ht (t.2.2.trans hT₁)) (norm_nonneg _))
    calc
      _ ≤ (t : ℝ) ^ (1 / 2 : ℝ) *
          ((1 + A) * (t : ℝ) ^ (-(1 / 2 : ℝ)) * ‖(J o).1.1‖ + ((1 + A) * P) * B) := by
        rw [hJT]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
          (add_le_add hNfree (hIntegrand t ht))) hPow
      _ = (1 + A) * ‖(J o).1.1‖ + ((1 + A) * B) * (t : ℝ) ^ (1 / 2 : ℝ) * P := by
        rw [mul_add, show (t : ℝ) ^ (1 / 2 : ℝ) *
            ((1 + A) * (t : ℝ) ^ (-(1 / 2 : ℝ)) * ‖(J o).1.1‖) =
              ((t : ℝ) ^ (1 / 2 : ℝ) * (t : ℝ) ^ (-(1 / 2 : ℝ))) *
                ((1 + A) * ‖(J o).1.1‖) by ring, hMul, one_mul]
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow ht.le t.2.2 (by norm_num))
            hPow hC) hP)
  have hBound : Z ≤ C * ‖(J o).1.1‖ + C * T ^ (1 / 2 : ℝ) * P := by
    apply (ContinuousMap.norm_le U
      (add_nonneg (mul_nonneg hC (norm_nonneg _))
        (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hT.le _)) hP))).2
    intro t
    have hN₀ : 0 ≤ U t := mul_nonneg (Real.rpow_nonneg t.2.1 _) (norm_nonneg _)
    rw [Real.norm_of_nonneg hN₀]
    exact hAll t
  have hSquare : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by
    rw [← Real.rpow_add hT, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hExpand : C * T ^ (1 / 2 : ℝ) * P =
      (C * T ^ (1 / 2 : ℝ) * L) * Z + C * (T * N) := by
    dsimp only [P]
    rw [mul_add, mul_assoc, show C * T ^ (1 / 2 : ℝ) * (N * T ^ (1 / 2 : ℝ)) =
        C * ((T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ)) * N) by ring, hSquare]
    ring
  rw [hExpand] at hBound
  have hHalf := mul_le_mul_of_nonneg_right hSmall hZ
  exact (hWt ⟨T, hT.le, le_rfl⟩).trans (by linarith)

end RestartEstimate

section DifferentiatedRestart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Value form of the actual rough first-jet restart at a positive time. -/
private theorem roughMildFirstJet_value_restart {κ b T : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T)
    (hT₁ : T ≤ 1) (hb : b < 1) {u₀ : TestDual E} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (J : Icc (0 : ℝ) T → torusC1Submodule E)
    (hJ : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      (J ⟨t, t.property.1.le, t.property.2⟩).1.1 x =
        heatFlow t u₀ x + (roughFlatJetDuhamel hT b f t).1.1 x)
    (a c : Ioc (0 : ℝ) T) (hac : (a : ℝ) ≤ c) :
    (J ⟨c, c.property.1.le, c.property.2⟩).1.1 =
      flatHeatOperator ((c : ℝ) - a) (J ⟨a, a.property.1.le, a.property.2⟩).1.1 +
        ∫ s in (a : ℝ)..(c : ℝ), flatHeatOperator ((c : ℝ) - s) (roughHeatUnweight hT b f s) := by
  obtain ⟨_, _, _, g, _, hg⟩ := exists_contNegHolderOn_flatHeatTrace hκ hT hT₁ hu₀
  have hFree : flatHeatOperator ((c : ℝ) - a) (g a) = g c :=
    flatHeatEvolution_heatFlow_restart hκ a.property.1 hac (c.property.2.trans hT₁) hu₀
      (g a) (g c) (hg a a.property).1 (hg c c.property).1
  have hV (s : Ioc (0 : ℝ) T) :
      (J ⟨s, s.property.1.le, s.property.2⟩).1.1 =
        g s + (roughFlatJetDuhamel hT b f s).1.1 := by
    apply ContinuousMap.ext
    intro x
    rw [ContinuousMap.add_apply, hJ s x, (hg s s.property).1 x]
  rw [hV c, hV a, map_add, hFree,
    roughFlatJetDuhamel_value_restart hT hT₁ hb f a.property.1 hac c.property.2]
  abel

/-- The actual partial paths satisfy the differentiated nondivergence restart
on any translated closed slab with positive left endpoint. -/
theorem exists_roughMildFirstJet_shifted_nondivergence
    {κ b T : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hb : b < 1)
    {u₀ : TestDual E} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (J : Icc (0 : ℝ) T → torusC1Submodule E)
    (hJ : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      (J ⟨t, t.property.1.le, t.property.2⟩).1.1 x =
        heatFlow t u₀ x + (roughFlatJetDuhamel hT b f t).1.1 x)
    (hJc : Continuous (fun t : Ioc (0 : ℝ) T => J ⟨t, t.property.1.le, t.property.2⟩))
    (A : Fin 2 → ℝ → torusC1Submodule (E →L[ℝ] E)) (Q : ℝ → torusC1Submodule E)
    (hA : ∀ j, ContinuousOn (A j) (Ioc 0 T)) (hQ : ContinuousOn Q (Ioc 0 T))
    (P : Fin 2 → C(Ioc (0 : ℝ) T, torusC1Submodule E))
    (hP : ∀ i (t : Ioc (0 : ℝ) T), (P i t).1.1 = torusFirstJetPartialCLM i
      (J (projIcc 0 T hT t)))
    (hF : ∀ s : Ioc (0 : ℝ) T, roughHeatUnweight hT b f s =
      (∑ j, torusFieldApply (A j s).1.1 (P j s).1.1) + (Q s).1.1)
    {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) (hcT : c ≤ T) :
    let hL := sub_nonneg.mpr hac
    let I := Icc (0 : ℝ) (c - a)
    let τ (t : I) : Ioc (0 : ℝ) T :=
      ⟨a + t, by linarith [t.property.1], by linarith [t.property.2]⟩
    ∃ D : Fin 2 → C(I, C(Torus2, E)),
      (∀ i s, D i s =
        (∑ j, torusFieldApply (A j (τ s)).1.1 (torusFirstJetPartialCLM j (P i (τ s)))) +
          ((∑ j, torusFieldApply (torusFirstJetPartialCLM i (A j (τ s))) (P j (τ s)).1.1) +
            torusFirstJetPartialCLM i (Q (τ s)))) ∧
      ∀ i (t : I), (P i (τ t)).1.1 =
        flatHeatOperator t (P i (τ ⟨0, le_rfl, hL⟩)).1.1 +
          ∫ s in (0 : ℝ)..(t : ℝ), flatHeatOperator ((t : ℝ) - s) (IccExtend hL (D i) s) := by
  intro hL I τ
  have hτ : Continuous τ :=
    (continuous_const.add continuous_subtype_val).subtype_mk _
  let A' (j : Fin 2) : C(I, torusC1Submodule (E →L[ℝ] E)) :=
    ⟨fun t => A j (τ t), (hA j).comp_continuous (continuous_const.add continuous_subtype_val)
      (fun t => (τ t).property)⟩
  let Q' : C(I, torusC1Submodule E) :=
    ⟨fun t => Q (τ t), hQ.comp_continuous (continuous_const.add continuous_subtype_val)
      (fun t => (τ t).property)⟩
  let P' (i : Fin 2) : C(I, torusC1Submodule E) := (P i).comp ⟨τ, hτ⟩
  let J' : C(I, torusC1Submodule E) :=
    ⟨fun t => J ⟨τ t, (τ t).property.1.le, (τ t).property.2⟩, hJc.comp hτ⟩
  have hP' (i : Fin 2) (t : I) : (P' i t).1.1 = torusFirstJetPartialCLM i (J' t) := by
    change (P i (τ t)).1.1 =
      torusFirstJetPartialCLM i (J ⟨τ t, (τ t).property.1.le, (τ t).property.2⟩)
    rw [hP, projIcc_of_mem hT (Ioc_subset_Icc_self (τ t).property)]
  have hMild (t : I) :
      (J' t).1.1 = flatHeatOperator t (J' ⟨0, le_rfl, hL⟩).1.1 + ∫ s in (0 : ℝ)..(t : ℝ),
        flatHeatOperator ((t : ℝ) - s)
          ((∑ j, torusFieldApply (IccExtend hL (A' j) s).1.1 (IccExtend hL (P' j) s).1.1) +
            (IccExtend hL Q' s).1.1) := by
    let z : I := ⟨0, le_rfl, hL⟩
    have hzt : (τ z : ℝ) ≤ τ t := by change a + 0 ≤ a + t; linarith [t.property.1]
    have h := roughMildFirstJet_value_restart hκ hT hT₁ hb hu₀ f J hJ (τ z) (τ t) hzt
    have hLag : (τ t : ℝ) - τ z = t := by change a + (t : ℝ) - (a + 0) = t; ring
    rw [hLag] at h
    change (J' t).1.1 = flatHeatOperator t (J' z).1.1 +
      ∫ v in (a + 0)..(a + (t : ℝ)), flatHeatOperator (a + (t : ℝ) - v)
        (roughHeatUnweight hT b f v) at h
    rw [h]
    apply congrArg (fun y : C(Torus2, E) => flatHeatOperator t (J' z).1.1 + y)
    have hShift := intervalIntegral.integral_comp_add_left
      (f := fun v : ℝ => flatHeatOperator (a + (t : ℝ) - v) (roughHeatUnweight hT b f v))
      (a := 0) (b := (t : ℝ)) a
    rw [← hShift]
    apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
    intro s hs
    let σ : I := ⟨s, hs.1.le, hs.2.le.trans t.property.2⟩
    have hLag' : a + (t : ℝ) - (a + s) = (t : ℝ) - s := by ring
    dsimp only
    rw [hLag']
    have hσ : s ∈ I := σ.property
    simp only [IccExtend_of_mem hL _ hσ]
    exact congrArg (flatHeatOperator ((t : ℝ) - s)) (hF (τ σ))
  exact exists_firstJetNondivergence_of_flatMild hL J' P' A' Q' hP' hMild

end DifferentiatedRestart

section HalfWindowWeights

/-- The heat restart on the final half of the time interval
controls the second derivative with its critical weight. -/
theorem weightedSecondJet_le_of_halfTime_restart
    (C m K H t κ : ℝ) (hC : 0 ≤ C) (hm : 0 ≤ m) (hK : 0 ≤ K)
    (ht : 0 < t) (_hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (h : Real.sqrt (t / 2) * H ≤
      2 * C * (m * (t / 2) ^ (-((1 + κ) / 2)) +
        (t / 2) * K * (t / 2) ^ (-(1 + κ)))) :
    t ^ (1 + κ / 2) * H ≤ 8 * C * (m + t ^ ((1 - κ) / 2) * K) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ t = 2 * s := ⟨t / 2, by positivity, by ring⟩
  have h2 : 2 * s / 2 = s := by ring
  rw [h2, Real.sqrt_eq_rpow] at h
  have i1 : s ^ (1 + κ / 2) = s ^ ((1:ℝ) / 2) * s ^ ((1 + κ) / 2) := by
    rw [← Real.rpow_add hs]; congr 1; ring
  have i2 : s ^ ((1 + κ) / 2) * s ^ (-((1 + κ) / 2)) = 1 := by
    rw [← Real.rpow_add hs]; simp
  have i3 : s ^ ((1 + κ) / 2) * (s * s ^ (-(1 + κ))) = s ^ ((1 - κ) / 2) := by
    have : s * s ^ (-(1 + κ)) = s ^ (-κ) := by
      calc
        s * s ^ (-(1 + κ)) = s ^ (1 : ℝ) * s ^ (-(1 + κ)) := by rw [Real.rpow_one]
        _ = s ^ (-κ) := by rw [← Real.rpow_add hs, show 1 + -(1 + κ) = -κ by ring]
    rw [this, ← Real.rpow_add hs]; congr 1; ring
  have hP : 0 < s ^ ((1:ℝ) / 2) := Real.rpow_pos_of_pos hs _
  have hg : 0 < s ^ ((1 + κ) / 2) := Real.rpow_pos_of_pos hs _
  have hq : 0 ≤ s ^ ((1 - κ) / 2) := (Real.rpow_pos_of_pos hs _).le
  have ha : (2:ℝ) ^ (1 + κ / 2) ≤ 4 := by
    calc (2:ℝ) ^ (1 + κ / 2) ≤ (2:ℝ) ^ (2:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := by norm_num
  have ha0 : 0 ≤ (2:ℝ) ^ (1 + κ / 2) := by positivity
  have hc : 1 ≤ (2:ℝ) ^ ((1 - κ) / 2) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  rw [Real.mul_rpow (by norm_num) hs.le, Real.mul_rpow (by norm_num) hs.le]
  have key := mul_le_mul_of_nonneg_left h hg.le
  have e : s ^ ((1 + κ) / 2) * (2 * C * (m * s ^ (-((1 + κ) / 2)) +
        s * K * s ^ (-(1 + κ)))) = 2 * C * (m + s ^ ((1 - κ) / 2) * K) := by
    have : s ^ ((1 + κ) / 2) * (s * K * s ^ (-(1 + κ))) = s ^ ((1 - κ) / 2) * K := by
      rw [← i3]; ring
    calc _ = 2 * C * (m * (s ^ ((1 + κ) / 2) * s ^ (-((1 + κ) / 2))) +
          s ^ ((1 + κ) / 2) * (s * K * s ^ (-(1 + κ)))) := by ring
      _ = _ := by rw [i2, this]; ring
  rw [e] at key
  have lhs : (2:ℝ) ^ (1 + κ / 2) * s ^ (1 + κ / 2) * H =
      (2:ℝ) ^ (1 + κ / 2) * (s ^ ((1 + κ) / 2) * (s ^ ((1:ℝ) / 2) * H)) := by
    rw [i1]; ring
  rw [lhs]
  have step1 := mul_le_mul_of_nonneg_left key ha0
  have step2 : (2:ℝ) ^ (1 + κ / 2) * (2 * C * (m + s ^ ((1 - κ) / 2) * K)) ≤
      4 * (2 * C * (m + s ^ ((1 - κ) / 2) * K)) :=
    mul_le_mul_of_nonneg_right ha (by positivity)
  have step3 : s ^ ((1 - κ) / 2) * K ≤ (2:ℝ) ^ ((1 - κ) / 2) * s ^ ((1 - κ) / 2) * K := by
    have : s ^ ((1 - κ) / 2) * 1 ≤ s ^ ((1 - κ) / 2) * (2:ℝ) ^ ((1 - κ) / 2) :=
      mul_le_mul_of_nonneg_left hc hq
    nlinarith [mul_le_mul_of_nonneg_right this hK]
  nlinarith [mul_le_mul_of_nonneg_left step3 hC]

end HalfWindowWeights

section NondivergenceBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm of a coordinate derivative is controlled by the actual first-jet
norm. The operator norm is evaluated on a unit coordinate vector. -/
theorem norm_torusFirstJetPartialCLM_le (i : Fin 2) (u : torusC1Submodule E) :
    ‖torusFirstJetPartialCLM i u‖ ≤ ‖u‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  rw [torusFirstJetPartialCLM_apply, torusPartial_eq_torusC1Submodule_snd]
  let e : Fin 2 → ℝ := Pi.single i 1
  have he : ‖e‖ = 1 := by dsimp only [e]; rw [Pi.norm_single, norm_one]
  change ‖u.1.2 x e‖ ≤ ‖u‖
  calc
    ‖u.1.2 x e‖ ≤ ‖u.1.2 x‖ * ‖e‖ := (u.1.2 x).le_opNorm e
    _ = ‖u.1.2 x‖ := by rw [he, mul_one]
    _ ≤ ‖u.1.2‖ := u.1.2.norm_coe_le_norm x
    _ ≤ ‖u‖ := by
      change ‖u.1.2‖ ≤ max ‖u.1.1‖ ‖u.1.2‖
      exact le_max_right _ _

/-- Pointwise coefficient and residual bounds give the full sup norm estimate
for the differentiated nondivergence force. -/
theorem norm_firstJetNondivergence_force_le
    {K N : ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N)
    (A : Fin 2 → C(Torus2, E →L[ℝ] E)) (u : torusC1Submodule E) (R : C(Torus2, E))
    (hA : ∀ j x, ‖A j x‖ ≤ K) (hR : ∀ x, ‖R x‖ ≤ N) :
    ‖(∑ j, torusFieldApply (A j) (torusFirstJetPartialCLM j u)) + R‖ ≤ 2 * K * ‖u‖ + N := by
  apply (ContinuousMap.norm_le _ (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hK)
    (norm_nonneg _)) hN)).mpr
  intro x
  rw [ContinuousMap.add_apply, ContinuousMap.sum_apply]
  have hD (j : Fin 2) : ‖torusFirstJetPartialCLM j u x‖ ≤ ‖u‖ :=
    ((torusFirstJetPartialCLM j u).norm_coe_le_norm x).trans (norm_torusFirstJetPartialCLM_le j u)
  have hTerm (j : Fin 2) : ‖torusFieldApply (A j) (torusFirstJetPartialCLM j u) x‖ ≤ K * ‖u‖ :=
    ((A j x).le_opNorm _).trans (mul_le_mul (hA j x) (hD j) (norm_nonneg _) hK)
  calc
    _ ≤ (∑ j, ‖torusFieldApply (A j) (torusFirstJetPartialCLM j u) x‖) + ‖R x‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
    _ ≤ (K * ‖u‖ + K * ‖u‖) + N := by
      apply add_le_add _ (hR x)
      rw [Fin.sum_univ_two]
      exact add_le_add (hTerm 0) (hTerm 1)
    _ = _ := by ring_nf; rfl

end NondivergenceBound

section WeightedHalfWindow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Heat restart on the final half-window gives the critical weighted second-jet
bound for the same spatial first jets of a rough mild path. -/
theorem exists_weighted_secondJet_le_of_roughMildFirstJet
    {κ b T : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hb : b < 1)
    {u₀ : TestDual E} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (J : Icc (0 : ℝ) T → torusC1Submodule E)
    (hJ : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      (J ⟨t, t.property.1.le, t.property.2⟩).1.1 x =
        heatFlow t u₀ x + (roughFlatJetDuhamel hT b f t).1.1 x)
    (hJc : Continuous (fun t : Ioc (0 : ℝ) T => J ⟨t, t.property.1.le, t.property.2⟩))
    (A : Fin 2 → ℝ → torusC1Submodule (E →L[ℝ] E)) (Q : ℝ → torusC1Submodule E)
    (hA : ∀ j, ContinuousOn (A j) (Ioc 0 T)) (hQ : ContinuousOn Q (Ioc 0 T))
    (P : Fin 2 → C(Ioc (0 : ℝ) T, torusC1Submodule E))
    (hP : ∀ i (t : Ioc (0 : ℝ) T), (P i t).1.1 = torusFirstJetPartialCLM i (J (projIcc 0 T hT t)))
    (hF : ∀ s : Ioc (0 : ℝ) T, roughHeatUnweight hT b f s =
      (∑ j, torusFieldApply (A j s).1.1 (P j s).1.1) + (Q s).1.1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (i : Fin 2) (L m K : ℝ),
        0 ≤ L → 0 ≤ m → 0 ≤ K →
        C * (t / 2) ^ (1 / 2 : ℝ) * (2 * L) ≤ 1 / 2 →
        (∀ s : Ioc (0 : ℝ) T, (s : ℝ) ∈ Icc (t / 2) t →
          ∀ j x, ‖(A j s).1.1 x‖ ≤ L) →
        (∀ s : Ioc (0 : ℝ) T, (s : ℝ) ∈ Icc (t / 2) t → ∀ x,
          ‖((∑ j, torusFieldApply (torusFirstJetPartialCLM i (A j s)) (P j s).1.1) +
              torusFirstJetPartialCLM i (Q s)) x‖ ≤ K * (t / 2) ^ (-(1 + κ))) →
        (∀ s : Ioc (0 : ℝ) T, (s : ℝ) = t / 2 →
          ‖(P i s).1.1‖ ≤ m * (t / 2) ^ (-((1 + κ) / 2))) →
        t ^ (1 + κ / 2) * ‖P i ⟨t, ht⟩‖ ≤ 8 * C * (m + t ^ ((1 - κ) / 2) * K) := by
  obtain ⟨C, hC, hEstimate⟩ := exists_norm_firstJet_terminal_le_of_value_restart (E := E)
  refine ⟨C, hC, ?_⟩
  intro t ht i L m K hL hm hK hSmall hDrift hResidual hStart
  let a := t / 2
  have ha : 0 < a := div_pos ht.1 (by norm_num)
  have hat : a < t := by dsimp [a]; linarith [ht.1]
  have haT : a ∈ Ioc (0 : ℝ) T := ⟨ha, hat.le.trans ht.2⟩
  let I := Icc (0 : ℝ) (t - a)
  let τ (s : I) : Ioc (0 : ℝ) T :=
    ⟨a + s, by linarith [s.property.1], by linarith [s.property.2, ht.2]⟩
  have hτ : Continuous τ := (continuous_const.add continuous_subtype_val).subtype_mk _
  let P' : C(I, torusC1Submodule E) := (P i).comp ⟨τ, hτ⟩
  obtain ⟨G, hG, hRestart⟩ := exists_roughMildFirstJet_shifted_nondivergence
    hκ hT hT₁ hb hu₀ f J hJ hJc A Q hA hQ P hP hF ha hat.le ht.2
  have hLen : t - a = t / 2 := by dsimp [a]; ring
  have hLen₁ : t - a ≤ 1 := by linarith [ht.2.trans hT₁, ha.le]
  have hBound (s : I) : ‖G i s‖ ≤ 2 * L * ‖P' s‖ + K * (t / 2) ^ (-(1 + κ)) := by
    have hWin : (τ s : ℝ) ∈ Icc (t / 2) t := by
      constructor
      · change a ≤ a + (s : ℝ)
        exact le_add_of_nonneg_right s.property.1
      · change a + (s : ℝ) ≤ t
        linarith [s.property.2]
    rw [hG]
    exact norm_firstJetNondivergence_force_le hL
      (mul_nonneg hK (Real.rpow_nonneg ha.le _)) _ _ _
      (hDrift (τ s) hWin) (hResidual (τ s) hWin)
  have hSmall' : C * (t - a) ^ (1 / 2 : ℝ) * (2 * L) ≤ 1 / 2 := by rwa [hLen]
  have hTerm := hEstimate (sub_pos.mpr hat) hLen₁ (mul_nonneg zero_le_two hL)
    (mul_nonneg hK (Real.rpow_nonneg ha.le _)) hSmall' P' (G i) hBound (hRestart i)
  let s₀ : I := ⟨0, le_rfl, sub_nonneg.mpr hat.le⟩
  let s₁ : I := ⟨t - a, sub_nonneg.mpr hat.le, le_rfl⟩
  have hz : τ s₀ = ⟨a, haT⟩ := Subtype.ext (add_zero a)
  have he : τ s₁ = ⟨t, ht⟩ := Subtype.ext (by change a + (t - a) = t; ring)
  change (t - a) ^ (1 / 2 : ℝ) * ‖P i (τ s₁)‖ ≤
    2 * C * (‖(P i (τ s₀)).1.1‖ + (t - a) * (K * (t / 2) ^ (-(1 + κ)))) at hTerm
  rw [he, hz, hLen] at hTerm
  apply weightedSecondJet_le_of_halfTime_restart C m K _ t κ hC hm hK ht.1 hκ.le hκ₁
  rw [Real.sqrt_eq_rpow, mul_assoc (t / 2) K]
  exact hTerm.trans (mul_le_mul_of_nonneg_left
    (add_le_add (hStart ⟨a, haT⟩ rfl) le_rfl) (mul_nonneg zero_le_two hC))

end WeightedHalfWindow
end HalfWindowRestart

section SmallDrift

/-- A final half-window makes the value drift small enough for terminal
heat smoothing, using the given bound on the weighted first jet. -/
theorem exists_halfTime_restart_drift_small (C κ b c M : ℝ) (hC : 0 ≤ C) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hM : 0 ≤ M) :
    ∃ t0 : ℝ, 0 < t0 ∧ ∀ t : ℝ, 0 < t → t ≤ t0 →
      C * Real.sqrt (t / 2) * 2 * (b + c * M * (t / 2) ^ (-(κ / 2))) ≤ 1 / 2 := by
  set e : ℝ := (1 - κ) / 2 with he
  have he0 : 0 < e := by rw [he]; linarith
  have he1 : e ≤ 1 / 2 := by rw [he]; linarith
  set K : ℝ := C * (b + c * M) with hK
  have hK0 : 0 ≤ K := by positivity
  set δ : ℝ := (4 * K + 1)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨2 * δ ^ (1 / e), by positivity, fun t ht htle => ?_⟩
  set s : ℝ := t / 2 with hs
  have hs0 : 0 < s := by positivity
  have hss : s ≤ δ ^ (1 / e) := by rw [hs]; linarith
  have hs1 : s ≤ 1 := hss.trans (Real.rpow_le_one hδ0.le hδ1 (by positivity))
  have hse : s ^ e ≤ δ := by
    calc s ^ e ≤ (δ ^ (1 / e)) ^ e := Real.rpow_le_rpow hs0.le hss he0.le
      _ = δ := by rw [← Real.rpow_mul hδ0.le]; field_simp; simp
  have hsq : Real.sqrt s ≤ s ^ e := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hs0 hs1 he1
  have hneg : s ^ (-(κ / 2)) * Real.sqrt s ≤ s ^ e := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs0]
    apply le_of_eq; congr 1; rw [he]; ring
  have key : C * Real.sqrt s * 2 * (b + c * M * s ^ (-(κ / 2)))
      = 2 * C * b * Real.sqrt s + 2 * C * c * M * (s ^ (-(κ / 2)) * Real.sqrt s) := by ring
  rw [key]
  have h1 : 2 * C * b * Real.sqrt s ≤ 2 * C * b * s ^ e :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have h2 : 2 * C * c * M * (s ^ (-(κ / 2)) * Real.sqrt s) ≤ 2 * C * c * M * s ^ e :=
    mul_le_mul_of_nonneg_left hneg (by positivity)
  have h3 : 2 * C * b * s ^ e + 2 * C * c * M * s ^ e = 2 * K * s ^ e := by rw [hK]; ring
  have h4 : 2 * K * s ^ e ≤ 2 * K * δ := mul_le_mul_of_nonneg_left hse (by positivity)
  have h5 : 4 * K * δ ≤ 1 := by
    rw [hδ]; rw [← div_eq_mul_inv]; rw [div_le_one (by positivity)]; linarith
  linarith
end SmallDrift

section ZeroTraceExtension

variable {E : Type*} [NormedAddCommGroup E]

/-- Extend a positive-time path whose norm tends to zero by its zero trace. -/
theorem exists_continuous_zeroTrace_of_tendsto_norm
    {T : ℝ} (hT : 0 ≤ T) (F : C(Ioc (0 : ℝ) T, E))
    (hF : Tendsto (fun s : Ioc (0 : ℝ) T => ‖F s‖)
      (comap (Subtype.val : Ioc (0 : ℝ) T → ℝ) (𝓝 0)) (𝓝 0)) :
    ∃ U : C(Icc (0 : ℝ) T, E), U ⟨0, le_rfl, hT⟩ = 0 ∧
      ∀ t : Ioc (0 : ℝ) T, U ⟨t, t.property.1.le, t.property.2⟩ = F t := by
  let I := Icc (0 : ℝ) T
  let V (t : I) : E := if ht : 0 < (t : ℝ) then F ⟨t, ht, t.property.2⟩ else 0
  have hV₀ : V ⟨0, le_rfl, hT⟩ = 0 := by simp [V]
  have hV (t : Ioc (0 : ℝ) T) : V ⟨t, t.property.1.le, t.property.2⟩ = F t := by
    simp only [V, dite_eq_left t.property.1]
  refine ⟨⟨V, continuous_iff_continuousAt.2 fun t => ?_⟩, hV₀, hV⟩
  by_cases ht : 0 < (t : ℝ)
  · let J := {z : I | 0 < (z : ℝ)}
    have hJ : IsOpen J := isOpen_Ioi.preimage continuous_subtype_val
    have hC : ContinuousOn V J := by
      rw [continuousOn_iff_continuous_domRestrict]
      let ι (z : J) : Ioc (0 : ℝ) T := ⟨z.1, z.2, z.1.property.2⟩
      have hι : Continuous ι := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      apply (F.continuous.comp hι).congr
      intro z
      change F (ι z) = V z.1
      dsimp only [V]
      rw [dite_eq_left (show 0 < ((z.1 : I) : ℝ) from z.2)]
    exact hC.continuousAt (hJ.mem_nhds ht)
  · have ht₀ : (t : ℝ) = 0 := le_antisymm (le_of_not_gt ht) t.property.1
    have ht' : t = ⟨0, le_rfl, hT⟩ := Subtype.ext ht₀
    rw [ht', ContinuousAt, hV₀]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hSmall := Metric.tendsto_nhds.1 hF ε hε
    have hE : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ),
        ∀ t : Ioc (0 : ℝ) T, (t : ℝ) = s → dist ‖F t‖ 0 < ε :=
      Filter.eventually_comap.1 hSmall
    have hpre := (continuous_subtype_val.continuousAt
      (x := (⟨0, le_rfl, hT⟩ : I))).tendsto.eventually hE
    filter_upwards [hpre] with r hr
    by_cases hpos : 0 < (r : ℝ)
    · simpa only [V, dite_eq_left hpos] using hr ⟨r, hpos, r.property.2⟩ rfl
    · simpa only [V, dite_eq_right hpos, norm_zero, dist_self] using hε
end ZeroTraceExtension

section ActualSecondJetTrace

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "E" => OneFormVal 𝔤

noncomputable local instance roughSecondJetTraceJetSpace :
    NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1
noncomputable local instance roughSecondJetTraceEndomorphismNorm : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
noncomputable local instance roughSecondJetTraceEndomorphismNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)
noncomputable local instance roughSecondJetTraceDirectionNorm :
    NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
noncomputable local instance roughSecondJetTraceDirectionNormedSpace :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

private theorem norm_torusFirstJetPartialCLM_le_of_weighted_value {κ s m : ℝ}
    (hs : 0 < s) (hm : 0 ≤ m) (J : torusC1Submodule E)
    (hJ : ‖roughJetWeight (κ / 2) s J‖ ≤ m) (i : Fin 2) :
    ‖torusFirstJetPartialCLM i J‖ ≤ m * s ^ (-((1 + κ) / 2)) := by
  apply (ContinuousMap.norm_le _ (mul_nonneg hm (Real.rpow_nonneg hs.le _))).mpr
  intro x
  rw [torusFirstJetPartialCLM_apply]
  have hW := (pointwise_le_of_norm_roughJetWeight_le hs.le J hJ x).2 i
  rw [show κ / 2 + 1 / 2 = (1 + κ) / 2 by ring] at hW
  exact rpow_mul_le_unweight hs hW

private theorem exists_backgroundRoughMild_weightedSecondJet_bound_near_zero
    (S : YMHSetting n 𝔤 V) {κ T T₀ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (hT : 0 < T) (hT₀ : 0 < T₀) (hTT₀ : T ≤ T₀) (hT₁ : T₀ ≤ 1)
    {B : ℝ → Torus2 → E} (hB : IsYMFlowOn S (Icc 0 T₀) B)
    {u₀ : TestDual E} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (U : C(Icc (0 : ℝ) T, TorusJetFields E))
    (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (J : Icc (0 : ℝ) T → torusC1Submodule E)
    (hU₀ : U ⟨0, le_rfl, hT.le⟩ = 0)
    (hU : ∀ t, U t = roughJetWeight (κ / 2) t (J t))
    (P : Fin 2 → C(Ioc (0 : ℝ) T, torusC1Submodule E))
    (hP : ∀ i (s : Ioc (0 : ℝ) T), (P i s).1.1 =
      torusFirstJetPartialCLM i (J (projIcc 0 T hT.le s)))
    (hMild : ∀ (s : Ioc (0 : ℝ) T) x,
      let z : Icc (0 : ℝ) T := ⟨s, s.2.1.le, s.2.2⟩
      ((s : ℝ) ^ (-(κ + 1 / 2)) • f z) x =
        backgroundFlatForcing S (B s) (J z).1.1 x ∧
      (J z).1.1 x = heatFlow s u₀ x + (roughFlatJetDuhamel hT.le (κ + 1 / 2) f s).1.1 x) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ Γ : C(ℝ, ℝ), Γ 0 = 0 ∧
      ∀ (s : Ioc (0 : ℝ) T), (s : ℝ) ≤ t₀ → ∀ i : Fin 2,
        (s : ℝ) ^ (1 + κ / 2) * ‖P i s‖ ≤ Γ s := by
  let j (s : ℝ) := J (projIcc 0 T hT.le s)
  let b := κ + 1 / 2
  let : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let M := ‖U‖
  have hb : b < 1 := by dsimp only [b]; linarith
  have hκ₁ : κ < 1 := by linarith
  have hJc := continuous_roughMildFirstJet U J hU
  obtain ⟨A, Q, hA, hQ, hAQ⟩ := exists_backgroundDriftPotentialFirstJets S hT.le hT₀ hTT₀ hB J hJc
  have hAeq (s : Ioc (0 : ℝ) T) (k : Fin 2) :
      ((A k s).1.1 : Torus2 → E →L[ℝ] E) = backgroundDriftField S (B s) (j s).1.1 k :=
    funext fun x => (hAQ s s.2 x).1 k
  have hQeq (s : Ioc (0 : ℝ) T) :
      ((Q s).1.1 : Torus2 → E) = backgroundPotentialField S (B s) (j s).1.1 :=
    funext fun x => (hAQ s s.2 x).2
  have hF (s : Ioc (0 : ℝ) T) :
      roughHeatUnweight hT.le b f s =
        (∑ k, torusFieldApply (A k s).1.1 (P k s).1.1) + (Q s).1.1 := by
    apply ContinuousMap.ext
    intro x
    have hs := Ioc_subset_Icc_self s.2
    have hForce : roughHeatUnweight hT.le b f s x =
        backgroundFlatForcing S (B s) (j s).1.1 x := by
      change ((s : ℝ) ^ (-b) • IccExtend hT.le f s) x = _
      rw [IccExtend_of_mem hT.le f hs]
      dsimp only [j]
      rw [projIcc_of_mem hT.le hs]
      exact (hMild s x).1
    rw [hForce, backgroundFlatForcing_eq_drift_add_potential, ContinuousMap.add_apply,
      ContinuousMap.sum_apply, (hAQ s s.2 x).2]
    apply congrArg (fun y : E => y + backgroundPotentialField S (B s) (j s).1.1 x)
    apply Finset.sum_congr rfl
    intro k _
    change _ = (A k s).1.1 x ((P k s).1.1 x)
    rw [(hAQ s s.2 x).1 k, hP, torusFirstJetPartialCLM_apply]
  obtain ⟨C, hC, hEstimate⟩ := exists_weighted_secondJet_le_of_roughMildFirstJet
    hκ hκ₁.le hT.le (hTT₀.trans hT₁) hb hu₀ f J (fun s x => (hMild s x).2) hJc A Q hA hQ P hP hF
  obtain ⟨b₀, L₀, hb₀, hL₀, hInputs⟩ :=
    exists_background_firstJet_window_inputs S hκ.le hκ₁.le hT₀ hT₁ hB
  obtain ⟨K, hK, hInputs'⟩ := hInputs M (norm_nonneg U)
  obtain ⟨t₀, ht₀, hSmall⟩ := exists_halfTime_restart_drift_small C κ b₀ L₀ M hC hκ.le hκ₁
    hb₀ hL₀ (norm_nonneg U)
  let m (t : ℝ) := ‖U (projIcc 0 T hT.le (t / 2))‖
  let Γ (t : ℝ) := 8 * C * (m t + t ^ ((1 - κ) / 2) * K)
  have hmNonneg (t : ℝ) : 0 ≤ m t := norm_nonneg (U (projIcc 0 T hT.le (t / 2)))
  have hm : Continuous m :=
    (U.continuous.comp (continuous_projIcc.comp (continuous_id.div_const 2))).norm
  have hm₀ : m 0 = 0 := by
    dsimp only [m]
    rw [zero_div, projIcc_of_mem hT.le (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.le⟩), hU₀,
      norm_zero]
  have hΓc : Continuous Γ := continuous_const.mul
    (hm.add ((Real.continuous_rpow_const (show 0 ≤ (1 - κ) / 2 by linarith)).mul continuous_const))
  have hΓ₀ : Γ 0 = 0 := by
    simp only [Γ, hm₀, Real.zero_rpow (show (1 - κ) / 2 ≠ 0 by linarith), zero_mul, add_zero,
      mul_zero]
  have hwgt (s : Ioc (0 : ℝ) T) :
      roughJetWeight (κ / 2) s (j s) = U (projIcc 0 T hT.le s) := by
    have hs := Ioc_subset_Icc_self s.2
    simpa only [j, projIcc_of_mem hT.le hs] using (hU ⟨s, hs⟩).symm
  have hEst (t : Ioc (0 : ℝ) T) (htt : (t : ℝ) ≤ t₀) (i : Fin 2) :
      (t : ℝ) ^ (1 + κ / 2) * ‖P i t‖ ≤ Γ t := by
    let a : ℝ := (t : ℝ) / 2
    let L := b₀ + L₀ * M * a ^ (-(κ / 2))
    have ha : 0 < a := half_pos t.2.1
    have hL : 0 ≤ L := by dsimp only [L, M]; positivity
    have hMono (s : ℝ) (hs : a ≤ s) (p : ℝ) (hp : p ≤ 0) : s ^ p ≤ a ^ p :=
      Real.rpow_le_rpow_of_nonpos ha hs hp
    have hBounds (s : Ioc (0 : ℝ) T) (x : Torus2) := by
      have hs : (s : ℝ) ∈ Ioc 0 T₀ := ⟨s.2.1, s.2.2.trans hTT₀⟩
      have hJet : ‖roughJetWeight (κ / 2) s (j s)‖ ≤ M := by
        rw [hwgt]
        exact U.norm_coe_le_norm _
      exact hInputs' s hs (j s) hJet x
    have hSm : C * ((t : ℝ) / 2) ^ (1 / 2 : ℝ) * (2 * L) ≤ 1 / 2 := by
      rw [← Real.sqrt_eq_rpow, ← mul_assoc]
      exact hSmall t t.2.1 htt
    apply hEstimate t.2 i L (m t) K hL (hmNonneg t) hK hSm
    · intro s hs k x
      rw [show (A k s).1.1 x = backgroundDriftField S (B s) (j s).1.1 k x from
        congrFun (hAeq s k) x]
      exact ((hBounds s x).1 k).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hMono s hs.1 _ (by linarith)) (by dsimp only [M]; positivity)))
    · intro s hs x
      have hResidual :
          ((∑ k, torusFieldApply (torusFirstJetPartialCLM i (A k s)) (P k s).1.1) +
            torusFirstJetPartialCLM i (Q s)) x =
          (∑ k : Fin 2, (torusPartial i (backgroundDriftField S (B s) (j s).1.1 k) x)
            (torusPartial k (j s).1.1 x)) +
            torusPartial i (backgroundPotentialField S (B s) (j s).1.1) x := by
        rw [ContinuousMap.add_apply, ContinuousMap.sum_apply, torusFirstJetPartialCLM_apply, hQeq]
        apply congrArg
          (fun v : E => v + torusPartial i (backgroundPotentialField S (B s) (j s).1.1) x)
        apply Finset.sum_congr rfl
        intro k _
        change (torusFirstJetPartialCLM i (A k s) x) ((P k s).1.1 x) = _
        simp only [hP, torusFirstJetPartialCLM_apply, hAeq, j]
      rw [hResidual]
      exact ((hBounds s x).2 i).trans (mul_le_mul_of_nonneg_left
        (hMono s hs.1 _ (by linarith)) hK)
    · intro s hs
      have hJet : ‖roughJetWeight (κ / 2) s (j s)‖ ≤ m t := by
        rw [hwgt, hs]
      rw [hP]
      change ‖torusFirstJetPartialCLM i (j s)‖ ≤ _
      have hStart : ‖torusFirstJetPartialCLM i (j s)‖ ≤ m t * (s : ℝ) ^ (-((1 + κ) / 2)) :=
        norm_torusFirstJetPartialCLM_le_of_weighted_value (κ := κ) (s := (s : ℝ)) (m := m t)
          s.2.1 (hmNonneg t) (j s) hJet i
      simpa only [hs] using hStart
  exact ⟨t₀, ht₀, ⟨Γ, hΓc⟩, hΓ₀, hEst⟩

/-- The same first-jet paths of a background-relative rough mild field have
continuous critically weighted second jets with zero trace. -/
theorem exists_backgroundRoughMild_weightedSecondJet_zeroTrace
    (S : YMHSetting n 𝔤 V) {κ T T₀ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (hT : 0 < T) (hT₀ : 0 < T₀) (hTT₀ : T ≤ T₀) (hT₁ : T₀ ≤ 1)
    {B : ℝ → Torus2 → E} (hB : IsYMFlowOn S (Icc 0 T₀) B)
    {u₀ : TestDual E} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (U : C(Icc (0 : ℝ) T, TorusJetFields E))
    (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (J : Icc (0 : ℝ) T → torusC1Submodule E)
    (hU₀ : U ⟨0, le_rfl, hT.le⟩ = 0)
    (hU : ∀ t, U t = roughJetWeight (κ / 2) t (J t))
    (P : Fin 2 → C(Ioc (0 : ℝ) T, torusC1Submodule E))
    (hP : ∀ i (s : Ioc (0 : ℝ) T), (P i s).1.1 =
      torusFirstJetPartialCLM i (J (projIcc 0 T hT.le s)))
    (hMild : ∀ (s : Ioc (0 : ℝ) T) x,
      let z : Icc (0 : ℝ) T := ⟨s, s.2.1.le, s.2.2⟩
      ((s : ℝ) ^ (-(κ + 1 / 2)) • f z) x =
        backgroundFlatForcing S (B s) (J z).1.1 x ∧
      (J z).1.1 x = heatFlow s u₀ x + (roughFlatJetDuhamel hT.le (κ + 1 / 2) f s).1.1 x) :
    ∃ Y : Fin 2 → C(Icc (0 : ℝ) T, torusC1Submodule E),
      (∀ i, Y i ⟨0, le_rfl, hT.le⟩ = 0) ∧
      ∀ i (s : Ioc (0 : ℝ) T), Y i ⟨s, s.2.1.le, s.2.2⟩ =
        (s : ℝ) ^ (1 + κ / 2) • P i s := by
  obtain ⟨t₀, ht₀, Γ, hΓ₀, hEst⟩ := exists_backgroundRoughMild_weightedSecondJet_bound_near_zero
    S hκ hκ' hT hT₀ hTT₀ hT₁ hB hu₀ U f J hU₀ hU P hP hMild
  let μ := comap (Subtype.val : Ioc (0 : ℝ) T → ℝ) (𝓝 0)
  have hVal : Tendsto (Subtype.val : Ioc (0 : ℝ) T → ℝ) μ (𝓝 0) := Filter.tendsto_comap
  have hLim : Tendsto (fun s : Ioc (0 : ℝ) T => Γ s) μ (𝓝 0) := by
    have h := Γ.continuous.tendsto 0
    rw [hΓ₀] at h
    exact h.comp hVal
  have hEv : ∀ᶠ s : Ioc (0 : ℝ) T in μ, (s : ℝ) ≤ t₀ :=
    hVal.eventually ((eventually_lt_nhds ht₀).mono fun _ ht => ht.le)
  let F (i : Fin 2) : C(Ioc (0 : ℝ) T, torusC1Submodule E) :=
    ⟨fun s => (s : ℝ) ^ (1 + κ / 2) • P i s,
      ((Real.continuous_rpow_const (by positivity)).comp
        continuous_subtype_val).smul (P i).continuous⟩
  have hEach (i : Fin 2) := exists_continuous_zeroTrace_of_tendsto_norm hT.le (F i)
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hEv.mono fun s hs => by
        change ‖(s : ℝ) ^ (1 + κ / 2) • P i s‖ ≤ Γ s
        refine (norm_smul_le _ _).trans ?_
        rw [Real.norm_of_nonneg (Real.rpow_nonneg s.2.1.le _)]
        exact hEst s hs i) hLim)
  choose Y hY₀ hY using hEach
  exact ⟨Y, hY₀, hY⟩

end ActualSecondJetTrace

end YangMillsGlobal

end
