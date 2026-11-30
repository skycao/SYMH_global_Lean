/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffQuadraticMean
public import YangMillsGlobal.Stochastic.CutoffQuadraticSolNorm

import YangMillsGlobal.Stochastic.DerivativeDuhamelWickTime
import YangMillsGlobal.Stochastic.CylindricalKernelMeasurability
import YangMillsGlobal.Stochastic.CylindricalKernelChaining
import YangMillsGlobal.Stochastic.CylindricalTimeLocalization
import YangMillsGlobal.Stochastic.TestedWickCutoff
import YangMillsGlobal.Stochastic.WickBandSum
import YangMillsGlobal.LocalTheory.SchauderKernelRows
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.SpaceTimeWordCalculus
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Spacetime Wick contractions of the quadratic Duhamel fields -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

private theorem integral_mul_wick_row_sums
    {a b Z : Type*} [Fintype a] [Fintype b] [MeasurableSpace Z]
    {ν : Measure Z} [SFinite ν] (c : a → ℝ) (d : b → ℝ)
    (f g : a → Z → ℝ) (F G : b → Z → ℝ)
    (hf : ∀ i j, Integrable (fun z => f i z * F j z) ν)
    (hg : ∀ i j, Integrable (fun z => g i z * G j z) ν) :
    let B (z : Z × Z) := ∑ i, c i * (f i z.1 * g i z.2)
    let A (z : Z × Z) := ∑ j, d j * (F j z.1 * G j z.2)
    Integrable (fun z => B z * A z) (ν.prod ν) ∧
      (∫ z, B z * A z ∂ν.prod ν) = ∑ i, ∑ j, c i * (d j *
        ((∫ z, f i z * F j z ∂ν) * (∫ z, g i z * G j z ∂ν))) := by
  classical
  intro B A
  let K (i : a) (j : b) (z : Z × Z) :=
    (c i * d j) * ((f i z.1 * F j z.1) * (g i z.2 * G j z.2))
  have hK (i : a) (j : b) : Integrable (K i j) (ν.prod ν) :=
    ((hf i j).mul_prod (hg i j)).const_mul _
  have he (z : Z × Z) : B z * A z = ∑ i, ∑ j, K i j z := by
    simp only [B, A, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by dsimp [K]; ring
  refine ⟨(integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hK i j))).congr
    (ae_of_all _ fun z => (he z).symm), ?_⟩
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hK i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hK i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [K]
  rw [integral_const_mul, integral_prod_mul (fun z => f i z * F j z) (fun z => g i z * G j z)]
  ring

section WickCovariance

variable {Y Ω Z a : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] [Fintype a]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
  {W : Ω → ℝ → TestDual Y} {ν : Measure Z} [SFinite ν]

/-- Internal. The covariance of finite centered Wiener pair sums is the sum of the two
noise-space kernel pairings, with the same measures in the direct and swapped terms. -/
theorem cutoffQuadratic_wickCovariance_eq_integral (hW : IsCylindricalWiener ℱ P W)
    (F₁ F₂ G₁ G₂ : a → cylindricalIntervalClosure Y)
    (f₁ f₂ g₁ g₂ : a → Z → ℝ) (c d : a × a → ℝ)
    (hF₁ : ∀ i, MemLp (f₁ i) 2 ν) (hF₂ : ∀ i, MemLp (f₂ i) 2 ν)
    (hG₁ : ∀ i, MemLp (g₁ i) 2 ν) (hG₂ : ∀ i, MemLp (g₂ i) 2 ν)
    (h₁₁ : ∀ i j, inner ℝ (F₁ i) (G₁ j) = ∫ z, f₁ i z * g₁ j z ∂ν)
    (h₁₂ : ∀ i j, inner ℝ (F₁ i) (G₂ j) = ∫ z, f₁ i z * g₂ j z ∂ν)
    (h₂₁ : ∀ i j, inner ℝ (F₂ i) (G₁ j) = ∫ z, f₂ i z * g₁ j z ∂ν)
    (h₂₂ : ∀ i j, inner ℝ (F₂ i) (G₂ j) = ∫ z, f₂ i z * g₂ j z ∂ν) :
    let B (z : Z × Z) := ∑ i : a × a, c i * (f₁ i.1 z.1 * f₂ i.2 z.2)
    let A (z : Z × Z) := ∑ j : a × a, d j * (g₁ j.1 z.1 * g₂ j.2 z.2)
    Integrable (fun z => B z * (A z + A z.swap)) (ν.prod ν) ∧
    inner ℝ (∑ i : a × a, c i • hW.centeredPairLp (F₁ i.1) (F₂ i.2))
      (∑ j : a × a, d j • hW.centeredPairLp (G₁ j.1) (G₂ j.2)) =
        ∫ z, B z * (A z + A z.swap) ∂ν.prod ν := by
  classical
  intro B A
  have hs (z : Z × Z) : A z.swap = ∑ j : a × a, d j * (g₂ j.2 z.1 * g₁ j.1 z.2) :=
    Finset.sum_congr rfl fun j _ => congrArg (d j * ·) (mul_comm _ _)
  obtain ⟨hD, hDE⟩ := integral_mul_wick_row_sums c d (fun i => f₁ i.1) (fun i => f₂ i.2)
    (fun j => g₁ j.1) (fun j => g₂ j.2)
    (fun i j => (hF₁ i.1).integrable_mul (hG₁ j.1))
    (fun i j => (hF₂ i.2).integrable_mul (hG₂ j.2))
  obtain ⟨hS, hSE⟩ := integral_mul_wick_row_sums c d (fun i => f₁ i.1) (fun i => f₂ i.2)
    (fun j => g₂ j.2) (fun j => g₁ j.1)
    (fun i j => (hF₁ i.1).integrable_mul (hG₂ j.2))
    (fun i j => (hF₂ i.2).integrable_mul (hG₁ j.1))
  have hD' : Integrable (fun z => B z * A z) (ν.prod ν) := hD
  have hS' : Integrable (fun z => B z * A z.swap) (ν.prod ν) := by simpa only [hs] using hS
  have hAdd : Integrable (fun z => B z * A z + B z * A z.swap) (ν.prod ν) := hD'.add hS'
  refine ⟨by simpa only [mul_add] using hAdd, ?_⟩
  simp_rw [mul_add, integral_add hD' hS', hs]
  rw [show (∫ z, B z * A z ∂ν.prod ν) = _ from hDE,
    show (∫ z, B z * _ ∂ν.prod ν) = _ from hSE, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, inner_centeredPairLp_eq,
    h₁₁, h₁₂, h₂₁, h₂₂, mul_add, Finset.sum_add_distrib]

end WickCovariance

section Continuity

variable {U Z Ω : Type*} [TopologicalSpace U] [FirstCountableTopology U] [MeasurableSpace U]
  [MeasurableSpace Z] [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure Z} [IsFiniteMeasure ν]

/-- Internal. A bounded noise kernel, continuous in the source parameter, realizes a
continuous family of second-chaos classes through its two covariance pairings. -/
theorem continuous_cutoffQuadraticWick_of_covariance
    {X : U → Lp ℝ 2 P} {B : U → Z × Z → ℝ}
    (hB : StronglyMeasurable (Function.uncurry B)) (hc : ∀ z, Continuous (fun u => B u z))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ u z, ‖B u z‖ ≤ C)
    (hCov : ∀ u v, inner ℝ (X u) (X v) =
      ∫ z, B u z * (B v z + B v z.swap) ∂ν.prod ν) : Continuous X := by
  let K (u v : U) := inner ℝ (X u) (X v)
  have hK {f g : U → U} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun u => K (f u) (g u)) := by
    apply continuous_iff_continuousAt.2
    intro u
    change Tendsto (fun v => K (f v) (g v)) (𝓝 u) (𝓝 (K (f u) (g u)))
    simp only [K, hCov]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : Z × Z => C * (C + C))
    · apply Eventually.of_forall
      intro v
      have hS (x : U) : StronglyMeasurable (B x) := by
        have hm : Measurable (fun z : Z × Z => (x, z)) := measurable_const.prodMk measurable_id
        exact hB.comp_measurable hm
      exact ((hS (f v)).mul ((hS (g v)).add
        ((hS (g v)).comp_measurable measurable_swap))).aestronglyMeasurable
    · exact Eventually.of_forall fun v => ae_of_all _ fun z => by
        rw [norm_mul]
        exact mul_le_mul (hb (f v) z) ((norm_add_le _ _).trans
          (add_le_add (hb (g v) z) (hb (g v) z.swap))) (norm_nonneg _) hC
    · exact integrable_const _
    · exact ae_of_all _ fun z => (((hc z).comp hf).mul
        (((hc z).comp hg).add ((hc z.swap).comp hg))).tendsto u
  apply continuous_iff_continuousAt.2
  intro u
  have hEq (v : U) : ‖X v - X u‖ ^ 2 = K v v - K v u - K u v + K u u := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    dsimp only [K]
    ring
  have hCont : Continuous (fun v => K v v - K v u - K u v + K u u) :=
    (((hK continuous_id continuous_id).sub (hK continuous_id continuous_const)).sub
      (hK continuous_const continuous_id)).add continuous_const
  have hdist : Continuous (fun v => dist (X v) (X u)) := by
    apply (Real.continuous_sqrt.comp hCont).congr
    intro v
    change Real.sqrt (K v v - K v u - K u v + K u u) = _
    rw [← hEq, dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  change Tendsto X (𝓝 u) (𝓝 (X u))
  exact tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_self] using hdist.tendsto u)

end Continuity

section Centering

variable {U Z Y Ω : Type*} [TopologicalSpace U] [SecondCountableTopology U]
  [MeasurableSpace U] [OpensMeasurableSpace U]
  [MeasurableSpace Z] [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {μ : Measure U} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
  {W : Ω → ℝ → TestDual Y}

/-- Internal. A joint raw field may be centered after integration. Its centered moment
is controlled by the square of the integrated two-noise contraction. -/
theorem cutoffQuadratic_integral_centered_eLpNorm_le (hW : IsCylindricalWiener ℱ P W)
    {X : U × Ω → ℝ} (hX : StronglyMeasurable X)
    {V : U → Lp ℝ 2 P} (hChaos : ∀ u, V u ∈ hW.secondChaos)
    {D : ℝ} (hD : ∀ u, ‖∫ ω, X (u, ω) ∂P‖ ≤ D)
    (hRep : ∀ u, (fun ω => X (u, ω) - ∫ ξ, X (u, ξ) ∂P) =ᵐ[P] V u)
    {B : U → Z × Z → ℝ} (hB : StronglyMeasurable (Function.uncurry B))
    (hc : ∀ z, Continuous (fun u => B u z)) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ u z, ‖B u z‖ ≤ C)
    (hCov : ∀ u v, inner ℝ (V u) (V v) =
      ∫ z, B u z * (B v z + B v z.swap) ∂ν.prod ν) :
    let A (z : Z × Z) := ∫ u, B u z ∂μ
    let J (ω : Ω) := ∫ u, X (u, ω) ∂μ
    Integrable X (μ.prod P) ∧ (∀ᵐ ω ∂P, Integrable (fun u => X (u, ω)) μ) ∧
      Integrable (fun z => A z ^ 2) (ν.prod ν) ∧ Integrable J P ∧
      ∀ p : ℝ, 1 ≤ p →
        eLpNorm (fun ω => J ω - ∫ ξ, J ξ ∂P) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (24 * p * Real.sqrt (2 * ∫ z, A z ^ 2 ∂ν.prod ν)) := by
  intro A J
  have hV := continuous_cutoffQuadraticWick_of_covariance hB hc hC hBound hCov
  let R := C * (C + C) * (ν.prod ν).real univ
  have hVb (u : U) : ‖V u‖ ≤ Real.sqrt R := by
    have hq : ‖V u‖ ^ 2 ≤ R := by
      rw [← real_inner_self_eq_norm_sq, hCov u u]
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le_const
      refine ae_of_all _ fun z => ?_
      rw [norm_mul]
      exact mul_le_mul (hBound u z) ((norm_add_le _ _).trans
        (add_le_add (hBound u z) (hBound u z.swap))) (norm_nonneg _) hC
    exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg ‖V u‖).trans hq)).2 hq
  have hVi : Integrable V μ := (integrable_const (Real.sqrt R)).mono'
    hV.stronglyMeasurable.aestronglyMeasurable (ae_of_all _ hVb)
  let m (u : U) := ∫ ω, X (u, ω) ∂P
  let H (p : U × Ω) := X p - m p.1
  have hm := hX.integral_prod_right' (ν := P)
  have hH : StronglyMeasurable H := hX.sub (hm.comp_measurable measurable_fst)
  obtain ⟨hHi, _, hA, hMom⟩ := cutoffQuadratic_integral_eLpNorm_le_of_wickKernel
    hW hVi (ae_of_all _ hChaos) hH.measurable (ae_of_all _ hRep) hB hC hBound hCov
  have hmi : Integrable m μ :=
    (integrable_const D).mono' hm.aestronglyMeasurable (ae_of_all _ hD)
  have hXi : Integrable X (μ.prod P) := by
    have hmprod : Integrable (fun p : U × Ω => m p.1) (μ.prod P) :=
      hmi.comp_fst P
    exact (hHi.add hmprod).congr (ae_of_all _ fun z => sub_add_cancel (X z) (m z.1))
  refine ⟨hXi, hXi.prod_left_ae, hA, hXi.integral_prod_right, fun p hp => ?_⟩
  have hMean : (∫ ω, J ω ∂P) = ∫ u, m u ∂μ :=
    (integral_integral_swap (f := fun u ω => X (u, ω)) hXi).symm
  have heq : (fun ω => J ω - ∫ ξ, J ξ ∂P) =ᵐ[P] fun ω => ∫ u, H (u, ω) ∂μ := by
    filter_upwards [hXi.prod_left_ae] with ω hω
    change (∫ u, X (u, ω) ∂μ) - (∫ ξ, J ξ ∂P) = ∫ u, X (u, ω) - m u ∂μ
    rw [hMean, integral_sub hω hmi]
  rw [eLpNorm_congr_ae heq]
  exact (hMom p hp).2

end Centering

universe u

variable {n : ℕ} {𝔤 V : Type*} {Ω : Type u} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V

/-- Internal. Each actual covariant band word admits a jointly measurable version with
one event of agreement on the positive cylinder. -/
theorem exists_joint_cutoffLinearBand_word (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (m j : ℕ) (w : List (Option (Fin 2))) :
    let D := Ioc (0 : ℝ) I.T ×ˢ (univ : Set Torus2)
    ∃ X : D × Ω → Y, StronglyMeasurable X ∧ ∀ᵐ ω ∂I.P, ∀ z : D,
      X (z, ω) = spaceTimeDerivativeWord (yAct S) I.B I.T
        ((I.D ϰ ω m).ansatz.linear j) w z.1.1 z.1.2 := by
  classical
  intro D
  let D' := Ioc (0 : ℝ) I.T ×ˢ (univ : Set (Fin 2 → ℝ))
  let r (x : Torus2) (i : Fin 2) :=
    ((AddCircle.measurableEquivIoc (2 * Real.pi) (0 : ℝ) (x i)).1 : ℝ)
  have hr : Measurable r := Measurable.of_eval fun i =>
    measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc (2 * Real.pi) 0).measurable.comp
      (measurable_pi_apply i))
  have hπ (x : Torus2) : torusProj (r x) = x := by
    funext i
    exact AddCircle.coe_equivIoc (p := 2 * Real.pi) (a := 0)
  let J (z : D) : D' := ⟨(z.1.1, r z.1.2), z.2.1, mem_univ _⟩
  have hJ : Measurable J := ((measurable_fst.comp measurable_subtype_coe).prodMk
    (hr.comp (measurable_snd.comp measurable_subtype_coe))).subtype_mk
  have hB : LiftSmooth I.T I.B := hI.2.2.2.2.1.1.2.1.1
  obtain ⟨a, ha, k, v, C, hC, hEq⟩ := exists_spaceTimeDerivativeWord_jetExpansion (yAct S) hB w
  let := ha
  let X (i : a) := exists_joint_cutoffLinearJet I hχ hT₀ hκ₁ hI m j (k i) (v i)
  choose P hP hPa using X
  let x (i : a) (p : D × Ω) := C i (J p.1) (P i (p.2, J p.1))
  have hx (i : a) : StronglyMeasurable (x i) := by
    have hc : Continuous (fun z : D' => C i z) :=
      continuousOn_iff_continuous_domRestrict.mp (hC i).continuousOn
    exact (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
      ((hc.stronglyMeasurable.comp_measurable (hJ.comp measurable_fst)).prodMk
        ((hP i).comp_measurable (measurable_snd.prodMk (hJ.comp measurable_fst))))
  refine ⟨∑ i, x i, Finset.stronglyMeasurable_sum _ (fun i _ => hx i), ?_⟩
  obtain ⟨_, _, hL⟩ := ae_cutoffLinearRealizations I hχ hT₀ hκ hκ₁ hI
  filter_upwards [hL, ae_all_iff.2 hPa] with ω hω he z
  have h := hEq _ (hω m j).1 (J z) (J z).2
  rw [show torusProj (J z).1.2 = z.1.2 from hπ _] at h
  rw [Finset.sum_apply, h]
  exact Finset.sum_congr rfl fun i _ => congrArg (C i (J z)) (he i (J z))

/-- Internal. The regulated linear kernel has joint continuity on the positive slab
in the source and terminal variables. -/
theorem continuousOn_cutoffQuadraticInputKernel (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hI : I.Admissible C₀ ϰ T₀)
    (m j : ℕ) (w : List (Option (Fin 2))) :
    ContinuousOn (fun z : (ℝ × Torus2) × (ℝ × Torus2) =>
      cutoffLinearWordKernel I m j w z.2.1 z.2.2 z.1.1 z.1.2)
      ((Ioi 0 ×ˢ univ) ×ˢ (Ioc 0 I.T ×ˢ univ)) := by
  let K := yKernel I.q I.p
  let ρ := rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹)
  let K' (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2) := ρ (t - s) • K s y t x
  have hB : LiftSmooth I.T I.B := hI.2.2.2.2.1.1.2.1.1
  have hK := isPositiveGapSmooth_yKernel hI.2.2.2.2.2.2.1.1 hI.2.2.2.2.2.2.2.2.1
  have hρ : ContDiff ℝ (⊤ : ℕ∞) ρ :=
    hI.2.2.2.1.1.comp (contDiff_const.mul contDiff_id)
  have hK' : IsPositiveGapSmooth K' I.T :=
    (hρ.comp (contDiff_snd.snd.fst.sub contDiff_fst)).contDiffOn.smul hK
  have he (s : ℝ) (y : Torus2) : (fun t x => dyadicKernel K' χ ((2 : ℝ) ^ j) t x s y) =
      (fun t x => lagLocalizedCovariantHeatKernel K I.ρ χ (((2 : ℝ) ^ m)⁻¹)
        ((2 : ℝ) ^ j) t x s y) := by
    funext t x
    simp only [dyadicKernel, dyadicCutoffN, K', ρ, lagLocalizedCovariantHeatKernel,
      smul_smul, mul_comm]
  have hR := continuousOn_cutoffQuadraticTerminalRow (N := (2 : ℝ) ^ j)
    (yAct S) I.B K' hχ hK' hB w
  refine hR.congr fun z _ => ?_
  simp only [cutoffLinearWordKernel, mixedKernelRow, List.replicate_zero, List.map_nil,
    List.nil_append, spaceTimeDerivativeWord]
  exact (congrArg (fun L => spaceTimeDerivativeWord (kernelTerminalAction (yAct S)) I.B
    I.T L w z.2.1 z.2.2) (he z.1.1 z.1.2)).symm

section RowCoordinates

variable {Y₀ : Type*} [NormedAddCommGroup Y₀] [InnerProductSpace ℝ Y₀]
  [FiniteDimensional ℝ Y₀]

/-- Internal. Expanding the two closed rows in an orthonormal basis gives their inner
product as a scalar noise-coordinate integral over the common support. -/
theorem cutoffQuadratic_closedRow_inner_eq_coordinates
    {D : Set (ℝ × Torus2)} (hD : MeasurableSet D)
    [IsFiniteMeasure ((volume : Measure (ℝ × Torus2)).restrict D)]
    {f g : cylindricalIntervalClosure Y₀} {r s : ℝ × Torus2 → Y₀}
    (hf : (f : Lp Y₀ 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume] r)
    (hg : (g : Lp Y₀ 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume] s)
    (hrD : ∀ z ∉ D, r z = 0) (hr : StronglyMeasurable r) (hs : StronglyMeasurable s)
    {C : ℝ} (hCr : ∀ z, ‖r z‖ ≤ C) (hCs : ∀ z, ‖s z‖ ≤ C) :
    let a := Fin (Module.finrank ℝ Y₀)
    let e := stdOrthonormalBasis ℝ Y₀
    let ν := ((volume : Measure (ℝ × Torus2)).restrict D).prod (Measure.count : Measure a)
    let r' (z : (ℝ × Torus2) × a) := inner ℝ (r z.1) (e z.2)
    let s' (z : (ℝ × Torus2) × a) := inner ℝ (s z.1) (e z.2)
    MemLp r' 2 ν ∧ MemLp s' 2 ν ∧ inner ℝ f g = ∫ z, r' z * s' z ∂ν := by
  intro a e ν r' s'
  have he : StronglyMeasurable (e : a → Y₀) := (SimpleFunc.ofFinite (e : a → Y₀)).stronglyMeasurable
  have hMem (k : ℝ × Torus2 → Y₀) (hk : StronglyMeasurable k) (hC : ∀ z, ‖k z‖ ≤ C) :
      MemLp (fun z : (ℝ × Torus2) × a => inner ℝ (k z.1) (e z.2)) 2 ν := by
    apply MemLp.of_bound ((hk.comp_measurable measurable_fst).inner
      (he.comp_measurable measurable_snd)).aestronglyMeasurable C
    exact ae_of_all _ fun z => (abs_real_inner_le_norm _ _).trans (by
      rw [e.norm_eq_one, mul_one]
      exact hC z.1)
  have hr' : MemLp r' 2 ν := hMem r hr hCr
  have hs' : MemLp s' 2 ν := hMem s hs hCs
  refine ⟨hr', hs', ?_⟩
  change inner ℝ (f : Lp Y₀ 2 (volume : Measure (ℝ × Torus2)))
    (g : Lp Y₀ 2 (volume : Measure (ℝ × Torus2))) = _
  have hi : Integrable (fun z => r' z * s' z) ν := hr'.integrable_mul hs'
  rw [L2.inner_def, integral_prod (fun z => r' z * s' z) hi, ← integral_indicator hD]
  apply integral_congr_ae
  filter_upwards [hf, hg] with z h₁ h₂
  rw [h₁, h₂]
  by_cases hz : z ∈ D
  · rw [indicator_of_mem hz, integral_count, ← e.sum_inner_mul_inner (r z) (s z)]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (inner ℝ (r z) (e i) * ·) (real_inner_comm (s z) (e i))
  · rw [indicator_of_notMem hz, hrD z hz, inner_zero_left]

end RowCoordinates

/-- Internal. All regulated words vanish when the source is at or above the
terminal time, since the dyadic lag factor vanishes on a neighborhood. -/
theorem cutoffQuadraticInputKernel_eq_zero_of_terminal_le_source (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (m j : ℕ) (w : List (Option (Fin 2)))
    {t s : ℝ} (ht : t ∈ Ioc 0 I.T) (hst : t ≤ s) (x y : Torus2) :
    cutoffLinearWordKernel I m j w t x s y = 0 := by
  let N := (2 : ℝ) ^ j
  let K (r : ℝ) (z : Torus2) := lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ
    (((2 : ℝ) ^ m)⁻¹) N r z s y
  let A := kernelTerminalAction (yAct S)
  have he : ∀ t ∈ Ioc (0 : ℝ) I.T, N ^ 2 * (t - s) < 1 / 16 → ∀ x,
      spaceTimeDerivativeWord A I.B I.T K w t x = 0 := by
    induction w with
    | nil =>
      intro r _ hr z
      have hzero : χ (N ^ 2 * (r - s)) = 0 := by
        by_contra h
        exact (not_le_of_gt hr) (hχ.2.2.1 h).1
      simp [K, lagLocalizedCovariantHeatKernel, spaceTimeDerivativeWord, hzero]
    | cons a w ih =>
      intro r hr hr' z
      cases a with
      | none =>
        have hCont : Continuous (fun p : ℝ => N ^ 2 * (p - s)) :=
          continuous_const.mul (continuous_id.sub continuous_const)
        have hl : ∀ᶠ p in 𝓝[Ioc 0 I.T] r, N ^ 2 * (p - s) < 1 / 16 :=
          hCont.continuousWithinAt.eventually_lt continuousWithinAt_const hr'
        have h : (fun p => spaceTimeDerivativeWord A I.B I.T K w p z)
            =ᶠ[𝓝[Ioc 0 I.T] r] fun _ => 0 := by
          filter_upwards [eventually_mem_nhdsWithin, hl] with p hp hp'
          exact ih p hp hp' z
        change derivWithin (fun p => spaceTimeDerivativeWord A I.B I.T K w p z)
          (Ioc 0 I.T) r = 0
        rw [h.derivWithin_eq_of_mem hr]
        exact congrFun (derivWithin_const _ _) r
      | some k =>
        change covD A (I.B r) k (spaceTimeDerivativeWord A I.B I.T K w r) z = 0
        rw [show spaceTimeDerivativeWord A I.B I.T K w r = 0 from funext (ih r hr hr')]
        simp [covD, torusPartial]
  have hlt : N ^ 2 * (t - s) < 1 / 16 :=
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) (sub_nonpos.mpr hst)).trans_lt (by norm_num)
  exact he t ht hlt x

/-- Internal. A closed input word can be represented over a common source cylinder
for all terminal times, using the zero extension of its actual kernel. -/
theorem exists_cutoffQuadraticInputRows_on_cylinder (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (m j : ℕ) (w : List (Option (Fin 2))) :
    letI : IsProbabilityMeasure I.P := hI.1
    let D := Ioc (0 : ℝ) I.T ×ˢ (univ : Set Torus2)
    let a := Fin (Module.finrank ℝ Y)
    let e := stdOrthonormalBasis ℝ Y
    let K (u : D) := D.indicator (fun z : ℝ × Torus2 =>
      cutoffLinearWordKernel I m j w u.1.1 u.1.2 z.1 z.2)
    ∃ F : D → a → cylindricalIntervalClosure Y,
      (∀ u i, (F u i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        fun z => (K u z).adjoint (e i)) ∧
      (∀ u, (fun ω => spaceTimeDerivativeWord (yAct S) I.B I.T
        ((I.D ϰ ω m).ansatz.linear j) w u.1.1 u.1.2) =ᵐ[I.P]
        hI.2.1.cylindricalVectorIntegral (F u)) := by
  intro D a e K
  let : IsProbabilityMeasure I.P := hI.1
  have h (u : D) := exists_ae_cutoffLinearWord_rows I hχ hT₀ hκ hκ₁ hI m j w u.2.1 u.1.2
  choose F hF hFu using h
  refine ⟨F, fun u i => ?_, hFu⟩
  filter_upwards [hF u i] with z hz
  rw [hz]
  by_cases hz' : z ∈ Prod.fst ⁻¹' Ioc 0 u.1.1
  · have hzD : z ∈ D := ⟨⟨hz'.1, hz'.2.trans u.2.1.2⟩, mem_univ _⟩
    simp only [cylindricalKernelRowOn, indicator_of_mem hz', cylindricalKernelRow_eq_adjoint,
      K, indicator_of_mem hzD, e]
  · rw [cylindricalKernelRowOn, indicator_of_notMem hz']
    have hz0 : K u z = 0 := by
      by_cases hzD : z ∈ D
      · rw [show K u z = _ from indicator_of_mem hzD _]
        exact cutoffQuadraticInputKernel_eq_zero_of_terminal_le_source I hχ m j w u.2.1
          (le_of_not_ge fun hu => hz' ⟨hzD.1.1, hu⟩) u.1.2 z.2
      · exact indicator_of_notMem hzD _
    simp only [hz0, map_zero, zero_apply]

/-- Internal. The common-cylinder extensions of the input kernels are strongly
measurable jointly and continuous in the terminal point. -/
theorem cutoffQuadraticInputKernel_commonCylinder_regular (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hI : I.Admissible C₀ ϰ T₀)
    (m j : ℕ) (w : List (Option (Fin 2))) :
    let D := Ioc (0 : ℝ) I.T ×ˢ (univ : Set Torus2)
    let K (u : D) := D.indicator (fun z : ℝ × Torus2 =>
      cutoffLinearWordKernel I m j w u.1.1 u.1.2 z.1 z.2)
    StronglyMeasurable (Function.uncurry K) ∧
      ∀ z : ℝ × Torus2, Continuous (fun u : D => K u z) := by
  classical
  intro D K
  let L (p : D × (ℝ × Torus2)) := cutoffLinearWordKernel I m j w p.1.1.1 p.1.1.2 p.2.1 p.2.2
  have hD : MeasurableSet D := measurableSet_Ioc.prod MeasurableSet.univ
  have hL : ContinuousOn L (univ ×ˢ D) := by
    let A (p : D × (ℝ × Torus2)) : (ℝ × Torus2) × (ℝ × Torus2) := (p.2, p.1.1)
    let F (p : (ℝ × Torus2) × (ℝ × Torus2)) :=
      cutoffLinearWordKernel I m j w p.2.1 p.2.2 p.1.1 p.1.2
    have hF : ContinuousOn F ((Ioi 0 ×ˢ univ) ×ˢ D) :=
      continuousOn_cutoffQuadraticInputKernel I hχ hI m j w
    have hA : Continuous A := continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)
    have hm : MapsTo A (univ ×ˢ D) ((Ioi 0 ×ˢ univ) ×ˢ D) :=
      fun p hp => ⟨⟨hp.2.1.1, hp.2.2⟩, p.1.2⟩
    change ContinuousOn (F ∘ A) (univ ×ˢ D)
    exact hF.comp hA.continuousOn hm
  refine ⟨?_, fun z => ?_⟩
  · let : MeasurableSpace (Y →L[ℝ] Y) := borel _
    let : BorelSpace (Y →L[ℝ] Y) := ⟨rfl⟩
    have h := (hL.measurable_piecewise (continuousOn_const (c := (0 : Y →L[ℝ] Y)))
      (MeasurableSet.univ.prod hD)).stronglyMeasurable
    have he : Function.uncurry K = (univ ×ˢ D).piecewise L (fun _ => 0) := by
      funext p
      change K p.1 p.2 = (univ ×ˢ D).piecewise L (fun _ => 0) p
      by_cases hz : p.2 ∈ D
      · have hp : p ∈ univ ×ˢ D := ⟨mem_univ _, hz⟩
        simp only [piecewise, ite_eq_left hp, K, indicator_of_mem hz, L]
      · have hp : p ∉ univ ×ˢ D := fun hp => hz hp.2
        simp only [piecewise, ite_eq_right hp, K, indicator_of_notMem hz]
    rw [he]
    exact h
  · by_cases hz : z ∈ D
    · have hc := hL.comp_continuous (continuous_id.prodMk (continuous_const (y := z)))
        (fun _ => ⟨mem_univ _, hz⟩)
      simpa only [Function.comp_def, id_eq, L, K, indicator_of_mem hz] using hc
    · simpa only [K, indicator_of_notMem hz] using (continuous_const (y := (0 : Y →L[ℝ] Y)))

private theorem bilinear_coordinates_of_adjoints
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a : Type*} [Fintype a] (e : OrthonormalBasis a ℝ E)
    (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (A B : E →L[ℝ] E) (i j : a) :
    β (A (e i)) (B (e j)) = ∑ p : a × a, β (e p.1) (e p.2) *
      (inner ℝ (A.adjoint (e p.1)) (e i) * inner ℝ (B.adjoint (e p.2)) (e j)) := by
  have h (L : E →L[ℝ] E) (s : a) : L (e s) =
      ∑ k, inner ℝ (L.adjoint (e k)) (e s) • e k := by
    simpa only [ContinuousLinearMap.adjoint_inner_left] using (e.sum_repr' (L (e s))).symm
  rw [h A i, h B j, ← Finset.univ_product_univ, Finset.sum_product]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- Internal. The actual centered band products have both spacetime Wick pairings for
the two regulated input kernels on the common cylinder. -/
theorem exists_cutoffQuadratic_inputPair_covariance (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (m N₁ N₂ : ℕ) (k : Fin 2) :
    letI : IsProbabilityMeasure I.P := hI.1
    let D := Ioc (0 : ℝ) I.T ×ˢ (univ : Set Torus2)
    let a := Fin (Module.finrank ℝ Y)
    let ν := ((volume : Measure (ℝ × Torus2)).restrict D).prod (Measure.count : Measure a)
    let e := stdOrthonormalBasis ℝ Y
    let K₁ (u : D) := D.indicator (fun z : ℝ × Torus2 =>
      cutoffLinearWordKernel I m N₁ [] u.1.1 u.1.2 z.1 z.2)
    let K₂ (u : D) := D.indicator (fun z : ℝ × Torus2 =>
      cutoffLinearWordKernel I m N₂ [some k] u.1.1 u.1.2 z.1 z.2)
    ∀ (β : D → Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (C : ℝ),
      (∀ u z, ‖K₁ u z‖ ≤ C) → (∀ u z, ‖K₂ u z‖ ≤ C) →
      let B (u : D) (z : ((ℝ × Torus2) × a) × ((ℝ × Torus2) × a)) :=
        β u (K₁ u z.1.1 (e z.1.2)) (K₂ u z.2.1 (e z.2.2))
      let X (u : D) (ω : Ω) :=
        let L := (I.D ϰ ω m).ansatz.linear
        β u (L N₁ u.1.1 u.1.2) (covD (yAct S) (I.B u.1.1) k (L N₂ u.1.1) u.1.2)
      ∃ V : D → Lp ℝ 2 I.P,
        (∀ u, Integrable (X u) I.P ∧
          ‖∫ ω, X u ω ∂I.P‖ ≤ (∑ p : a × a, ‖β u (e p.1) (e p.2)‖) * (C * C * ν.real univ) ∧
          V u ∈ hI.2.1.secondChaos ∧
          (fun ω => X u ω - ∫ ξ, X u ξ ∂I.P) =ᵐ[I.P] V u) ∧
        ∀ u v, inner ℝ (V u) (V v) = ∫ z, B u z * (B v z + B v z.swap) ∂ν.prod ν := by
  classical
  intro D a ν e K₁ K₂ β C hb₁ hb₂ B X
  let : IsProbabilityMeasure I.P := hI.1
  let W := hI.2.1
  have hD : MeasurableSet D := measurableSet_Ioc.prod MeasurableSet.univ
  let : IsFiniteMeasure ((volume : Measure (ℝ × Torus2)).restrict D) :=
    isFiniteMeasure_restrict.2
      ((measure_mono (show D ⊆ Icc 0 I.T ×ˢ (univ : Set Torus2) from
        prod_mono Ioc_subset_Icc_self le_rfl)).trans_lt
        (isCompact_Icc.prod isCompact_univ).measure_lt_top).ne
  let j (d : Bool) := if d then N₂ else N₁
  let w (d : Bool) : List (Option (Fin 2)) := if d then [some k] else []
  let K (d : Bool) (u : D) := D.indicator (fun z : ℝ × Torus2 =>
    cutoffLinearWordKernel I m (j d) (w d) u.1.1 u.1.2 z.1 z.2)
  have hKn (d : Bool) (u : D) (z : ℝ × Torus2) : ‖K d u z‖ ≤ C := by
    cases d
    · exact hb₁ u z
    · exact hb₂ u z
  have hRows (d : Bool) := exists_cutoffQuadraticInputRows_on_cylinder I hχ hT₀ hκ hκ₁ hI
    m (j d) (w d)
  choose F hF hFr using hRows
  let r (d : Bool) (u : D) (i : a) (z : ℝ × Torus2) := (K d u z).adjoint (e i)
  let sc (d : Bool) (u : D) (i : a) (z : (ℝ × Torus2) × a) := inner ℝ (r d u i z.1) (e z.2)
  have hrm (d : Bool) (u : D) (i : a) : StronglyMeasurable (r d u i) := by
    have hm := (cutoffQuadraticInputKernel_commonCylinder_regular I hχ hI m (j d) (w d)).1
    have hKu : StronglyMeasurable (K d u) := hm.comp_measurable
      (measurable_const.prodMk measurable_id)
    exact (((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp continuous_id).clm_apply
      continuous_const).comp_stronglyMeasurable hKu
  have hrn (d : Bool) (u : D) (i : a) (z : ℝ × Torus2) : ‖r d u i z‖ ≤ C := by
    refine ((K d u z).adjoint.le_opNorm _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map, e.norm_eq_one, mul_one]
    exact hKn d u z
  have hr0 (d : Bool) (u : D) (i : a) (z : ℝ × Torus2) (hz : z ∉ D) : r d u i z = 0 := by
    have hk : K d u z = 0 := indicator_of_notMem hz _
    simp only [r, hk, map_zero, zero_apply]
  have hs (d d' : Bool) (u v : D) (i j : a) :=
    cutoffQuadratic_closedRow_inner_eq_coordinates hD (hF d u i) (hF d' v j)
      (hr0 d u i)
      (hrm d u i) (hrm d' v j) (hrn d u i) (hrn d' v j)
  let V (u : D) : Lp ℝ 2 I.P := ∑ p : a × a,
    (β u (e p.1) (e p.2)) • W.centeredPairLp (F false u p.1) (F true u p.2)
  refine ⟨V, ?_, fun u v => ?_⟩
  · intro u
    let L := (fun ω => (I.D ϰ ω m).ansatz.linear)
    let U₁ (ω : Ω) := L ω N₁ u.1.1 u.1.2
    let U₂ (ω : Ω) := covD (yAct S) (I.B u.1.1) k (L ω N₂ u.1.1) u.1.2
    have hf : U₁ =ᵐ[I.P] W.cylindricalVectorIntegral (F false u) := hFr false u
    have hg : U₂ =ᵐ[I.P] W.cylindricalVectorIntegral (F true u) := hFr true u
    have hTest (U : Ω → Y) (G : a → cylindricalIntervalClosure Y)
        (hG : U =ᵐ[I.P] W.cylindricalVectorIntegral G) (i : a) :
        (fun ω => inner ℝ (e i) (U ω)) =ᵐ[I.P] W.cylindricalIntegration (G i) := by
      have hTest := W.ae_apply_cylindricalVectorIntegral G (innerSL ℝ (e i))
      rw [show e = stdOrthonormalBasis ℝ Y from rfl,
        cylindricalVectorTest_innerSL_stdOrthonormalBasis] at hTest
      exact (hG.fun_comp (innerSL ℝ (e i))).trans hTest
    obtain ⟨hi, hMean, hV⟩ := cutoffQuadratic_bilinearPair I W e e (β u)
      (F false u) (F true u) (hTest U₁ _ hf) (hTest U₂ _ hg)
    refine ⟨hi, ?_, ?_⟩
    · have hi' (i j : a) : ‖inner ℝ (F false u i) (F true u j)‖ ≤ C * C * ν.real univ := by
        rw [(hs false true u u i j).2.2]
        apply norm_integral_le_of_norm_le_const
        refine ae_of_all _ fun z => ?_
        have hsc (d : Bool) (i : a) : ‖sc d u i z‖ ≤ C :=
          (abs_real_inner_le_norm _ _).trans (by
            rw [e.norm_eq_one, mul_one]
            exact hrn d u i z.1)
        rw [norm_mul]
        exact mul_le_mul (hsc false i) (hsc true j) (norm_nonneg _)
          ((norm_nonneg _).trans (hsc false i))
      change ‖∫ ω, β u (U₁ ω) (U₂ ω) ∂I.P‖ ≤ _
      rw [hMean, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hi' p.1 p.2) (norm_nonneg _)
    · simpa only [V, ContinuousLinearMap.id_apply] using hV (ContinuousLinearMap.id ℝ ℝ)
  · have hExp (u : D) (z : ((ℝ × Torus2) × a) × ((ℝ × Torus2) × a)) : B u z =
        ∑ p : a × a, (β u (e p.1) (e p.2)) * (sc false u p.1 z.1 * sc true u p.2 z.2) :=
      bilinear_coordinates_of_adjoints e (β u) (K₁ u z.1.1) (K₂ u z.2.1) z.1.2 z.2.2
    simp_rw [hExp]
    exact (cutoffQuadratic_wickCovariance_eq_integral W (F false u) (F true u)
      (F false v) (F true v) (sc false u) (sc true u) (sc false v) (sc true v)
      (fun p => β u (e p.1) (e p.2)) (fun p => β v (e p.1) (e p.2))
      (fun i => (hs false false u u i i).1) (fun i => (hs true true u u i i).1)
      (fun i => (hs false false v v i i).1) (fun i => (hs true true v v i i).1)
      (fun i j => (hs false false u v i j).2.2) (fun i j => (hs false true u v i j).2.2)
      (fun i j => (hs true false u v i j).2.2) (fun i j => (hs true true u v i j).2.2)).2

/-- Internal. Integrating the actual quadratic input product against a bounded continuous
bilinear coefficient gives the centered moment with its contracted, regulated kernel. -/
theorem cutoffQuadratic_inputPair_centeredIntegral_le (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (m N₁ N₂ : ℕ) (k : Fin 2) :
    let D := Ioc (0 : ℝ) I.T ×ˢ (univ : Set Torus2)
    let a := Fin (Module.finrank ℝ Y)
    let ν := ((volume : Measure (ℝ × Torus2)).restrict D).prod (Measure.count : Measure a)
    let e := stdOrthonormalBasis ℝ Y
    let K₁ (u : D) := D.indicator (fun z : ℝ × Torus2 =>
      cutoffLinearWordKernel I m N₁ [] u.1.1 u.1.2 z.1 z.2)
    let K₂ (u : D) := D.indicator (fun z : ℝ × Torus2 =>
      cutoffLinearWordKernel I m N₂ [some k] u.1.1 u.1.2 z.1 z.2)
    ∀ (μ : Measure D), IsFiniteMeasure μ →
    ∀ β : D → Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ, Continuous (fun p : D × (Y × Y) => β p.1 p.2.1 p.2.2) →
      ∀ C L : ℝ, 0 ≤ C → 0 ≤ L → (∀ u a b, ‖β u a b‖ ≤ L * ‖a‖ * ‖b‖) →
      (∀ u z, ‖K₁ u z‖ ≤ C) → (∀ u z, ‖K₂ u z‖ ≤ C) →
      let B (u : D) (z : ((ℝ × Torus2) × a) × ((ℝ × Torus2) × a)) :=
        β u (K₁ u z.1.1 (e z.1.2)) (K₂ u z.2.1 (e z.2.2))
      let X (u : D) (ω : Ω) :=
        let U := (I.D ϰ ω m).ansatz.linear
        β u (U N₁ u.1.1 u.1.2) (covD (yAct S) (I.B u.1.1) k (U N₂ u.1.1) u.1.2)
      let J (ω : Ω) := ∫ u, X u ω ∂μ
      Integrable J I.P ∧ Integrable (fun z => (∫ u, B u z ∂μ) ^ 2) (ν.prod ν) ∧
      ∀ p : ℝ, 1 ≤ p →
        eLpNorm (fun ω => J ω - ∫ ξ, J ξ ∂I.P) (ENNReal.ofReal p) I.P ≤
          ENNReal.ofReal (24 * p * Real.sqrt (2 * ∫ z, (∫ u, B u z ∂μ) ^ 2 ∂ν.prod ν)) := by
  classical
  intro D a ν e K₁ K₂ μ hμ β hβ C L hC hL hβb hK₁ hK₂ B X J
  let : IsProbabilityMeasure I.P := hI.1
  let : IsFiniteMeasure μ := hμ
  let W := hI.2.1
  let Z := (ℝ × Torus2) × a
  obtain ⟨V, hV, hCov⟩ := exists_cutoffQuadratic_inputPair_covariance I hχ hT₀ hκ hκ₁ hI
    m N₁ N₂ k β C hK₁ hK₂
  have hD : MeasurableSet D := measurableSet_Ioc.prod MeasurableSet.univ
  let : IsFiniteMeasure ((volume : Measure (ℝ × Torus2)).restrict D) :=
    isFiniteMeasure_restrict.2
      ((measure_mono (show D ⊆ Icc 0 I.T ×ˢ (univ : Set Torus2) from
        prod_mono Ioc_subset_Icc_self le_rfl)).trans_lt
        (isCompact_Icc.prod isCompact_univ).measure_lt_top).ne
  obtain ⟨hKm₁, hKc₁⟩ := cutoffQuadraticInputKernel_commonCylinder_regular I hχ hI m N₁ []
  obtain ⟨hKm₂, hKc₂⟩ := cutoffQuadraticInputKernel_commonCylinder_regular I hχ hI m N₂ [some k]
  have hBm : StronglyMeasurable (Function.uncurry B) := by
    have he : StronglyMeasurable (e : a → Y) := (SimpleFunc.ofFinite (e : a → Y)).stronglyMeasurable
    have hK (K : D → ℝ × Torus2 → Y →L[ℝ] Y) (h : StronglyMeasurable (Function.uncurry K))
        {l : D × (Z × Z) → Z} (hl : Measurable l) :
        StronglyMeasurable (fun p : D × (Z × Z) => K p.1 (l p).1 (e (l p).2)) :=
      (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
        ((h.comp_measurable (measurable_fst.prodMk (measurable_fst.comp hl))).prodMk
          (he.comp_measurable (measurable_snd.comp hl)))
    have hm₁ := hK K₁ hKm₁ (measurable_fst.comp measurable_snd)
    have hm₂ := hK K₂ hKm₂ (measurable_snd.comp measurable_snd)
    exact hβ.comp_stronglyMeasurable (measurable_fst.stronglyMeasurable.prodMk (hm₁.prodMk hm₂))
  have hBc (z : Z × Z) : Continuous (fun u : D => B u z) :=
    hβ.comp (continuous_id.prodMk (((hKc₁ z.1.1).clm_apply continuous_const).prodMk
      ((hKc₂ z.2.1).clm_apply continuous_const)))
  have hBk (u : D) (z : Z × Z) : ‖B u z‖ ≤ L * C * C := by
    have h₁ : ‖K₁ u z.1.1 (e z.1.2)‖ ≤ C := ((K₁ u z.1.1).le_opNorm _).trans
      (by simpa only [e.norm_eq_one, mul_one] using hK₁ u z.1.1)
    have h₂ : ‖K₂ u z.2.1 (e z.2.2)‖ ≤ C := ((K₂ u z.2.1).le_opNorm _).trans
      (by simpa only [e.norm_eq_one, mul_one] using hK₂ u z.2.1)
    exact (hβb u _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hL) h₂
      (norm_nonneg _) (mul_nonneg hL hC))
  obtain ⟨X₁, hX₁, he₁⟩ := exists_joint_cutoffLinearBand_word I hχ hT₀ hκ hκ₁ hI m N₁ []
  obtain ⟨X₂, hX₂, he₂⟩ := exists_joint_cutoffLinearBand_word I hχ hT₀ hκ hκ₁ hI m N₂ [some k]
  let X₀ (p : D × Ω) := β p.1 (X₁ p) (X₂ p)
  have hX₀ : StronglyMeasurable X₀ :=
    hβ.comp_stronglyMeasurable (measurable_fst.stronglyMeasurable.prodMk (hX₁.prodMk hX₂))
  have he : ∀ᵐ ω ∂I.P, ∀ u : D, X₀ (u, ω) = X u ω := by
    filter_upwards [he₁, he₂] with ω h₁ h₂ u
    dsimp only [X₀, X]
    rw [h₁ u, h₂ u]
    rfl
  have hx (u : D) : (fun ω => X₀ (u, ω)) =ᵐ[I.P] X u := he.mono fun ω h => h u
  have hXm (u : D) : ‖∫ ω, X₀ (u, ω) ∂I.P‖ ≤
      ((Fintype.card (a × a) : ℝ) * L) * (C * C * ν.real univ) := by
    rw [integral_congr_ae (hx u)]
    apply (hV u).2.1.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ ∑ _ : a × a, L := Finset.sum_le_sum fun p _ => by
        simpa only [e.norm_eq_one, mul_one] using hβb u (e p.1) (e p.2)
      _ = _ := by simp [nsmul_eq_mul]
  have hXr (u : D) : (fun ω => X₀ (u, ω) - ∫ ξ, X₀ (u, ξ) ∂I.P) =ᵐ[I.P] V u := by
    have hm := integral_congr_ae (hx u)
    have hm' : (fun _ : Ω => ∫ ξ, X₀ (u, ξ) ∂I.P) =ᵐ[I.P] fun _ => ∫ ξ, X u ξ ∂I.P :=
      ae_of_all _ fun _ => hm
    exact ((hx u).sub hm').trans (hV u).2.2.2
  obtain ⟨_, _, hInt, hJi, hMom⟩ := cutoffQuadratic_integral_centered_eLpNorm_le (μ := μ)
    (ν := ν) W hX₀ (fun u => (hV u).2.2.1) hXm hXr hBm hBc (by positivity) hBk hCov
  have hJeq : (fun ω => ∫ u, X₀ (u, ω) ∂μ) =ᵐ[I.P] J :=
    he.mono fun ω h => integral_congr_ae (ae_of_all _ h)
  refine ⟨hJi.congr hJeq, hInt, fun p hp => ?_⟩
  have hm := integral_congr_ae hJeq
  have hm' : (fun _ : Ω => ∫ ξ, (∫ u, X₀ (u, ξ) ∂μ) ∂I.P) =ᵐ[I.P] fun _ => ∫ ξ, J ξ ∂I.P :=
    ae_of_all _ fun _ => hm
  have hce : (fun ω => (∫ u, X₀ (u, ω) ∂μ) - ∫ ξ, (∫ u, X₀ (u, ξ) ∂μ) ∂I.P)
      =ᵐ[I.P] fun ω => J ω - ∫ ξ, J ξ ∂I.P := hJeq.sub hm'
  exact (eLpNorm_congr_ae (p := ENNReal.ofReal p) hce).symm.le.trans (hMom p hp)

private theorem lintegral_ignore_noise_coordinates {S a : Type*}
    [MeasurableSpace S] [MeasurableSpace a] [Fintype a] [MeasurableSingletonClass a]
    (μ : Measure S) [SFinite μ] (f : S × S → ℝ≥0∞) (hf : Measurable f) :
    let ν := μ.prod (Measure.count : Measure a)
    (∫⁻ z : (S × a) × (S × a), f (z.1.1, z.2.1) ∂ν.prod ν) =
      (Fintype.card a : ℝ≥0∞) ^ 2 * ∫⁻ z, f z ∂μ.prod μ := by
  intro ν
  let c : ℝ≥0∞ := Fintype.card a
  have hc : (Measure.count : Measure a) univ = c := by simp [c, Measure.count_univ]
  have h₁ (g : S → ℝ≥0∞) (hg : Measurable g) : (∫⁻ z : S × a, g z.1 ∂ν) =
      c * ∫⁻ z, g z ∂μ := by
    have h := lintegral_prod_mul (μ := μ) (ν := (Measure.count : Measure a))
      hg.aemeasurable (f := g) (g := fun _ => (1 : ℝ≥0∞)) aemeasurable_const
    simpa only [mul_one, lintegral_const, one_mul, hc, mul_comm] using h
  have h₂ (z : S × a) : (∫⁻ q : S × a, f (z.1, q.1) ∂ν) = c * ∫⁻ v, f (z.1, v) ∂μ :=
    h₁ _ (hf.comp (measurable_const.prodMk measurable_id))
  have h₃ : Measurable (fun s : S => ∫⁻ v, f (s, v) ∂μ) := hf.lintegral_prod_right'
  have hm : Measurable (fun z : (S × a) × (S × a) => f (z.1.1, z.2.1)) :=
    hf.comp (measurable_fst.fst.prodMk measurable_snd.fst)
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [h₂]
  have hm' : Measurable (fun (z : S × a) => ∫⁻ v, f (z.1, v) ∂μ) := h₃.comp measurable_fst
  rw [lintegral_const_mul _ hm', h₁ _ h₃, ← lintegral_prod _ hf.aemeasurable, pow_two, mul_assoc]

/-- Internal. A scalar contracted row dominated by three Gaussian envelopes has
the full largest-band gain in its summed squared noise coordinates. -/
theorem cutoffQuadratic_countedGaussian_sq_le {a : Type*}
    [MeasurableSpace a] [Fintype a] [MeasurableSingletonClass a]
    {μ : Measure (ℝ × Torus2)} [SFinite μ] (hμ : μ ≤ volume)
    {c M N₁ N₂ : ℝ} (hc : 0 < c) (hM : 0 < M) (h₁ : 0 < N₁) (h₂ : 0 < N₂)
    (t : ℝ × Torus2) (D : ℝ≥0∞)
    (H : ((ℝ × Torus2) × a) × ((ℝ × Torus2) × a) → ℝ) :
    let ν := μ.prod (Measure.count : Measure a)
    let G (z : (ℝ × Torus2) × (ℝ × Torus2)) := ∫⁻ u,
      cutoffQuadraticLagGaussian c M t u * cutoffQuadraticLagGaussian c N₁ u z.1 *
        cutoffQuadraticLagGaussian c N₂ u z.2
    Integrable (fun z => H z ^ 2) (ν.prod ν) →
    (∀ᵐ z ∂ν.prod ν, ENNReal.ofReal ‖H z‖ ≤ D * G (z.1.1, z.2.1)) →
    ENNReal.ofReal (∫ z, H z ^ 2 ∂ν.prod ν) ≤ D ^ 2 * (Fintype.card a : ℝ≥0∞) ^ 2 *
      ENNReal.ofReal ((32 * Real.pi / c) ^ 4 / (M * N₁ * N₂ * max M (max N₁ N₂)) ^ 4) := by
  intro ν G hi hB
  let A := ℝ × Torus2
  let d (p : A × (A × A)) := cutoffQuadraticLagGaussian c M t p.1 *
    cutoffQuadraticLagGaussian c N₁ p.1 p.2.1 * cutoffQuadraticLagGaussian c N₂ p.1 p.2.2
  have hD : Measurable d :=
    (((measurable_cutoffQuadraticLagGaussian c M).comp
      (measurable_const.prodMk measurable_fst)).mul
        ((measurable_cutoffQuadraticLagGaussian c N₁).comp
          (measurable_fst.prodMk measurable_snd.fst))).mul
            ((measurable_cutoffQuadraticLagGaussian c N₂).comp
              (measurable_fst.prodMk measurable_snd.snd))
  have hG : Measurable G := hD.lintegral_prod_left'
  have he : ENNReal.ofReal (∫ z, H z ^ 2 ∂ν.prod ν) =
      ∫⁻ z, ENNReal.ofReal ‖H z‖ ^ 2 ∂ν.prod ν := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
    apply lintegral_congr
    intro z
    rw [← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  rw [he]
  apply (lintegral_mono_ae (hB.mono fun z hz => pow_le_pow_left' hz (2 : ℕ))).trans
  simp_rw [mul_pow D]
  have hm : Measurable (fun z : (A × a) × (A × a) => G (z.1.1, z.2.1) ^ 2) :=
    (hG.comp (measurable_fst.fst.prodMk measurable_snd.fst)).pow_const 2
  rw [lintegral_const_mul _ hm, lintegral_ignore_noise_coordinates μ (fun z => G z ^ 2)
    (hG.pow_const 2), mul_assoc]
  exact mul_le_mul_right (mul_le_mul_right
    ((lintegral_mono' (Measure.prod_mono hμ hμ) (fun _ => le_rfl)).trans
      (cutoffQuadraticLagGaussian_contraction_sq_le hc hM h₁ h₂ t)) _) _

/-- Internal. A true band row majorized on the dyadic lag window is dominated by
the parabolic Gaussian with the same amplitude. -/
theorem ofReal_le_cutoffQuadraticLagGaussian
    (q : ℝ) {c N A : ℝ} (hN : 0 < N) (hA : 0 ≤ A)
    (u v : ℝ × Torus2)
    (h : q ≤ A * (Icc (1 / 16 : ℝ) 16).indicator
      (fun _ => Real.exp (-(c * N ^ 2 * dist u.2 v.2 ^ 2))) (N ^ 2 * (u.1 - v.1))) :
    ENNReal.ofReal q ≤ ENNReal.ofReal A * cutoffQuadraticLagGaussian c N u v := by
  by_cases hw : N ^ 2 * (u.1 - v.1) ∈ Icc (1 / 16 : ℝ) 16
  · have hp : 0 < N ^ 2 := pow_pos hN 2
    have hw' : u.1 - v.1 ∈ Icc (0 : ℝ) (16 / N ^ 2) := by
      refine ⟨nonneg_of_mul_nonneg_right (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 16) hw.1) hp,
        (le_div_iff₀ hp).2 (by simpa only [mul_comm] using hw.2)⟩
    rw [cutoffQuadraticLagGaussian, indicator_of_mem hw', ← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal (by simpa only [indicator_of_mem hw] using h)
  · rw [indicator_of_notMem hw, mul_zero] at h
    rw [ENNReal.ofReal_eq_zero.mpr h]
    exact zero_le

/-- Internal. Converting the squared Gaussian contraction back to a real standard deviation
gives exactly the differentiated output power and inverse largest band. -/
theorem cutoffQuadratic_gaussianVariance_sqrt_le {A C M N₁ N₂ H : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hM : 0 < M) (h₁ : 0 < N₁) (h₂ : 0 < N₂)
    (hH : 0 ≤ H) (r : ℕ) :
    let K := max M (max N₁ N₂)
    H ≤ (A * M ^ (r + 2) * N₁ ^ 2 * N₂ ^ 3) ^ 2 * C ^ 2 / (M * N₁ * N₂ * K) ^ 4 →
    Real.sqrt (2 * H) ≤ 2 * A * C * M ^ r / K := by
  intro K hb
  have hK : 0 < K := hM.trans_le (le_max_left _ _)
  have h₂K : N₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hUF : H ≤ (A * C * M ^ r / K) ^ 2 := by
    apply hb.trans
    have he : (A * M ^ (r + 2) * N₁ ^ 2 * N₂ ^ 3) ^ 2 * C ^ 2 / (M * N₁ * N₂ * K) ^ 4 =
        (A * C * M ^ r / K) ^ 2 * (N₂ / K) ^ 2 := by
      rw [pow_add]
      field_simp [hM.ne', h₁.ne', h₂.ne', hK.ne']
    rw [he]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀
      (div_nonneg h₂.le hK.le) ((div_le_one₀ hK).2 h₂K))
  have hU : 0 ≤ A * C * M ^ r / K := by positivity
  have h₂H : 0 ≤ 2 * H := by positivity
  have hh : Real.sqrt (2 * H) ≤ 2 * (A * C * M ^ r / K) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hU)).mp
    rw [Real.sq_sqrt h₂H, mul_pow]
    nlinarith only [hUF, sq_nonneg (A * C * M ^ r / K)]
  exact hh.trans_eq (by ring)

/-- Internal. A scalar test of the actual differentiated three-kernel integral has
the centered moment with the paper's output-band scaling. -/
theorem eventually_cutoffQuadratic_bandIntegral_test_bound (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    UniformBound S χ (fun I ϰ C =>
      ∀ m M N₁ N₂ : ℕ, ∀ k : Fin 2, ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 13 →
      ∀ t ∈ Ioc 0 I.T, ∀ x : Torus2, ∀ ℓ : Y →L[ℝ] ℝ,
      let L := fun ω j => (I.D ϰ ω m).ansatz.linear j
      let J (ω : _) := ℓ (spaceTimeDerivativeWord (yAct S) I.B I.T
        (dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ M)
          (fun s y => Q (L ω N₁ s y) (covD (yAct S) (I.B s) k (L ω N₂ s) y))) w t x)
      Integrable J I.P ∧ ∀ p : ℝ, 2 ≤ p →
        eLpNorm (fun ω => J ω - ∫ ξ, J ξ ∂I.P) (ENNReal.ofReal p) I.P ≤
          ENNReal.ofReal (C * ‖ℓ‖ * p * I.T ^ (-3 * deltaLossOf ϰ) *
            ((2 : ℝ) ^ M) ^ parabolicOrder w / (2 : ℝ) ^ max M (max N₁ N₂))) := by
  filter_upwards [eventually_exists_cutoffLinearWordKernel_bound S hχ,
    eventually_cutoffQuadraticDuhamel_band_words13 S hχ] with C₀ hRows hJet
  obtain ⟨A, c, hA, hc, hb⟩ := hRows
  have hpos : ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), 0 < ϰ := eventually_mem_nhdsWithin
  have hsmall : ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ϰ < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hJet, hpos, hsmall] with ϰ hJet hϰ hϰ₁
  obtain ⟨T₀, hT₀, _, _, hJet⟩ := hJet
  have hκ : 0 < kappaOf ϰ := by unfold kappaOf; positivity
  have hκ₁ : kappaOf ϰ < 1 := by unfold kappaOf; exact pow_lt_one₀ hϰ.le hϰ₁ (by decide)
  let Qc := Q.toContinuousBilinearMap
  obtain ⟨Aq, hAq, hQb⟩ := Qc.isBoundedBilinearMap.bound
  let C₁ := (Module.finrank ℝ Y : ℝ) * (32 * Real.pi / c) ^ 2
  let H₀ := 48 * Aq * A ^ 3 * C₁
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hH₀ : 0 ≤ H₀ := by dsimp [H₀]; positivity
  refine ⟨T₀, hT₀, 1 + H₀, by linarith, ?_⟩
  intro Ω _ I hI m M N₁ N₂ k w hw t ht x ℓ L J
  let U := ℝ × Torus2
  let D := Ioc (0 : ℝ) I.T ×ˢ (univ : Set Torus2)
  let μ := (volume : Measure U).restrict D
  let μ' : Measure D := (volume : Measure U).comap Subtype.val
  let r := parabolicOrder w
  let M' := (2 : ℝ) ^ M
  let n₁ := (2 : ℝ) ^ N₁
  let n₂ := (2 : ℝ) ^ N₂
  let b := A * I.T ^ (-deltaLossOf ϰ)
  have hb₀ : 0 ≤ b := mul_nonneg hA.le (Real.rpow_nonneg hI.2.2.1.1.le _)
  have hm : 0 < M' := by dsimp [M']; positivity
  have hn₁ : 0 < n₁ := by dsimp [n₁]; positivity
  have hn₂ : 0 < n₂ := by dsimp [n₂]; positivity
  have hD : MeasurableSet D := measurableSet_Ioc.prod MeasurableSet.univ
  have hmD : (volume : Measure U) D < ⊤ :=
    (measure_mono (show D ⊆ Icc 0 I.T ×ˢ (univ : Set Torus2) from
      prod_mono Ioc_subset_Icc_self le_rfl)).trans_lt
      (isCompact_Icc.prod isCompact_univ).measure_lt_top
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hmD.ne
  have hμ' : IsFiniteMeasure μ' := ⟨by
    rw [Measure.comap_apply _ Subtype.val_injective
      (MeasurableEmbedding.subtype_coe hD).measurableSet_image' _ MeasurableSet.univ,
      image_univ, Subtype.range_coe]
    exact hmD⟩
  let : IsFiniteMeasure μ' := hμ'
  let R (u : U) := schauderTerminalRow (yAct S) I.B (yKernel I.q I.p) χ I.T M' w t x u.1 u.2
  let β (u : D) := ((LinearMap.llcomp ℝ Y Y ℝ) (ℓ.comp (R u)).toLinearMap).comp Q
  have hβ (u : D) (a b : Y) : β u a b = ℓ (R u (Qc a b)) := by
    simp only [β, Qc, LinearMap.comp_apply, LinearMap.llcomp_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      LinearMap.toContinuousBilinearMap_apply]
  have hB : LiftSmooth I.T I.B := hI.2.2.2.2.1.1.2.1.1
  have hK := isPositiveGapSmooth_yKernel hI.2.2.2.2.2.2.1.1 hI.2.2.2.2.2.2.2.2.1
  have hRc : Continuous (fun u : D => R u) := by
    have h := continuousOn_cutoffQuadraticTerminalRow (N := M')
      (yAct S) I.B (yKernel I.q I.p) hχ hK hB w
    have hm : MapsTo (fun u : D => (u.val, (t, x))) univ
        ((Ioi 0 ×ˢ (univ : Set Torus2)) ×ˢ (Ioc 0 I.T ×ˢ (univ : Set Torus2))) :=
      fun u _ => ⟨⟨u.2.1.1, u.2.2⟩, ht, mem_univ x⟩
    exact h.comp_continuous (continuous_subtype_val.prodMk
      (continuous_const (y := (t, x)))) (fun u => hm (mem_univ u))
  have hβc : Continuous (fun p : D × (Y × Y) => β p.1 p.2.1 p.2.2) := by
    simp only [hβ]
    exact ℓ.continuous.comp ((hRc.comp continuous_fst).clm_apply
      (Qc.continuous₂.comp continuous_snd))
  let K (j : ℕ) (v : List (Option (Fin 2))) (u : D) := D.indicator (fun z : U =>
    cutoffLinearWordKernel I m j v u.1.1 u.1.2 z.1 z.2)
  have hK₀ (j : ℕ) (v : List (Option (Fin 2))) (hv : parabolicOrder v ≤ 13) (u : D) (z : U) :
      ‖K j v u z‖ ≤ b * ((2 : ℝ) ^ j) ^ (parabolicOrder v + 2) := by
    have hp : 0 ≤ b * ((2 : ℝ) ^ j) ^ (parabolicOrder v + 2) :=
      mul_nonneg hb₀ (by positivity)
    by_cases hz : z ∈ D
    · rw [show K j v u z = _ from indicator_of_mem hz _]
      refine (hb I hT₀.2 hI m j v hv hz.1.1 u.2.1 u.1.2 z.2).trans ?_
      apply mul_le_of_le_one_right hp
      by_cases h : ((2 : ℝ) ^ j) ^ 2 * (u.1.1 - z.1) ∈ Icc (1 / 16 : ℝ) 16
      · rw [indicator_of_mem h]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      · rw [indicator_of_notMem h]
        exact zero_le_one
    · have he : K j v u z = 0 := indicator_of_notMem hz _
      rw [he, ContinuousLinearMap.opNorm_zero]
      exact hp
  have hv₁ : parabolicOrder ([] : List (Option (Fin 2))) ≤ 13 := by decide
  have hv₂ : parabolicOrder [some k] ≤ 13 := by simp [parabolicOrder]
  have hRb (u : D) : ‖R u‖ ≤ b * M' ^ (r + 2) := by
    rw [show R u = cutoffLinearWordKernel I (M + 3) M w t x u.1.1 u.1.2 from
      cutoffQuadraticTerminalRow_eq_cutoffLinearWordKernel I hχ hI.2.2.2.1 M w t x _ _]
    refine (hb I hT₀.2 hI (M + 3) M w hw u.2.1.1 ht x u.1.2).trans ?_
    apply mul_le_of_le_one_right (mul_nonneg hb₀ (pow_nonneg hm.le _))
    by_cases h : M' ^ 2 * (t - u.1.1) ∈ Icc (1 / 16 : ℝ) 16
    · rw [indicator_of_mem h]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    · rw [indicator_of_notMem h]
      exact zero_le_one
  let La := ‖ℓ‖ * (b * M' ^ (r + 2)) * Aq
  have hLa : 0 ≤ La := mul_nonneg
    (mul_nonneg (ℓ.opNorm_nonneg) (mul_nonneg hb₀ (pow_nonneg hm.le _))) hAq.le
  have hβb (u : D) (x y : Y) : ‖β u x y‖ ≤ La * ‖x‖ * ‖y‖ := by
    rw [hβ]
    calc
      _ ≤ ‖ℓ‖ * (‖R u‖ * ‖Qc x y‖) := (ℓ.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((R u).le_opNorm _) ℓ.opNorm_nonneg)
      _ ≤ ‖ℓ‖ * (b * M' ^ (r + 2) * (Aq * ‖x‖ * ‖y‖)) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hRb u) (hQb x y) (norm_nonneg _)
          (mul_nonneg hb₀ (pow_nonneg hm.le _))) ℓ.opNorm_nonneg
      _ = _ := by dsimp [La]; ring
  let Cr := b * n₁ ^ 2 + b * n₂ ^ 3
  have hCr : 0 ≤ Cr := add_nonneg (mul_nonneg hb₀ (by positivity)) (mul_nonneg hb₀ (by positivity))
  have hKr₁ (u : D) (z : U) : ‖K N₁ [] u z‖ ≤ Cr :=
    (hK₀ N₁ [] hv₁ u z).trans (le_add_of_nonneg_right (mul_nonneg hb₀ (by positivity)))
  have hKr₂ (u : D) (z : U) : ‖K N₂ [some k] u z‖ ≤ Cr :=
    (hK₀ N₂ [some k] hv₂ u z).trans (le_add_of_nonneg_left (mul_nonneg hb₀ (by positivity)))
  obtain ⟨hJi, hHi, hMom⟩ := cutoffQuadratic_inputPair_centeredIntegral_le I hχ hT₀.2 hκ hκ₁ hI
    m N₁ N₂ k μ' hμ' β hβc Cr La hCr hLa hβb hKr₁ hKr₂
  -- Reduce the scalar Duhamel moment to the three Gaussian envelopes.
  let a := Fin (Module.finrank ℝ Y)
  let Z := U × a
  let e := stdOrthonormalBasis ℝ Y
  let ν := μ.prod (Measure.count : Measure a)
  let B (u : D) (z : Z × Z) :=
    β u (K N₁ [] u z.1.1 (e z.1.2)) (K N₂ [some k] u z.2.1 (e z.2.2))
  let H (z : Z × Z) := ∫ u : D, B u z ∂μ'
  let G := cutoffQuadraticLagGaussian c
  let D₀ := ‖ℓ‖ * Aq * b ^ 3 * M' ^ (r + 2) * n₁ ^ 2 * n₂ ^ 3
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  have hfK (j : ℕ) (v : List (Option (Fin 2))) (hv : parabolicOrder v ≤ 13) (u : D) (z : U) :
      ENNReal.ofReal ‖K j v u z‖ ≤ ENNReal.ofReal (b * ((2 : ℝ) ^ j) ^ (parabolicOrder v + 2)) *
        G ((2 : ℝ) ^ j) u z := by
    by_cases hz : z ∈ D
    · rw [show K j v u z = _ from indicator_of_mem hz _]
      exact ofReal_le_cutoffQuadraticLagGaussian (c := c) (N := (2 : ℝ) ^ j)
        (A := b * ((2 : ℝ) ^ j) ^ (parabolicOrder v + 2)) _ (by positivity)
        (mul_nonneg hb₀ (by positivity)) u z (hb I hT₀.2 hI m j v hv hz.1.1 u.2.1 u.1.2 z.2)
    · have he : K j v u z = 0 := indicator_of_notMem hz _
      rw [he, ContinuousLinearMap.opNorm_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hfR (u : D) : ENNReal.ofReal ‖R u‖ ≤ ENNReal.ofReal (b * M' ^ (r + 2)) * G M' (t, x) u := by
    rw [show R u = cutoffLinearWordKernel I (M + 3) M w t x u.1.1 u.1.2 from
      cutoffQuadraticTerminalRow_eq_cutoffLinearWordKernel I hχ hI.2.2.2.1 M w t x _ _]
    exact ofReal_le_cutoffQuadraticLagGaussian _ hm (mul_nonneg hb₀ (pow_nonneg hm.le _))
      (t, x) u (hb I hT₀.2 hI (M + 3) M w hw u.2.1.1 ht x u.1.2)
  have hBB (u : D) (z : Z × Z) : ENNReal.ofReal ‖B u z‖ ≤
      ENNReal.ofReal D₀ * (G M' (t, x) u * G n₁ u z.1.1 * G n₂ u z.2.1) := by
    have h (K : Y →L[ℝ] Y) (i : a) : ‖K (e i)‖ ≤ ‖K‖ := by
      simpa only [e.norm_eq_one, mul_one] using K.le_opNorm (e i)
    rw [show B u z = ℓ (R u (Qc (K N₁ [] u z.1.1 (e z.1.2))
      (K N₂ [some k] u z.2.1 (e z.2.2)))) from hβ u _ _]
    have hL (F G : Y →L[ℝ] Y) (i j : a) : ‖Qc (F (e i)) (G (e j))‖ ≤
        Aq * ‖F‖ * ‖G‖ := (hQb _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (h F i) hAq.le) (h G j)
        (norm_nonneg _) (by positivity))
    refine (ENNReal.ofReal_le_ofReal ((ℓ.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (((R u).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hL _ _ _ _) (norm_nonneg _))) (norm_nonneg _)))).trans ?_
    rw [ENNReal.ofReal_mul ℓ.opNorm_nonneg, ENNReal.ofReal_mul (R u).opNorm_nonneg,
      ENNReal.ofReal_mul (mul_nonneg hAq.le (K N₁ [] u z.1.1).opNorm_nonneg),
      ENNReal.ofReal_mul hAq.le]
    refine (mul_le_mul_right (mul_le_mul' (hfR u) (mul_le_mul'
      (mul_le_mul_right (hfK N₁ [] hv₁ u z.1.1) _) (hfK N₂ [some k] hv₂ u z.2.1))) _).trans_eq ?_
    have ha : D₀ = ‖ℓ‖ * ((b * M' ^ (r + 2)) * (Aq * (b * n₁ ^ 2) * (b * n₂ ^ 3))) := by
      dsimp [D₀]
      ring
    change ENNReal.ofReal ‖ℓ‖ * ((ENNReal.ofReal (b * M' ^ (r + 2)) * G M' (t, x) u) *
      ((ENNReal.ofReal Aq * (ENNReal.ofReal (b * n₁ ^ 2) * G n₁ u z.1.1)) *
        (ENNReal.ofReal (b * n₂ ^ 3) * G n₂ u z.2.1))) = _
    rw [ha, ENNReal.ofReal_mul ℓ.opNorm_nonneg, ENNReal.ofReal_mul
      (mul_nonneg hb₀ (pow_nonneg hm.le _)), ENNReal.ofReal_mul
        (mul_nonneg hAq.le (mul_nonneg hb₀ (pow_nonneg hn₁.le _))), ENNReal.ofReal_mul hAq.le]
    have he (a b d₁ d₂ d₃ g₁ g₂ g₃ : ℝ≥0∞) :
        a * ((d₁ * g₁) * ((b * (d₂ * g₂)) * (d₃ * g₃))) =
          (a * (d₁ * (b * d₂ * d₃))) * (g₁ * g₂ * g₃) := by ac_rfl
    exact he _ _ _ _ _ _ _ _
  have hHbd (z : Z × Z) : ENNReal.ofReal ‖H z‖ ≤ ENNReal.ofReal D₀ * ∫⁻ u : U,
      G M' (t, x) u * G n₁ u z.1.1 * G n₂ u z.2.1 := by
    refine ((ENNReal.ofReal_le_ofReal (norm_integral_le_lintegral_norm _)).trans
      ENNReal.ofReal_toReal_le).trans ?_
    apply (lintegral_mono fun u : D => hBB u z).trans
    have hm : Measurable (fun u : U => G M' (t, x) u * G n₁ u z.1.1 * G n₂ u z.2.1) :=
      (((measurable_cutoffQuadraticLagGaussian c M').comp
        (measurable_const.prodMk measurable_id)).mul
          ((measurable_cutoffQuadraticLagGaussian c n₁).comp
            (measurable_id.prodMk measurable_const))).mul
              ((measurable_cutoffQuadraticLagGaussian c n₂).comp
                (measurable_id.prodMk measurable_const))
    rw [lintegral_subtype_comap hD
      (fun u : U => ENNReal.ofReal D₀ * (G M' (t, x) u * G n₁ u z.1.1 * G n₂ u z.2.1)),
      lintegral_const_mul _ hm]
    exact mul_le_mul_right (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)) _
  -- The last algebraic step and transport from the fixed-cylinder integral use the same rows.
  have hHN := cutoffQuadratic_countedGaussian_sq_le (μ := μ) Measure.restrict_le_self hc hm hn₁ hn₂
    (t, x) (ENNReal.ofReal D₀) H hHi (ae_of_all _ hHbd)
  let Kmax := max M' (max n₁ n₂)
  have hKb : 0 < Kmax := hm.trans_le (le_max_left _ _)
  have hqr : (∫ z, H z ^ 2 ∂ν.prod ν) ≤ D₀ ^ 2 * C₁ ^ 2 / (M' * n₁ * n₂ * Kmax) ^ 4 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    have ha : Fintype.card a = Module.finrank ℝ Y := Fintype.card_fin _
    rw [ha, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hD₀,
      ← ENNReal.ofReal_pow (Nat.cast_nonneg (α := ℝ) _),
      ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hHN
    refine hHN.trans_eq ?_
    congr 1
    dsimp [C₁, Kmax]
    ring
  have hS := cutoffQuadratic_gaussianVariance_sqrt_le
    (A := ‖ℓ‖ * Aq * b ^ 3) (C := C₁) (H := ∫ z, H z ^ 2 ∂ν.prod ν)
    (by positivity) hC₁ hm hn₁ hn₂ (integral_nonneg fun _ => sq_nonneg _) r hqr
  let f (ω : Ω) (s : ℝ) (y : Torus2) := Q (L ω N₁ s y) (covD (yAct S) (I.B s) k (L ω N₂ s) y)
  let J' (ω : Ω) := ∫ u : D, β u (L ω N₁ u.1.1 u.1.2)
    (covD (yAct S) (I.B u.1.1) k (L ω N₂ u.1.1) u.1.2) ∂μ'
  have he : J =ᵐ[I.P] J' := by
    filter_upwards [hJet I hI] with ω hω
    obtain ⟨hi, he⟩ := (hω m M N₁ N₂ k Q).2 w hw t ht x
    change ℓ (spaceTimeDerivativeWord (yAct S) I.B I.T
      (dyadicDuhamel (yKernel I.q I.p) χ M' (f ω)) w t x) = J' ω
    rw [he, ← ℓ.integral_comp_comm hi]
    unfold J'
    let j (u : U) := ℓ (R u (f ω u.1 u.2))
    rw [show schauderCylinder I.T = μ from
      Measure.restrict_prod_eq_prod_univ (Ioc 0 I.T)]
    rw [← integral_subtype_comap hD j]
    apply integral_congr_ae
    exact ae_of_all _ fun u => (hβ u _ _).symm
  refine ⟨hJi.congr he.symm, fun p hp => ?_⟩
  have hmean := integral_congr_ae he
  have hmean' : (fun _ : Ω => ∫ ξ, J ξ ∂I.P) =ᵐ[I.P] fun _ => ∫ ξ, J' ξ ∂I.P :=
    ae_of_all _ fun _ => hmean
  have hce : (fun ω => J ω - ∫ ξ, J ξ ∂I.P) =ᵐ[I.P]
      fun ω => J' ω - ∫ ξ, J' ξ ∂I.P := he.sub hmean'
  refine (eLpNorm_congr_ae (p := ENNReal.ofReal p) hce).le.trans ?_
  refine (hMom p (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ 24 * p * (2 * (‖ℓ‖ * Aq * b ^ 3) * C₁ * M' ^ r / Kmax) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    _ = H₀ * ‖ℓ‖ * p * I.T ^ (-3 * deltaLossOf ϰ) * M' ^ r / Kmax := by
      dsimp [H₀, b]
      rw [mul_pow, ← Real.rpow_mul_natCast hI.2.2.1.1.le]
      rw [show -deltaLossOf ϰ * (↑(3 : ℕ) : ℝ) = -3 * deltaLossOf ϰ by push_cast; ring]
      ring
    _ ≤ _ := by
      have hk : Kmax = (2 : ℝ) ^ max M (max N₁ N₂) := by
        dsimp [Kmax, M', n₁, n₂]
        rw [← Monotone.map_max (pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2)),
          ← Monotone.map_max (pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2))]
      rw [← hk]
      apply div_le_div_of_nonneg_right _ hKb.le
      have hh : H₀ ≤ 1 + H₀ := le_add_of_nonneg_left zero_le_one
      gcongr
      exact Real.rpow_nonneg hI.2.2.1.1.le _

/-- Internal. Pointwise centered outer-jet moments, with the specified output-band loss. -/
@[expose] def CenteredOuterJetEstimate (S : YMHSetting n 𝔤 V) (χ : ℝ → ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (loss : ℝ) : Prop :=
  UniformBound.{u} S χ (fun I ϰ C =>
    ∀ m M N₁ N₂ : ℕ, ∀ k : Fin 2, ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 13 →
    ∀ t ∈ Ioc 0 I.T, ∀ x : Torus2,
    let L := fun ω j => (I.D ϰ ω m).ansatz.linear j
    let J (ω : _) := spaceTimeDerivativeWord (yAct S) I.B I.T
      (dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ M)
        (fun s y => Q (L ω N₁ s y) (covD (yAct S) (I.B s) k (L ω N₂ s) y))) w t x
    Integrable J I.P ∧ ∀ p : ℝ, 2 ≤ p →
      eLpNorm (fun ω => J ω - ∫ ξ, J ξ ∂I.P) (ENNReal.ofReal p) I.P ≤
        ENNReal.ofReal (C * p * I.T ^ (-3 * deltaLossOf ϰ) *
          ((2 : ℝ) ^ M) ^ ((parabolicOrder w : ℝ) - loss) / (2 : ℝ) ^ max M (max N₁ N₂)))

/-- Internal. The actual centered outer jets have the paper's loss-zero scaling. -/
theorem cutoffQuadratic_centeredOuterJetEstimate (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    CenteredOuterJetEstimate.{u} S χ Q 0 := by
  classical
  have hs := eventually_cutoffQuadratic_bandIntegral_test_bound S hχ Q
  unfold UniformBound at hs
  unfold CenteredOuterJetEstimate UniformBound
  filter_upwards [hs] with C₀ h
  filter_upwards [h] with ϰ h
  obtain ⟨T₀, hT₀, C, hC, h⟩ := h
  let a := Fin (Module.finrank ℝ Y)
  let d := (Fintype.card a : ℝ)
  let e := stdOrthonormalBasis ℝ Y
  let ℓ (i : a) := innerSL ℝ (e i)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨T₀, hT₀, (d + 1) * C, mul_pos (by linarith) hC, ?_⟩
  intro Ω _ I hI m M N₁ N₂ k w hw t ht x L J
  let : IsProbabilityMeasure I.P := hI.1
  have hℓ (i : a) : ‖ℓ i‖ = 1 := (innerSL_apply_norm _ _).trans (e.norm_eq_one i)
  have hcoord (i : a) : Integrable (fun ω => ℓ i (J ω)) I.P :=
    (h I hI m M N₁ N₂ k w hw t ht x (ℓ i)).1
  have hsum (v : Y) : ∑ i : a, ℓ i v • e i = v := e.sum_repr' v
  have hJ : Integrable J I.P :=
    (integrable_finsetSum _ (fun i _ => (hcoord i).smul_const (e i))).congr
      (ae_of_all _ (fun ω => hsum (J ω)))
  refine ⟨hJ, fun p hp => ?_⟩
  let J₀ (ω : Ω) := J ω - ∫ ξ, J ξ ∂I.P
  let F (i : a) (ω : Ω) := (ℓ i (J₀ ω)) • e i
  have hF : J₀ = ∑ i : a, F i := by
    ext ω
    rw [Finset.sum_apply]
    exact (hsum _).symm
  let U := C * p * I.T ^ (-3 * deltaLossOf ϰ) * ((2 : ℝ) ^ M) ^ parabolicOrder w /
    (2 : ℝ) ^ max M (max N₁ N₂)
  have hU : 0 ≤ U := by
    dsimp [U]
    exact div_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg hC.le (by linarith)) (Real.rpow_nonneg hI.2.2.1.1.le _))
      (by positivity)) (by positivity)
  have hLp (i : a) : eLpNorm (F i) (ENNReal.ofReal p) I.P ≤ ENNReal.ofReal U := by
    have hi : ℓ i (∫ ξ, J ξ ∂I.P) = ∫ ξ, ℓ i (J ξ) ∂I.P :=
      ((ℓ i).integral_comp_comm hJ).symm
    have hF' (ω : Ω) : ‖F i ω‖ = ‖ℓ i (J ω) - ∫ ξ, ℓ i (J ξ) ∂I.P‖ := by
      simp only [F, J₀, norm_smul, e.norm_eq_one, mul_one, map_sub, hi]
    have hJ₀ : AEStronglyMeasurable J₀ I.P :=
      (hJ.sub (integrable_const _)).aestronglyMeasurable
    have hFm : AEStronglyMeasurable (F i) I.P :=
      ((ℓ i).continuous.comp_aestronglyMeasurable hJ₀).smul aestronglyMeasurable_const
    refine (eLpNorm_mono hFm (fun ω => (hF' ω).le)).trans ?_
    simpa only [hℓ i, mul_one, U] using (h I hI m M N₁ N₂ k w hw t ht x (ℓ i)).2 p hp
  have hp' : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  change eLpNorm J₀ _ _ ≤ _
  rw [hF]
  refine (eLpNorm_sum_le hp').trans ((Finset.sum_le_sum fun i _ => hLp i).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_zero, Real.rpow_natCast]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hd]
  apply ENNReal.ofReal_le_ofReal
  calc
    d * U ≤ (d + 1) * U := mul_le_mul_of_nonneg_right (by linarith) hU
    _ = _ := by dsimp [U]; ring

/-- Internal. The cutoff supremum of a fixed centered outer jet has the same scaling
as at one cutoff. The zero range and plateau leave at most five cutoffs. -/
theorem cutoffQuadratic_centeredOuterJet_cutoffSup (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    UniformBound.{u} S χ (fun I ϰ C =>
      ∀ M N₁ N₂ : ℕ, ∀ k : Fin 2, ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 13 →
      ∀ t ∈ Ioc 0 I.T, ∀ x : Torus2,
      let L := fun ω m j => (I.D ϰ ω m).ansatz.linear j
      let J m (ω : _) := spaceTimeDerivativeWord (yAct S) I.B I.T
        (dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ M)
          (fun s y => Q (L ω m N₁ s y) (covD (yAct S) (I.B s) k (L ω m N₂ s) y))) w t x
      let U (ω : _) := ⨆ m, ‖J m ω - ∫ ξ, J m ξ ∂I.P‖ₑ
      AEMeasurable U I.P ∧ ∀ p : ℝ, 2 ≤ p →
        eLpNorm U (ENNReal.ofReal p) I.P ≤ ENNReal.ofReal (C * p * I.T ^ (-3 * deltaLossOf ϰ) *
          ((2 : ℝ) ^ M) ^ parabolicOrder w / (2 : ℝ) ^ max M (max N₁ N₂))) := by
  have h := cutoffQuadratic_centeredOuterJetEstimate.{u} S hχ Q
  unfold CenteredOuterJetEstimate UniformBound at h
  unfold UniformBound
  filter_upwards [h] with C₀ h
  filter_upwards [h] with ϰ h
  obtain ⟨T₀, hT₀, C, hC, h⟩ := h
  refine ⟨T₀, hT₀, 5 * C, mul_pos (by norm_num) hC, ?_⟩
  intro Ω _ I hI M N₁ N₂ k w hw t ht x L J U
  let : IsProbabilityMeasure I.P := hI.1
  let F (m : ℕ) (ω : Ω) := J m ω - ∫ ξ, J m ξ ∂I.P
  have hJ (m : ℕ) : Integrable (J m) I.P := (h I hI m M N₁ N₂ k w hw t ht x).1
  have hF (m : ℕ) : AEStronglyMeasurable (F m) I.P :=
    ((hJ m).sub (integrable_const _)).aestronglyMeasurable
  let cap := max N₁ N₂
  have hZero (m : ℕ) (hm : m + 2 ≤ cap) : J m = 0 := by
    funext ω
    have hz := (cutoffQuadraticDuhamel_band_cutoff I hχ hI.2.2.2.1 ϰ Q k M N₁ N₂ ω).1 m hm
    have eq := congrArg (fun f => spaceTimeDerivativeWord (yAct S) I.B I.T f w t x) hz
    change J m ω = spaceTimeDerivativeWord (yAct S) I.B I.T 0 w t x at eq
    exact eq.trans (by rw [spaceTimeDerivativeWord_zero]; rfl)
  have hPlateau (m : ℕ) (hm : cap + 3 ≤ m) : J m = J (cap + 3) := by
    funext ω
    exact congrArg (fun f => spaceTimeDerivativeWord (yAct S) I.B I.T f w t x)
      ((cutoffQuadraticDuhamel_band_cutoff I hχ hI.2.2.2.1 ϰ Q k M N₁ N₂ ω).2 m hm)
  have he (m : ℕ) : AEMeasurable (fun ω => ‖F m ω‖ₑ) I.P := (hF m).enorm
  refine ⟨AEMeasurable.iSup he, fun p hp => ?_⟩
  let B := C * p * I.T ^ (-3 * deltaLossOf ϰ) * ((2 : ℝ) ^ M) ^ parabolicOrder w /
    (2 : ℝ) ^ max M (max N₁ N₂)
  have hBound (m : ℕ) : eLpNorm (fun ω => ‖F m ω‖ₑ) (ENNReal.ofReal p) I.P ≤
      ENNReal.ofReal B := by
    rw [eLpNorm_enorm _ (hF m)]
    simpa only [sub_zero, Real.rpow_natCast, B] using (h I hI m M N₁ N₂ k w hw t ht x).2 p hp
  have hSup := (eLpNorm_iSup_le_of_dyadic_cutoff_plateau (B := ENNReal.ofReal B)
    (ENNReal.one_le_ofReal.mpr (by linarith : 1 ≤ p)) cap (fun m ω => ‖F m ω‖ₑ) he
    (fun m hm => ae_of_all _ fun ω => by simp [F, hZero m hm])
    (fun m hm => ae_of_all _ fun ω => by simp only [F, hPlateau m hm]) hBound).2
  refine hSup.trans_eq ?_
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (5 : ℝ))]
  congr 1
  dsimp [B]
  ring

/-- Internal. Summable moments of band norms and their cutoff plateaus give the
cutoff-supremum moment and the pathwise two-cutoff limit of a dominated field. -/
theorem cutoffQuadratic_control_of_summable_cutoffBands
    {E F Ω' ι : Type*} [AddGroup E] [Sub F] [MeasurableSpace Ω'] [Denumerable ι]
    {P : Measure Ω'} [IsProbabilityMeasure P]
    (X : Ω' → ℕ → F) (N : F → ℝ≥0∞)
    (U : Ω' → ℕ → ι → E) (B : ι → E → ℝ≥0∞) (cap : ι → ℕ)
    (b : ι → ℝ≥0∞) (hb : (∑' i, b i) < ⊤) {A : ℝ} (hA : 0 ≤ A)
    (hN : ∀ m, AEMeasurable (fun ω => N (X ω m)) P)
    (hB : ∀ i m, AEMeasurable (fun ω => B i (U ω m i)) P)
    (hB₀ : ∀ i, B i 0 = 0)
    (hSub : ∀ i v w, B i (v - w) ≤ B i v + B i w)
    (hZero : ∀ i m, m + 2 ≤ cap i → ∀ ω, U ω m i = 0)
    (hPlateau : ∀ i m, cap i + 3 ≤ m → ∀ ω, U ω m i = U ω (cap i + 3) i)
    (hMoment : ∀ i m (p : ℝ), 2 ≤ p →
      eLpNorm (fun ω => B i (U ω m i)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (A * p) * b i)
    (hDom : ∀ᵐ ω ∂P, ∀ m, N (X ω m) ≤ ∑' i, B i (U ω m i))
    (hDiff : ∀ᵐ ω ∂P, ∀ mm : ℕ × ℕ,
      N (X ω mm.1 - X ω mm.2) ≤ ∑' i, B i (U ω mm.1 i - U ω mm.2 i)) :
    Control P X N 2 (5 * A * (∑' i, b i).toReal) := by
  classical
  let V (i : ι) (ω : Ω') := ⨆ m, B i (U ω m i)
  let Z (ω : Ω') := ∑' i, V i ω
  have hV (i : ι) : AEMeasurable (V i) P := AEMeasurable.iSup (hB i)
  have hZ : AEMeasurable Z P := AEMeasurable.tsum hV
  have hZMom (p : ℝ) (hp : 2 ≤ p) :
      eLpNorm Z (ENNReal.ofReal p) P ≤ ENNReal.ofReal (5 * A * (∑' i, b i).toReal * p) := by
    let V' (i : ι) := (hV i).mk (V i)
    let e := (Denumerable.eqv ι).symm
    have he : Z =ᵐ[P] fun ω => ∑' j : ℕ, V' (e j) ω := by
      filter_upwards [ae_all_iff.2 fun i => (hV i).ae_eq_mk] with ω hω
      exact (tsum_congr hω).trans (e.tsum_eq (fun i => V' i ω)).symm
    have hV' (i : ι) : eLpNorm (V' i) (ENNReal.ofReal p) P ≤
        5 * (ENNReal.ofReal (A * p) * b i) := by
      rw [← eLpNorm_congr_ae (hV i).ae_eq_mk]
      exact (eLpNorm_iSup_le_of_dyadic_cutoff_plateau
        (ENNReal.one_le_ofReal.mpr (by linarith)) (cap i) (fun m ω => B i (U ω m i)) (hB i)
        (fun m hm => ae_of_all _ fun ω => by
          change B i (U ω m i) = 0
          rw [hZero i m hm ω, hB₀])
        (fun m hm => ae_of_all _ fun ω => congrArg (B i) (hPlateau i m hm ω))
        (fun m => hMoment i m p hp)).2
    rw [eLpNorm_congr_ae he]
    have hsum := eLpNorm_tsum_weighted_iSup_ennreal_le (ι := fun _ => Unit)
      (D := fun j _ => V' (e j)) (fun j _ => (hV (e j)).measurable_mk)
      (by linarith : 1 ≤ p) (fun _ => 1) _ (fun _ => ENNReal.one_ne_top) (fun j _ => hV' (e j))
    simp only [iSup_unique, one_mul, Fintype.card_unit, Nat.cast_one, ENNReal.one_rpow] at hsum
    refine hsum.trans_eq ?_
    simp_rw [← mul_assoc, ENNReal.tsum_mul_left]
    rw [e.tsum_eq b]
    conv_lhs => rw [← ENNReal.ofReal_toReal hb.ne]
    rw [← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (5 : ℝ)), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hs : AEMeasurable (fun ω => ⨆ m, N (X ω m)) P := AEMeasurable.iSup hN
  refine ⟨⟨hs, ?_⟩, hN, ?_⟩
  · intro p hp
    have he : ∀ᵐ ω ∂P, (⨆ m, N (X ω m)) ≤ Z ω :=
      hDom.mono fun ω hω => iSup_le fun m => (hω m).trans
        (tsum_le_tsum fun i => le_iSup (fun k => B i (U ω k i)) m)
    refine (eLpNorm_mono_enorm_ae (g := Z) hs.aestronglyMeasurable
      (he.mono fun _ h => by simpa only [enorm_eq_self] using h)).trans ?_
    norm_num only [Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]
    exact hZMom p hp
  · have hL1 : (∫⁻ ω, Z ω ∂P) ≤ eLpNorm Z (ENNReal.ofReal 2) P := by
      simpa only [eLpNorm_one_eq_lintegral_enorm hZ.aestronglyMeasurable, enorm_eq_self] using
        (eLpNorm_le_eLpNorm_of_exponent_le (μ := P) (f := Z) (by norm_num : 1 ≤ ENNReal.ofReal 2))
    have hZint : (∫⁻ ω, Z ω ∂P) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hL1.trans (hZMom 2 le_rfl))
    filter_upwards [ae_lt_top' hZ hZint, hDiff] with ω hω hD
    have hMaj : (∑' i, (V i ω + V i ω)) ≠ ⊤ := by
      rw [tsum_add]
      exact ENNReal.add_ne_top.mpr ⟨hω.ne, hω.ne⟩
    have ht := tendsto_tsum_cutoffDifferences_of_plateau
      (fun mm i => B i (U ω mm.1 i - U ω mm.2 i)) (fun i => V i ω + V i ω) hMaj
      (fun mm i => (hSub i _ _).trans (add_le_add
        (le_iSup (fun m => B i (U ω m i)) mm.1) (le_iSup (fun m => B i (U ω m i)) mm.2)))
      (fun i => ⟨cap i + 3, fun mm hm => by
        rw [hPlateau i mm.1 hm.1 ω, hPlateau i mm.2 hm.2 ω, sub_self, hB₀]⟩)
    exact ENNReal.tendsto_atTop_zero.2 fun ε hε => by
      obtain ⟨mm, hm⟩ := ENNReal.tendsto_atTop_zero.1 ht ε hε
      exact ⟨mm, fun nn hn => (hD nn).trans (hm nn hn)⟩

end YangMillsGlobal.Proofs.CutoffEnhancement
