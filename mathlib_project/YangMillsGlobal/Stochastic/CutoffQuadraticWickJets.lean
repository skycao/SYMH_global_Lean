/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffEnhancementRealizations
public import YangMillsGlobal.Stochastic.CutoffLinearJetMoments
public import YangMillsGlobal.Stochastic.SecondChaosMoments
public import YangMillsGlobal.LocalTheory.SchauderInterfaces

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Heat.CovariantIntegralCalculus
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.LocalTheory.SchauderKernelRows
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.SolutionNormSeries
import YangMillsGlobal.LocalTheory.SpaceTimeWordCalculus
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.Stochastic.CylindricalDyadicReconstruction
import YangMillsGlobal.Stochastic.CylindricalTimeIntegralVersion
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Tested cylindrical rows for cutoff quadratic forcings -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Y" => NoiseSpace 𝔤 V

private abbrev Cover := Fin 2 → ℝ
private abbrev Terminal := ℝ × Cover

variable {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type u} [MeasurableSpace Ω]

/-- Internal. A scalar test of a terminal jet splits into its two projected Wiener rows. -/
theorem exists_ae_cutoffLinearJet_projectedTest (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m j k : ℕ)
    (v : Fin k → ℝ × (Fin 2 → ℝ)) (z : ℝ × (Fin 2 → ℝ)) (hz : z.1 ∈ Ioc 0 I.T)
    (ℓ : Y →L[ℝ] ℝ) :
    letI : IsProbabilityMeasure I.P := hI.1
    ∃ (f : cylindricalIntervalClosure Conn) (g : cylindricalIntervalClosure V),
      (ℓ.comp yInl = 0 → f = 0) ∧ (ℓ.comp yInr = 0 → g = 0) ∧
      (fun ω => ℓ (cutoffLinearJet I ϰ m j v ω z)) =ᵐ[I.P] fun ω =>
        hI.2.1.noiseConn.cylindricalIntegration f ω +
          hI.2.1.noiseHiggs.cylindricalIntegration g ω := by
  let : IsProbabilityMeasure I.P := hI.1
  obtain ⟨F, G, _, _, hRow⟩ := exists_ae_cutoffLinearJet_rows I hχ hT₀ hκ₁ hI m j k v z hz
  refine ⟨cylindricalVectorTest F (ℓ.comp yInl), cylindricalVectorTest G (ℓ.comp yInr),
    fun h => by simp [h, cylindricalVectorTest], fun h => by simp [h, cylindricalVectorTest], ?_⟩
  filter_upwards [hRow,
    hI.2.1.noiseConn.ae_apply_cylindricalVectorIntegral F (ℓ.comp yInl),
    hI.2.1.noiseHiggs.ae_apply_cylindricalVectorIntegral G (ℓ.comp yInr)] with ω hω hf hg
  exact (congrArg ℓ hω).trans ((map_add ℓ _ _).trans (congrArg₂ (· + ·) hf hg))

/-- Internal. The tested value and covariant first derivative are finite sums of terminal jets,
on the same event of smoothness as the cutoff bands. -/
theorem ae_cutoffLinearSum_firstJet (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) :
    ∀ᵐ ω ∂I.P, ∀ m t, t ∈ Ioc 0 I.T → ∀ (x : Fin 2 → ℝ) (i : Fin 2),
      I.L ω m t (torusProj x) =
        ∑ j ∈ cappedScales I.T (m + 1), cutoffLinearJet I ϰ m j Fin.elim0 ω (t, x) ∧
      covD (yAct S) (I.B t) i (I.L ω m t) (torusProj x) =
        ∑ j ∈ cappedScales I.T (m + 1),
          (cutoffLinearJet I ϰ m j (fun _ : Fin 1 => (0, Pi.single i 1)) ω (t, x) +
            yAct S (I.B t (torusProj x) i)
              (cutoffLinearJet I ϰ m j Fin.elim0 ω (t, x))) := by
  obtain ⟨_, _, hReal⟩ := ae_cutoffLinearRealizations I hχ hT₀ hκ hκ₁ hI
  filter_upwards [hReal] with ω hω m t ht x i
  let A (j : ℕ) := (I.D ϰ ω m).ansatz.linear j
  let s := cappedScales I.T (m + 1)
  let D : Set Terminal := Ioc 0 I.T ×ˢ univ
  have hz : (t, x) ∈ D := ⟨ht, mem_univ _⟩
  have hd : UniqueDiffOn ℝ D := (uniqueDiffOn_Ioc _ _).prod uniqueDiffOn_univ
  have hL (r : ℝ) (y : Torus2) : I.L ω m r y = ∑ j ∈ s, A j r y := by
    unfold Inputs.L cutoffLinearSum linSum
    exact Finset.sum_congr rfl fun j _ => (cutoffLinear_eq_raw I hχ hI.2.2.2.1 ϰ ω m j r y).symm
  have hR (j : ℕ) :
      HasFDerivAt (fun y : Cover => A j t (torusProj y))
        ((fderivWithin ℝ (fun z : Terminal => A j z.1 (torusProj z.2)) D (t, x)).comp
          ((0 : Cover →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Cover))) x := by
    have hDiff := ((hω m j).1.differentiableOn (by simp) (t, x) hz).hasFDerivWithinAt
    exact hDiff.comp_hasFDerivAt x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
      (Eventually.of_forall fun y : Cover => (show (t, y) ∈ D from ⟨ht, mem_univ _⟩))
  have hzero (j : ℕ) : cutoffLinearJet I ϰ m j Fin.elim0 ω (t, x) = A j t (torusProj x) :=
    iteratedFDerivWithin_zero_apply _
  have hone (j : ℕ) :
      cutoffLinearJet I ϰ m j (fun _ : Fin 1 => (0, Pi.single i 1)) ω (t, x) =
        fderiv ℝ (fun y : Cover => A j t (torusProj y)) x (Pi.single i 1) := by
    unfold cutoffLinearJet
    rw [iteratedFDerivWithin_one_apply (hd _ hz), (hR j).fderiv]
    rfl
  have hsum := HasFDerivAt.fun_sum (u := s) (fun j _ => hR j)
  have hslice : (I.L ω m t ∘ torusProj) = fun y : Cover => ∑ j ∈ s, A j t (torusProj y) :=
    funext fun y => hL t (torusProj y)
  have hdiff : DifferentiableAt ℝ (I.L ω m t ∘ torusProj) x := hslice ▸ hsum.differentiableAt
  refine ⟨by simpa only [hzero] using hL t (torusProj x), ?_⟩
  rw [covD, torusPartial_torusProj hdiff, hslice, hsum.fderiv, sum_apply, hL, map_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hzero, hone, (hR j).fderiv]

private theorem ae_sum_cylindricalIntegration
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W) (s : Finset ℕ)
    (f : ℕ → cylindricalIntervalClosure E) :
    (fun ω => ∑ j ∈ s, hW.cylindricalIntegration (f j) ω) =ᵐ[P]
      hW.cylindricalIntegration (∑ j ∈ s, f j) := by
  rw [map_sum]
  exact (Lp.coeFn_fun_finsetSum s (fun j => hW.cylindricalIntegration (f j))).symm

private theorem ae_add_cylindricalIntegration
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W)
    (f g : cylindricalIntervalClosure E) :
    (fun ω => hW.cylindricalIntegration f ω + hW.cylindricalIntegration g ω) =ᵐ[P]
      hW.cylindricalIntegration (f + g) := by
  rw [map_add]
  exact (Lp.coeFn_add _ _).symm

/-- Internal. The scalar tests of the actual cutoff value and first covariant derivative are
represented by closed rows from the two noise sectors. A test vanishing on one sector has
zero row in that sector. -/
theorem exists_ae_cutoffLinearSum_covD_projectedTest (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2)
    (i : Fin 2) (ℓ₀ ℓ₁ : Y →L[ℝ] ℝ) :
    letI : IsProbabilityMeasure I.P := hI.1
    ∃ (f : cylindricalIntervalClosure Conn) (g : cylindricalIntervalClosure V),
      (ℓ₀.comp yInl = 0 → ℓ₁.comp yInl = 0 → f = 0) ∧
      (ℓ₀.comp yInr = 0 → ℓ₁.comp yInr = 0 → g = 0) ∧
      (fun ω => ℓ₀ (I.L ω m t x) + ℓ₁ (covD (yAct S) (I.B t) i (I.L ω m t) x)) =ᵐ[I.P]
        fun ω => hI.2.1.noiseConn.cylindricalIntegration f ω +
          hI.2.1.noiseHiggs.cylindricalIntegration g ω := by
  let : IsProbabilityMeasure I.P := hI.1
  let W := hI.2.1
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let s := cappedScales I.T (m + 1)
  let b := I.B t (torusProj ξ) i
  let A := (yAct S b).toContinuousLinearMap
  let ℓ := ℓ₀ + ℓ₁.comp A
  have hA₀ (v : Conn) : A (yInl v) = yInl (oneFormAct S.bracket b v) := by
    change WithLp.toLp 2 (WithLp.toLp 2 (fun j => S.bracket b (v j)), S.ρStar b (0 : V)) =
      WithLp.toLp 2 (WithLp.toLp 2 (fun j => S.bracket b (v j)), (0 : V))
    rw [map_zero]
  have hA₁ (v : V) : A (yInr v) = yInr (S.ρStar b v) := by
    change WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin 2 => S.bracket b (0 : 𝔤)), S.ρStar b v) =
      WithLp.toLp 2 ((0 : Conn), S.ρStar b v)
    simp only [map_zero]
    rfl
  choose f₀ g₀ h₀ using fun j : ℕ =>
    exists_ae_cutoffLinearJet_projectedTest I hχ hT₀ hκ₁ hI m j 0 Fin.elim0 (t, ξ) ht ℓ
  choose f₁ g₁ h₁ using fun j : ℕ =>
    exists_ae_cutoffLinearJet_projectedTest I hχ hT₀ hκ₁ hI m j 1
      (fun _ => (0, Pi.single i 1)) (t, ξ) ht ℓ₁
  refine ⟨∑ j ∈ s, (f₀ j + f₁ j), ∑ j ∈ s, (g₀ j + g₁ j), ?_, ?_, ?_⟩
  · intro hℓ₀ hℓ₁
    have hℓ : ℓ.comp yInl = 0 := by
      ext u
      have h (v : Conn) : ℓ₁ (yInl v) = 0 :=
        congrArg (fun L : Conn →L[ℝ] ℝ => L v) hℓ₁
      change ℓ₀ (yInl u) + ℓ₁ (A (yInl u)) = 0
      rw [hA₀, h, add_zero]
      exact congrArg (fun L : Conn →L[ℝ] ℝ => L u) hℓ₀
    exact Finset.sum_eq_zero fun j _ => by rw [(h₀ j).1 hℓ, (h₁ j).1 hℓ₁, add_zero]
  · intro hℓ₀ hℓ₁
    have hℓ : ℓ.comp yInr = 0 := by
      ext u
      have h (v : V) : ℓ₁ (yInr v) = 0 := congrArg (fun L : V →L[ℝ] ℝ => L v) hℓ₁
      change ℓ₀ (yInr u) + ℓ₁ (A (yInr u)) = 0
      rw [hA₁, h, add_zero]
      exact congrArg (fun L : V →L[ℝ] ℝ => L u) hℓ₀
    exact Finset.sum_eq_zero fun j _ => by rw [(h₀ j).2.1 hℓ, (h₁ j).2.1 hℓ₁, add_zero]
  · have hSum := ae_cutoffLinearSum_firstJet I hχ hT₀ hκ hκ₁ hI
    filter_upwards [hSum, ae_all_iff.2 (fun j => (h₀ j).2.2),
      ae_all_iff.2 (fun j => (h₁ j).2.2),
      ae_all_iff.2 (fun j => ae_add_cylindricalIntegration W.noiseConn (f₀ j) (f₁ j)),
      ae_all_iff.2 (fun j => ae_add_cylindricalIntegration W.noiseHiggs (g₀ j) (g₁ j)),
      ae_sum_cylindricalIntegration W.noiseConn s (fun j => f₀ j + f₁ j),
      ae_sum_cylindricalIntegration W.noiseHiggs s (fun j => g₀ j + g₁ j)]
      with ω hω he₀ he₁ hc hp hsc hsp
    rw [(hω m t ht ξ i).1, (hω m t ht ξ i).2, map_sum, map_sum, ← Finset.sum_add_distrib,
      ← hsc, ← hsp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hc j, ← hp j, map_add]
    change _ + (_ + ℓ₁ (A (cutoffLinearJet I ϰ m j Fin.elim0 ω (t, ξ)))) = _
    have hEq := congrArg₂ (· + ·) (he₀ j) (he₁ j)
    change (ℓ₀ (cutoffLinearJet I ϰ m j Fin.elim0 ω (t, ξ)) +
      ℓ₁ (A (cutoffLinearJet I ϰ m j Fin.elim0 ω (t, ξ)))) + _ = _ at hEq
    linear_combination hEq

/-- Internal. The tested cutoff value and first covariant derivative can be added on the
original Wiener space. The row is the sum of the two orthogonal sector embeddings. -/
theorem exists_ae_cutoffLinearSum_covD_test (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2)
    (i : Fin 2) (ℓ₀ ℓ₁ : Y →L[ℝ] ℝ) :
    letI : IsProbabilityMeasure I.P := hI.1
    ∃ f : cylindricalIntervalClosure Y,
      (fun ω => ℓ₀ (I.L ω m t x) + ℓ₁ (covD (yAct S) (I.B t) i (I.L ω m t) x)) =ᵐ[I.P]
        hI.2.1.cylindricalIntegration f := by
  let : IsProbabilityMeasure I.P := hI.1
  let W := hI.2.1
  obtain ⟨f, g, _, _, he⟩ :=
    exists_ae_cutoffLinearSum_covD_projectedTest I hχ hT₀ hκ hκ₁ hI m ht x i ℓ₀ ℓ₁
  let a := cylindricalIntervalClosureMap (connectionNoiseEmbedding (V := V)) f
  let b := cylindricalIntervalClosureMap (higgsNoiseEmbedding (𝔤 := 𝔤)) g
  refine ⟨a + b, he.trans ?_⟩
  have h₀ : W.cylindricalIntegration a = W.noiseConn.cylindricalIntegration f :=
    W.cylindricalIntegration_connectionEmbedding f
  have h₁ : W.cylindricalIntegration b = W.noiseHiggs.cylindricalIntegration g :=
    W.cylindricalIntegration_higgsEmbedding g
  rw [← h₀, ← h₁]
  exact ae_add_cylindricalIntegration W a b

/-- Internal. The cutoff value and its covariant first derivatives admit joint versions on
the positive time-space slab, agreeing with the pathwise fields on a common event. -/
theorem exists_joint_cutoffLinearSum_covD (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) :
    let A := (Ioc (0 : ℝ) I.T) × Torus2
    ∃ (X : Ω × A → Y) (Z : Fin 2 → Ω × A → Y), StronglyMeasurable X ∧
      (∀ i, StronglyMeasurable (Z i)) ∧
      ∀ᵐ ω ∂I.P, ∀ z : A, X (ω, z) = I.L ω m z.1 z.2 ∧
        ∀ i, Z i (ω, z) = covD (yAct S) (I.B z.1) i (I.L ω m z.1) z.2 := by
  intro A
  let B := Ioc 0 I.T ×ˢ (univ : Set Cover)
  let r (x : Torus2) (i : Fin 2) :=
    ((AddCircle.measurableEquivIoc (2 * Real.pi) (0 : ℝ) (x i)).1 : ℝ)
  have hr : Measurable r := Measurable.of_eval fun i =>
    measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc (2 * Real.pi) 0).measurable.comp
      (measurable_pi_apply i))
  have hπ (x : Torus2) : torusProj (r x) = x := by
    funext i
    exact AddCircle.coe_equivIoc (p := 2 * Real.pi) (a := 0)
  let lift (z : A) : B := ⟨(z.1, r z.2), z.1.2, mem_univ _⟩
  have hLift : Measurable lift :=
    ((measurable_subtype_coe.comp measurable_fst).prodMk
      (hr.comp measurable_snd)).subtype_mk
  let J (p : Ω × A) := (p.1, lift p.2)
  have hJ : Measurable J := measurable_fst.prodMk (hLift.comp measurable_snd)
  let s := cappedScales I.T (m + 1)
  have h0 (j : ℕ) := exists_joint_cutoffLinearJet I hχ hT₀ hκ₁ hI m j 0 Fin.elim0
  have h1 (i : Fin 2) (j : ℕ) := exists_joint_cutoffLinearJet I hχ hT₀ hκ₁ hI m j 1
    (fun _ => (0, Pi.single i 1))
  choose X hXm hX using h0
  choose Z hZm hZ using h1
  let v (p : Ω × A) := ∑ j ∈ s, X j (J p)
  let d (i : Fin 2) (p : Ω × A) := ∑ j ∈ s, Z i j (J p)
  have hv : StronglyMeasurable v := by
    convert (Finset.stronglyMeasurable_sum s fun j _ => (hXm j).comp_measurable hJ) using 1
    funext p
    rw [Finset.sum_apply]
    rfl
  have hd (i : Fin 2) : StronglyMeasurable (d i) := by
    convert (Finset.stronglyMeasurable_sum s fun j _ => (hZm i j).comp_measurable hJ) using 1
    funext p
    rw [Finset.sum_apply]
    rfl
  have hB := hI.2.2.2.2.1.1.2.1.1
  have hb (i : Fin 2) : StronglyMeasurable (fun p : Ω × A => I.B p.2.1 p.2.2 i) := by
    let b : B → 𝔤 := fun z => I.B z.1.1 (torusProj z.1.2) i
    have hc : Continuous b := (PiLp.continuous_apply 2 _ i).comp
      (continuousOn_iff_continuous_domRestrict.1 hB.continuousOn)
    simpa only [b, lift, hπ, Function.comp_def] using
      hc.stronglyMeasurable.comp_measurable (hLift.comp measurable_snd)
  let w (i : Fin 2) (p : Ω × A) := d i p + yAct S (I.B p.2.1 p.2.2 i) (v p)
  have hw (i : Fin 2) : StronglyMeasurable (w i) := by
    have hAct := (yAct S).toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable
      ((hb i).prodMk hv)
    exact (hd i).add hAct
  refine ⟨v, w, hv, hw, ?_⟩
  filter_upwards [ae_cutoffLinearSum_firstJet I hχ hT₀ hκ hκ₁ hI, ae_all_iff.2 hX,
    ae_all_iff.2 fun i => ae_all_iff.2 (hZ i)] with ω hω hx hz z
  have he (i : Fin 2) := hω m z.1 z.1.2 (r z.2) i
  simp only [hπ] at he
  refine ⟨?_, fun i => ?_⟩
  · rw [(he 0).1]
    exact Finset.sum_congr rfl fun j _ => hx j (lift z)
  · change (∑ j ∈ s, Z i j (J (ω, z))) +
      yAct S (I.B z.1 z.2 i) (∑ j ∈ s, X j (J (ω, z))) = _
    rw [(he i).2, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg₂ (· + ·) (hz i j (lift z)) (congrArg (yAct S (I.B z.1 z.2 i)) (hx j (lift z)))

/-- Internal. The unregulated terminal covariant gradient on the joint heat-kernel fiber. -/
@[expose] noncomputable def cutoffQuadraticGradientKernel (I : Inputs S χ Ω) (k : Fin 2)
    (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2) : Y →L[ℝ] Y :=
  covD (kernelTerminalAction (yAct S)) (I.B t) k (yKernel I.q I.p s y t) x

private theorem sum_cutoffLinearWordKernel_covD (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    (hT : 0 < I.T) (hT₁ : I.T ≤ 1 / 128) (m : ℕ) (k : Fin 2)
    {s t : ℝ} (hs : s ∈ Ioc 0 t) (ht : t ≤ I.T) (y x : Torus2) :
    (∑ j ∈ cappedScales I.T (m + 1), cutoffLinearWordKernel I m j [some k] t x s y) =
      rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (t - s) • cutoffQuadraticGradientKernel I k s y t x := by
  let a := rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (t - s)
  let b (j : ℕ) := dyadicCutoffN χ ((2 : ℝ) ^ j) (t - s)
  have hlag : t - s ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1.le).trans (ht.trans (hT₁.trans (by norm_num)))⟩
  have hfull := sum_dyadic_lagLocalizedCovariantHeatKernel
    (fun _ _ _ _ => ContinuousLinearMap.id ℝ ℝ) hρ hχ.2.2.1 hχ.2.2.2 m hlag x y
  rw [show ((1 / 2 : ℝ) ^ m) = ((2 : ℝ) ^ m)⁻¹ by rw [one_div, inv_pow]] at hfull
  have hfull' : (∑ j ∈ Finset.range (m + 2), a * b j) = a := by
    simpa only [lagLocalizedCovariantHeatKernel, a, b, dyadicCutoffN, sum_apply,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] using
      congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hfull
  have hcap : (∑ j ∈ cappedScales I.T (m + 1), a * b j) = a := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).trans hfull'
    intro j hj hnot
    have hlt : (2 : ℝ) ^ j < lowDyadicScale I.T :=
      lt_of_not_ge fun h => hnot (Finset.mem_filter.mpr ⟨hj, h⟩)
    rw [show b j = 0 from dyadicCutoffN_eq_zero_of_lt_lowDyadicScale hχ hT hT₁
      ((sub_le_self t hs.1.le).trans ht) hlt, mul_zero]
  have he (j : ℕ) : cutoffLinearWordKernel I m j [some k] t x s y =
      (a * b j) • cutoffQuadraticGradientKernel I k s y t x := by
    change covD (kernelTerminalAction (yAct S)) (I.B t) k
      (fun x' => (a * b j) • yKernel I.q I.p s y t x') x = _
    exact congrFun (congrFun (spaceTimeDerivativeWord_smul
      (act := kernelTerminalAction (yAct S)) (B := I.B) (T := I.T)
      (a * b j) (fun r => yKernel I.q I.p s y r) [some k]) t) x
  simp_rw [he, ← Finset.sum_smul, hcap, a]

/-- Internal. The covariant first derivative of the full cutoff has deterministic rows
given by the adjoint gradient of the same kernel as the value, with the same regulator. -/
theorem exists_ae_cutoffLinearSum_covD_rows (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) (k : Fin 2) {t : ℝ} (ht : t ∈ Ioc 0 I.T)
    (x : Torus2) :
    letI : IsProbabilityMeasure I.P := hI.1
    ∃ F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ i, (F i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun s y => rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (t - s) •
          cutoffQuadraticGradientKernel I k s y t x) i 0 t) ∧
      (fun ω => covD (yAct S) (I.B t) k (I.L ω m t) x) =ᵐ[I.P]
        hI.2.1.cylindricalVectorIntegral F := by
  classical
  let : IsProbabilityMeasure I.P := hI.1
  let A := cappedScales I.T (m + 1)
  let μ : Measure (ℝ × Torus2) := volume
  let K (j : ℕ) := cutoffLinearWordKernel I m j [some k] t x
  let K₀ (s : ℝ) (y : Torus2) := rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (t - s) •
    cutoffQuadraticGradientKernel I k s y t x
  choose G hG hMatch using fun j : ℕ =>
    exists_ae_cutoffLinearWord_rows I hχ hT₀ hκ hκ₁ hI m j [some k] ht x
  let F (i : Fin (Module.finrank ℝ Y)) := ∑ j ∈ A, G j i
  refine ⟨F, ?_, ?_⟩
  · intro i
    have hcoeff : (F i : Lp Y 2 μ) = ∑ j ∈ A, (G j i : Lp Y 2 μ) :=
      map_sum (cylindricalIntervalClosure Y).subtype _ _
    rw [hcoeff]
    filter_upwards [Lp.coeFn_fun_finsetSum A (fun j => (G j i : Lp Y 2 μ)),
      ae_all_iff.2 fun j => hG j i] with z hsum hrow
    simp only [hsum, hrow]
    change (∑ j ∈ A, cylindricalKernelRowOn (K j) i 0 t z) = cylindricalKernelRowOn K₀ i 0 t z
    by_cases hz : z ∈ Prod.fst ⁻¹' Ioc 0 t
    · simp only [cylindricalKernelRowOn, indicator_of_mem hz, cylindricalKernelRow_eq_adjoint]
      have hk : (∑ j ∈ A, K j z.1 z.2) = K₀ z.1 z.2 :=
        sum_cutoffLinearWordKernel_covD I hχ hI.2.2.2.1 hI.2.2.1.1
          (hI.2.2.1.2.trans hT₀) m k hz ht.2 z.2 x
      rw [← hk, map_sum, sum_apply]
    · simp [cylindricalKernelRowOn, indicator_of_notMem hz]
  · obtain ⟨_, _, hSmooth⟩ := ae_cutoffLinearRealizations I hχ hT₀ hκ hκ₁ hI
    have hInt (i : Fin (Module.finrank ℝ Y)) :
        (hI.2.1.cylindricalIntegration (F i) : Ω → ℝ) =ᵐ[I.P]
          fun ω => ∑ j ∈ A, hI.2.1.cylindricalIntegration (G j i) ω := by
      rw [show hI.2.1.cylindricalIntegration (F i) =
        ∑ j ∈ A, hI.2.1.cylindricalIntegration (G j i) from map_sum _ _ _]
      exact Lp.coeFn_fun_finsetSum _ _
    filter_upwards [hSmooth, ae_all_iff.2 hMatch, ae_all_iff.2 hInt] with ω hs hω hsum
    let φ (j : ℕ) := (I.D ϰ ω m).ansatz.linear j
    have hL : I.L ω m = ∑ j ∈ A, φ j := by
      funext r y
      simp only [Finset.sum_apply]
      unfold Inputs.L cutoffLinearSum linSum
      exact Finset.sum_congr rfl fun j _ => (cutoffLinear_eq_raw I hχ hI.2.2.2.1 ..).symm
    have hw := spaceTimeDerivativeWord_finset_sum (act := yAct S) (B := I.B) (T := I.T) A
      (φ := φ) (fun j _ => isParabolicC10On_of_contDiffOn (yAct S)
        hI.2.2.2.2.1.1.2.1.1 (hs m j).1) (w := [some k])
          (show parabolicOrder [some k] ≤ 10 from (by decide : 1 ≤ 10)) t ht
    change covD (yAct S) (I.B t) k (I.L ω m t) x =
      hI.2.1.cylindricalVectorIntegral F ω
    rw [hL]
    change spaceTimeDerivativeWord (yAct S) I.B I.T (∑ j ∈ A, φ j) [some k] t x = _
    rw [hw, Finset.sum_apply]
    have he (j : ℕ) : spaceTimeDerivativeWord (yAct S) I.B I.T (φ j) [some k] t x =
        hI.2.1.cylindricalVectorIntegral (G j) ω := hω j
    simp only [he, IsCylindricalWiener.cylindricalVectorIntegral, hsum]
    simp_rw [Finset.sum_smul]
    exact Finset.sum_comm

/-- Internal. A real value represented by a cylindrical row has an integrable product with
any second such value. The covariance is the pairing of the deterministic rows and the
centered product has the exact second-chaos representative. -/
theorem cutoffQuadratic_testedPair
    (I : Inputs S χ Ω) [IsProbabilityMeasure I.P]
    (hW : IsCylindricalWiener I.filtration I.P I.W)
    {X Z : Ω → ℝ} {f g : cylindricalIntervalClosure Y}
    (hX : X =ᵐ[I.P] hW.cylindricalIntegration f)
    (hZ : Z =ᵐ[I.P] hW.cylindricalIntegration g) :
    Integrable (fun ω => X ω * Z ω) I.P ∧
      (∫ ω, X ω * Z ω ∂I.P) = inner ℝ f g ∧
      (fun ω => X ω * Z ω - ∫ η, X η * Z η ∂I.P) =ᵐ[I.P] hW.centeredPairLp f g := by
  have hMean : (∫ ω, X ω * Z ω ∂I.P) = inner ℝ f g :=
    (integral_congr_ae (hX.mul hZ)).trans (hW.integral_mul_cylindricalIntegration f g)
  refine ⟨(Lp.memLp _).integrable_mul (Lp.memLp _) |>.congr (hX.mul hZ).symm, hMean, ?_⟩
  rw [hMean]
  exact ((hX.mul hZ).sub (EventuallyEq.rfl : (fun _ : Ω => inner ℝ f g) =ᵐ[I.P] _)).trans
    (hW.ae_centeredPairLp f g).symm

/-- Internal. The expectation of a bilinear expression is a contraction of its two tested
Wiener rows. Testing the centered expression gives an element of the closed second chaos. -/
theorem cutoffQuadratic_bilinearPair (I : Inputs S χ Ω) [IsProbabilityMeasure I.P]
    (hW : IsCylindricalWiener I.filtration I.P I.W)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    {a b : Type*} [Fintype a] [Fintype b]
    (e : OrthonormalBasis a ℝ A) (e' : OrthonormalBasis b ℝ B)
    (Q : A →ₗ[ℝ] B →ₗ[ℝ] E) {X : Ω → A} {Z : Ω → B}
    (f : a → cylindricalIntervalClosure Y) (g : b → cylindricalIntervalClosure Y)
    (hX : ∀ i, (fun ω => inner ℝ (e i) (X ω)) =ᵐ[I.P] hW.cylindricalIntegration (f i))
    (hZ : ∀ i, (fun ω => inner ℝ (e' i) (Z ω)) =ᵐ[I.P] hW.cylindricalIntegration (g i)) :
    Integrable (fun ω => Q (X ω) (Z ω)) I.P ∧
      (∫ ω, Q (X ω) (Z ω) ∂I.P) =
        ∑ p : a × b, inner ℝ (f p.1) (g p.2) • Q (e p.1) (e' p.2) ∧
      ∀ ℓ : E →L[ℝ] ℝ,
        let L : Lp ℝ 2 I.P := ∑ p : a × b, ℓ (Q (e p.1) (e' p.2)) •
          hW.centeredPairLp (f p.1) (g p.2)
        L ∈ hW.secondChaos ∧
          (fun ω => ℓ (Q (X ω) (Z ω) - ∫ η, Q (X η) (Z η) ∂I.P)) =ᵐ[I.P] L := by
  classical
  let q (p : a × b) := Q (e p.1) (e' p.2)
  let c (p : a × b) (ω : Ω) := inner ℝ (e p.1) (X ω) * inner ℝ (e' p.2) (Z ω)
  let d (p : a × b) := inner ℝ (f p.1) (g p.2)
  have hPair (p : a × b) := cutoffQuadratic_testedPair I hW (hX p.1) (hZ p.2)
  have hEq (ω : Ω) : Q (X ω) (Z ω) = ∑ p : a × b, c p ω • q p := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    conv_lhs => rw [← e.sum_repr' (X ω), ← e'.sum_repr' (Z ω)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.smul_sum, smul_smul, q, c]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have hi (p : a × b) : Integrable (fun ω => c p ω • q p) I.P :=
    (hPair p).1.smul_const _
  have hMean : (∫ ω, Q (X ω) (Z ω) ∂I.P) = ∑ p : a × b, d p • q p := by
    simp_rw [hEq]
    rw [integral_finsetSum _ (fun p _ => hi p)]
    exact Finset.sum_congr rfl fun p _ => by rw [integral_smul_const, (hPair p).2.1]
  refine ⟨(integrable_finsetSum _ (fun p _ => hi p)).congr (ae_of_all _ fun ω => (hEq ω).symm),
    hMean, fun ℓ => ⟨?_, ?_⟩⟩
  · exact Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (hW.centeredPairLp_mem_secondChaos _ _)
  · let F (p : a × b) : Lp ℝ 2 I.P := ℓ (q p) • hW.centeredPairLp (f p.1) (g p.2)
    have hSmul (p : a × b) := Lp.coeFn_smul (ℓ (q p)) (hW.centeredPairLp (f p.1) (g p.2))
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ F,
      ae_all_iff.2 hSmul, ae_all_iff.2 (fun p => (hPair p).2.2)] with ω hF hs hc
    change ℓ (Q (X ω) (Z ω) - _) = (∑ p, F p) ω
    rw [hEq, hMean, map_sub, map_sum, map_sum, ← Finset.sum_sub_distrib, hF]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hcp : c p ω - d p = hW.centeredPairLp (f p.1) (g p.2) ω := by
      simpa only [c, d, (hPair p).2.1] using hc p
    rw [show F p ω = _ from hs p, Pi.smul_apply, ← hcp, map_smul, map_smul]
    change c p ω * ℓ (q p) - d p * ℓ (q p) = ℓ (q p) * (c p ω - d p)
    ring

/-- Internal. Each quadratic Duhamel block with two fixed input bands vanishes below
the input cap and is exactly constant once both bands are on the fine-cutoff plateau. -/
theorem cutoffQuadraticDuhamel_band_cutoff (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass)
    (hρ : I.ρ ∈ mollifierClass) (ϰ : ℝ) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (k : Fin 2) (M N₁ N₂ : ℕ) (ω : Ω) :
    let J := max N₁ N₂
    let L := fun m j => (I.D ϰ ω m).ansatz.linear j
    let U := fun m => dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ M)
      (fun s y => Q (L m N₁ s y) (covD (yAct S) (I.B s) k (L m N₂ s) y))
    (∀ m, m + 2 ≤ J → U m = 0) ∧ (∀ m, J + 3 ≤ m → U m = U (J + 3)) := by
  intro J L U
  have hZero (m j : ℕ) (hj : m + 2 ≤ j) : L m j = 0 := by
    funext t x
    simp only [L, cutoffLinear_eq_raw I hχ hρ, cutoffLinearConn, cutoffLinearHiggs,
      cutoffLinearBlock_eq_zero_above_cap _ _ hχ hρ hj, map_zero, add_zero, Pi.zero_apply]
  have hPlateau (m j : ℕ) (hj : j + 3 ≤ m) (hjj : j + 3 ≤ J + 3) :
      L m j = L (J + 3) j := by
    funext t x
    simp only [L, cutoffLinear_eq_raw I hχ hρ, cutoffLinearConn, cutoffLinearHiggs,
      cutoffLinearBlock_eq_unregulated _ _ hχ hρ hj,
      cutoffLinearBlock_eq_unregulated _ _ hχ hρ hjj]
  have hF (m : ℕ) (hm : m + 2 ≤ J) :
      (fun s y => Q (L m N₁ s y) (covD (yAct S) (I.B s) k (L m N₂ s) y)) = 0 := by
    rcases le_max_iff.mp hm with h | h
    · rw [hZero m N₁ h]
      simp only [Pi.zero_apply, map_zero]
      rfl
    · rw [hZero m N₂ h]
      funext s y
      simp [covD, torusPartial]
  refine ⟨?_, ?_⟩
  · intro m hm
    unfold U
    rw [hF m hm]
    funext t x
    simp [dyadicDuhamel]
  · intro m hm
    unfold U
    have h₁ : N₁ + 3 ≤ J + 3 := Nat.add_le_add_right (le_max_left _ _) _
    have h₂ : N₂ + 3 ≤ J + 3 := Nat.add_le_add_right (le_max_right _ _) _
    rw [hPlateau m N₁ (h₁.trans hm) h₁, hPlateau m N₂ (h₂.trans hm) h₂]

private theorem integrable_cutoffQuadratic_bandForcing (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass) (ϰ : ℝ) (ω : Ω)
    (hB : LiftSmooth I.T I.B) (m N₁ N₂ : ℕ) (k : Fin 2) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hL : ∀ j, LiftSmooth I.T ((I.D ϰ ω m).ansatz.linear j)) :
    let L := (I.D ϰ ω m).ansatz.linear
    Integrable (fun z : ℝ × Torus2 => Q (L N₁ z.1 z.2)
      (covD (yAct S) (I.B z.1) k (L N₂ z.1) z.2)) (schauderCylinder I.T) := by
  intro L
  let a := (((2 : ℝ) ^ m)⁻¹) ^ 2
  let F (z : ℝ × Torus2) := Q (L N₁ z.1 z.2)
    (covD (yAct S) (I.B z.1) k (L N₂ z.1) z.2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hF : ContinuousOn F (Ioc 0 I.T ×ˢ univ) := by
    apply continuousOn_torus_slab_of_lift
    exact (Q.toContinuousBilinearMap.continuous₂).comp_continuousOn
      ((hL N₁).continuousOn.prodMk
        (contDiffOn_spaceTimeDerivativeWord (yAct S) hB (hL N₂) [some k]).continuousOn)
  have hEarly (z : ℝ × Torus2) (hz : z.1 ≤ a) : F z = 0 := by
    simp only [F, L, cutoffLinear_eq_raw I hχ hρ, cutoffLinearConn, cutoffLinearHiggs,
      cutoffLinearBlock_eq_zero_of_early _ _ hρ m N₁ hz, map_zero, add_zero,
      LinearMap.zero_apply]
  let D := Icc a I.T ×ˢ (univ : Set Torus2)
  have hD : IsCompact D := isCompact_Icc.prod isCompact_univ
  have hsub : D ⊆ Ioc 0 I.T ×ˢ (univ : Set Torus2) := fun z hz =>
    ⟨⟨ha.trans_le hz.1.1, hz.1.2⟩, hz.2⟩
  change Integrable F (schauderCylinder I.T)
  rw [show schauderCylinder I.T = volume.restrict (Ioc 0 I.T ×ˢ (univ : Set Torus2)) from
    Measure.restrict_prod_eq_prod_univ (Ioc 0 I.T)]
  refine ((hF.mono hsub).integrableOn_compact hD).integrable_indicator hD.measurableSet
    |>.integrableOn.congr_fun (fun z hz => ?_) (measurableSet_Ioc.prod MeasurableSet.univ)
  by_cases hzD : z ∈ D
  · exact indicator_of_mem hzD F
  · rw [indicator_of_notMem hzD, hEarly z]
    exact le_of_not_ge fun hza => hzD ⟨⟨hza, hz.1.2⟩, hz.2⟩

/-- Internal. The lifted terminal rows are smooth jointly in source and terminal data. -/
theorem contDiffOn_cutoffQuadraticTerminalRow
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → Conn) (K : OperatorKernel E) {T N : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hK : IsPositiveGapSmooth K T) (hB : LiftSmooth T B)
    (w : List (Option (Fin 2))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : (ℝ × (Fin 2 → ℝ)) × (ℝ × (Fin 2 → ℝ)) =>
      schauderTerminalRow act B K χ T N w z.2.1 (torusProj z.2.2)
        z.1.1 (torusProj z.1.2)) ((Ioi 0 ×ˢ univ) ×ˢ (Ioc 0 T ×ˢ univ)) := by
  let D : Set (Terminal × Terminal) := (Ioi 0 ×ˢ univ) ×ˢ (Ioc 0 T ×ˢ univ)
  let row (v) (z : Terminal × Terminal) :=
    schauderTerminalRow act B K χ T N v z.2.1 (torusProj z.2.2)
      z.1.1 (torusProj z.1.2)
  have hD : UniqueDiffOn ℝ D := ((uniqueDiffOn_Ioi 0).prod uniqueDiffOn_univ).prod
    ((uniqueDiffOn_Ioc 0 T).prod uniqueDiffOn_univ)
  change ContDiffOn ℝ (⊤ : ℕ∞) (row w) D
  induction w with
  | nil =>
    let lag (z : Terminal × Terminal) := N ^ 2 * (z.2.1 - z.1.1)
    have hLag : ContDiff ℝ (⊤ : ℕ∞) lag :=
      contDiff_const.mul (contDiff_snd.fst.sub contDiff_fst.fst)
    apply contDiffOn_of_locally_contDiffOn
    intro z hz
    by_cases hgap : z.1.1 < z.2.1
    · refine ⟨{p | p.1.1 < p.2.1}, isOpen_lt continuous_fst.fst continuous_snd.fst,
        hgap, ?_⟩
      have hmap : ContDiff ℝ (⊤ : ℕ∞) (fun p : Terminal × Terminal => (p.1.1, p.1.2, p.2)) :=
        contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)
      exact (hχ.1.comp hLag).contDiffOn.smul
        (hK.comp hmap.contDiffOn fun p hp => ⟨hp.1.1.1, hp.2, hp.1.2.1.2⟩)
    · have hz' : lag z < 1 / 16 := (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N)
        (sub_nonpos.mpr (le_of_not_gt hgap))).trans_lt (by norm_num)
      refine ⟨lag ⁻¹' Iio (1 / 16), isOpen_Iio.preimage hLag.continuous, hz',
        (contDiffOn_const (c := (0 : E →L[ℝ] E))).congr fun p hp => ?_⟩
      have hzero : χ (lag p) = 0 := by
        by_contra hne
        exact (not_le_of_gt hp.2) (hχ.2.2.1 hne).1
      change χ (lag p) • _ = _
      rw [hzero, zero_smul]
  | cons a w ih =>
    have hder := ih.fderivWithin (m := (⊤ : ℕ∞)) hD (by simp)
    cases a with
    | none =>
      apply ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) (0, 1, 0)).contDiff.comp_contDiffOn
        hder).congr
      rintro ⟨p, r, z⟩ hz
      have hl : HasDerivAt (fun u : ℝ => (p, u, z)) (0, 1, 0) r := by
        exact HasDerivAt.prodMk (hasDerivAt_const r p)
          (HasDerivAt.prodMk (hasDerivAt_id r) (hasDerivAt_const r z))
      have hd := (ih.differentiableOn (by simp) _ hz).hasFDerivWithinAt.comp_hasDerivWithinAt r
        hl.hasDerivWithinAt (fun u hu => show (p, u, z) ∈ D from ⟨hz.1, hu, mem_univ _⟩)
      exact hd.derivWithin (uniqueDiffOn_Ioc 0 T r hz.2.1)
    | some j =>
      have hp : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Terminal × Terminal => torusPartial j
          (fun x => schauderTerminalRow act B K χ T N w q.2.1 x q.1.1 (torusProj q.1.2))
          (torusProj q.2.2)) D := by
        let v : Terminal × Terminal := (0, 0, Pi.single j 1)
        apply ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) v).contDiff.comp_contDiffOn hder).congr
        rintro ⟨p, r, z⟩ hz
        have hl := (ih.differentiableOn (by simp) _ hz).hasFDerivWithinAt.comp_hasFDerivAt z
          ((hasFDerivAt_const p z).prodMk (hasFDerivAt_prodMk_right (𝕜 := ℝ) r z))
          (Eventually.of_forall fun v => show (p, r, v) ∈ D from ⟨hz.1, hz.2.1, mem_univ _⟩)
        change HasFDerivAt ((fun x => schauderTerminalRow act B K χ T N w r x
          p.1 (torusProj p.2)) ∘ torusProj) _ z at hl
        rw [torusPartial_torusProj hl.differentiableAt, hl.fderiv]
        rfl
      have hm : MapsTo (Prod.snd : Terminal × Terminal → Terminal) D (Ioc 0 T ×ˢ univ) :=
        fun _ hz => hz.2
      have hb := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn
        (hB.comp contDiff_snd.contDiffOn hm)
      let A : 𝔤 →L[ℝ] (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
        (kernelTerminalAction act).toContinuousBilinearMap
      have hA := (A.contDiff.comp_contDiffOn hb).clm_apply ih
      refine hp.add (hA.congr fun q _ => ?_)
      exact ((kernelTerminalAction act).toContinuousBilinearMap_apply _ _).symm

/-- Internal. Kernel words are jointly continuous on the positive source and terminal
slabs, including where the lag cutoff vanishes. -/
theorem continuousOn_cutoffQuadraticTerminalRow
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → Conn) (K : OperatorKernel E) {T N : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hK : IsPositiveGapSmooth K T) (hB : LiftSmooth T B)
    (w : List (Option (Fin 2))) :
    ContinuousOn (fun p : (ℝ × Torus2) × (ℝ × Torus2) =>
      schauderTerminalRow act B K χ T N w p.2.1 p.2.2 p.1.1 p.1.2)
      ((Ioi 0 ×ˢ univ) ×ˢ (Ioc 0 T ×ˢ univ)) := by
  let π : Terminal → ℝ × Torus2 := Prod.map id torusProj
  have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  rw [continuousOn_iff_continuous_domRestrict]
  exact ((hπ.prodMap hπ).restrictPreimage _).continuous_comp_iff.mp
    (continuousOn_iff_continuous_domRestrict.mp
      (contDiffOn_cutoffQuadraticTerminalRow act B K hχ hK hB (N := N) w).continuousOn)

/-- Internal. Each actual quadratic band pair admits differentiation under the Bochner
integral through parabolic order ten, with the differentiated curvature and scalar kernels. -/
theorem eventually_cutoffQuadraticDuhamel_band_words (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ _ => ∀ᵐ ω ∂I.P,
      ∀ m M N₁ N₂ : ℕ, ∀ k : Fin 2, ∀ Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y,
      lowDyadicScale I.T ≤ (2 : ℝ) ^ M →
      let L := (I.D ϰ ω m).ansatz.linear
      let f := fun s y => Q (L N₁ s y) (covD (yAct S) (I.B s) k (L N₂ s) y)
      let K := yKernel I.q I.p
      let N := (2 : ℝ) ^ M
      Integrable (Function.uncurry f) (schauderCylinder I.T) ∧
      (∀ t ∈ Ioc (0 : ℝ) I.T, ∀ x : Torus2,
        IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ N t x z.1 z.2 (f z.1 z.2))
          (Ioo (0 : ℝ) t ×ˢ univ)) ∧
      IsParabolicC10On (yAct S) I.B I.T (dyadicDuhamel K χ N f) ∧
      ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 →
        ∀ t ∈ Ioc (0 : ℝ) I.T, ∀ x : Torus2,
          IntegrableOn (fun z : ℝ × Torus2 =>
            schauderTerminalRow (yAct S) I.B K χ I.T N w t x z.1 z.2 (f z.1 z.2))
            (Ioo (0 : ℝ) t ×ˢ univ) ∧
          spaceTimeDerivativeWord (yAct S) I.B I.T (dyadicDuhamel K χ N f) w t x =
            ∫ z in Ioo (0 : ℝ) t ×ˢ univ,
              schauderTerminalRow (yAct S) I.B K χ I.T N w t x z.1 z.2 (f z.1 z.2)) := by
  filter_upwards [schauderBothKernels_localizedRows S 0 (by decide)] with C₀ hC₀
  have hpos : ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), 0 < ϰ := eventually_mem_nhdsWithin
  have hsmall : ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ϰ < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hC₀.2, hpos, hsmall] with ϰ hrows hϰ hϰ₁
  have hκ : 0 < kappaOf ϰ := by unfold kappaOf; positivity
  have hκ₁ : kappaOf ϰ < 1 := by
    unfold kappaOf
    exact pow_lt_one₀ hϰ.le hϰ₁ (by decide)
  obtain ⟨D, c, hD, hc, hrows⟩ := hrows χ hχ
  refine ⟨1 / 128, ⟨by norm_num, le_rfl⟩, 1, one_pos, ?_⟩
  intro Ω _ I hI
  have hT := hI.2.2.1
  have hFlow := hI.2.2.2.2.1.1
  have hB : LiftSmooth I.T I.B := hFlow.2.1.1
  obtain ⟨_, _, hs⟩ := ae_cutoffLinearRealizations I hχ le_rfl hκ hκ₁ hI
  filter_upwards [hs] with ω hω m M N₁ N₂ k Q hM
  intro L f K N
  have hN : 0 < N := by dsimp [N]; positivity
  obtain ⟨hSmooth, hBound⟩ :=
    (hrows hT.1 hT.2 hFlow hI.2.2.2.2.2.2.2.2 hM).1 I.q hI.2.2.2.2.2.2.1
  have hU : ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 →
      ∃ A : ℝ, ∀ t ∈ Ioc (0 : ℝ) I.T, ∀ x s y, 0 < s → s < t →
        ‖schauderTerminalRow (yAct S) I.B K χ I.T N w t x s y‖ ≤ A := by
    intro w hw
    refine ⟨D * I.T ^ (-deltaLossOf ϰ) * N ^ (parabolicOrder w + 2), ?_⟩
    intro t ht x s y hs hst
    have hr := hBound w hw [] (by simp) hs hst ht.2 y x
    simp only [List.length_nil, Nat.cast_zero, mul_zero, add_zero, neg_zero, zero_div,
      Real.rpow_zero, one_mul] at hr
    have he : Real.exp (-(c * N ^ 2 * dist x y ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hpow : N ^ (parabolicOrder w + 2) * Real.exp (-(c * N ^ 2 * dist x y ^ 2)) ≤
        N ^ (parabolicOrder w + 2) := mul_le_of_le_one_right (by positivity) he
    have hfin := mul_le_mul' (mul_le_mul_right hI.2.2.2.2.2.1 (ENNReal.ofReal D))
      (ENNReal.ofReal_le_ofReal hpow)
    have hp := mul_nonneg hD.le (Real.rpow_nonneg hT.1.le (-deltaLossOf ϰ))
    rw [← ENNReal.ofReal_mul hD.le, ← ENNReal.ofReal_mul hp] at hfin
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hp (pow_nonneg hN.le _))).mp ?_
    calc ENNReal.ofReal ‖schauderTerminalRow (yAct S) I.B K χ I.T N w t x s y‖ =
        ‖schauderTerminalRow (yAct S) I.B K χ I.T N w t x s y‖ₑ := ofReal_norm _
      _ ≤ _ := hr.trans hfin
  have hf := integrable_cutoffQuadratic_bandForcing I hχ hI.2.2.2.1 ϰ ω hB m N₁ N₂ k Q
    (fun j => (hω m j).1)
  obtain ⟨hInt, hC, hWord⟩ := schauderDuhamel_words_of_uniform_rows (yAct S) I.B K
    hT.1 hN hχ hB hSmooth hU f hf
  refine ⟨hf, hInt, hC, fun w hw t ht x => ⟨?_, hWord w hw t ht x⟩⟩
  obtain ⟨A, hA⟩ := hU w hw
  let R (z : ℝ × Torus2) := schauderTerminalRow (yAct S) I.B K χ I.T N w t x z.1 z.2
  let D := Ioo 0 t ×ˢ (univ : Set Torus2)
  have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  have hR : ContinuousOn R D := by
    obtain ⟨ξ, hξ⟩ := torusProj_surjective x
    apply continuousOn_torus_slab_of_lift
    have hm : MapsTo (fun z : Terminal => (z, (t, ξ))) (Ioo 0 t ×ˢ univ)
        ((Ioi 0 ×ˢ univ) ×ˢ (Ioc 0 I.T ×ˢ univ)) :=
      fun _ hz => ⟨⟨hz.1.1, hz.2⟩, ht, mem_univ _⟩
    have hrow := contDiffOn_cutoffQuadraticTerminalRow (N := N) (yAct S)
      I.B K hχ hSmooth hB w
    simpa only [R, hξ, Function.comp_def, id_eq] using hrow.continuousOn.comp
      (continuous_id.prodMk (continuous_const (y := (t, ξ)))).continuousOn hm
  have hfD : IntegrableOn (Function.uncurry f) D := by
    have hμ : schauderCylinder I.T = volume.restrict (Ioc 0 I.T ×ˢ (univ : Set Torus2)) :=
      Measure.restrict_prod_eq_prod_univ (Ioc 0 I.T)
    refine hf.mono_measure ?_
    rw [hμ]
    exact Measure.restrict_mono_set _
      (prod_mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2)) le_rfl)
  exact (hfD.norm.const_mul A).mono'
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((hR.aestronglyMeasurable hD).prodMk hfD.aestronglyMeasurable))
    ((ae_restrict_mem hD).mono fun z hz => (ContinuousLinearMap.le_opNorm (R z) _).trans
      (mul_le_mul_of_nonneg_right (hA t ht x z.1 z.2 hz.1.1 hz.1.2) (norm_nonneg _)))

/-- Internal. A stabilized regulated band is the outer Duhamel kernel, including all its
terminal covariant words. -/
theorem cutoffQuadraticTerminalRow_eq_cutoffLinearWordKernel (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass) (j : ℕ)
    (w : List (Option (Fin 2))) (t : ℝ) (x : Torus2) (s : ℝ) (y : Torus2) :
    schauderTerminalRow (yAct S) I.B (yKernel I.q I.p) χ I.T ((2 : ℝ) ^ j) w t x s y =
      cutoffLinearWordKernel I (j + 3) j w t x s y := by
  have he : (fun r z => lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ
      (((2 : ℝ) ^ (j + 3))⁻¹) ((2 : ℝ) ^ j) r z s y) =
      (fun r z => dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ j) r z s y) := by
    funext r z
    rw [← inv_pow, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    exact congrFun (congrFun (lagLocalizedCovariantHeatKernel_dyadic_eq_unregulated
      (yKernel I.q I.p) hρ hχ.2.2.1 (le_rfl : j + 3 ≤ j + 3) r z) s) y
  unfold cutoffLinearWordKernel
  simp only [mixedKernelRow, List.replicate_zero, List.map_nil, List.nil_append,
    spaceTimeDerivativeWord, he]

/-- Internal. The actual unregulated outer kernel words have the order-thirteen Gaussian
bound, by taking the stabilized cutoff in the linear row bound. -/
theorem eventually_cutoffQuadraticTerminalRow_bound (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ →
        ∀ (j : ℕ) (w : List (Option (Fin 2))), parabolicOrder w ≤ 13 →
        ∀ {s t : ℝ}, 0 < s → t ∈ Ioc 0 I.T → ∀ x y,
          let N := (2 : ℝ) ^ j
          ‖schauderTerminalRow (yAct S) I.B (yKernel I.q I.p) χ I.T N w t x s y‖ ≤
            A * I.T ^ (-deltaLossOf ϰ) * N ^ (parabolicOrder w + 2) *
              (Icc (1 / 16 : ℝ) 16).indicator
                (fun _ => Real.exp (-(c * N ^ 2 * dist x y ^ 2))) (N ^ 2 * (t - s)) := by
  filter_upwards [eventually_exists_cutoffLinearWordKernel_bound S hχ] with C₀ hC₀
  obtain ⟨A, c, hA, hc, h⟩ := hC₀
  refine ⟨A, c, hA, hc, ?_⟩
  intro Ω _ I ϰ T₀ hT₀ hI j w hw s t hs ht x y
  dsimp only
  rw [cutoffQuadraticTerminalRow_eq_cutoffLinearWordKernel I hχ hI.2.2.2.1]
  exact h I hT₀ hI (j + 3) j w hw hs ht x y

/-- Internal. An integrable bound on the slopes permits differentiation on a convex interval. -/
theorem hasDerivWithinAt_integral_of_cutoffBounds
    {A E : Type*} [MeasurableSpace A] {μ : Measure A}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {J : Set ℝ} (hJ : Convex ℝ J) {t : ℝ} (ht : t ∈ J)
    {F D : ℝ → A → E} {b : A → ℝ} (hF : ∀ r ∈ J, Integrable (F r) μ)
    (hb : Integrable b μ) (hD : ∀ᵐ z ∂μ, ∀ r ∈ J,
      HasDerivWithinAt (fun u => F u z) (D r z) J r ∧ ‖D r z‖ ≤ b z) :
    HasDerivWithinAt (fun r => ∫ z, F r z ∂μ) (∫ z, D t z ∂μ) J t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hj : ∀ᶠ r in 𝓝[J \ {t}] t, r ∈ J \ {t} := eventually_mem_nhdsWithin
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝[J \ {t}] t)
    (F := fun r z => slope (fun u => F u z) t r) (f := D t) b (hj.mono fun r hr => by
      simp only [slope_def_module]
      exact ((hF r hr.1).aestronglyMeasurable.sub (hF t ht).aestronglyMeasurable).const_smul _)
    (hj.mono fun r hr => hD.mono fun z hz => by
      have hm := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu => (hz u hu).1) (fun u hu => (hz u hu).2) ht hr.1
      have hp : 0 < ‖r - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr.2)
      rw [slope_def_module, norm_smul, norm_inv, ← div_eq_inv_mul]
      exact (div_le_iff₀ hp).2 hm)
    hb (hD.mono fun z hz => hasDerivWithinAt_iff_tendsto_slope.mp (hz t ht).1)
  apply h.congr'
  filter_upwards [hj] with r hr
  simp only [slope_def_module, integral_smul, integral_sub (hF r hr.1) (hF t ht)]

/-- Internal. Bounded terminal rows commute with the fixed-cylinder integral up to the
specified parabolic order. The rows vanish above the current integration time. -/
theorem cutoffQuadraticDuhamel_words_of_rowBound (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (hB : LiftSmooth I.T I.B)
    (hK : IsPositiveGapSmooth (yKernel I.q I.p) I.T) (j L : ℕ)
    (D : List (Option (Fin 2)) → ℝ)
    (hD : ∀ w, parabolicOrder w ≤ L → ∀ t ∈ Ioc (0 : ℝ) I.T, ∀ x s y, 0 < s →
      ‖schauderTerminalRow (yAct S) I.B (yKernel I.q I.p) χ I.T ((2 : ℝ) ^ j) w t x s y‖ ≤ D w)
    (hzero : ∀ t ∈ Ioc (0 : ℝ) I.T, ∀ x s y, t ≤ s → ∀ w, parabolicOrder w ≤ L →
      schauderTerminalRow (yAct S) I.B (yKernel I.q I.p) χ I.T ((2 : ℝ) ^ j) w t x s y = 0)
    (f : ℝ → Torus2 → Y) (hf : Integrable (Function.uncurry f) (schauderCylinder I.T)) :
    ∀ w, parabolicOrder w ≤ L → ∀ t ∈ Ioc (0 : ℝ) I.T, ∀ x,
      let R (z : ℝ × Torus2) :=
        schauderTerminalRow (yAct S) I.B (yKernel I.q I.p) χ I.T ((2 : ℝ) ^ j) w t x z.1 z.2
      Integrable (fun z => R z (f z.1 z.2)) (schauderCylinder I.T) ∧
      spaceTimeDerivativeWord (yAct S) I.B I.T
        (dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ j) f) w t x =
        ∫ z, R z (f z.1 z.2) ∂schauderCylinder I.T := by
  let J := Ioc (0 : ℝ) I.T
  let U := J ×ˢ (univ : Set Torus2)
  let μ := schauderCylinder I.T
  have hμ : μ = (volume : Measure (ℝ × Torus2)).restrict U :=
    Measure.restrict_prod_eq_prod_univ J
  have hmU : MeasurableSet U := measurableSet_Ioc.prod MeasurableSet.univ
  have hmem : ∀ᵐ z ∂μ, z ∈ U := hμ ▸ ae_restrict_mem hmU
  let R (w : List (Option (Fin 2))) (t : ℝ) (x : Torus2) (z : ℝ × Torus2) :=
    schauderTerminalRow (yAct S) I.B (yKernel I.q I.p) χ I.T ((2 : ℝ) ^ j) w t x z.1 z.2
  let F (w) (t : ℝ) (x : Torus2) (z : ℝ × Torus2) := R w t x z (f z.1 z.2)
  let G (w) (t : ℝ) (x : Torus2) := ∫ z, F w t x z ∂μ
  have hLift := contDiffOn_cutoffQuadraticTerminalRow (N := (2 : ℝ) ^ j) (yAct S)
    I.B (yKernel I.q I.p) hχ hK hB
  have hRc (w) : ContinuousOn
      (fun p : (ℝ × Torus2) × (ℝ × Torus2) => R w p.2.1 p.2.2 p.1)
      ((Ioi 0 ×ˢ univ) ×ˢ U) :=
    continuousOn_cutoffQuadraticTerminalRow (N := (2 : ℝ) ^ j)
      (yAct S) I.B (yKernel I.q I.p) hχ hK hB w
  have hSlice (w) (z : ℝ × Torus2) (hz : z ∈ U) :
      LiftSmooth I.T (fun t x => R w t x z) := by
    obtain ⟨y, hy⟩ := torusProj_surjective z.2
    have hc := (hLift w).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (show MapsTo (fun p : Terminal => ((z.1, y), p)) (J ×ˢ univ)
        ((Ioi 0 ×ˢ univ) ×ˢ (J ×ˢ univ)) from
        fun _ hp => ⟨⟨hz.1.1, mem_univ _⟩, hp⟩)
    simpa only [R, Function.comp_def, id_eq, hy] using hc
  have hClass (w) (z : ℝ × Torus2) (hz : z ∈ U) :=
    isParabolicC10On_of_contDiffOn (kernelTerminalAction (yAct S)) hB (hSlice w z hz)
  let b (w) (z : ℝ × Torus2) := D w * ‖f z.1 z.2‖
  have hb (w) : Integrable (b w) μ := hf.norm.const_mul _
  have hBound (w) (hw : parabolicOrder w ≤ L) (t : ℝ) (ht : t ∈ J) (x : Torus2)
      (z : ℝ × Torus2) (hz : z ∈ U) : ‖F w t x z‖ ≤ b w z :=
    (ContinuousLinearMap.le_opNorm (R w t x z) _).trans
      (mul_le_mul_of_nonneg_right (hD w hw t ht x z.1 z.2 hz.1.1) (norm_nonneg _))
  have hInt (w) (hw : parabolicOrder w ≤ L) (t : ℝ) (ht : t ∈ J) (x : Torus2) :
      Integrable (F w t x) μ := by
    have hc := (hRc w).comp (continuous_id.prodMk continuous_const).continuousOn
      (show MapsTo (fun z : ℝ × Torus2 => (z, (t, x))) U ((Ioi 0 ×ˢ univ) ×ˢ U) from
        fun _ hz => ⟨⟨hz.1.1, hz.2⟩, ht, mem_univ x⟩)
    have hm : AEStronglyMeasurable (R w t x) μ := hμ.symm ▸ hc.aestronglyMeasurable hmU
    exact (hb w).mono' ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hm.prodMk hf.aestronglyMeasurable)) (hmem.mono fun z hz => hBound w hw t ht x z hz)
  have hTime (w) (hw : parabolicOrder w ≤ L) (hd : parabolicOrder (none :: w) ≤ L)
      (t : ℝ) (ht : t ∈ J) (x : Torus2) :
      HasDerivWithinAt (fun s => G w s x) (G (none :: w) t x) J t := by
    apply hasDerivWithinAt_integral_of_cutoffBounds (convex_Ioc _ _) ht
      (D := fun r => F (none :: w) r x) (fun r hr => hInt w hw r hr x) (hb (none :: w))
    filter_upwards [hmem] with z hz
    intro r hr
    have h := (hClass w z hz [] (by decide)).2.1 (by decide) r hr x
    change DifferentiableWithinAt ℝ (fun s => R w s x z) J r at h
    have h' := (ContinuousLinearMap.apply ℝ Y (f z.1 z.2)).hasFDerivAt.comp_hasDerivWithinAt r
      h.hasDerivWithinAt
    exact ⟨h', hBound (none :: w) hd r hr x z hz⟩
  have hSpace (w) (hw : parabolicOrder w ≤ L) (i : Fin 2)
      (hd : parabolicOrder (some i :: w) ≤ L) (t : ℝ) (ht : t ∈ J) (x : Torus2) :
      covD (yAct S) (I.B t) i (G w t) x = G (some i :: w) t x := by
    have hBt : Continuous (I.B t) := continuous_of_continuous_comp_torusProj
      (contDiff_torus_slice hB ht).continuous
    have hev (z : ℝ × Torus2) (hz : z ∈ U) (x : Torus2) :
        covD (yAct S) (I.B t) i (fun y => F w t y z) x = F (some i :: w) t x z := by
      have h := (hClass w z hz [] (by decide)).2.2 (by decide) t ht x i
      change DifferentiableAt ℝ (fun r : ℝ => R w t
        (x + Pi.single i (r : AddCircle (2 * Real.pi))) z) 0 at h
      have hder := (ContinuousLinearMap.apply ℝ Y (f z.1 z.2)).hasFDerivAt.comp_hasDerivAt 0
        h.hasDerivAt
      have hh : HasDerivAt (fun r : ℝ => F w t
          (x + Pi.single i (r : AddCircle (2 * Real.pi))) z) _ 0 := hder
      rw [covD, torusPartial, hh.deriv]
      change _ = covD (kernelTerminalAction (yAct S)) (I.B t) i (fun y => R w t y z) x (f z.1 z.2)
      rw [covD, add_apply]
      rfl
    have hdi (x : Torus2) : Integrable (fun z =>
        covD (yAct S) (I.B t) i (fun y => F w t y z) x) μ :=
      (hInt (some i :: w) hd t ht x).congr (hmem.mono fun z hz => (hev z hz x).symm)
    have hnorm : ∀ᵐ z ∂μ, ∀ x, ‖F w t x z‖ ≤ b w z ∧
        ‖covD (yAct S) (I.B t) i (fun y => F w t y z) x‖ ≤ b (some i :: w) z :=
      hmem.mono fun z hz x => ⟨hBound w hw t ht x z hz, by
        rw [hev z hz x]
        exact hBound (some i :: w) hd t ht x z hz⟩
    have hdiff : ∀ᵐ z ∂μ, Differentiable ℝ ((fun y => F w t y z) ∘ torusProj) :=
      hmem.mono fun z hz => ((contDiff_torus_slice (hSlice w z hz) ht).clm_apply
        (contDiff_const (c := f z.1 z.2))).differentiable (by simp)
    rw [show G w t = fun y => ∫ z, F w t y z ∂μ from rfl,
      covD_integral_of_dominated (yAct S) (I.B t) hBt i (fun z y => F w t y z)
        (b w) (b (some i :: w)) (hb w) (hb (some i :: w)) (hInt w hw t ht) hdi hnorm hdiff x]
    exact integral_congr_ae (hmem.mono fun z hz => hev z hz x)
  have hbase (hw : parabolicOrder [] ≤ L) (t : ℝ) (ht : t ∈ J) (x : Torus2) :
      dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ j) f t x = G [] t x := by
    rw [dyadicDuhamel, show G [] t x = ∫ z, F [] t x z ∂μ from rfl, hμ]
    symm
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmU
      (fun z hz => ⟨⟨hz.1.1, hz.1.2.le.trans ht.2⟩, hz.2⟩) ?_
    intro z hz
    have hle : t ≤ z.1 := le_of_not_gt fun h => hz.2 ⟨⟨hz.1.1.1, h⟩, hz.1.2⟩
    change R [] t x z (f z.1 z.2) = 0
    rw [show R [] t x z = 0 from hzero t ht x z.1 z.2 hle [] hw, zero_apply]
  intro w hw t ht x
  refine ⟨hInt w hw t ht x, ?_⟩
  induction w generalizing t x with
  | nil => exact hbase hw t ht x
  | cons a w ih =>
    cases a with
    | none =>
      have hw' : parabolicOrder w ≤ L := by
        simp only [parabolicOrder_cons, Option.elim_none] at hw
        omega
      exact ((hTime w hw' hw t ht x).congr_of_mem (fun r hr => ih hw' r hr x) ht).derivWithin
        (uniqueDiffOn_Ioc 0 I.T t ht)
    | some i =>
      have hw' : parabolicOrder w ≤ L := by
        simp only [parabolicOrder_cons, Option.elim_some] at hw
        omega
      change covD (yAct S) (I.B t) i _ x = G (some i :: w) t x
      rw [funext (ih hw' t ht)]
      exact hSpace w hw' i hw t ht x

/-- Internal. The actual band-pair Duhamel identity extends through order thirteen. -/
theorem eventually_cutoffQuadraticDuhamel_band_words13 (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ _ => ∀ᵐ ω ∂I.P,
      ∀ m M N₁ N₂ : ℕ, ∀ k : Fin 2, ∀ Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y,
      let L := (I.D ϰ ω m).ansatz.linear
      let f := fun s y => Q (L N₁ s y) (covD (yAct S) (I.B s) k (L N₂ s) y)
      let K := yKernel I.q I.p
      let N := (2 : ℝ) ^ M
      Integrable (Function.uncurry f) (schauderCylinder I.T) ∧
      ∀ w, parabolicOrder w ≤ 13 → ∀ t ∈ Ioc (0 : ℝ) I.T, ∀ x,
        let R (z : ℝ × Torus2) := schauderTerminalRow (yAct S) I.B K χ I.T N w t x z.1 z.2
        Integrable (fun z => R z (f z.1 z.2)) (schauderCylinder I.T) ∧
        spaceTimeDerivativeWord (yAct S) I.B I.T (dyadicDuhamel K χ N f) w t x =
          ∫ z, R z (f z.1 z.2) ∂schauderCylinder I.T) := by
  filter_upwards [eventually_cutoffQuadraticTerminalRow_bound S hχ] with C₀ hb
  obtain ⟨A, c, hA, hc, hb⟩ := hb
  have hpos : ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), 0 < ϰ := eventually_mem_nhdsWithin
  have hsmall : ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ϰ < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos, hsmall] with ϰ hϰ hϰ₁
  have hκ : 0 < kappaOf ϰ := by unfold kappaOf; positivity
  have hκ₁ : kappaOf ϰ < 1 := by unfold kappaOf; exact pow_lt_one₀ hϰ.le hϰ₁ (by decide)
  refine ⟨1 / 128, ⟨by norm_num, le_rfl⟩, 1, one_pos, ?_⟩
  intro Ω _ I hI
  have hB : LiftSmooth I.T I.B := hI.2.2.2.2.1.1.2.1.1
  have hK := isPositiveGapSmooth_yKernel hI.2.2.2.2.2.2.1.1 hI.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, hs⟩ := ae_cutoffLinearRealizations I hχ le_rfl hκ hκ₁ hI
  filter_upwards [hs] with ω hω m M N₁ N₂ k Q
  intro L f K N
  have hf := integrable_cutoffQuadratic_bandForcing I hχ hI.2.2.2.1 ϰ ω hB m N₁ N₂ k Q
    (fun j => (hω m j).1)
  refine ⟨hf, cutoffQuadraticDuhamel_words_of_rowBound I hχ hB hK M 13
    (fun w => A * I.T ^ (-deltaLossOf ϰ) * N ^ (parabolicOrder w + 2)) ?_ ?_ f hf⟩
  · intro w hw t ht x s y hs
    have hD : 0 ≤ A * I.T ^ (-deltaLossOf ϰ) * N ^ (parabolicOrder w + 2) :=
      mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg hI.2.2.1.1.le _)) (by dsimp [N]; positivity)
    refine (hb I le_rfl hI M w hw hs ht x y).trans (mul_le_of_le_one_right hD ?_)
    by_cases h : N ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
    · rw [indicator_of_mem h]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    · rw [indicator_of_notMem h]
      exact zero_le_one
  · intro t ht x s y hst w hw
    have hz : N ^ 2 * (t - s) ∉ Icc (1 / 16 : ℝ) 16 := fun h =>
      (by norm_num : ¬ (1 / 16 : ℝ) ≤ 0)
        (h.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) (sub_nonpos.mpr hst)))
    apply norm_le_zero_iff.mp
    have h := hb I le_rfl hI M w hw (ht.1.trans_le hst) ht x y
    simpa only [N, indicator_of_notMem hz, mul_zero] using h

section KernelMass

/-- Internal. A parabolic Gaussian envelope with the upper dyadic lag support. -/
@[expose] noncomputable def cutoffQuadraticLagGaussian (c N : ℝ)
    (u v : ℝ × Torus2) : ℝ≥0∞ :=
  (Icc (0 : ℝ) (16 / N ^ 2)).indicator
    (fun _ => ENNReal.ofReal (Real.exp (-(c * N ^ 2 * dist u.2 v.2 ^ 2)))) (u.1 - v.1)

/-- Internal. The parabolic Gaussian envelope is jointly measurable in both endpoints. -/
theorem measurable_cutoffQuadraticLagGaussian (c N : ℝ) :
    Measurable (Function.uncurry (cutoffQuadraticLagGaussian c N)) := by
  let R (z : (ℝ × Torus2) × (ℝ × Torus2)) := z.1.1 - z.2.1
  have hR : Measurable R := measurable_fst.fst.sub measurable_snd.fst
  let G (z : (ℝ × Torus2) × (ℝ × Torus2)) :=
    ENNReal.ofReal (Real.exp (-(c * N ^ 2 * dist z.1.2 z.2.2 ^ 2)))
  have hG : Continuous G := by
    exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      ((((continuous_fst.snd.dist continuous_snd.snd).pow 2).const_mul (c * N ^ 2)).neg))
  have hm : MeasurableSet (R ⁻¹' Icc (0 : ℝ) (16 / N ^ 2)) := measurableSet_Icc.preimage hR
  have h := hG.measurable.indicator hm
  convert h using 1
  ext z
  change (Icc (0 : ℝ) (16 / N ^ 2)).indicator (fun _ => G z) (R z) = _
  by_cases hz : R z ∈ Icc (0 : ℝ) (16 / N ^ 2) <;>
    simp [hz]

/-- Internal. Each parabolic Gaussian has mass bounded by a constant times `N⁻⁴`
in either endpoint. The same mass bound holds for its square. -/
theorem cutoffQuadraticLagGaussian_mass_le {c N : ℝ} (hc : 0 < c) (hN : 0 < N)
    (u : ℝ × Torus2) (r : ℕ) (hr : 1 ≤ r) :
    let A := ENNReal.ofReal ((32 * Real.pi / c) / N ^ 4)
    (∫⁻ v, cutoffQuadraticLagGaussian c N u v ^ r) ≤ A ∧
      (∫⁻ v, cutoffQuadraticLagGaussian c N v u ^ r) ≤ A := by
  intro A
  let L := 16 / N ^ 2
  let g (y : Torus2) := Real.exp (-(c * N ^ 2 * dist u.2 y ^ 2))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨hgi, hgI, _⟩ := integral_exp_neg_mul_dist_sq_rpow_le hc (q := 1) one_pos hN u.2
  have hInt : Integrable g := by simpa only [Real.rpow_one] using hgi
  have hG : (∫⁻ y, ENNReal.ofReal (g y)) ≤ ENNReal.ofReal (2 * Real.pi / (c * N ^ 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Real.rpow_one, one_mul] using hgI)
  have hPow (v w : ℝ × Torus2) : cutoffQuadraticLagGaussian c N v w ^ r ≤
      cutoffQuadraticLagGaussian c N v w := by
    have hle : cutoffQuadraticLagGaussian c N v w ≤ 1 := by
      unfold cutoffQuadraticLagGaussian
      by_cases h : v.1 - w.1 ∈ Icc (0 : ℝ) (16 / N ^ 2)
      · rw [indicator_of_mem h, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      · rw [indicator_of_notMem h]
        exact zero_le_one
    exact (pow_le_pow_of_le_one zero_le hle hr).trans_eq (pow_one _)
  have hTime (a b : ℝ) (hab : b - a = L) :
      (∫⁻ s, (Icc a b).indicator (fun _ => ENNReal.ofReal (2 * Real.pi / (c * N ^ 2))) s) = A := by
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, hab,
      mul_comm _ (ENNReal.ofReal L), ← ENNReal.ofReal_mul hL]
    congr 1
    dsimp only [L, A]
    field_simp
    ring
  constructor
  · refine (lintegral_mono (hPow u)).trans ?_
    rw [Measure.volume_eq_prod]
    refine (lintegral_prod_le _).trans
      ((lintegral_mono fun s => ?_).trans (hTime (u.1 - L) u.1 (by ring)).le)
    by_cases hs : s ∈ Icc (u.1 - L) u.1
    · have hlag : u.1 - s ∈ Icc (0 : ℝ) (16 / N ^ 2) :=
        ⟨sub_nonneg.mpr hs.2, by linarith only [hs.1]⟩
      simpa only [cutoffQuadraticLagGaussian, indicator_of_mem hlag, indicator_of_mem hs] using hG
    · have hlag : u.1 - s ∉ Icc (0 : ℝ) (16 / N ^ 2) :=
        fun h => hs ⟨by linarith only [h.2], by linarith only [h.1]⟩
      simp only [cutoffQuadraticLagGaussian, indicator_of_notMem hlag, lintegral_zero, zero_le]
  · refine (lintegral_mono fun v => hPow v u).trans ?_
    rw [Measure.volume_eq_prod]
    refine (lintegral_prod_le _).trans
      ((lintegral_mono fun s => ?_).trans (hTime u.1 (u.1 + L) (by ring)).le)
    by_cases hs : s ∈ Icc u.1 (u.1 + L)
    · have hlag : s - u.1 ∈ Icc (0 : ℝ) (16 / N ^ 2) :=
        ⟨sub_nonneg.mpr hs.1, by linarith only [hs.2]⟩
      simpa only [cutoffQuadraticLagGaussian, indicator_of_mem hlag, indicator_of_mem hs,
        dist_comm _ u.2] using hG
    · have hlag : s - u.1 ∉ Icc (0 : ℝ) (16 / N ^ 2) :=
        fun h => hs ⟨by linarith only [h.1], by linarith only [h.2]⟩
      simp only [cutoffQuadraticLagGaussian, indicator_of_notMem hlag, lintegral_zero, zero_le]

private theorem lintegral_weighted_sq_le {U : Type*} [MeasurableSpace U] {μ : Measure U}
    {a f : U → ℝ≥0∞} (ha : Measurable a) (hf : Measurable f) :
    (∫⁻ s, a s * f s ∂μ) ^ 2 ≤ (∫⁻ s, a s ∂μ) * ∫⁻ s, a s * f s ^ 2 ∂μ := by
  let b (s : U) := a s * f s ^ 2
  have hb : Measurable b := ha.mul (hf.pow_const 2)
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ) ha.aemeasurable hb.aemeasurable
    (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have he (s : U) : a s ^ (1 / 2 : ℝ) * b s ^ (1 / 2 : ℝ) = a s * f s := by
    change a s ^ (1 / 2 : ℝ) * (a s * f s ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = _
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast_mul,
      show (↑(2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
      ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  simp_rw [he] at h
  have hsq := pow_le_pow_left' h 2
  rwa [mul_pow, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast,
    show (1 / 2 : ℝ) * ↑(2 : ℕ) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hsq

private theorem lintegral_weighted_kernel_sq_le {U Z : Type*}
    [MeasurableSpace U] [MeasurableSpace Z]
    {μ : Measure U} {ν : Measure Z} [SFinite μ] [SFinite ν]
    {A F : U × Z → ℝ≥0∞} (hA : Measurable A) (hF : Measurable F)
    {a : ℝ≥0∞} (ha : ∀ z, (∫⁻ s, A (s, z) ∂μ) ≤ a) :
    (∫⁻ z, (∫⁻ s, A (s, z) * F (s, z) ∂μ) ^ 2 ∂ν) ≤
      a * ∫⁻ s, ∫⁻ z, A (s, z) * F (s, z) ^ 2 ∂ν ∂μ := by
  have hg : Measurable (fun p => A p * F p ^ 2) := hA.mul (hF.pow_const 2)
  calc
    _ ≤ ∫⁻ z, a * ∫⁻ s, A (s, z) * F (s, z) ^ 2 ∂μ ∂ν :=
      lintegral_mono fun z => (lintegral_weighted_sq_le (μ := μ)
        (hA.comp (measurable_prodMk_right (y := z)))
        (hF.comp (measurable_prodMk_right (y := z)))).trans (mul_le_mul_left (ha z) _)
    _ = _ := by
      rw [lintegral_const_mul a hg.lintegral_prod_left']
      congr 1
      exact lintegral_lintegral_swap (μ := ν) (ν := μ)
        (f := fun z s => A (s, z) * F (s, z) ^ 2) (hg.comp measurable_swap).aemeasurable

/-- Internal. In the squared contraction of three nonnegative kernel envelopes, any one
leg can be used as a weight. Its two integral-mass bounds are used in place of a squared
kernel bound. Taking the minimum gives the gain at the largest band. -/
theorem cutoffQuadratic_threeKernel_sq_le {U Z₁ Z₂ : Type*}
    [MeasurableSpace U] [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    (μ : Measure U) (ν₁ : Measure Z₁) (ν₂ : Measure Z₂)
    [SFinite μ] [SFinite ν₁] [SFinite ν₂]
    (A : U → ℝ≥0∞) (F : U × Z₁ → ℝ≥0∞) (G : U × Z₂ → ℝ≥0∞)
    (hA : Measurable A) (hF : Measurable F) (hG : Measurable G)
    (a₁ a₂ f₁ f₂ g₁ g₂ : ℝ≥0∞)
    (ha₁ : (∫⁻ s, A s ∂μ) ≤ a₁) (ha₂ : (∫⁻ s, A s ^ 2 ∂μ) ≤ a₂)
    (hf₁ : (∀ z, (∫⁻ s, F (s, z) ∂μ) ≤ f₁) ∧ (∀ s, (∫⁻ z, F (s, z) ∂ν₁) ≤ f₁))
    (hg₁ : (∀ z, (∫⁻ s, G (s, z) ∂μ) ≤ g₁) ∧ (∀ s, (∫⁻ z, G (s, z) ∂ν₂) ≤ g₁))
    (hf₂ : ∀ s, (∫⁻ z, F (s, z) ^ 2 ∂ν₁) ≤ f₂)
    (hg₂ : ∀ s, (∫⁻ z, G (s, z) ^ 2 ∂ν₂) ≤ g₂) :
    (∫⁻ z : Z₁ × Z₂, (∫⁻ s, A s * F (s, z.1) * G (s, z.2) ∂μ) ^ 2 ∂ν₁.prod ν₂) ≤
      min (a₁ ^ 2 * f₂ * g₂) (min (a₂ * f₁ ^ 2 * g₂) (a₂ * f₂ * g₁ ^ 2)) := by
  let ν := ν₁.prod ν₂
  let a (p : U × (Z₁ × Z₂)) := A p.1
  let f (p : U × (Z₁ × Z₂)) := F (p.1, p.2.1)
  let g (p : U × (Z₁ × Z₂)) := G (p.1, p.2.2)
  have ha : Measurable a := hA.comp measurable_fst
  have hf : Measurable f := hF.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hg : Measurable g := hG.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hProd (s : U) (i j : ℕ) :
      (∫⁻ z, f (s, z) ^ i * g (s, z) ^ j ∂ν) =
        (∫⁻ z, F (s, z) ^ i ∂ν₁) * (∫⁻ z, G (s, z) ^ j ∂ν₂) :=
    lintegral_prod_mul ((hF.comp (measurable_prodMk_left (x := s))).pow_const i).aemeasurable
      ((hG.comp (measurable_prodMk_left (x := s))).pow_const j).aemeasurable
  have hBound (i j : ℕ) (H : U → ℝ≥0∞) (hH : Measurable H) (b c : ℝ≥0∞)
      (hb : ∀ s, (∫⁻ z, F (s, z) ^ i ∂ν₁) ≤ b)
      (hc : ∀ s, (∫⁻ z, G (s, z) ^ j ∂ν₂) ≤ c) :
      (∫⁻ s, ∫⁻ z, H s * (f (s, z) ^ i * g (s, z) ^ j) ∂ν ∂μ) ≤
        b * c * ∫⁻ s, H s ∂μ := by
    calc
      _ ≤ ∫⁻ s, (b * c) * H s ∂μ := lintegral_mono fun s => by
        have hm : Measurable (fun z => f (s, z) ^ i * g (s, z) ^ j) :=
          ((hf.comp (measurable_prodMk_left (x := s))).pow_const i).mul
            ((hg.comp (measurable_prodMk_left (x := s))).pow_const j)
        rw [lintegral_const_mul _ hm, hProd s i j, mul_comm (H s)]
        exact mul_le_mul_left (mul_le_mul' (hb s) (hc s)) _
      _ = _ := lintegral_const_mul _ hH
  change (∫⁻ z, (∫⁻ s, a (s, z) * f (s, z) * g (s, z) ∂μ) ^ 2 ∂ν) ≤ _
  refine le_min ?_ (le_min ?_ ?_)
  · have h : (∫⁻ z, (∫⁻ s, a (s, z) * (f (s, z) * g (s, z)) ∂μ) ^ 2 ∂ν) ≤
        a₁ * ∫⁻ s, ∫⁻ z, a (s, z) * (f (s, z) * g (s, z)) ^ 2 ∂ν ∂μ :=
      lintegral_weighted_kernel_sq_le ha (hf.mul hg) (fun _ => ha₁)
    simp_rw [← mul_assoc] at h
    refine h.trans ?_
    simp_rw [mul_pow]
    exact (mul_le_mul_right ((hBound 2 2 A hA f₂ g₂ hf₂ hg₂).trans
      (mul_le_mul_right ha₁ _)) a₁).trans_eq (by rw [pow_two]; ac_rfl)
  · have h : (∫⁻ z, (∫⁻ s, f (s, z) * (a (s, z) * g (s, z)) ∂μ) ^ 2 ∂ν) ≤
        f₁ * ∫⁻ s, ∫⁻ z, f (s, z) * (a (s, z) * g (s, z)) ^ 2 ∂ν ∂μ :=
      lintegral_weighted_kernel_sq_le hf (ha.mul hg) (fun z => hf₁.1 z.1)
    simp_rw [← mul_assoc, mul_comm (f _) (a _)] at h
    refine h.trans ?_
    have he (s : U) (z : Z₁ × Z₂) :
        f (s, z) * (a (s, z) * g (s, z)) ^ 2 =
          A s ^ 2 * (f (s, z) * g (s, z) ^ 2) := by
      change _ = a (s, z) ^ 2 * _
      rw [mul_pow]
      ac_rfl
    simp_rw [he]
    have hB := hBound 1 2 (fun s => A s ^ 2) (hA.pow_const 2) f₁ g₂
      (fun s => by simpa only [pow_one] using hf₁.2 s) hg₂
    simp_rw [pow_one] at hB
    exact (mul_le_mul_right (hB.trans (mul_le_mul_right ha₂ _)) f₁).trans_eq
      (by rw [pow_two]; ac_rfl)
  · have h : (∫⁻ z, (∫⁻ s, g (s, z) * (a (s, z) * f (s, z)) ∂μ) ^ 2 ∂ν) ≤
        g₁ * ∫⁻ s, ∫⁻ z, g (s, z) * (a (s, z) * f (s, z)) ^ 2 ∂ν ∂μ :=
      lintegral_weighted_kernel_sq_le hg (ha.mul hf) (fun z => hg₁.1 z.2)
    simp_rw [mul_comm (g _) (a _ * f _)] at h
    refine h.trans ?_
    have he (s : U) (z : Z₁ × Z₂) :
        g (s, z) * (a (s, z) * f (s, z)) ^ 2 =
          A s ^ 2 * (f (s, z) ^ 2 * g (s, z)) := by
      change _ = a (s, z) ^ 2 * _
      rw [mul_pow]
      ac_rfl
    simp_rw [he]
    have hB := hBound 2 1 (fun s => A s ^ 2) (hA.pow_const 2) f₂ g₁ hf₂
      (fun s => by simpa only [pow_one] using hg₁.2 s)
    simp_rw [pow_one] at hB
    exact (mul_le_mul_right (hB.trans (mul_le_mul_right ha₂ _)) g₁).trans_eq
      (by rw [pow_two]; ac_rfl)

end KernelMass

/-- Internal. The squared contraction of the three parabolic Gaussian envelopes retains
one additional inverse fourth power of the largest band. -/
theorem cutoffQuadraticLagGaussian_contraction_sq_le {c M N₁ N₂ : ℝ}
    (hc : 0 < c) (hM : 0 < M) (h₁ : 0 < N₁) (h₂ : 0 < N₂) (t : ℝ × Torus2) :
    let μ : Measure (ℝ × Torus2) := volume
    let K := max M (max N₁ N₂)
    (∫⁻ z : (ℝ × Torus2) × (ℝ × Torus2),
      (∫⁻ s, cutoffQuadraticLagGaussian c M t s * cutoffQuadraticLagGaussian c N₁ s z.1 *
        cutoffQuadraticLagGaussian c N₂ s z.2 ∂μ) ^ 2 ∂μ.prod μ) ≤
      ENNReal.ofReal ((32 * Real.pi / c) ^ 4 / (M * N₁ * N₂ * K) ^ 4) := by
  intro μ K
  let g := cutoffQuadraticLagGaussian c
  let A := 32 * Real.pi / c
  let D (N : ℝ) := ENNReal.ofReal (A / N ^ 4)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have gM : Measurable (g M t) := (measurable_cutoffQuadraticLagGaussian c M).comp
    (measurable_const.prodMk measurable_id)
  have hm {N : ℝ} (hN : 0 < N) (i : ℕ) (hi : 1 ≤ i) (s : ℝ × Torus2) :
      (∫⁻ z, g N s z ^ i ∂μ) ≤ D N ∧ (∫⁻ z, g N z s ^ i ∂μ) ≤ D N :=
    cutoffQuadraticLagGaussian_mass_le hc hN s i hi
  have h₀ := cutoffQuadratic_threeKernel_sq_le μ μ μ (g M t) (Function.uncurry (g N₁))
    (Function.uncurry (g N₂)) gM (measurable_cutoffQuadraticLagGaussian c N₁)
    (measurable_cutoffQuadraticLagGaussian c N₂)
    (D M) (D M) (D N₁) (D N₁) (D N₂) (D N₂)
    (by simpa only [pow_one] using (hm hM 1 le_rfl t).1) ((hm hM 2 (by decide) t).1)
    ⟨fun s => by
      change (∫⁻ z, g N₁ z s ∂μ) ≤ D N₁
      simpa only [pow_one] using (hm h₁ 1 le_rfl s).2, fun s => by
      change (∫⁻ z, g N₁ s z ∂μ) ≤ D N₁
      simpa only [pow_one] using (hm h₁ 1 le_rfl s).1⟩
    ⟨fun s => by
      change (∫⁻ z, g N₂ z s ∂μ) ≤ D N₂
      simpa only [pow_one] using (hm h₂ 1 le_rfl s).2, fun s => by
      change (∫⁻ z, g N₂ s z ∂μ) ≤ D N₂
      simpa only [pow_one] using (hm h₂ 1 le_rfl s).1⟩
    (fun s => (hm h₁ 2 (by decide) s).1) (fun s => (hm h₂ 2 (by decide) s).1)
  have hpos {x : ℝ} (hx : 0 < x) : 0 ≤ A / x ^ 4 := div_nonneg hA (pow_nonneg hx.le _)
  have hEq {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
      D a ^ 2 * D b * D d = ENNReal.ofReal (A ^ 4 / (a * b * d * a) ^ 4) := by
    dsimp [D]
    rw [← ENNReal.ofReal_pow (hpos ha), ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (hpos hb))]
    congr 1
    field_simp [ha.ne', hb.ne', hd.ne']
  refine h₀.trans ?_
  by_cases h : max N₁ N₂ ≤ M
  · rw [show K = M from max_eq_left h]
    exact (min_le_left _ _).trans_eq (hEq hM h₁ h₂)
  · have hK : K = max N₁ N₂ := max_eq_right (le_of_not_ge h)
    rcases le_total N₁ N₂ with hle | hle
    · rw [hK, max_eq_right hle]
      refine (min_le_right _ _).trans ((min_le_right _ _).trans_eq ?_)
      calc
        _ = D N₂ ^ 2 * D M * D N₁ := by ac_rfl
        _ = _ := (hEq h₂ hM h₁).trans (congrArg ENNReal.ofReal (by ring))
    · rw [hK, max_eq_left hle]
      refine (min_le_right _ _).trans ((min_le_left _ _).trans_eq ?_)
      calc
        _ = D N₁ ^ 2 * D M * D N₂ := by ac_rfl
        _ = _ := (hEq h₁ hM h₂).trans (congrArg ENNReal.ofReal (by ring))

/-- Internal. For positive `M`, `N₁`, and `N₂`, the minimum of `N₂ ^ 2 / M ^ 4`,
`N₂ ^ 2 / N₁ ^ 4`, and `1 / N₂ ^ 2` is at most `1 / (max M (max N₁ N₂)) ^ 2`. -/
theorem cutoffQuadratic_threeKernel_scale_sq_le {M N₁ N₂ : ℝ}
    (hM : 0 < M) (h₁ : 0 < N₁) (h₂ : 0 < N₂) :
    min (N₂ ^ 2 / M ^ 4) (min (N₂ ^ 2 / N₁ ^ 4) (1 / N₂ ^ 2)) ≤
      1 / (max M (max N₁ N₂)) ^ 2 := by
  have ha (a : ℝ) (ha : 0 < a) (h : N₂ ≤ a) : N₂ ^ 2 / a ^ 4 ≤ 1 / a ^ 2 := by
    calc
      _ ≤ a ^ 2 / a ^ 4 := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ h₂.le h 2) (by positivity)
      _ = _ := by field_simp
  by_cases h : max N₁ N₂ ≤ M
  · rw [max_eq_left h]
    exact (min_le_left _ _).trans (ha M hM ((le_max_right _ _).trans h))
  rw [max_eq_right (le_of_not_ge h)]
  rcases le_total N₁ N₂ with hle | hle
  · rw [max_eq_right hle]
    exact (min_le_right _ _).trans (min_le_right _ _)
  · rw [max_eq_left hle]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (ha N₁ h₁ hle))

section WickIntegral

private theorem integrable_of_uniform_norm_bound {D : Type*} [MeasurableSpace D]
    {η : Measure D} [IsFiniteMeasure η] {g : D → ℝ} (hg : StronglyMeasurable g)
    {K : ℝ} (hK : ∀ d, ‖g d‖ ≤ K) : Integrable g η :=
  (integrable_const K).mono' hg.aestronglyMeasurable (ae_of_all _ hK)

variable {U Z Ω Y₀ : Type*} [MeasurableSpace U] [MeasurableSpace Z] [MeasurableSpace Ω]
  [NormedAddCommGroup Y₀] [InnerProductSpace ℝ Y₀] [FiniteDimensional ℝ Y₀]
  {μ : Measure U} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
  {W : Ω → ℝ → TestDual Y₀}

/-- Internal. Integrating a second-chaos field over a finite measure space preserves the
two Wick pairings. A joint representative transfers the resulting moment estimate to the
samplewise integral. -/
theorem cutoffQuadratic_integral_eLpNorm_le_of_wickKernel (hW : IsCylindricalWiener ℱ P W)
    {V : U → Lp ℝ 2 P} (hV : Integrable V μ) (hChaos : ∀ᵐ u ∂μ, V u ∈ hW.secondChaos)
    {X : U × Ω → ℝ} (hX : Measurable X)
    (hRep : ∀ᵐ u ∂μ, (fun ω => X (u, ω)) =ᵐ[P] V u)
    {B : U → Z × Z → ℝ} (hB : StronglyMeasurable (Function.uncurry B))
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ u z, ‖B u z‖ ≤ C)
    (hCov : ∀ u v, inner ℝ (V u) (V v) =
      ∫ z, B u z * (B v z + B v z.swap) ∂ν.prod ν) :
    let A (z : Z × Z) := ∫ u, B u z ∂μ
    Integrable X (μ.prod P) ∧ (∀ᵐ ω ∂P, Integrable (fun u => X (u, ω)) μ) ∧
    Integrable (fun z => A z ^ 2) (ν.prod ν) ∧
    ∀ p : ℝ, 1 ≤ p →
      MemLp (fun ω => ∫ u, X (u, ω) ∂μ) (ENNReal.ofReal p) P ∧
      eLpNorm (fun ω => ∫ u, X (u, ω) ∂μ) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (24 * p * Real.sqrt (2 * ∫ z, A z ^ 2 ∂ν.prod ν)) := by
  intro A
  let Q := ν.prod ν
  let F (u : U) (z : Z × Z) := B u z + B u z.swap
  let E (z : Z × Z) := A z + A z.swap
  let D := ∫ _ : U, C ∂μ
  have hF : StronglyMeasurable (Function.uncurry F) :=
    hB.add (hB.comp_measurable (measurable_fst.prodMk (measurable_swap.comp measurable_snd)))
  have hSlice (z : Z × Z) : Integrable (fun u => B u z) μ := by
    have hm : Measurable (fun u : U => (u, z)) := measurable_id.prodMk measurable_const
    exact integrable_of_uniform_norm_bound (g := fun u => B u z)
      (hB.comp_measurable hm) (fun u => hBound u z)
  have hEq (z : Z × Z) : (∫ u, F u z ∂μ) = E z := integral_add (hSlice z) (hSlice z.swap)
  have hAm : StronglyMeasurable A := hB.integral_prod_left'
  have hAs : StronglyMeasurable (fun z : Z × Z => A z.swap) :=
    hAm.comp_measurable measurable_swap
  have hAb (z : Z × Z) : ‖A z‖ ≤ D :=
    norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ fun u => hBound u z)
  have hD : 0 ≤ D := integral_nonneg fun _ => hC
  have hFub (u : U) : Integrable (fun q : U × (Z × Z) => B u q.2 * F q.1 q.2) (μ.prod Q) := by
    apply integrable_of_uniform_norm_bound (K := C * (C + C))
      ((hB.comp_measurable (measurable_const.prodMk measurable_snd)).mul hF)
    intro q
    change ‖B u q.2 * F q.1 q.2‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hBound u q.2) ((norm_add_le _ _).trans
      (add_le_add (hBound q.1 q.2) (hBound q.1 q.2.swap))) (norm_nonneg _) hC
  have hFub' : Integrable (fun q : U × (Z × Z) => B q.1 q.2 * E q.2) (μ.prod Q) := by
    apply integrable_of_uniform_norm_bound (K := C * (D + D))
      (hB.mul ((hAm.add hAs).comp_measurable measurable_snd))
    intro q
    change ‖B q.1 q.2 * E q.2‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hBound q.1 q.2) ((norm_add_le _ _).trans
      (add_le_add (hAb q.2) (hAb q.2.swap))) (norm_nonneg _) hC
  let J : Lp ℝ 2 P := ∫ u, V u ∂μ
  have hSquare : ‖J‖ ^ 2 = ∫ z, A z * E z ∂Q := by
    calc
      _ = ∫ u, ∫ v, inner ℝ (V u) (V v) ∂μ ∂μ := by
        rw [← real_inner_self_eq_norm_sq, ← integral_inner hV]
        exact integral_congr_ae (ae_of_all _ fun u =>
          (real_inner_comm _ _).trans (integral_inner hV (V u)).symm)
      _ = ∫ u, ∫ z, B u z * E z ∂Q ∂μ := by
        apply integral_congr_ae
        refine ae_of_all _ fun u => ?_
        simp only [hCov]
        rw [integral_integral_swap (hFub u)]
        exact integral_congr_ae (ae_of_all _ fun z => by
          change (∫ v, B u z * F v z ∂μ) = B u z * E z
          rw [integral_const_mul, hEq z])
      _ = _ := by
        rw [integral_integral_swap hFub']
        exact integral_congr_ae (ae_of_all _ fun z => integral_mul_const _ _)
  have hsq : Integrable (fun z => A z ^ 2) Q :=
    integrable_of_uniform_norm_bound (hAm.pow 2) (K := D ^ 2) fun z => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hAb z) _
  have hcross : Integrable (fun z : Z × Z => A z * E z) Q := by
    apply integrable_of_uniform_norm_bound (hAm.mul (hAm.add hAs)) (K := D * (D + D))
    intro z
    change ‖A z * E z‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hAb z) ((norm_add_le _ _).trans
      (add_le_add (hAb z) (hAb z.swap))) (norm_nonneg _) hD
  have hJ : ‖J‖ ^ 2 ≤ 2 * ∫ z, A z ^ 2 ∂Q := by
    rw [hSquare]
    have hsw : Integrable (fun z : Z × Z => A z.swap ^ 2) Q := hsq.swap
    calc
      _ ≤ ∫ z, (3 / 2 : ℝ) * A z ^ 2 + 1 / 2 * A z.swap ^ 2 ∂Q :=
        integral_mono hcross ((hsq.const_mul _).add (hsw.const_mul _)) (fun z => by
          dsimp only [E]
          nlinarith only [sq_nonneg (A z - A z.swap)])
      _ = _ := by
        rw [integral_add (hsq.const_mul (3 / 2 : ℝ)) (hsw.const_mul (1 / 2 : ℝ)),
          integral_const_mul, integral_const_mul, integral_prod_swap (fun z => A z ^ 2)]
        ring
  have hJ' : ‖J‖ ≤ Real.sqrt (2 * ∫ z, A z ^ 2 ∂Q) :=
    (Real.le_sqrt (norm_nonneg _) ((sq_nonneg ‖J‖).trans hJ)).2 hJ
  obtain ⟨hXint, hXeq⟩ := integrable_and_ae_integral_eq_integral_Lp_two_of_joint hV hX hRep
  refine ⟨hXint, hXint.prod_left_ae, hsq, fun p hp => ?_⟩
  have hMem : eLpNorm (fun ω => ∫ u, X (u, ω) ∂μ) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (24 * p * Real.sqrt (2 * ∫ z, A z ^ 2 ∂Q)) := by
    rw [eLpNorm_congr_ae hXeq]
    exact (hW.eLpNorm_le_of_mem_secondChaos (hW.integral_mem_secondChaos hV hChaos) hp).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hJ' (by positivity)))
  exact ⟨memLp_iff.2 (hMem.trans_lt ENNReal.ofReal_lt_top), hMem⟩

end WickIntegral

/-- Internal. The geometric decay at the largest of the output band and two input
bands is summable over the ordered triples. -/
theorem tsum_pow_cube_max_le {q : ℝ≥0∞} (hq : q < 1) :
    (∑' v : ℕ × ℕ × ℕ, (q ^ 3) ^ max v.1 (max v.2.1 v.2.2)) ≤ ((1 - q)⁻¹) ^ 3 ∧
      ((1 - q)⁻¹) ^ 3 ≠ ⊤ := by
  have hg : (∑' j : ℕ, q ^ j) = (1 - q)⁻¹ := ENNReal.tsum_geometric _
  refine ⟨?_, ENNReal.pow_ne_top (hg ▸ (tsum_geometric_lt_top.mpr hq).ne)⟩
  calc
    _ ≤ ∑' v : ℕ × ℕ × ℕ, q ^ v.1 * q ^ v.2.1 * q ^ v.2.2 :=
      tsum_le_tsum fun ⟨i, j, k⟩ => by
        rw [← pow_mul, ← pow_add, ← pow_add]
        exact pow_le_pow_of_le_one zero_le hq.le (by omega)
    _ = _ := by
      rw [tsum_prod' (f := fun v : ℕ × ℕ × ℕ => q ^ v.1 * q ^ v.2.1 * q ^ v.2.2)]
      have he (i : ℕ) : (∑' v : ℕ × ℕ, q ^ i * q ^ v.1 * q ^ v.2) =
          q ^ i * (1 - q)⁻¹ * (1 - q)⁻¹ := by
        rw [tsum_prod' (f := fun v : ℕ × ℕ => q ^ i * q ^ v.1 * q ^ v.2)]
        simp only [ENNReal.tsum_mul_left, hg, ENNReal.tsum_mul_right]
      simp only [he, ENNReal.tsum_mul_right, hg]
      rw [pow_succ, pow_two]

/-- Internal. A summable majorant and an eventual plateau for each band imply a
two-cutoff limit for the sum of the band differences. -/
theorem tendsto_tsum_cutoffDifferences_of_plateau {ι : Type*}
    (D : ℕ × ℕ → ι → ℝ≥0∞) (a : ι → ℝ≥0∞) (ha : (∑' i, a i) ≠ ⊤)
    (hD : ∀ mm i, D mm i ≤ a i)
    (hPlateau : ∀ i, ∃ j : ℕ, ∀ mm : ℕ × ℕ, (j, j) ≤ mm → D mm i = 0) :
    Tendsto (fun mm : ℕ × ℕ => ∑' i, D mm i) atTop (𝓝 0) := by
  classical
  refine ENNReal.tendsto_atTop_zero.2 fun ε hε => ?_
  have hTail := ENNReal.tendsto_tsum_compl_atTop_zero ha
  obtain ⟨s, hs⟩ := ENNReal.tendsto_atTop_zero.1 hTail ε hε
  choose j hj using hPlateau
  refine ⟨(s.sup j, s.sup j), fun mm hmm => ?_⟩
  have heq (i : ι) : D mm i ≤ ((s : Set ι)ᶜ).indicator a i := by
    by_cases hi : i ∈ s
    · have hj' := Finset.le_sup (f := j) hi
      rw [hj i mm ⟨hj'.trans hmm.1, hj'.trans hmm.2⟩]
      exact zero_le
    · simpa [hi] using hD mm i
  have hbound : (∑' i, D mm i) ≤ ∑' i, ((s : Set ι)ᶜ).indicator a i := tsum_le_tsum heq
  refine hbound.trans ?_
  rw [← tsum_subtype]
  exact hs s le_rfl

end YangMillsGlobal.Proofs.CutoffEnhancement

end
