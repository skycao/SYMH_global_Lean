/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffDerivativeFirstContractionsTwo
import YangMillsGlobal.Stochastic.DerivativeDuhamelClosedRows
import YangMillsGlobal.Stochastic.CutoffLinearModSolNormTwo
import YangMillsGlobal.Stochastic.CylindricalSlabClosure
import YangMillsGlobal.Stochastic.CylindricalDyadicIntegralConvergence
import YangMillsGlobal.Stochastic.CylindricalKernelMeasurability
import YangMillsGlobal.Stochastic.CylindricalTestedKernelRows
import YangMillsGlobal.Stochastic.CylindricalTimeIntegralVersion
import YangMillsGlobal.Stochastic.WickBandSum
import YangMillsGlobal.LocalTheory.SchauderKernelRows
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Order.ProjIcc

/-! # Outer integration of the first–third contraction -/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

section MeasurableRows

variable {A Z E : Type*} [MeasurableSpace A] [MeasurableSpace Z]
  [NormedAddCommGroup E] [SeparableSpace E]
  {μ : Measure Z} [SFinite μ] [MeasurableSpace.CountablyGenerated Z]

/-- Internal. Jointly strongly measurable representatives give a strongly
measurable family of L² classes, using the distances to fixed classes. -/
theorem stronglyMeasurable_Lp_two_of_joint
    {F : A → Lp E 2 μ} {R : A × Z → E} (hR : StronglyMeasurable R)
    (hrep : ∀ a, (F a : Z → E) =ᵐ[μ] fun z => R (a, z)) :
    StronglyMeasurable F := by
  let p : ℝ≥0∞ := 2
  let : Fact (1 ≤ p) := ⟨by norm_num [p]⟩
  let : Fact (p ≠ ⊤) := ⟨by simp [p]⟩
  let : MeasurableSpace (Lp E p μ) := borel _
  let : BorelSpace (Lp E p μ) := ⟨rfl⟩
  change StronglyMeasurable (F : A → Lp E p μ)
  have hd (g : Lp E p μ) :
      Measurable (fun a => edist (F a) g) := by
    let H (q : A × Z) := R q - g q.2
    have hH : StronglyMeasurable H :=
      hR.sub ((Lp.stronglyMeasurable g).comp_measurable measurable_snd)
    have hEq (a : A) : edist (F a) g =
        (∫⁻ z, ‖H (a, z)‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
      rw [Lp.edist_def, eLpNorm_congr_ae ((hrep a).sub EventuallyEq.rfl)]
      change eLpNorm (H ∘ Prod.mk a) p μ = _
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num [p]) (by simp [p])
        ((hH.comp_measurable (measurable_prodMk_left (x := a))).aestronglyMeasurable)]
      rfl
    simp_rw [hEq]
    exact ((hH.enorm.pow_const _).lintegral_prod_right').pow_const _
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro U hU
  let B := {s : Set (Lp E p μ) | ∃ (g : Lp E p μ) (r : ℝ), s = Metric.ball g r ∧ s ⊆ U}
  have hU' : ⋃₀ B = U := by
    ext g
    constructor
    · rintro ⟨s, ⟨_, _, _, hs⟩, hg⟩
      exact hs hg
    · intro hg
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU g hg
      exact ⟨_, ⟨g, r, rfl, hsub⟩, Metric.mem_ball_self hr⟩
  obtain ⟨B', hc, hB', he⟩ := isOpen_sUnion_countable B
    (fun s ⟨g, r, hs, _⟩ => hs ▸ Metric.isOpen_ball)
  rw [← hU', ← he, sUnion_eq_biUnion]
  simp only [preimage_iUnion]
  refine MeasurableSet.biUnion hc ?_
  rintro b hb
  obtain ⟨g, r, rfl, _⟩ := hB' hb
  have hm := (hd g).ennreal_toReal
  change MeasurableSet {a | dist (F a) g < r}
  simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using
    (measurableSet_lt hm (measurable_const (a := r)))

end MeasurableRows

section KernelContinuity

variable {n : ℕ} {𝔤 V Ω : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "Z" => ℝ × Torus2
local notation "Cover" => Fin 2 → ℝ
local notation "Lift" => ℝ × Cover × ℝ × Cover

private def crossGap (T : ℝ) : Set (Z × Z) :=
  {p | 0 < p.2.1 ∧ p.2.1 < p.1.1 ∧ p.1.1 ≤ T}

private def crossLiftGap (T : ℝ) : Set Lift :=
  {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T}

private theorem cross_continuousOn_of_lift {E : Type*} [TopologicalSpace E]
    {T : ℝ} {f : Z × Z → E}
    (h : ContinuousOn (fun p : Lift =>
      f ((p.2.2.1, torusProj p.2.2.2), (p.1, torusProj p.2.1))) (crossLiftGap T)) :
    ContinuousOn f (crossGap T) := by
  let P : ℝ × Cover → Z := Prod.map id torusProj
  have hP : IsOpenQuotientMap P := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  rw [continuousOn_iff_continuous_domRestrict]
  apply ((hP.prodMap hP).restrictPreimage (crossGap T)).continuous_comp_iff.mp
  let R (z : (ℝ × Cover) × (ℝ × Cover)) : Lift := (z.2.1, z.2.2, z.1.1, z.1.2)
  have hR : Continuous R := (continuous_fst.comp continuous_snd).prodMk
    ((continuous_snd.comp continuous_snd).prodMk continuous_fst)
  exact h.comp_continuous (hR.comp continuous_subtype_val) (fun z => z.property)

private theorem uniqueDiffOn_crossLiftGap (T : ℝ) : UniqueDiffOn ℝ (crossLiftGap T) := by
  let A : Set Lift := univ ×ˢ (univ ×ˢ (Iic T ×ˢ univ))
  let B : Set Lift := {p | 0 < p.1 ∧ p.1 < p.2.2.1}
  have hA : UniqueDiffOn ℝ A := uniqueDiffOn_univ.prod (uniqueDiffOn_univ.prod
    ((uniqueDiffOn_Iic T).prod uniqueDiffOn_univ))
  have hB : IsOpen B := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have he : crossLiftGap T = A ∩ B := by
    ext p
    simp only [crossLiftGap, A, B, mem_inter_iff, mem_prod, mem_univ, mem_Iic, and_true,
      true_and, mem_ofPred_eq]
    tauto
  rw [he]
  exact hA.inter hB

private theorem cross_continuousOn_rawPartial {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ → Torus2 → ℝ → Torus2 → E} {T : ℝ}
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Lift =>
      K p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2)) (crossLiftGap T)) (k : Fin 2) :
    ContinuousOn (fun p : Lift =>
      torusPartial k (K p.1 (torusProj p.2.1) p.2.2.1) (torusProj p.2.2.2))
      (crossLiftGap T) := by
  let G (p : Lift) := K p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2)
  let A := crossLiftGap T
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G A := hK
  let d : Lift := (0, 0, 0, Pi.single k 1)
  have hd : ContinuousOn (fun p : Lift => fderivWithin ℝ G A p d) A :=
    (hG.continuousOn_fderivWithin (uniqueDiffOn_crossLiftGap T) (by simp)).clm_apply
      continuousOn_const
  refine hd.congr ?_
  intro p hp
  let L (x : Cover) : Lift := (p.1, p.2.1, p.2.2.1, x)
  let x := p.2.2.2
  let L' : Cover →L[ℝ] Lift := (0 : Cover →L[ℝ] ℝ).prod
    ((0 : Cover →L[ℝ] Cover).prod ((0 : Cover →L[ℝ] ℝ).prod
      (ContinuousLinearMap.id ℝ Cover)))
  have hL : HasFDerivAt L L' x :=
    (hasFDerivAt_const p.1 x).prodMk ((hasFDerivAt_const p.2.1 x).prodMk
      ((hasFDerivAt_const p.2.2.1 x).prodMk (hasFDerivAt_id x)))
  have h := ((hG.differentiableOn (by simp) p hp).hasFDerivWithinAt).comp_hasFDerivAt
    x hL (Eventually.of_forall fun z => (show L z ∈ A from hp))
  change HasFDerivAt ((K p.1 (torusProj p.2.1) p.2.2.1) ∘ torusProj) _ x at h
  change torusPartial k (K p.1 (torusProj p.2.1) p.2.2.1) (torusProj x) = _
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv]
  rfl

private theorem cross_continuousOn_rawGradient {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {K : ℝ → Torus2 → ℝ → Torus2 → E}
    (hB : ContinuousOn (fun z : ℝ × Cover => B z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Lift =>
      K p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2)) (crossLiftGap T)) (k : Fin 2) :
    ContinuousOn (fun p : Z × Z => covD act (B p.1.1) k
      (K p.2.1 p.2.2 p.1.1) p.1.2) (crossGap T) := by
  let G (p : Lift) := K p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2)
  let A := crossLiftGap T
  have hG : ContinuousOn G A := hK.continuousOn
  have hP := cross_continuousOn_rawPartial (K := K) (T := T) hK k
  let J (p : Lift) := (p.2.2.1, p.2.2.2)
  have hJ : Continuous J := continuous_snd.comp continuous_snd
  have hBk : ContinuousOn (fun p : Lift => B p.2.2.1 (torusProj p.2.2.2) k) A :=
    (PiLp.continuous_apply 2 _ k).comp_continuousOn (hB.comp hJ.continuousOn
      (fun p hp => ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, mem_univ _⟩))
  let L := act.toContinuousBilinearMap
  have hAct : ContinuousOn (fun p => L (B p.2.2.1 (torusProj p.2.2.2) k) (G p)) A :=
    L.continuous₂.comp_continuousOn (hBk.prodMk hG)
  apply cross_continuousOn_of_lift
  simpa only [covD, L, G, LinearMap.toContinuousBilinearMap_apply, Pi.add_def] using hP.add hAct

private theorem cross_noiseKernel_eq_gap (I : Inputs S χ Ω)
    (m j : ℕ) (w : Option (Fin 2)) (v u : Z) (hu : u.1 ∈ Ioc 0 v.1) :
    cutoffCrossNoiseKernel I m j (w.elim [] fun k => [some k]) v u =
      (rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (v.1 - u.1) *
        dyadicCutoffN χ ((2 : ℝ) ^ j) (v.1 - u.1)) •
      (w.elim (yKernel I.q I.p u.1 u.2 v.1 v.2) fun k =>
        covD (kernelTerminalAction (yAct S)) (I.B v.1) k
          (yKernel I.q I.p u.1 u.2 v.1) v.2) := by
  rw [cutoffCrossNoiseKernel, indicator_of_mem hu]
  cases w with
  | none => rfl
  | some k =>
    let c := rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (v.1 - u.1) *
      dyadicCutoffN χ ((2 : ℝ) ^ j) (v.1 - u.1)
    let f := yKernel I.q I.p u.1 u.2 v.1
    change covD (kernelTerminalAction (yAct S)) (I.B v.1) k (fun x => c • f x) v.2 = _
    have h := spaceTimeDerivativeWord_smul (act := kernelTerminalAction (yAct S))
      (B := fun _ => I.B v.1) (T := I.T) c (fun _ => f) [some k]
    exact congrFun (congrFun h v.1) v.2

/-- Internal. Restricted actual value and gradient kernels are jointly continuous
on positive source times through the closed terminal face. -/
theorem continuousOn_cutoffCrossNoiseKernel
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hI : I.Admissible C₀ ϰ T₀) (m j : ℕ) (w : Option (Fin 2)) :
    ContinuousOn (fun p : Z × Z => cutoffCrossNoiseKernel I m j
      (w.elim [] fun k => [some k]) p.1 p.2) {p | 0 < p.2.1 ∧ p.1.1 ≤ I.T} := by
  let N := (2 : ℝ) ^ j
  let D := {p : Z × Z | 0 < p.2.1 ∧ p.1.1 ≤ I.T}
  let lag (p : Z × Z) := p.1.1 - p.2.1
  have hl : Continuous lag :=
    (continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)
  have hG : Continuous (fun p => rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (lag p) *
      dyadicCutoffN χ N (lag p)) :=
    ((hI.2.2.2.1.1.continuous.comp (continuous_const.mul continuous_id)).comp hl).mul
      (hχ.1.continuous.comp (hl.const_mul _))
  have hRaw : ContinuousOn (fun p : Z × Z => w.elim
      (yKernel I.q I.p p.2.1 p.2.2 p.1.1 p.1.2) (fun k =>
        covD (kernelTerminalAction (yAct S)) (I.B p.1.1) k
          (yKernel I.q I.p p.2.1 p.2.2 p.1.1) p.1.2)) (crossGap I.T) := by
    cases w with
    | none =>
      apply cross_continuousOn_of_lift
      exact (isPositiveGapSmooth_yKernel hI.2.2.2.2.2.2.1.1
        hI.2.2.2.2.2.2.2.2.1).continuousOn
    | some k =>
      exact cross_continuousOn_rawGradient (kernelTerminalAction (yAct S))
        hI.2.2.2.2.1.1.2.1.1.continuousOn
        (isPositiveGapSmooth_yKernel hI.2.2.2.2.2.2.1.1 hI.2.2.2.2.2.2.2.2.1) k
  have hGap : ContinuousOn (fun p : Z × Z => cutoffCrossNoiseKernel I m j
        (w.elim [] fun k => [some k]) p.1 p.2) (crossGap I.T) :=
    (hG.continuousOn.smul hRaw).congr fun p hp =>
      cross_noiseKernel_eq_gap I m j w p.1 p.2 ⟨hp.1, hp.2.1.le⟩
  let δ := (1 / 32 : ℝ) / N ^ 2
  have hδ : 0 < δ := by dsimp [δ, N]; positivity
  apply continuousOn_of_locally_continuousOn
  intro p hp
  by_cases h : 0 < lag p
  · refine ⟨lag ⁻¹' Ioi 0, isOpen_Ioi.preimage hl, h, hGap.mono ?_⟩
    exact fun q hq => ⟨hq.1.1, sub_pos.mp hq.2, hq.1.2⟩
  · refine ⟨lag ⁻¹' Iio δ, isOpen_Iio.preimage hl, (le_of_not_gt h).trans_lt hδ, ?_⟩
    apply (continuousOn_const (c := (0 : Y →L[ℝ] Y))).congr
    intro q hq
    change cutoffCrossNoiseKernel I m j (w.elim [] fun k => [some k]) q.1 q.2 = 0
    by_cases hu : q.2.1 ∈ Ioc 0 q.1.1
    · have hN : 0 < N ^ 2 := by dsimp [N]; positivity
      have hlow : N ^ 2 * lag q < 1 / 16 := by
        have h₀ := (lt_div_iff₀ hN).mp hq.2
        linarith only [show N ^ 2 * lag q < 1 / 32 by simpa only [mul_comm] using h₀]
      have hzero : dyadicCutoffN χ N (lag q) = 0 := by
        by_contra hne
        exact (not_le_of_gt hlow) (hχ.2.2.1 hne).1
      rw [cross_noiseKernel_eq_gap I m j w q.1 q.2 hu]
      let B : Y →L[ℝ] Y := w.elim (yKernel I.q I.p q.2.1 q.2.2 q.1.1 q.1.2) fun k =>
        covD (kernelTerminalAction (yAct S)) (I.B q.1.1) k
          (yKernel I.q I.p q.2.1 q.2.2 q.1.1) q.1.2
      change (rhoEps I.ρ _ _ * dyadicCutoffN χ N (lag q)) • B = 0
      rw [hzero, mul_zero]
      exact zero_smul ℝ B
    · exact indicator_of_notMem hu _

end KernelContinuity

section BoundedRows

variable {A E : Type*} [MeasurableSpace A] {η : Measure A} [IsFiniteMeasure η]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Z" => ℝ × Torus2
local notation "μ" => (volume : Measure Z)

private theorem crossSlab_measure_ne_top (T : ℝ) :
    μ (Prod.fst ⁻¹' Ioc 0 T) ≠ ⊤ := by
  have he : (Prod.fst ⁻¹' Ioc 0 T : Set Z) = Ioc 0 T ×ˢ univ := by
    ext z
    simp
  rw [he, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem memLp_two_of_crossSlab_bound {f : Z → E} (hF : StronglyMeasurable f)
    (T : ℝ) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C)
    (hZero : ∀ z, z.1 ∉ Ioc 0 T → f z = 0) : MemLp f 2 μ := by
  let D : Set Z := Prod.fst ⁻¹' Ioc 0 T
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  let : IsFiniteMeasure ((μ).restrict D) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr (crossSlab_measure_ne_top T)⟩
  have hLp : MemLp f 2 ((μ).restrict D) :=
    (memLp_const C).mono' hF.aestronglyMeasurable
      (ae_of_all _ hC)
  have he : D.indicator f = f := by
    ext z
    by_cases hz : z ∈ D
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz, hZero z hz]
  rw [← he]
  exact (memLp_indicator_iff_restrict hD.nullMeasurableSet).2 hLp

/-- Internal. A bounded jointly measurable family of tests supported on a common positive
slab has an integrable version in the closed cylindrical step space. Its integral represents
the pointwise row integral. -/
theorem exists_integrable_closedRows_of_crossSlab_bound
    {R : A × Z → E} (hR : StronglyMeasurable R) (T : ℝ)
    {C : ℝ} (hC : ∀ a z, ‖R (a, z)‖ ≤ C)
    (hZero : ∀ a z, z.1 ∉ Ioc 0 T → R (a, z) = 0) :
    ∃ F : A → cylindricalIntervalClosure E, Integrable F η ∧
      Integrable R (η.prod μ) ∧
      (∀ a, (F a : Lp E 2 μ) =ᵐ[μ] fun z => R (a, z)) ∧
      ((∫ a, F a ∂η : cylindricalIntervalClosure E) : Lp E 2 μ) =ᵐ[μ]
        (fun z => ∫ a, R (a, z) ∂η) := by
  let D : Set Z := Prod.fst ⁻¹' Ioc 0 T
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  have hLp (a : A) : MemLp (fun z => R (a, z)) 2 μ :=
    memLp_two_of_crossSlab_bound
      (hR.comp_measurable (measurable_prodMk_left (x := a))) T (hC a) (hZero a)
  let F (a : A) : cylindricalIntervalClosure E :=
    ⟨(hLp a).toLp _, mem_cylindricalIntervalClosure_of_memLp_slab T (hLp a) (hZero a)⟩
  have hRep (a : A) : (F a : Lp E 2 μ) =ᵐ[μ] fun z => R (a, z) :=
    (hLp a).coeFn_toLp
  have hFM : StronglyMeasurable F := by
    let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
    let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
      ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
    let : SecondCountableTopology E := e.toHomeomorph.secondCountableTopology
    let : SecondCountableTopology (Lp E 2 μ) := Lp.SecondCountableTopology
    let : SecondCountableTopology (cylindricalIntervalClosure E) :=
      Subtype.secondCountableTopology (cylindricalIntervalClosure E : Set (Lp E 2 μ))
    let : MeasurableSpace (Lp E 2 μ) := borel _
    let : BorelSpace (Lp E 2 μ) := ⟨rfl⟩
    have hf := (stronglyMeasurable_Lp_two_of_joint hR hRep).measurable
    exact hf.subtype_mk.stronglyMeasurable
  let B := (μ D ^ (1 / 2 : ℝ) * ENNReal.ofReal C).toReal
  have hB (a : A) : ‖F a‖ ≤ B := by
    change ‖(F a : Lp E 2 μ)‖ ≤ B
    rw [Lp.norm_def, eLpNorm_congr_ae (hRep a)]
    apply ENNReal.toReal_mono
    · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (crossSlab_measure_ne_top T)) ENNReal.ofReal_ne_top
    · have he : D.indicator (fun z => R (a, z)) = fun z => R (a, z) := by
        ext z
        by_cases hz : z ∈ D
        · exact indicator_of_mem hz _
        · rw [indicator_of_notMem hz, hZero a z hz]
      rw [← he, eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet]
      have hb := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞))
        ((hLp a).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
        (ae_of_all ((μ).restrict D) (hC a))
      simpa only [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, one_div] using hb
  have hFI : Integrable F η := (integrable_const B).mono' hFM.aestronglyMeasurable
    (ae_of_all _ hB)
  have hFin : (η.prod μ) (univ ×ˢ D) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (crossSlab_measure_ne_top T)
  have hRI : Integrable R (η.prod μ) := by
    have hi := (integrableOn_const (C := C) hFin).mono' hR.aestronglyMeasurable
      (ae_of_all _ fun p => hC p.1 p.2)
    exact IntegrableOn.integrable_of_forall_notMem_eq_zero hi fun p hp =>
      hZero p.1 p.2 (fun hz => hp ⟨mem_univ _, hz⟩)
  exact ⟨F, hFI, hRI, hRep,
    ae_integral_cylindricalIntervalClosure hFI hRI (ae_of_all _ fun a => (hRep a).symm)⟩

end BoundedRows

section ActualRows

variable {n : ℕ} {𝔤 V Ω : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "Z" => ℝ × Torus2

private theorem continuous_crossCovector (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (ℓ : Y₂ →L[ℝ] ℝ) :
    Continuous (fun p : (Y →L[ℝ] Y) × (Y →L[ℝ] Y) × (Y →L[ℝ] Y) =>
      cutoffCrossCovector Q ℓ p.1 p.2.1 p.2.2) := by
  let L := Y →L[ℝ] Y
  let C (p : L × L × L) := cutoffCrossCovector Q ℓ p.1 p.2.1 p.2.2
  let e := stdOrthonormalBasis ℝ Y
  let q := Q.toContinuousBilinearMap
  let tm := (TensorProduct.mk ℝ Y Y).toContinuousBilinearMap
  have hcoord (u : Y) : Continuous (fun p => inner ℝ (C p) u) := by
    have he (p : L × L × L) : inner ℝ (C p) u =
        ∑ i, ℓ (p.1 (q (p.2.1 (e i)) u) ⊗ₜ[ℝ] p.2.2 (e i)) := by
      have h := cutoffCrossCovector_inner Q ℓ p.1 p.2.1 p.2.2
        (ContinuousLinearMap.id ℝ Y) u
      simpa only [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.id_apply,
        C, q, e, LinearMap.toContinuousBilinearMap_apply] using h
    simp only [he]
    refine continuous_finsetSum _ fun i _ => ℓ.continuous.comp ?_
    have hM : Continuous (fun p : L × L × L => p.2.1 (e i)) :=
      (continuous_fst.comp continuous_snd).clm_apply continuous_const
    have hJ : Continuous (fun p : L × L × L => p.2.2 (e i)) :=
      (continuous_snd.comp continuous_snd).clm_apply continuous_const
    have hU : Continuous (fun _ : L × L × L => u) := continuous_const
    have hQ := q.continuous₂.comp (hM.prodMk hU)
    exact tm.continuous₂.comp ((continuous_fst.clm_apply hQ).prodMk hJ)
  have he : (fun p => ∑ i, inner ℝ (C p) (e i) • e i) = C := by
    funext p
    simpa only [real_inner_comm] using e.sum_repr' (C p)
  change Continuous C
  rw [← he]
  exact continuous_finsetSum _ fun i _ => (hcoord (e i)).smul continuous_const

private theorem cutoffCrossOuterKernel_eq_fine (I : Inputs S χ Ω)
    {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass) (hI : I.Admissible C₀ ϰ T₀)
    (j : ℕ) (v a : Z) :
    cutoffCrossOuterKernel I j v a = cutoffCrossNoiseKernel I (j + 3) j [] v a := by
  unfold cutoffCrossOuterKernel cutoffCrossNoiseKernel
  have he : cutoffLinearWordKernel I (j + 3) j [] v.1 v.2 a.1 a.2 =
      dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ j) v.1 v.2 a.1 a.2 := by
    change lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ
      (((2 : ℝ) ^ (j + 3))⁻¹) ((2 : ℝ) ^ j) v.1 v.2 a.1 a.2 = _
    have h := lagLocalizedCovariantHeatKernel_dyadic_eq_unregulated
      (yKernel I.q I.p) hI.2.2.2.1 hχ.2.2.1 (j := j) le_rfl v.1 v.2
    simpa only [one_div, inv_pow, dyadicKernel, dyadicCutoffN] using
      congrFun (congrFun h a.1) a.2
  by_cases ha : a.1 ∈ Ioc 0 v.1
  · rw [indicator_of_mem ha, he]
    by_cases hlt : a.1 < v.1
    · exact indicator_of_mem (show a.1 ∈ Ioo 0 v.1 from ⟨ha.1, hlt⟩) _
    · have heq : a.1 = v.1 := le_antisymm ha.2 (le_of_not_gt hlt)
      have hχ₀ : χ 0 = 0 := by
        by_contra h
        have hn := (hχ.2.2.1 h).1
        norm_num at hn
      rw [indicator_of_notMem (fun hz : a.1 ∈ Ioo 0 v.1 => hlt hz.2)]
      simp only [dyadicKernel, dyadicCutoffN, heq, sub_self, mul_zero, hχ₀, zero_smul]
  · rw [indicator_of_notMem ha, indicator_of_notMem
      (fun hz : a.1 ∈ Ioo 0 v.1 => ha ⟨hz.1, hz.2.le⟩)]

private theorem crossNoiseKernel_stronglyMeasurable_piecewise
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hI : I.Admissible C₀ ϰ T₀) (m j : ℕ) (w : Option (Fin 2)) :
    StronglyMeasurable
      ({p : Z × Z | 0 < p.2.1 ∧ p.1.1 ≤ I.T}.indicator fun p =>
        cutoffCrossNoiseKernel I m j (w.elim [] fun k => [some k]) p.1 p.2) := by
  classical
  let : MeasurableSpace (Y →L[ℝ] Y) := borel _
  let : BorelSpace (Y →L[ℝ] Y) := ⟨rfl⟩
  have hD : MeasurableSet {p : Z × Z | 0 < p.2.1 ∧ p.1.1 ≤ I.T} :=
    (measurableSet_Ioi.preimage (measurable_fst.comp measurable_snd)).inter
      (measurableSet_Iic.preimage (measurable_fst.comp measurable_fst))
  let D : Set (Z × Z) := {p | 0 < p.2.1 ∧ p.1.1 ≤ I.T}
  let F (p : Z × Z) := cutoffCrossNoiseKernel I m j (w.elim [] fun k => [some k]) p.1 p.2
  have he : D.piecewise F (fun _ => 0) = D.indicator F := by
    funext p
    by_cases hp : p ∈ D
    · rw [piecewise_eq_of_mem D _ _ hp, indicator_of_mem hp]
    · rw [piecewise_eq_of_notMem D _ _ hp, indicator_of_notMem hp]
  change StronglyMeasurable (D.indicator F)
  rw [← he]
  exact ((continuousOn_cutoffCrossNoiseKernel I hχ hI m j w).measurable_piecewise
    (continuousOn_const (c := (0 : Y →L[ℝ] Y))) hD).stronglyMeasurable

/-- Internal. The original Duhamel kernel is jointly strongly measurable after
extension by zero past the terminal horizon. -/
theorem stronglyMeasurable_cutoffCrossOuterKernel
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hI : I.Admissible C₀ ϰ T₀) (j : ℕ) :
    StronglyMeasurable
      ({p : Z × Z | p.1.1 ≤ I.T}.indicator fun p => cutoffCrossOuterKernel I j p.1 p.2) := by
  have h := crossNoiseKernel_stronglyMeasurable_piecewise I hχ hI (j + 3) j none
  have he : ({p : Z × Z | p.1.1 ≤ I.T}.indicator fun p => cutoffCrossOuterKernel I j p.1 p.2) =
      {p : Z × Z | 0 < p.2.1 ∧ p.1.1 ≤ I.T}.indicator (fun p =>
        cutoffCrossNoiseKernel I (j + 3) j [] p.1 p.2) := by
    funext p
    by_cases ht : p.1.1 ≤ I.T
    · rw [indicator_of_mem (show p ∈ {q : Z × Z | q.1.1 ≤ I.T} from ht)]
      by_cases hs : 0 < p.2.1
      · rw [indicator_of_mem (show p ∈ {q : Z × Z | 0 < q.2.1 ∧ q.1.1 ≤ I.T} from ⟨hs, ht⟩)]
        exact cutoffCrossOuterKernel_eq_fine I hχ hI j p.1 p.2
      · rw [indicator_of_notMem (fun hmem : p ∈ {q : Z × Z | 0 < q.2.1 ∧ q.1.1 ≤ I.T} =>
          hs hmem.1)]
        exact indicator_of_notMem (fun hmem : p.2.1 ∈ Ioo 0 p.1.1 => hs hmem.1) _
    · rw [indicator_of_notMem (show p ∉ {q : Z × Z | q.1.1 ≤ I.T} from ht),
        indicator_of_notMem (fun hm : p ∈ {q : Z × Z | 0 < q.2.1 ∧ q.1.1 ≤ I.T} => ht hm.2)]
  rw [he]
  exact h

private theorem cross_stronglyMeasurable_clm_apply {A E F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : A → E →L[ℝ] F} {x : A → E}
    (hL : StronglyMeasurable L) (hx : StronglyMeasurable x) :
    StronglyMeasurable (fun a => L a (x a)) :=
  (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable (hL.prodMk hx)

private theorem stronglyMeasurable_crossCovector {A : Type*} [MeasurableSpace A]
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (ℓ : Y₂ →L[ℝ] ℝ)
    {K M J : A → Y →L[ℝ] Y}
    (hK : StronglyMeasurable K) (hM : StronglyMeasurable M) (hJ : StronglyMeasurable J) :
    StronglyMeasurable (fun a => cutoffCrossCovector Q ℓ (K a) (M a) (J a)) := by
  let e := stdOrthonormalBasis ℝ Y
  let C (a : A) := cutoffCrossCovector Q ℓ (K a) (M a) (J a)
  let q := Q.toContinuousBilinearMap
  let tm := (TensorProduct.mk ℝ Y Y).toContinuousBilinearMap
  have hcoord (u : Y) : StronglyMeasurable (fun a => inner ℝ (C a) u) := by
    have he (a : A) : inner ℝ (C a) u =
        ∑ i, ℓ (K a (q (M a (e i)) u) ⊗ₜ[ℝ] J a (e i)) := by
      have h := cutoffCrossCovector_inner Q ℓ (K a) (M a) (J a)
        (ContinuousLinearMap.id ℝ Y) u
      simpa only [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.id_apply,
        C, q, e, LinearMap.toContinuousBilinearMap_apply] using h
    simp only [he]
    apply Finset.stronglyMeasurable_fun_sum
    intro i _
    have hMu := cross_stronglyMeasurable_clm_apply hM (stronglyMeasurable_const (b := e i))
    have hJu := cross_stronglyMeasurable_clm_apply hJ (stronglyMeasurable_const (b := e i))
    have hQu := (q.continuous₂.comp_stronglyMeasurable
      (hMu.prodMk (stronglyMeasurable_const (b := u))))
    have hT := tm.continuous₂.comp_stronglyMeasurable
      ((cross_stronglyMeasurable_clm_apply hK hQu).prodMk hJu)
    exact ℓ.continuous.comp_stronglyMeasurable hT
  have he : (fun a => ∑ i, inner ℝ (C a) (e i) • e i) = C := by
    funext a
    simpa only [real_inner_comm] using e.sum_repr' (C a)
  change StronglyMeasurable C
  rw [← he]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ =>
    (hcoord (e i)).smul_const (e i)

private theorem crossNoiseKernel_support (I : Inputs S χ Ω)
    (m j : ℕ) (w : List (Option (Fin 2))) (a u : Z) (hu : u.1 ∉ Ioc 0 a.1) :
    cutoffCrossNoiseKernel I m j w a u = 0 :=
  indicator_of_notMem hu _

private theorem crossCovector_zero_outer (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (ℓ : Y₂ →L[ℝ] ℝ)
    (M J : Y →L[ℝ] Y) : cutoffCrossCovector Q ℓ 0 M J = 0 := by
  simp [cutoffCrossCovector]

/-- Internal. The actual tested contraction kernel is jointly measurable in the
surviving source variable and vanishes outside the positive time slab. -/
theorem cutoffCrossTestKernel_stronglyMeasurable_and_support
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hI : I.Admissible C₀ ϰ T₀) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (ℓ : Y₂ →L[ℝ] ℝ)
    (k l : Fin 2) (m jK jL jM jN : ℕ) (v : Z) (hv : v.1 ∈ Ioc 0 I.T) :
    StronglyMeasurable (cutoffCrossTestKernel I Q ℓ k l m jK jL jM jN v) ∧
      ∀ u : Z, u.1 ∉ Ioc 0 I.T → cutoffCrossTestKernel I Q ℓ k l m jK jL jM jN v u = 0 := by
  let D : Set (Z × Z) := {p | 0 < p.2.1 ∧ p.1.1 ≤ I.T}
  let R (i j : ℕ) (w : Option (Fin 2)) :=
    D.indicator (fun p => cutoffCrossNoiseKernel I i j (w.elim [] fun k => [some k]) p.1 p.2)
  have hR (i j : ℕ) (w : Option (Fin 2)) : StronglyMeasurable (R i j w) :=
    crossNoiseKernel_stronglyMeasurable_piecewise I hχ hI i j w
  have hEq (i j : ℕ) (w : Option (Fin 2)) (a b : Z) (ha : a.1 ≤ I.T) :
      R i j w (a, b) = cutoffCrossNoiseKernel I i j (w.elim [] fun k => [some k]) a b := by
    by_cases hb : 0 < b.1
    · exact indicator_of_mem (show (a, b) ∈ D from ⟨hb, ha⟩) _
    · rw [show R i j w (a, b) = 0 from indicator_of_notMem
          (fun hp : (a, b) ∈ D => hb hp.1) _,
        crossNoiseKernel_support _ _ _ _ _ _ (fun hp => hb hp.1)]
  let G (p : (Z × Z) × Z) :=
    (R m jN (some k) (p.1.2, p.1.1)).adjoint
      (cutoffCrossCovector Q ℓ (R (jK + 3) jK none (v, p.1.2))
        (R m jM none (p.1.2, p.2)) (R m jL (some l) (v, p.2)))
  have hG : StronglyMeasurable G := by
    have hA : StronglyMeasurable (fun p : (Z × Z) × Z => R (jK + 3) jK none (v, p.1.2)) :=
      (hR (jK + 3) jK none).comp_measurable
      (measurable_const.prodMk (measurable_snd.comp measurable_fst))
    have hM : StronglyMeasurable (fun p : (Z × Z) × Z => R m jM none (p.1.2, p.2)) :=
      (hR m jM none).comp_measurable
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hJ : StronglyMeasurable (fun p : (Z × Z) × Z => R m jL (some l) (v, p.2)) :=
      (hR m jL (some l)).comp_measurable (measurable_const.prodMk measurable_snd)
    have hN : StronglyMeasurable (fun p : (Z × Z) × Z => R m jN (some k) (p.1.2, p.1.1)) :=
      (hR m jN (some k)).comp_measurable
      ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))
    exact cross_stronglyMeasurable_clm_apply
      ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_stronglyMeasurable hN)
      (stronglyMeasurable_crossCovector Q ℓ hA hM hJ)
  have hG_eq (u a b : Z) :
      G ((u, a), b) = (cutoffCrossNoiseKernel I m jN [some k] a u).adjoint
        (cutoffCrossCovector Q ℓ (cutoffCrossOuterKernel I jK v a)
          (cutoffCrossNoiseKernel I m jM [] a b) (cutoffCrossNoiseKernel I m jL [some l] v b)) := by
    have hA : R (jK + 3) jK none (v, a) = cutoffCrossOuterKernel I jK v a :=
      (hEq _ _ _ _ _ hv.2).trans (cutoffCrossOuterKernel_eq_fine I hχ hI jK v a).symm
    by_cases ha : a.1 ∈ Ioo 0 v.1
    · have haT := ha.2.le.trans hv.2
      simp only [G, hA, hEq m jN (some k) a u haT, hEq m jM none a b haT,
        hEq m jL (some l) v b hv.2, Option.elim_some, Option.elim_none]
    · have hA₀ : cutoffCrossOuterKernel I jK v a = 0 := indicator_of_notMem ha _
      simp only [G, hA, hA₀, crossCovector_zero_outer, map_zero]
  constructor
  · have he : (fun u : Z => ∫ a : Z, ∫ b : Z, G ((u, a), b)) =
        cutoffCrossTestKernel I Q ℓ k l m jK jL jM jN v := by
      funext u
      simp only [cutoffCrossTestKernel, hG_eq]
    rw [← he]
    exact hG.integral_prod_right'.integral_prod_right'
  · intro u hu
    unfold cutoffCrossTestKernel
    have h0 (a b : Z) :
        (cutoffCrossNoiseKernel I m jN [some k] a u).adjoint
          (cutoffCrossCovector Q ℓ (cutoffCrossOuterKernel I jK v a)
            (cutoffCrossNoiseKernel I m jM [] a b)
            (cutoffCrossNoiseKernel I m jL [some l] v b)) = 0 := by
      by_cases ha : a.1 ∈ Ioo 0 v.1
      · have hu' : u.1 ∉ Ioc 0 a.1 := fun h => hu ⟨h.1, h.2.trans (ha.2.le.trans hv.2)⟩
        simp only [crossNoiseKernel_support _ _ _ _ _ _ hu', map_zero,
          zero_apply]
      · have hA : cutoffCrossOuterKernel I jK v a = 0 := indicator_of_notMem ha _
        simp only [hA, crossCovector_zero_outer, map_zero]
    simp only [h0, integral_zero]

/-- Internal. The tested kernel of each actual first–third band tuple is in the original
closed cylindrical domain. The resulting row is uniquely determined by its representative. -/
theorem eventually_exists_closed_cutoffCrossTestKernel (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
      {ϰ T₀ : ℝ}, T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ →
      ∀ (ℓ : Y₂ →L[ℝ] ℝ) (k l : Fin 2) (m jK jL jM jN : ℕ)
        (v : Z), v.1 ∈ Ioc 0 I.T →
        ∃! F : cylindricalIntervalClosure Y,
          (F : Lp Y 2 (volume : Measure Z)) =ᵐ[volume]
            cutoffCrossTestKernel I Q ℓ k l m jK jL jM jN v := by
  filter_upwards [eventually_cutoffCrossTestKernel_sq_and_support S hχ Q] with C₀ h
  obtain ⟨B, c, _, _, hb⟩ := h
  intro Ω _ I ϰ T₀ hT₀ hI ℓ k l m jK jL jM jN v hv
  let R := cutoffCrossTestKernel I Q ℓ k l m jK jL jM jN v
  obtain ⟨hm, hs⟩ := cutoffCrossTestKernel_stronglyMeasurable_and_support
    I hχ hI Q ℓ k l m jK jL jM jN v hv
  have hfin : (∫⁻ u, ‖R u‖ₑ ^ (2 : ℕ)) < ⊤ :=
    (hb I hT₀ hI ℓ k l m jK jL jM jN v hv).1.trans_lt ENNReal.ofReal_lt_top
  have hLp : MemLp R 2 (volume : Measure Z) := by
    rw [memLp_iff]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hm.aestronglyMeasurable,
      ENNReal.toReal_ofNat]
    simp_rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne
  let F : cylindricalIntervalClosure Y :=
    ⟨hLp.toLp R, mem_cylindricalIntervalClosure_of_memLp_slab I.T hLp hs⟩
  refine ⟨F, hLp.coeFn_toLp, fun G hG => Subtype.ext (Lp.ext ?_)⟩
  exact hG.trans hLp.coeFn_toLp.symm

end ActualRows

section StochasticRows

variable {n : ℕ} {𝔤 V Ω : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "Z" => ℝ × Torus2
local notation "μ" => (volume : Measure Z)

private theorem eventually_crossNoiseKernel_uniform (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
      {ϰ T₀ : ℝ}, T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ →
      ∀ (m j : ℕ) (w : Option (Fin 2)), ∃ B : ℝ, 0 ≤ B ∧
        ∀ a b : Z, a.1 ≤ I.T →
          ‖cutoffCrossNoiseKernel I m j (w.elim [] fun k => [some k]) a b‖ ≤ B := by
  filter_upwards [eventually_cutoffCrossKernels_le S hχ] with C₀ h
  obtain ⟨A, c, hA, hc, h⟩ := h
  intro Ω _ I ϰ T₀ hT₀ hI m j w
  let W := w.elim [] fun k => [some k]
  let B := A * I.T ^ (-deltaLossOf ϰ) * ((2 : ℝ) ^ j) ^ (parabolicOrder W + 2)
  have hB : 0 ≤ B := mul_nonneg
    (mul_nonneg hA.le (Real.rpow_nonneg hI.2.2.1.1.le _)) (by positivity)
  have hW : parabolicOrder W ≤ 13 := by cases w <;> norm_num [W, parabolicOrder]
  change ∃ B ≥ 0, ∀ a b : Z, a.1 ≤ I.T → ‖cutoffCrossNoiseKernel I m j W a b‖ ≤ B
  refine ⟨B, hB, fun a b ha => ?_⟩
  by_cases ha₀ : 0 < a.1
  · have hG : cutoffCrossGaussian c ((2 : ℝ) ^ j) a b ≤ 1 := by
      by_cases hb : b.1 ∈ cutoffCrossLagWindow ((2 : ℝ) ^ j) a.1
      · rw [cutoffCrossGaussian, indicator_of_mem hb, one_mul, crossSpatialGaussian,
          ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity)))
      · simp [cutoffCrossGaussian, indicator_of_notMem hb]
    apply (ENNReal.ofReal_le_ofReal_iff hB).1
    rw [ofReal_norm (cutoffCrossNoiseKernel I m j W a b)]
    exact ((h I hT₀ hI).2 m j W hW a b ⟨ha₀, ha⟩).trans
      (mul_le_of_le_one_right' hG)
  · have hb : b.1 ∉ Ioc 0 a.1 := fun hb => ha₀ (hb.1.trans_le hb.2)
    rw [crossNoiseKernel_support _ _ _ _ _ _ hb, ContinuousLinearMap.opNorm_zero]
    exact hB

private theorem cutoffCross_exists_integrable_covectorRows
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hI : I.Admissible C₀ ϰ T₀)
    (hBound : ∀ (m j : ℕ) (w : Option (Fin 2)), ∃ B : ℝ, 0 ≤ B ∧
      ∀ a b : Z, a.1 ≤ I.T →
        ‖cutoffCrossNoiseKernel I m j (w.elim [] fun k => [some k]) a b‖ ≤ B)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (ℓ : Y₂ →L[ℝ] ℝ)
    (k l : Fin 2) (m jK jL jM jN : ℕ) (v : Z) (hv : v.1 ∈ Ioc 0 I.T) :
    let D : Set Z := Prod.fst ⁻¹' Ioc 0 I.T
    let ν := (μ).restrict D
    ∃ (C : Z → Y) (F : Z → cylindricalIntervalClosure Y),
      StronglyMeasurable C ∧ Integrable F ν ∧
      (∀ a : Z, a ∈ D → C a = ∫ b : Z, cutoffCrossCovector Q ℓ
        (cutoffCrossOuterKernel I jK v a) (cutoffCrossNoiseKernel I m jM [] a b)
        (cutoffCrossNoiseKernel I m jL [some l] v b)) ∧
      (∀ a : Z, a ∈ D → (F a : Lp Y 2 μ) =ᵐ[volume]
        fun u => (cutoffCrossNoiseKernel I m jN [some k] a u).adjoint (C a)) ∧
      ((∫ a, F a ∂ν : cylindricalIntervalClosure Y) : Lp Y 2 μ) =ᵐ[volume]
        fun u => ∫ a, (cutoffCrossNoiseKernel I m jN [some k] a u).adjoint (C a) ∂ν := by
  intro D ν
  let : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr (crossSlab_measure_ne_top I.T)⟩
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  let L := Y →L[ℝ] Y
  let P : Set (Z × Z) := {p | 0 < p.2.1 ∧ p.1.1 ≤ I.T}
  let U (i j : ℕ) (w : Option (Fin 2)) :=
    P.indicator (fun (p : Z × Z) =>
      cutoffCrossNoiseKernel I i j (w.elim [] fun k => [some k]) p.1 p.2)
  have hU (i j : ℕ) (w : Option (Fin 2)) : StronglyMeasurable (U i j w) :=
    crossNoiseKernel_stronglyMeasurable_piecewise I hχ hI i j w
  have hUeq (i j : ℕ) (w : Option (Fin 2)) (a b : Z) (ha : a.1 ≤ I.T) :
      U i j w (a, b) = cutoffCrossNoiseKernel I i j (w.elim [] fun k => [some k]) a b := by
    by_cases hb : 0 < b.1
    · exact indicator_of_mem (show (a, b) ∈ P from ⟨hb, ha⟩) _
    · rw [show U i j w (a, b) = 0 from indicator_of_notMem
          (fun hp : (a, b) ∈ P => hb hp.1) _,
        crossNoiseKernel_support _ _ _ _ _ _ (fun hp => hb hp.1)]
  let A (a : Z) := U (jK + 3) jK none (v, a)
  have hA (a : Z) : A a = cutoffCrossOuterKernel I jK v a :=
    (hUeq _ _ _ _ _ hv.2).trans (cutoffCrossOuterKernel_eq_fine I hχ hI jK v a).symm
  let M := U m jM none
  let J (b : Z) := U m jL (some l) (v, b)
  let N := U m jN (some k)
  let C₁ (p : Z × Z) := cutoffCrossCovector Q ℓ (A p.1) (M p) (J p.2)
  let C (a : Z) := ∫ b, C₁ (a, b) ∂ν
  have hC₁ : StronglyMeasurable C₁ := by
    have hAm : StronglyMeasurable (fun p : Z × Z => A p.1) :=
      (hU _ _ _).comp_measurable (measurable_const.prodMk measurable_fst)
    have hJm : StronglyMeasurable (fun p : Z × Z => J p.2) :=
      (hU _ _ _).comp_measurable (measurable_const.prodMk measurable_snd)
    exact stronglyMeasurable_crossCovector Q ℓ hAm (hU _ _ _) hJm
  have hC : StronglyMeasurable C := hC₁.integral_prod_right'
  have hCeq (a : Z) (ha : a.1 ≤ I.T) :
      C a = ∫ b : Z, cutoffCrossCovector Q ℓ (cutoffCrossOuterKernel I jK v a)
        (cutoffCrossNoiseKernel I m jM [] a b) (cutoffCrossNoiseKernel I m jL [some l] v b) := by
    rw [show C a = ∫ b, C₁ (a, b) ∂ν from rfl, ← integral_indicator hD]
    apply integral_congr_ae (ae_of_all _ fun b => ?_)
    by_cases hb : b ∈ D
    · rw [indicator_of_mem hb]
      simp only [C₁, hA, M, J, hUeq _ _ none _ _ ha, hUeq _ _ (some l) _ _ hv.2,
        Option.elim_none, Option.elim_some]
    · have hJ₀ := crossNoiseKernel_support I m jL [some l] v b
        (fun h => hb ⟨h.1, h.2.trans hv.2⟩)
      simp [indicator_of_notMem hb, hJ₀, cutoffCrossCovector]
  have hUbound (i j : ℕ) (w : Option (Fin 2)) :
      ∃ B ≥ 0, ∀ p, ‖U i j w p‖ ≤ B := by
    obtain ⟨B, hB, h⟩ := hBound i j w
    refine ⟨B, hB, fun p => ?_⟩
    by_cases hp : p ∈ P
    · exact (congrArg norm (indicator_of_mem hp _)).le.trans (h p.1 p.2 hp.2)
    · have hz : U i j w p = 0 := indicator_of_notMem hp _
      rw [hz, ContinuousLinearMap.opNorm_zero]
      exact hB
  obtain ⟨BA, _, hBA⟩ := hUbound (jK + 3) jK none
  obtain ⟨BM, _, hBM⟩ := hUbound m jM none
  obtain ⟨BJ, _, hBJ⟩ := hUbound m jL (some l)
  obtain ⟨BN, hBN₀, hBN⟩ := hUbound m jN (some k)
  let ball (b : ℝ) := Metric.closedBall (0 : L) b
  let E := ball BA ×ˢ (ball BM ×ˢ ball BJ)
  let : ProperSpace L := FiniteDimensional.proper ℝ L
  have hE : IsCompact E :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨B, hB⟩ := hE.exists_bound_of_continuousOn (continuous_crossCovector Q ℓ).continuousOn
  have hCb (a : Z) : ‖C a‖ ≤ B * (μ D).toReal := by
    apply norm_setIntegral_le_of_norm_le_const (crossSlab_measure_ne_top I.T).lt_top
    intro b _
    have hb (L₁ : L) (b : ℝ) (h : ‖L₁‖ ≤ b) : L₁ ∈ ball b :=
      Metric.mem_closedBall.mpr ((dist_zero_right L₁).trans_le h)
    exact hB (A a, M (a, b), J b)
      ⟨hb _ _ (hBA (v, a)), hb _ _ (hBM (a, b)), hb _ _ (hBJ (v, b))⟩
  let R (p : Z × Z) := (N p).adjoint (C p.1)
  have hR : StronglyMeasurable R :=
    cross_stronglyMeasurable_clm_apply
      ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_stronglyMeasurable (hU _ _ _))
      (hC.comp_measurable measurable_fst)
  have hR₀ (a u : Z) (hu : u.1 ∉ Ioc 0 I.T) : R (a, u) = 0 := by
    by_cases ha : a.1 ≤ I.T
    · have hz : u.1 ∉ Ioc 0 a.1 := fun h => hu ⟨h.1, h.2.trans ha⟩
      simp only [R, N, hUeq _ _ (some k) _ _ ha, Option.elim_some,
        crossNoiseKernel_support _ _ _ _ _ _ hz, map_zero, zero_apply]
    · have hn : N (a, u) = 0 := indicator_of_notMem (fun h : (a, u) ∈ P => ha h.2) _
      simp only [R, hn, map_zero, zero_apply]
  have hRb (a u : Z) : ‖R (a, u)‖ ≤ BN * (B * (μ D).toReal) := by
    refine ((N (a, u)).adjoint.le_opNorm _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul (hBN (a, u)) (hCb a) (norm_nonneg _) hBN₀
  obtain ⟨F, hFI, _, hFRep, hFInt⟩ :=
    exists_integrable_closedRows_of_crossSlab_bound (η := ν) hR I.T hRb hR₀
  have hRep (a : Z) (ha : a ∈ D) (u : Z) :
      R (a, u) = (cutoffCrossNoiseKernel I m jN [some k] a u).adjoint (C a) := by
    simp only [R, N, hUeq _ _ (some k) _ _ ha.2, Option.elim_some]
  refine ⟨C, F, hC, hFI, fun a ha => hCeq a ha.2, ?_, ?_⟩
  · intro a ha
    exact (hFRep a).trans (ae_of_all _ (hRep a ha))
  · refine hFInt.trans (ae_of_all _ fun u => ?_)
    exact integral_congr_ae ((ae_restrict_mem hD).mono fun a ha => hRep a ha u)

/-- Internal. A scalar-tested first–third band tuple, integrated in the copied
variable before the Duhamel source, is the original Wiener integral of the
closed row represented by the tested kernel. -/
theorem eventually_cutoffCross_copyFirst_eq_cylindricalIntegration (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
      {ϰ T₀ : ℝ}, T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 →
      ∀ (hI : I.Admissible C₀ ϰ T₀),
      letI : IsProbabilityMeasure I.P := hI.1
      ∀ (ℓ : Y₂ →L[ℝ] ℝ) (k l : Fin 2) (m jK jL jM jN : ℕ)
        (v : Z), v.1 ∈ Ioc 0 I.T →
        ∃ F : cylindricalIntervalClosure Y,
          (F : Lp Y 2 μ) =ᵐ[volume] cutoffCrossTestKernel I Q ℓ k l m jK jL jM jN v ∧
          (fun ω => ∫ a : Z, ∫ η,
            ℓ (cutoffCrossOuterKernel I jK v a
                (Q ((I.D ϰ η m).ansatz.linear jM a.1 a.2)
                  (covD (yAct S) (I.B a.1) k ((I.D ϰ ω m).ansatz.linear jN a.1) a.2)) ⊗ₜ[ℝ]
              covD (yAct S) (I.B v.1) l ((I.D ϰ η m).ansatz.linear jL v.1) v.2) ∂I.P) =ᵐ[I.P]
            hI.2.1.cylindricalIntegration F := by
  filter_upwards [eventually_crossNoiseKernel_uniform S hχ] with C₀ hBound
  intro Ω _ I ϰ T₀ hT₀ hκ hκ₁ hI
  let : IsProbabilityMeasure I.P := hI.1
  intro ℓ k l m jK jL jM jN v hv
  let W := hI.2.1
  let D : Set Z := Prod.fst ⁻¹' Ioc 0 I.T
  let ν := (μ).restrict D
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  obtain ⟨C, F, hC, hFI, hCeq, hFRep, hFInt⟩ :=
    cutoffCross_exists_integrable_covectorRows I hχ hI (hBound I hT₀ hI)
      Q ℓ k l m jK jL jM jN v hv
  let F₀ : cylindricalIntervalClosure Y := ∫ a, F a ∂ν
  have hF₀ : (F₀ : Lp Y 2 μ) =ᵐ[volume] cutoffCrossTestKernel I Q ℓ k l m jK jL jM jN v := by
    refine hFInt.trans (ae_of_all _ fun u => ?_)
    change (∫ a, (cutoffCrossNoiseKernel I m jN [some k] a u).adjoint (C a) ∂ν) = _
    rw [cutoffCrossTestKernel_eq_integral_copyCovector I hχ hT₀ hκ hκ₁ hI Q ℓ
      k l m jK jL jM jN v u hv, ← integral_indicator hD]
    apply integral_congr_ae (ae_of_all _ fun a => ?_)
    by_cases ha : a ∈ D
    · simp only [indicator_of_mem ha, hCeq a ha]
    · have ha' : a.1 ∉ Ioo 0 v.1 := fun h => ha ⟨h.1, h.2.le.trans hv.2⟩
      have hA₀ : cutoffCrossOuterKernel I jK v a = 0 := indicator_of_notMem ha' _
      simp only [indicator_of_notMem ha, hA₀, crossCovector_zero_outer, integral_zero, map_zero]
  refine ⟨F₀, hF₀, ?_⟩
  obtain ⟨X, hX, _, hXa⟩ := exists_joint_cutoffLinearWord I hχ hT₀ hκ hκ₁ hI m jN [some k]
  let clamp (a : Z) := (projIcc 0 I.T hI.2.2.1.1.le a.1, a.2)
  have hClamp : Continuous clamp :=
    (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
  have hCl (a : Z) (ha : a ∈ D) : ((clamp a).1 : ℝ) = a.1 := by
    change ↑(projIcc 0 I.T hI.2.2.1.1.le a.1) = a.1
    rw [coe_projIcc, min_eq_right ha.2, max_eq_right ha.1.le]
  have hCl₂ (a : Z) : (clamp a).2 = a.2 := rfl
  let G (p : Z × Ω) := inner ℝ (C p.1) (X (p.2, clamp p.1))
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have hG : Measurable G := by
    have hXm : StronglyMeasurable (fun p : Z × Ω => X (p.2, clamp p.1)) :=
      hX.comp_measurable (measurable_snd.prodMk (hClamp.measurable.comp measurable_fst))
    exact (continuous_inner.comp_stronglyMeasurable
      ((hC.comp_measurable measurable_fst).prodMk hXm)).measurable
  have hGa : ∀ᵐ a ∂ν, (fun ω => G (a, ω)) =ᵐ[I.P] W.cylindricalIntegration (F a) := by
    filter_upwards [ae_restrict_mem hD] with a ha
    obtain ⟨H, hH, hW⟩ :=
      exists_ae_cutoffLinearWord_rows I hχ hT₀ hκ hκ₁ hI m jN [some k] ha a.2
    let H₀ := cylindricalVectorTest H (innerSL ℝ (C a))
    have hH₀ : H₀ = F a := by
      apply Subtype.ext
      apply Lp.ext
      refine (ae_cylindricalVectorTest_eq_adjoint _ 0 a.1 H (C a) hH).trans ?_
      refine EventuallyEq.trans ?_ (hFRep a ha).symm
      apply ae_of_all
      intro u
      change (Prod.fst ⁻¹' Ioc 0 a.1).indicator
        (fun u => (cutoffLinearWordKernel I m jN [some k] a.1 a.2 u.1 u.2).adjoint (C a))
        u = _
      by_cases hu : u.1 ∈ Ioc 0 a.1
      · rw [indicator_of_mem (show u ∈ Prod.fst ⁻¹' Ioc 0 a.1 from hu)]
        simp only [cutoffCrossNoiseKernel, indicator_of_mem hu]
      · rw [indicator_of_notMem (show u ∉ Prod.fst ⁻¹' Ioc 0 a.1 from hu)]
        simp only [crossNoiseKernel_support _ _ _ _ _ _ hu, map_zero, zero_apply]
    rw [← hH₀]
    filter_upwards [hXa, hW, W.ae_apply_cylindricalVectorIntegral H (innerSL ℝ (C a))]
      with ω hω hω' htest
    have he := hω (clamp a)
    have he' : X (ω, clamp a) = W.cylindricalVectorIntegral H ω := by
      rw [hCl a ha, hCl₂ a] at he
      exact he.trans hω'
    simpa only [G, he', innerSL_apply_apply] using htest
  have hOuter := (cutoffDerivative_integral_cylindricalRow I W hG hFI hGa).2
  refine EventuallyEq.trans ?_ hOuter
  filter_upwards [hXa] with ω hω
  change _ = ∫ a, G (a, ω) ∂ν
  rw [← integral_indicator hD]
  apply integral_congr_ae (ae_of_all _ fun a => ?_)
  by_cases ha : a ∈ D
  · rw [indicator_of_mem ha]
    let z := covD (yAct S) (I.B a.1) k ((I.D ϰ ω m).ansatz.linear jN a.1) a.2
    have hz : X (ω, clamp a) = z := by
      simpa only [z, hCl a ha, hCl₂ a, spaceTimeDerivativeWord] using hω (clamp a)
    have hCop := (cutoffCross_copyPair_eq_integral_covector I hχ hT₀ hκ hκ₁ hI Q ℓ
      l m jK jL jM v a hv ha).2
    simpa only [G, hz, hCeq a ha] using (hCop z).2
  · have ha' : a.1 ∉ Ioo 0 v.1 := fun h => ha ⟨h.1, h.2.le.trans hv.2⟩
    have hzero : cutoffCrossOuterKernel I jK v a = 0 := indicator_of_notMem ha' _
    simp [indicator_of_notMem ha, hzero]

/-- Internal. For a fixed tuple, the tested row is pointwise continuous on the closed terminal
cylinder, with a uniform bound on its representatives. -/
theorem eventually_cutoffCrossTestKernel_terminal_continuous (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
      {ϰ T₀ : ℝ}, T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ →
      ∀ (ℓ : Y₂ →L[ℝ] ℝ) (k l : Fin 2) (m jK jL jM jN : ℕ),
        let A := Icc (0 : ℝ) I.T × Torus2
        let v (z : A) : Z := (z.1, z.2)
        let F (z : A) (u : Z) := cutoffCrossTestKernel I Q ℓ k l m jK jL jM jN (v z) u
        (∀ u, Continuous (fun z => F z u)) ∧ ∃ C ≥ 0, ∀ z u, ‖F z u‖ ≤ C := by
  filter_upwards [eventually_crossNoiseKernel_uniform S hχ] with C₀ hBound
  intro Ω _ I ϰ T₀ hT₀ hI ℓ k l m jK jL jM jN A v F
  let D : Set Z := Prod.fst ⁻¹' Ioc 0 I.T
  let ν := (μ).restrict D
  let : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (crossSlab_measure_ne_top I.T).lt_top⟩
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  have hv (z : A) : (v z).1 ≤ I.T := z.1.2.2
  have hv_cont : Continuous v := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  let L := Y →L[ℝ] Y
  let P : Set (Z × Z) := {p | 0 < p.2.1 ∧ p.1.1 ≤ I.T}
  let W (i j : ℕ) (w : Option (Fin 2)) :=
    P.indicator (fun (p : Z × Z) =>
      cutoffCrossNoiseKernel I i j (w.elim [] fun k => [some k]) p.1 p.2)
  have hW (i j : ℕ) (w : Option (Fin 2)) : StronglyMeasurable (W i j w) :=
    crossNoiseKernel_stronglyMeasurable_piecewise I hχ hI i j w
  have hWeq (i j : ℕ) (w : Option (Fin 2)) (a b : Z) (ha : a.1 ≤ I.T) :
      W i j w (a, b) = cutoffCrossNoiseKernel I i j (w.elim [] fun k => [some k]) a b := by
    by_cases hb : 0 < b.1
    · exact indicator_of_mem (show (a, b) ∈ P from ⟨hb, ha⟩) _
    · rw [show W i j w (a, b) = 0 from indicator_of_notMem
          (fun hp : (a, b) ∈ P => hb hp.1) _,
        crossNoiseKernel_support _ _ _ _ _ _ (fun hp => hb hp.1)]
  have hWc (i j : ℕ) (w : Option (Fin 2)) (a : Z) (ha : a ∈ D) :
      Continuous (fun z => W i j w (v z, a)) := by
    refine ((continuousOn_cutoffCrossNoiseKernel I hχ hI i j w).comp_continuous
      (hv_cont.prodMk continuous_const) (fun z => ⟨ha.1, hv z⟩)).congr ?_
    intro z
    exact (hWeq _ _ _ _ _ (hv z)).symm
  have hWbound (i j : ℕ) (w : Option (Fin 2)) :
      ∃ B ≥ 0, ∀ p, ‖W i j w p‖ ≤ B := by
    obtain ⟨B, hB, h⟩ := hBound I hT₀ hI i j w
    refine ⟨B, hB, fun p => ?_⟩
    by_cases hp : p ∈ P
    · exact (congrArg norm (indicator_of_mem hp _)).le.trans (h p.1 p.2 hp.2)
    · have hz : W i j w p = 0 := indicator_of_notMem hp _
      rw [hz, ContinuousLinearMap.opNorm_zero]
      exact hB
  let G (z : A) (u : Z) (p : Z × Z) :=
    (W m jN (some k) (p.1, u)).adjoint
      (cutoffCrossCovector Q ℓ (W (jK + 3) jK none (v z, p.1))
        (W m jM none p) (W m jL (some l) (v z, p.2)))
  have hGm (z : A) (u : Z) : StronglyMeasurable (G z u) := by
    have hK : StronglyMeasurable (fun p : Z × Z => W (jK + 3) jK none (v z, p.1)) :=
      (hW _ _ _).comp_measurable (measurable_const.prodMk measurable_fst)
    have hL : StronglyMeasurable (fun p : Z × Z => W m jL (some l) (v z, p.2)) :=
      (hW _ _ _).comp_measurable (measurable_const.prodMk measurable_snd)
    have hN : StronglyMeasurable (fun p : Z × Z => W m jN (some k) (p.1, u)) :=
      (hW _ _ _).comp_measurable (measurable_fst.prodMk measurable_const)
    exact cross_stronglyMeasurable_clm_apply
      ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_stronglyMeasurable hN)
      (stronglyMeasurable_crossCovector Q ℓ hK (hW _ _ _) hL)
  have haeb : ∀ᵐ p ∂ν.prod ν, p ∈ D ×ˢ D :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hD.prod hD)).2
      ((ae_restrict_mem hD).mono fun _ ha => (ae_restrict_mem hD).mono fun _ hb => ⟨ha, hb⟩)
  have hGc (u : Z) : ∀ᵐ p ∂ν.prod ν, Continuous (fun z => G z u p) := haeb.mono fun p hp => by
    let J (z : A) : L × L × L :=
      (W (jK + 3) jK none (v z, p.1), W m jM none p, W m jL (some l) (v z, p.2))
    have hJ : Continuous J := (hWc (jK + 3) jK none p.1 hp.1).prodMk
      (continuous_const.prodMk (hWc m jL (some l) p.2 hp.2))
    have hc := (continuous_crossCovector Q ℓ).comp hJ
    exact ((W m jN (some k) (p.1, u)).adjoint).continuous.comp hc
  obtain ⟨BK, _, hBK⟩ := hWbound (jK + 3) jK none
  obtain ⟨BM, _, hBM⟩ := hWbound m jM none
  obtain ⟨BL, _, hBL⟩ := hWbound m jL (some l)
  obtain ⟨BN, hBN₀, hBN⟩ := hWbound m jN (some k)
  let E := Metric.closedBall (0 : L) BK ×ˢ
    (Metric.closedBall (0 : L) BM ×ˢ Metric.closedBall (0 : L) BL)
  let : ProperSpace L := FiniteDimensional.proper ℝ L
  have hE : IsCompact E :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨B, hB⟩ := hE.exists_bound_of_continuousOn (continuous_crossCovector Q ℓ).continuousOn
  let C := BN * max B 0
  have hC : 0 ≤ C := mul_nonneg hBN₀ (le_max_right _ _)
  have hb (L₁ : L) (b : ℝ) (h : ‖L₁‖ ≤ b) : L₁ ∈ Metric.closedBall 0 b :=
    Metric.mem_closedBall.mpr ((dist_zero_right L₁).trans_le h)
  have hGb (z : A) (u : Z) (p : Z × Z) : ‖G z u p‖ ≤ C := by
    let F₁ := W m jN (some k) (p.1, u)
    let f : L × L × L := (W (jK + 3) jK none (v z, p.1), W m jM none p,
      W m jL (some l) (v z, p.2))
    let w := cutoffCrossCovector Q ℓ f.1 f.2.1 f.2.2
    have hw : ‖w‖ ≤ max B 0 := (hB f
      ⟨hb _ _ (hBK (v z, p.1)), hb _ _ (hBM p), hb _ _ (hBL (v z, p.2))⟩).trans (le_max_left _ _)
    have hf : ‖F₁‖ ≤ BN := hBN (p.1, u)
    change ‖F₁.adjoint w‖ ≤ BN * max B 0
    refine (F₁.adjoint.le_opNorm w).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul hf hw (norm_nonneg w) hBN₀
  have hF (z : A) (u : Z) : F z u = ∫ p, G z u p ∂ν.prod ν := by
    rw [integral_prod _ ((integrable_const C).mono' (hGm z u).aestronglyMeasurable
      (ae_of_all _ (hGb z u)))]
    change cutoffCrossTestKernel I Q ℓ k l m jK jL jM jN (v z) u = _
    unfold cutoffCrossTestKernel
    rw [← integral_indicator hD]
    apply integral_congr_ae (ae_of_all _ fun a => ?_)
    by_cases ha : a ∈ D
    · rw [indicator_of_mem ha, ← integral_indicator hD]
      apply integral_congr_ae (ae_of_all _ fun b => ?_)
      by_cases hb' : b ∈ D
      · simp only [indicator_of_mem hb', G, hWeq _ _ _ a _ ha.2, hWeq _ _ _ (v z) _ (hv z),
          Option.elim_some, Option.elim_none, ← cutoffCrossOuterKernel_eq_fine I hχ hI]
      · have hzero : cutoffCrossNoiseKernel I m jL [some l] (v z) b = 0 :=
          crossNoiseKernel_support _ _ _ _ _ _ (fun h => hb' ⟨h.1, h.2.trans (hv z)⟩)
        simp [indicator_of_notMem hb', hzero, cutoffCrossCovector]
    · have hzero : cutoffCrossOuterKernel I jK (v z) a = 0 :=
        indicator_of_notMem (fun h : a.1 ∈ Ioo 0 (v z).1 => ha ⟨h.1, h.2.le.trans (hv z)⟩) _
      simp only [indicator_of_notMem ha, hzero, crossCovector_zero_outer, map_zero, integral_zero]
  simp_rw [hF]
  exact ⟨fun u => continuous_of_dominated (fun z => (hGm z u).aestronglyMeasurable)
    (fun z => ae_of_all _ (hGb z u)) (integrable_const C) (hGc u),
    ⟨C * (ν.prod ν).real univ, mul_nonneg hC ENNReal.toReal_nonneg,
      fun z u => by
        simpa only [integral_const, smul_eq_mul, mul_comm] using
          (norm_integral_le_of_norm_le_const (ae_of_all (ν.prod ν) (hGb z u)))⟩⟩

end StochasticRows

section ClosedTerminalRows

private theorem continuous_Lp_two_of_crossSlab_bounds {A Z E : Type*}
    [TopologicalSpace A] [FirstCountableTopology A] [MeasurableSpace Z]
    [NormedAddCommGroup E] {μ : Measure Z}
    {F : A → Lp E 2 μ} {R : A → Z → E}
    (hrep : ∀ a, ⇑(F a) =ᵐ[μ] R a)
    (hcont : ∀ z, Continuous (fun a => R a z))
    {D : Set Z} (hD : MeasurableSet D) (hFin : μ D ≠ ⊤)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ a z, ‖R a z‖ ≤ C)
    (hzero : ∀ a z, z ∉ D → R a z = 0) : Continuous F := by
  apply continuous_iff_continuousAt.2
  intro a
  change Tendsto F (𝓝 a) (𝓝 (F a))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm' F (F a)]
  let G (b : A) (z : Z) := ‖R b z - R a z‖ₑ ^ (2 : ℕ)
  let bound := D.indicator (fun _ => ENNReal.ofReal ((2 * C) ^ 2))
  have hMem (b : A) : AEStronglyMeasurable (R b - R a) μ :=
    ((Lp.aestronglyMeasurable (F b)).congr (hrep b)).sub
      ((Lp.aestronglyMeasurable (F a)).congr (hrep a))
  have h₀ : (∫⁻ z, bound z ∂μ) ≠ ∞ := by
    rw [lintegral_indicator_const hD]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFin
  have hpow (x : ℝ≥0∞) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by
    exact_mod_cast ENNReal.rpow_natCast x 2
  have hlim : Tendsto (fun b => ∫⁻ z, G b z ∂μ) (𝓝 a) (𝓝 0) := by
    rw [← lintegral_zero (α := Z) (μ := μ)]
    apply tendsto_lintegral_filter_of_dominated_convergence' bound ?_ ?_ h₀ ?_
    · exact Eventually.of_forall fun b => (hMem b).enorm.pow_const _
    · refine Eventually.of_forall fun b => ae_of_all _ fun z => ?_
      by_cases hz : z ∈ D
      · change ‖R b z - R a z‖ₑ ^ (2 : ℕ) ≤ D.indicator
          (fun _ => ENNReal.ofReal ((2 * C) ^ 2)) z
        rw [indicator_of_mem hz, ENNReal.ofReal_pow (by positivity)]
        refine pow_le_pow_left' (b := ENNReal.ofReal (2 * C)) ?_ 2
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        exact (norm_sub_le _ _).trans (by linarith only [hbound b z, hbound a z])
      · simp only [G, hzero b z hz, hzero a z hz, sub_zero, enorm_zero,
          zero_pow (by decide : (2 : ℕ) ≠ 0), zero_le]
    · refine ae_of_all _ fun z => ?_
      have hc : Continuous (fun b : A => ‖R b z - R a z‖ₑ ^ (2 : ℝ)) :=
        (ENNReal.continuous_rpow_const (y := (2 : ℝ))).comp
          ((hcont z).sub (continuous_const (y := R a z))).enorm
      simpa only [G, sub_self, enorm_zero, hpow,
        zero_pow (by decide : (2 : ℕ) ≠ 0)] using hc.tendsto a
  have hnorm (b : A) :
      eLpNorm (⇑(F b) - ⇑(F a)) 2 μ = (∫⁻ z, G b z ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_congr_ae ((hrep b).sub (hrep a)),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (hMem b),
      ENNReal.toReal_ofNat]
    simp only [G, Pi.sub_apply, hpow]
  simp_rw [hnorm]
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
    (((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hlim)

variable {n : ℕ} {𝔤 V Ω : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "Z" => ℝ × Torus2
local notation "μ" => (volume : Measure Z)

/-- Internal. Closed rows for an actual tuple extend continuously to the terminal cylinder,
stabilize at the three Wiener plateaux, and satisfy the primitive interval bound. -/
theorem eventually_cutoffCross_closedRows_interval (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
        {ϰ T₀ : ℝ}, T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ →
        ∀ (ℓ : Y₂ →L[ℝ] ℝ) (k l : Fin 2) (jK jL jM jN : ℕ),
          let K := (2 : ℝ) ^ jK
          let L := (2 : ℝ) ^ jL
          let M := (2 : ℝ) ^ jM
          let N := (2 : ℝ) ^ jN
          let G := B * ‖ℓ‖ * (I.T ^ (-deltaLossOf ϰ)) ^ 4
          let A := (32 * Real.pi / c) ^ 5 * (G * L ^ 3 * N / (max M L ^ 2 * max K N ^ 2)) ^ 2
          let R := 16 / K ^ 2 + 16 / N ^ 2
          ∃ F : ℕ → Z → cylindricalIntervalClosure Y,
            (∀ m, Continuous (F m)) ∧
            (∀ m v, v.1 ∈ Icc 0 I.T →
              (F m v : Lp Y 2 μ) =ᵐ[volume] cutoffCrossTestKernel I Q ℓ k l m jK jL jM jN v) ∧
            (∀ m m', max jL (max jM jN) + 3 ≤ m → max jL (max jM jN) + 3 ≤ m' → F m = F m') ∧
            (∀ m v, v.1 ∈ Icc 0 I.T → ‖F m v‖ ^ 2 ≤ A) ∧
            ∀ m x a b, 0 ≤ a → a ≤ b → b ≤ I.T →
              ‖∫ t in Ioc a b, F m (t, x)‖ ^ 2 ≤ (b - a) * min (b - a) (2 * R) * A := by
  classical
  filter_upwards [eventually_cutoffCrossTestKernel_terminal_continuous S hχ Q,
    eventually_exists_closed_cutoffCrossTestKernel S hχ Q,
    eventually_cutoffCrossTestKernel_sq_and_support S hχ Q] with C₀ hCont hClosed hBounds
  obtain ⟨B, c, hB, hc, hBounds⟩ := hBounds
  refine ⟨B, c, hB, hc, ?_⟩
  intro Ω _ I ϰ T₀ hT₀ hI ℓ k l jK jL jM jN K L M N G A R
  let D := Icc (0 : ℝ) I.T × Torus2
  let v (z : D) : Z := (z.1, z.2)
  let U (m : ℕ) (z : D) := cutoffCrossTestKernel I Q ℓ k l m jK jL jM jN (v z)
  let D₀ : Set Z := Prod.fst ⁻¹' Ioc 0 I.T
  have hD₀ : MeasurableSet D₀ := measurableSet_Ioc.preimage measurable_fst
  have hU₀ (m : ℕ) (z : D) (hz : (z.1 : ℝ) = 0) : U m z = 0 := by
    funext u
    unfold U cutoffCrossTestKernel
    have hzero (a : Z) : cutoffCrossOuterKernel I jK (v z) a = 0 :=
      indicator_of_notMem (by change a.1 ∉ Ioo 0 (z.1 : ℝ); simp [hz]) _
    simp only [hzero, crossCovector_zero_outer, map_zero, integral_zero, Pi.zero_apply]
  have hExists (m : ℕ) (z : D) : ∃ F : cylindricalIntervalClosure Y,
      (F : Lp Y 2 μ) =ᵐ[volume] U m z := by
    by_cases hz : 0 < (z.1 : ℝ)
    · exact (hClosed I hT₀ hI ℓ k l m jK jL jM jN (v z) ⟨hz, z.1.2.2⟩).exists
    · refine ⟨0, ?_⟩
      rw [hU₀ m z (le_antisymm (le_of_not_gt hz) z.1.2.1), Submodule.coe_zero]
      exact Lp.coeFn_zero _ _ _
  choose F hF using hExists
  have hFc (m : ℕ) : Continuous (F m) := by
    have hcF := hCont I hT₀ hI ℓ k l m jK jL jM jN
    obtain ⟨hPt, C, hC, hNorm⟩ := hcF
    have h₀ (z : D) (u : Z) (hu : u ∉ D₀) : U m z u = 0 := by
      by_cases hz : 0 < (z.1 : ℝ)
      · exact (cutoffCrossTestKernel_stronglyMeasurable_and_support I hχ hI Q ℓ
          k l m jK jL jM jN (v z) ⟨hz, z.1.2.2⟩).2 u hu
      · rw [hU₀ m z (le_antisymm (le_of_not_gt hz) z.1.2.1)]
        rfl
    apply continuous_induced_rng.mpr
    exact continuous_Lp_two_of_crossSlab_bounds (hF m) hPt hD₀ (crossSlab_measure_ne_top I.T)
      hC hNorm h₀
  let cl (z : Z) : D := (projIcc 0 I.T hI.2.2.1.1.le z.1, z.2)
  have hcl : Continuous cl := (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
  have hcl_eq (z : Z) (hz : z.1 ∈ Icc 0 I.T) : v (cl z) = z := by
    apply Prod.ext
    · change ↑(projIcc 0 I.T hI.2.2.1.1.le z.1) = z.1
      rw [coe_projIcc, min_eq_right hz.2, max_eq_right hz.1]
    · rfl
  let F' (m : ℕ) (z : Z) := F m (cl z)
  have hFrep (m : ℕ) (z : Z) (hz : z.1 ∈ Icc 0 I.T) :
      (F' m z : Lp Y 2 μ) =ᵐ[volume] cutoffCrossTestKernel I Q ℓ k l m jK jL jM jN z := by
    have h := hF m (cl z)
    simpa only [U, hcl_eq z hz] using h
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hNorm (m : ℕ) (z : Z) (hz : z.1 ∈ Icc 0 I.T) : ‖F' m z‖ ^ 2 ≤ A := by
    apply norm_sq_lagBandClosure_le_of_lintegral (hFrep m z hz) hA
    by_cases ht : 0 < z.1
    · exact (hBounds I hT₀ hI ℓ k l m jK jL jM jN z ⟨ht, hz.2⟩).1
    · have hz' : ((cl z).1 : ℝ) = 0 := (congrArg Prod.fst (hcl_eq z hz)).trans
        (le_antisymm (le_of_not_gt ht) hz.1)
      have h0 := hU₀ m (cl z) hz'
      change cutoffCrossTestKernel I Q ℓ k l m jK jL jM jN (v (cl z)) = 0 at h0
      rw [hcl_eq z hz] at h0
      simp [h0]
  refine ⟨F', fun m => (hFc m).comp hcl, hFrep, ?_, hNorm, ?_⟩
  · intro m m' hm hm'
    funext z
    apply Subtype.ext
    apply Lp.ext
    have hEq : U m (cl z) =ᵐ[volume] U m' (cl z) := ae_of_all _
      (cutoffCrossTestKernel_eq_of_plateau I hχ hI.2.2.2.1 Q ℓ k l hm hm' (v (cl z)))
    exact (hF m (cl z)).trans (hEq.trans (hF m' (cl z)).symm)
  · intro m x a b ha hab hb
    let : CompleteSpace (cylindricalIntervalClosure Y) :=
      (cylindricalIntervalSteps Y).isClosed_topologicalClosure.completeSpace_coe
    have hcont : Continuous (fun t => F' m (t, x)) :=
      (hFc m).comp (hcl.comp (continuous_id.prodMk continuous_const))
    have hInt : IntegrableOn (fun t => F' m (t, x)) (Ioc a b) volume :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hR : 0 ≤ R := by dsimp [R, K, N]; positivity
    apply norm_setIntegral_Ioc_sq_le_of_inner_eq_zero hab hR hA hInt
      (fun t ht => hNorm m (t, x) ⟨ha.trans ht.1.le, ht.2.trans hb⟩)
    intro s hs t ht hgap
    have hSupp (r : ℝ) (hr : r ∈ Ioc a b) : ∀ᵐ u ∂μ,
        r - u.1 ∉ Icc 0 R → (F' m (r, x) : Lp Y 2 μ) u = 0 := by
      have hr' : r ∈ Ioc 0 I.T := ⟨ha.trans_lt hr.1, hr.2.trans hb⟩
      filter_upwards [hFrep m (r, x) ⟨hr'.1.le, hr'.2⟩] with u hu hn
      exact hu.trans ((hBounds I hT₀ hI ℓ k l m jK jL jM jN (r, x) hr').2.1 u hn)
    exact inner_eq_zero_of_ae_lag_support (hSupp s hs) (hSupp t ht) hgap

end ClosedTerminalRows

section PrimitiveMoments

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {w : Ω → ℝ → TestDual E}

/-- Internal. The norm bound on a primitive of a closed row gives the Gaussian moment of
the same primitive under the original cylindrical Wiener integral. -/
theorem eLpNorm_cylindricalIntegration_crossPrimitive_le
    (hW : IsCylindricalWiener 𝓕 P w) (F : ℝ → cylindricalIntervalClosure E)
    {a b B : ℝ} (hB : ‖∫ t in Ioc a b, F t‖ ^ 2 ≤ B)
    {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm (hW.cylindricalIntegration (∫ t in Ioc a b, F t) : Ω → ℝ)
      (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Real.sqrt (p + 2) * Real.sqrt B) := by
  let G := ∫ t in Ioc a b, F t
  have h := hW.eLpNorm_sub_cylindricalIntegration_le_sqrt_add_two G 0 hp
  rw [sub_zero] at h
  have he : (fun ω => hW.cylindricalIntegration G ω - hW.cylindricalIntegration 0 ω) =ᵐ[P]
      hW.cylindricalIntegration G := by
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω hzero
    have hz : hW.cylindricalIntegration 0 ω = 0 := by rw [map_zero]; exact hzero
    rw [hz, sub_zero]
  have hg : ‖G‖ ≤ Real.sqrt B := by
    rw [← Real.sqrt_sq (norm_nonneg G)]
    exact Real.sqrt_le_sqrt hB
  exact ((eLpNorm_congr_ae he).symm.trans_le h).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _)))

/-- Internal. Continuous scalar Wiener rows have a jointly measurable version whose
samplewise interval integrals realize the integrated rows with their Gaussian moments. -/
theorem exists_crossPrimitive_version (hW : IsCylindricalWiener 𝓕 P w)
    {F : ℝ → cylindricalIntervalClosure E} (hF : Continuous F) :
    ∃ X : ℝ × Ω → ℝ, Measurable X ∧
      (∀ t, (fun ω => X (t, ω)) =ᵐ[P] hW.cylindricalIntegration (F t)) ∧
      ∀ {a b : ℝ}, a ≤ b →
        Integrable X ((volume.restrict (Ioc a b)).prod P) ∧
        (fun ω => ∫ t in a..b, X (t, ω)) =ᵐ[P]
          hW.cylindricalIntegration (∫ t in Ioc a b, F t) ∧
        ∀ {p B : ℝ}, 2 ≤ p → ‖∫ t in Ioc a b, F t‖ ^ 2 ≤ B →
          eLpNorm (fun ω => ∫ t in a..b, X (t, ω)) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (Real.sqrt (p + 2) * Real.sqrt B) := by
  let : CompleteSpace (cylindricalIntervalClosure E) :=
    (cylindricalIntervalSteps E).isClosed_topologicalClosure.completeSpace_coe
  let : MeasurableSpace (cylindricalIntervalClosure E) := borel _
  let : BorelSpace (cylindricalIntervalClosure E) := ⟨rfl⟩
  obtain ⟨X, hm, hEq⟩ :=
    hW.exists_measurable_cylindricalIntegration_family F hF.measurable (isSeparable_range hF)
  refine ⟨X, hm, hEq, fun {a b} hab => ?_⟩
  let η : Measure ℝ := volume.restrict (Ioc a b)
  have hi : Integrable F η := hF.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let W := hW.cylindricalIntegration.toContinuousLinearMap
  have hWi : Integrable (fun t => W (F t)) η := W.integrable_comp hi
  obtain ⟨hX, h⟩ := integrable_and_ae_integral_eq_integral_Lp_two_of_joint hWi hm (ae_of_all _ hEq)
  rw [W.integral_comp_comm hi] at h
  have hInt : (fun ω => ∫ t in a..b, X (t, ω)) =ᵐ[P]
      hW.cylindricalIntegration (∫ t in Ioc a b, F t) := by
    filter_upwards [h] with ω hω
    rw [intervalIntegral.integral_of_le hab]
    exact hω
  exact ⟨hX, hInt, fun {_ _} hp hB => by
    rw [eLpNorm_congr_ae hInt]
    exact eLpNorm_cylindricalIntegration_crossPrimitive_le hW F hB hp⟩

end PrimitiveMoments

/-- Internal. Geometric decay at the maximum of the four dyadic band indices has a
finite sum over all tuples. -/
theorem tsum_pow_four_max_le {q : ℝ≥0∞} (hq : q < 1) :
    let J := (ℕ × ℕ) × (ℕ × ℕ)
    (∑' v : J, (q ^ 4) ^ max (max v.1.1 v.1.2) (max v.2.1 v.2.2)) ≤ ((1 - q)⁻¹) ^ 4 ∧
      ((1 - q)⁻¹) ^ 4 ≠ ⊤ := by
  intro J
  let f (v : ℕ × ℕ) := (q ^ 2) ^ max v.1 v.2
  have hsum : (∑' v, f v) ≤ ((1 - q)⁻¹) ^ 2 := (tsum_pow_sq_max_le hq).1
  have hne : ((1 - q)⁻¹) ^ 4 ≠ ⊤ := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact ENNReal.pow_ne_top (tsum_pow_sq_max_le hq).2
  refine ⟨?_, hne⟩
  calc
    _ ≤ ∑' v : J, f v.1 * f v.2 := tsum_le_tsum fun v => by
      dsimp only [f]
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      exact pow_le_pow_of_le_one zero_le hq.le (by omega)
    _ = (∑' v, f v) ^ 2 := by
      rw [tsum_prod' (f := fun v : (ℕ × ℕ) × (ℕ × ℕ) => f v.1 * f v.2)]
      simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, pow_two]
    _ ≤ _ := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
      exact pow_le_pow_left' hsum _

/-- Internal. A geometric majorant at the largest of the four bands transfers
the three Wiener plateaux to a joint two-cutoff limit of tuple differences. -/
theorem tendsto_tsum_crossTupleDifferences_of_geometricPlateau
    {q : ℝ≥0∞} (hq : q < 1) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (D : ℕ × ℕ → ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ≥0∞)
    (hD : ∀ mm v, D mm v ≤ C * (q ^ 4) ^ max (max v.1.1 v.1.2) (max v.2.1 v.2.2))
    (hPlateau : ∀ mm v, max v.1.2 (max v.2.1 v.2.2) + 3 ≤ min mm.1 mm.2 → D mm v = 0) :
    Tendsto (fun mm : ℕ × ℕ => ∑' v, D mm v) atTop (𝓝 0) := by
  let a (v : (ℕ × ℕ) × (ℕ × ℕ)) :=
    C * (q ^ 4) ^ max (max v.1.1 v.1.2) (max v.2.1 v.2.2)
  have hsum : (∑' v, a v) ≠ ⊤ := by
    simp only [a, ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top hC
      (ne_top_of_le_ne_top (tsum_pow_four_max_le hq).2 (tsum_pow_four_max_le hq).1)
  apply tendsto_tsum_cutoffDifferences_of_plateau D a hsum hD
  intro v
  let j := max v.1.2 (max v.2.1 v.2.2) + 3
  exact ⟨j, fun mm hmm => hPlateau mm v (le_min hmm.1 hmm.2)⟩

end YangMillsGlobal.Proofs.CutoffEnhancement
