/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedIteration
public import YangMillsGlobal.Global.OrdinaryRestartMeasurability

import YangMillsGlobal.Global.OrdinaryLifetimeAtTwo
import YangMillsGlobal.Global.OrdinaryRestartResponse
import YangMillsGlobal.Global.OrdinaryRoughJump
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Stochastic.CutoffEnhancementRealizations
import YangMillsGlobal.Stochastic.CutoffLinearLimit
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.CylindricalLollipopCurvatureUniform
import YangMillsGlobal.Stochastic.CylindricalKernelCutoffScale
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Measurable linear windows of the modified iteration -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

universe uLaw

local notation "Path(" E ")" => TestedWienerPath E
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

section Component

variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (#98; L14209–14218). Extend the limits of the basis evaluations linearly. -/
@[expose] noncomputable def windowTestedLimit
    (F : ℕ → ℝ≥0 → X × Path(E) → TestDual E) (t : ℝ≥0) (i : X × Path(E)) : TestDual E :=
  let basis := Module.Basis.ofVectorSpace ℝ testFunctions
  basis.constr ℝ fun j => restartLimitKernel (fun m p => F m p.1.1 (p.1.2, p.2) (basis j))
    ((t, i.1), i.2)

/-- Internal (#98; L14209–14218). Tested limits of measurable observations are measurable. -/
private theorem measurable_windowTestedLimit {F : ℕ → ℝ≥0 → X × Path(E) → TestDual E}
    (hF : ∀ m φ, Measurable[_, borel E] (fun p : ℝ≥0 × (X × Path(E)) => F m p.1 p.2 φ))
    (φ : testFunctions) :
    Measurable[_, borel E] (fun p : ℝ≥0 × (X × Path(E)) => windowTestedLimit F p.1 p.2 φ) := by
  borelize E
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  simp only [windowTestedLimit, Module.Basis.constr_apply, Finsupp.sum]
  apply Finset.measurable_fun_sum
  intro j _
  let pack (p : ℝ≥0 × (X × Path(E))) := ((p.1, p.2.1), p.2.2)
  let unpack (p : (ℝ≥0 × X) × Path(E)) := (p.1.1, (p.1.2, p.2))
  have hp : Measurable pack := (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  have hu : Measurable unpack :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  exact ((measurable_restartLimitKernel fun m => (hF m _).comp hu).comp hp).const_smul _

/-- Internal (#98; L14209–14218). The tested limit agrees with an actual negative Hölder limit. -/
private theorem windowTestedLimit_eq {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    {F : ℕ → ℝ≥0 → X × Path(E) → TestDual E} {t : ℝ≥0} {p : X × Path(E)} {a : TestDual E}
    (hN : Tendsto (fun m => negHolderNorm (-κ) (F m t p - a)) atTop (𝓝 0)) :
    windowTestedLimit F t p = a := by
  borelize E
  unfold windowTestedLimit
  apply Module.Basis.constr_eq
  intro j
  apply restartLimitKernel_eq_of_tendsto
  let φ := Module.Basis.ofVectorSpace ℝ testFunctions j
  change Tendsto (fun m => F m t p φ) atTop (𝓝 (a φ))
  have hReal : Tendsto (fun m => (negHolderNorm (-κ) (F m t p - a)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hN
  have he : Tendsto (fun m => (F m t p - a) φ) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun m => negNormOrderConst *
      (negHolderNorm (-κ) (F m t p - a)).toReal * cNorm 6 φ)
    · filter_upwards [hN.eventually (Iio_mem_nhds ENNReal.zero_lt_top)] with m hm
      exact norm_apply_le_negHolderNorm_mul_cNorm hκ hκ₂ hm.ne φ
    · simpa only [mul_zero, zero_mul] using
      (hReal.const_mul negNormOrderConst).mul_const (cNorm 6 φ)
  simpa only [LinearMap.sub_apply, sub_add_cancel, zero_add] using
    he.add (tendsto_const_nhds (x := a φ))

omit [MeasurableSpace X] [FiniteDimensional ℝ E] in
/-- Internal (#98; L14209–14218). The linear limit preserves agreement of its approximations. -/
private theorem windowTestedLimit_congr {F : ℕ → ℝ≥0 → X × Path(E) → TestDual E}
    {t : ℝ≥0} {p p' : X × Path(E)} (h : ∀ m, F m t p = F m t p') :
    windowTestedLimit F t p = windowTestedLimit F t p' := by
  classical
  unfold windowTestedLimit
  apply congrArg ((Module.Basis.ofVectorSpace ℝ testFunctions).constr ℝ)
  funext j
  have he : (fun m => F m t p (Module.Basis.ofVectorSpace ℝ testFunctions j)) =
      fun m => F m t p' (Module.Basis.ofVectorSpace ℝ testFunctions j) :=
    funext fun m =>
      congrArg (fun a : TestDual E => a (Module.Basis.ofVectorSpace ℝ testFunctions j)) (h m)
  let φ := Module.Basis.ofVectorSpace ℝ testFunctions j
  change (if ∃ v, Tendsto (fun m => F m t p φ) atTop (𝓝 v)
      then limUnder atTop (fun m => F m t p φ) else 0) =
    (if ∃ v, Tendsto (fun m => F m t p' φ) atTop (𝓝 v)
      then limUnder atTop (fun m => F m t p' φ) else 0)
  rw [show (fun m => F m t p φ) = (fun m => F m t p' φ) from he]

/-- Internal (#98; L14209–14218). Observe an entire cutoff window on one measurable event.
The cutoff tests themselves use only the observed prefix. -/
private theorem windowComponent {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (cap : X → ℝ≥0) (K : X → Kernel E) (hm : Measurable cap)
    (hT : ∀ b, (cap b : ℝ) ∈ Ioc 0 (1 / 128))
    (hKm : Measurable[_, borel (E →L[ℝ] E)] (fun z : X × ℝ × Torus2 × ℝ × Torus2 =>
      K z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2))
    {L : X → ℝ → (Torus2 → E) → Torus2 → E}
    (hK : ∀ b, IsFundamentalSolOn (L b) (cap b) (K b))
    (hComp : ∀ b {s r t : ℝ}, 0 < s → s < r → r < t → t ≤ cap b → ∀ y x,
      K b s y t x = ∫ z, (K b r z t x).comp (K b s y r z))
    (hBound : ∀ b, ∀ t₀ ∈ Ioc (0 : ℝ) (cap b : ℝ), ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc t₀ (cap b : ℝ) → δ ≤ t - s →
        ∀ x y : Torus2, ‖K b s y t x‖ ≤ M) :
    ∃ (F : ℕ → ℝ≥0 → X × Path(E) → TestDual E) (G C : Set (X × Path(E))),
      MeasurableSet G ∧ MeasurableSet C ∧
      (∀ m φ, Measurable[_, borel E] (fun p : ℝ≥0 × (X × Path(E)) => F m p.1 p.2 φ)) ∧
      (∀ m b x x' (t : ℝ≥0), (∀ j : ℝ≥0 × testFunctions × E, j.1 ≤ t → x j = x' j) →
        F m t (b, x) = F m t (b, x')) ∧
      (∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual E),
        IsCylindricalWiener 𝓕 P W → ∀ b, ∀ᵐ x ∂P, (b, testedWienerPath W x) ∈ G) ∧
      ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
        {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}, IsCylindricalWiener 𝓕 P W →
        ∀ b x, let i := (b, testedWienerPath W x)
        let A (m : ℕ) (t : ℝ) := F m t.toNNReal i
        let U (t : ℝ) := windowTestedLimit F t.toNNReal i
        i ∈ G →
        (∀ m, A m 0 = 0 ∧ IsContNegHolderOn (-κ) (Icc 0 (cap b : ℝ)) (A m) ∧
          ∀ t ∈ Ioc 0 (cap b : ℝ), IsRepresentedBy (A m t) (fun y =>
            ∑ j ∈ cappedScales (cap b) (m + 1), cutoffLinearBlock (K b) χ ρ (W x) m j t y)) ∧
        (i ∈ C ↔ IsContNegHolderOn (-κ) (Icc 0 (cap b : ℝ)) U ∧ U 0 = 0 ∧
          TendstoNegHolderUniformlyOn (-κ) (Icc 0 (cap b : ℝ)) A U atTop) := by
  classical
  borelize E
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let a (m j : ℕ) (u : ℝ) := rhoEps ρ ((2 : ℝ) ^ m)⁻¹ u * dyadicCutoffN χ ((2 : ℝ) ^ j) u
  let Δ (m : ℕ) := (((2 : ℝ) ^ m)⁻¹) ^ 2
  have hΔ (m : ℕ) : 0 < Δ m := by dsimp [Δ]; positivity
  have ha (m j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a m j) :=
    (hρ.1.comp (contDiff_const.mul contDiff_id)).mul (hχ.1.comp (contDiff_const.mul contDiff_id))
  have ha₀ (m j : ℕ) : ∀ u ∈ Icc 0 (Δ m), a m j u = 0 := by
    intro u hu
    dsimp only [a]
    rw [rhoEps_eq_zero_of_mem_Icc_lag hρ (by positivity) hu, zero_mul]
  choose G hG hFull hRep using fun m j : ℕ =>
    exists_joint_ordinaryBand_internal.{uLaw} cap K hm
      (fun b => ⟨(hT b).1, (hT b).2.trans (by norm_num)⟩) hKm hK hComp hBound hρ
      (ha m j) (hΔ m) (ha₀ m j)
  let U (m : ℕ) (t : ℝ≥0) (i : X × Path(E)) (y : Torus2) : E :=
    ∑ j ∈ Finset.range (m + 2), restartWeightedResponse K cap ρ (a m j) ((i.1, t, y), i.2)
  let F (m : ℕ) (t : ℝ≥0) (i : X × Path(E)) :=
    if t = 0 then 0 else restartResponseTestDual (U m t i)
  have hMeas (m : ℕ) (φ : testFunctions) :
      Measurable (fun p : ℝ≥0 × (X × Path(E)) => F m p.1 p.2 φ) := by
    have hU : Measurable (fun p : (ℝ≥0 × (X × Path(E))) × Torus2 => U m p.1.1 p.1.2 p.2) := by
      exact Finset.measurable_sum _ fun j _ =>
        (measurable_restartWeightedResponse hm hKm hK hρ (ha m j) (hΔ m) (ha₀ m j)).comp
          ((measurable_fst.snd.fst.prodMk (measurable_fst.fst.prodMk measurable_snd)).prodMk
            measurable_fst.snd.snd)
    have hg := measurable_restartResponseTestDual
      (F := fun p : ℝ≥0 × (X × Path(E)) => U m p.1 p.2) hU φ
    have h₀ : MeasurableSet {p : ℝ≥0 × (X × Path(E)) | p.1 = 0} :=
      measurableSet_eq_fun measurable_fst measurable_const
    have hF : Measurable (fun p : ℝ≥0 × (X × Path(E)) =>
        if p.1 = 0 then (0 : E) else restartResponseTestDual (U m p.1 p.2) φ) :=
      Measurable.ite h₀ measurable_const hg
    convert hF using 1
    funext p
    dsimp [F]
    split_ifs <;> rfl
  obtain ⟨C, hC, hCe⟩ := CertificateSize.exists_ordinaryLinearCauchyEvent_internal hκ hκ₂
    (cap ∘ Prod.fst) (hm.comp measurable_fst) (fun i => (hT i.1).1) F
    (fun m t φ => (hMeas m φ).comp (measurable_const.prodMk measurable_id))
  refine ⟨F, ⋂ m, ⋂ j, G m j, C, MeasurableSet.iInter fun m => MeasurableSet.iInter (hG m),
    hC, hMeas, ?_, ?_, ?_⟩
  · intro m b x x' t h
    have he : U m t (b, x) = U m t (b, x') := funext fun y => Finset.sum_congr rfl fun j _ => by
      dsimp only
      rw [restartWeightedResponse_congr K cap ρ (a m j) (b, t, y) h]
    simp only [F, he]
  · intro Ω mΩ P hP 𝓕 W hW b
    exact (ae_all_iff.2 fun m => ae_all_iff.2 fun j => hFull m j P 𝓕 W hW b).mono
      fun _ hx => mem_iInter.2 fun m => mem_iInter.2 (hx m)
  · intro Ω mΩ P 𝓕 W hW b x i A Z hi
    let f (m : ℕ) (t : ℝ) (y : Torus2) :=
      ∑ j ∈ cappedScales (cap b) (m + 1), cutoffLinearBlock (K b) χ ρ (W x) m j t y
    have hBand (m j : ℕ) := hRep m j hW b x (mem_iInter.1 (mem_iInter.1 hi m) j)
    have hSmooth (m : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × (Fin 2 → ℝ) => f m p.1 (torusProj p.2)) (Ioc 0 (cap b : ℝ) ×ˢ univ) := by
      refine ContDiffOn.sum fun j _ => ?_
      simpa only [cutoffLinearBlock, dyadicKernel, a, smul_smul] using (hBand m j).1
    have hA₀ (m : ℕ) : A m 0 = 0 := by simp [A, F]
    have hRepresent (m : ℕ) (t : ℝ) (ht : t ∈ Ioc 0 (cap b : ℝ)) :
        IsRepresentedBy (A m t) (f m t) := by
      have htn : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht.1
      have he : U m t.toNNReal i = f m t := by
        funext y
        calc
          _ = ∑ j ∈ Finset.range (m + 2), cutoffLinearBlock (K b) χ ρ (W x) m j t y := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have he := (hBand m j).2 t.toNNReal htn (Real.toNNReal_le_iff_le_coe.mpr ht.2) y
            simpa only [Real.coe_toNNReal t ht.1.le, cutoffLinearBlock, dyadicKernel, a, smul_smul]
              using he
          _ = f m t y := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
            exact Proofs.CutoffEnhancement.cutoffLinearBlock_eq_zero_below_scale (K b) (W x) hχ
              (hT b).1 (hT b).2 m j
                (lt_of_not_ge fun hl => hnot (Finset.mem_filter.mpr ⟨hj, hl⟩)) ht.2 y
      simp only [A, F, htn.ne', ite_false, he]
      exact isRepresentedBy_restartResponseTestDual (integrable_of_continuous_torus
        (continuous_of_continuous_comp_torusProj
          (contDiff_torusLift_slice (hSmooth m) ht).continuous))
    have hAc (m : ℕ) : IsContNegHolderOn (-κ) (Icc 0 (cap b : ℝ)) (A m) := by
      refine CertificateSize.ordinaryContNegHolder_of_representations_internal (neg_lt_zero.mpr hκ)
        (hΔ m) (continuousOn_torus_slab_of_lift (f := Function.uncurry (f m))
          (hSmooth m).continuousOn) ?_
        (hA₀ m) (hRepresent m)
      intro t ht y
      exact Finset.sum_eq_zero fun j _ =>
        Proofs.CutoffEnhancement.cutoffLinearBlock_eq_zero_of_early (K b) (W x) hρ m j ht y
    refine ⟨fun m => ⟨hA₀ m, hAc m, hRepresent m⟩, ?_⟩
    refine ⟨fun hx => ?_, fun hx => (hCe i hAc hA₀).2 ⟨Z, hx⟩⟩
    obtain ⟨U, hU, hU₀, hLim⟩ := (hCe i hAc hA₀).1 hx
    have he : EqOn Z U (Icc 0 (cap b : ℝ)) := by
      intro t ht
      apply windowTestedLimit_eq hκ hκ₂
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
        (fun _ => zero_le) (fun _ => le_iSup₂_of_le t ht le_rfl)
    exact ⟨CertificateSize.ordinaryContNegHolder_congr_internal he.symm hU,
      (he ⟨le_rfl, (hT b).1.le⟩).trans hU₀,
      hLim.congr fun m => iSup_congr fun t => iSup_congr fun ht => by rw [he ht]⟩

end Component

section Joint

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type*} [MeasurableSpace X]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
/-- Internal (#98; L14209–14218). The connection projection of the tested path is coordinatewise. -/
private theorem windowRead_conn {Ω : Type*} (W : Ω → ℝ → TestDual Noise) (x : Ω) :
    restartResponseRead (connectionNoiseEmbedding (V := V)) (testedWienerPath W x) =
      testedWienerPath (fun sample t => noiseConn (W sample t)) x := by
  funext j
  change inner ℝ (W x j.1 j.2.1) (WithLp.toLp 2 (j.2.2, (0 : V))) =
    inner ℝ (W x j.1 j.2.1).fst j.2.2
  simp only [WithLp.prod_inner_apply, inner_zero_right, add_zero, WithLp.fst]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
/-- Internal (#98; L14209–14218). The scalar projection of the tested path is coordinatewise. -/
private theorem windowRead_higgs {Ω : Type*} (W : Ω → ℝ → TestDual Noise) (x : Ω) :
    restartResponseRead (higgsNoiseEmbedding (𝔤 := 𝔤)) (testedWienerPath W x) =
      testedWienerPath (fun sample t => noiseHiggs (W sample t)) x := by
  funext j
  change inner ℝ (W x j.1 j.2.1) (WithLp.toLp 2 ((0 : Conn), j.2.2)) =
    inner ℝ (W x j.1 j.2.1).snd j.2.2
  simp only [WithLp.prod_inner_apply, inner_zero_right, zero_add, WithLp.snd]

/-- Internal (#98; L14209–14218). The two components of the joint cutoff use their own noise. -/
private theorem windowCutoff_projections (T : ℝ) (χ ρ : ℝ → ℝ) (q : Kernel Conn) (p : Kernel V)
    (w : ℝ → TestDual Noise) (m : ℕ) (t : ℝ) (y : Torus2) :
    (cutoffLinearSum T χ ρ q p w m t y).fst = ∑ j ∈ cappedScales T (m + 1),
      cutoffLinearBlock q χ ρ (fun s => noiseConn (w s)) m j t y ∧
    (cutoffLinearSum T χ ρ q p w m t y).snd = ∑ j ∈ cappedScales T (m + 1),
      cutoffLinearBlock p χ ρ (fun s => noiseHiggs (w s)) m j t y := by
  let J := cappedScales T (m + 1)
  let Q (j : ℕ) := cutoffLinearConn q χ ρ w m j t y
  let H (j : ℕ) := cutoffLinearHiggs p χ ρ w m j t y
  let F (j : ℕ) : Noise := yInl (Q j) + yInr (H j)
  change (WithLp.fstₗ 2 ℝ Conn V) (∑ j ∈ J, F j) = ∑ j ∈ J, Q j ∧
    (WithLp.sndₗ 2 ℝ Conn V) (∑ j ∈ J, F j) = ∑ j ∈ J, H j
  simp only [map_sum]
  exact ⟨Finset.sum_congr rfl fun j _ => add_zero (Q j),
    Finset.sum_congr rfl fun j _ => zero_add (H j)⟩

/-- Internal (#98; L14209–14218). A heat envelope bounds any positive-lag window. -/
private theorem window_gapBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : T ≤ 1) {K : Kernel E} {G : ℝ} (hG : 0 ≤ G)
    (hK : ∀ {s t : ℝ}, 0 < s → s < t → t ≤ T → ∀ y x : Torus2,
      ‖K s y t x‖ ≤ G * torusHeatKernel (t - s) (x - y)) :
    ∀ b ∈ Ioc (0 : ℝ) T, ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b T → δ ≤ t - s → ∀ x y : Torus2, ‖K s y t x‖ ≤ M := by
  obtain ⟨C, hC₀, hC⟩ := exists_torusHeatKernel_le_div_of_le_one
  intro b _ δ hδ
  refine ⟨G * (C / δ), fun {s t} hs ht hgap x y => ?_⟩
  have hl : 0 < t - s := hδ.trans_le hgap
  exact (hK hs (sub_pos.mp hl) ht.2 y x).trans (mul_le_mul_of_nonneg_left
    ((hC hl ((sub_le_self _ hs.le).trans (ht.2.trans hT)) _).trans
      (div_le_div_of_nonneg_left (zero_le_one.trans hC₀) hδ hgap)) hG)

/-- Internal (#98; L14209–14218). Observe the closed-slab linear limits on one common
Wiener event. The connection observations are measurable and causal on their own tested path. -/
private theorem windowPair (S : YMHSetting n 𝔤 V) {ϰ : ℝ}
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (cap : X → ℝ≥0) (hm : Measurable cap) (hT : ∀ b, (cap b : ℝ) ∈ Ioc 0 (1 / 128))
    (B : X → ℝ → Torus2 → Conn) (A₀ : X → TestDual Conn) (q : X → Kernel Conn) (p : X → Kernel V)
    (hI : ∀ b, IsInitialClassFlow S (kappaOf ϰ) (cap b) (A₀ b) (B b))
    (hq : ∀ b, IsCovHeatKernelCurv S S.bracket (cap b) (B b) (q b))
    (hp : ∀ b, IsCovHeatKernel (higgsAct S) (cap b) (B b) (p b))
    (hqm : Measurable[_, borel (Conn →L[ℝ] Conn)] (fun z : X × ℝ × Torus2 × ℝ × Torus2 =>
      q z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2))
    (hpm : Measurable[_, borel (V →L[ℝ] V)] (fun z : X × ℝ × Torus2 × ℝ × Torus2 =>
      p z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)) :
    ∃ (U : ℝ≥0 → X × Path(Conn) → TestDual Conn) (Z : ℝ≥0 → X × Path(V) → TestDual V)
      (G : Set (X × Path(Noise))),
      MeasurableSet G ∧ WienerFull.{uLaw, _, _, _} G ∧
      (∀ φ, Measurable[_, borel Conn] (fun i : ℝ≥0 × (X × Path(Conn)) => U i.1 i.2 φ)) ∧
      (∀ φ, Measurable[_, borel V] (fun i : ℝ≥0 × (X × Path(V)) => Z i.1 i.2 φ)) ∧
      (∀ b x x' (t : ℝ≥0), (∀ j : ℝ≥0 × testFunctions × Conn, j.1 ≤ t → x j = x' j) →
        U t (b, x) = U t (b, x')) ∧
      ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
        {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}, IsCylindricalWiener 𝓕 P W →
        ∀ b x, let i := (b, testedWienerPath W x)
        i ∈ G → IsLinearLimit ϰ (cap b) χ ρ (q b) (p b) (W x)
          (fun t => U t.toNNReal (b, restartResponseRead (connectionNoiseEmbedding (V := V)) i.2))
          (fun t => Z t.toNNReal (b, restartResponseRead (higgsNoiseEmbedding (𝔤 := 𝔤)) i.2)) := by
  have hκ₂ : kappaOf ϰ ≤ 2 := hκ₁.le.trans (by norm_num)
  have hT₁ (b : X) : (cap b : ℝ) ≤ 1 := (hT b).2.trans (by norm_num)
  have hFlow (b : X) := (hI b).1.2.1
  have hQ (b : X) : IsFundamentalSolOn (fun t => covLapCurv S S.bracket (B b t)) (cap b) (q b) :=
    hq b
  have hP (b : X) : IsFundamentalSolOn (fun t => covLap (higgsAct S) (B b t)) (cap b) (p b) := hp b
  have hCQ (b : X) {s r t : ℝ} (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ cap b) (y x) :
      q b s y t x = ∫ z, (q b r z t x).comp (q b s y r z) :=
    Proofs.isCovHeatKernelCurv_bracket_comp S (hFlow b) (hq b) hs hsr hrt ht y x
  have hCP (b : X) {s r t : ℝ} (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ cap b) (y x) :
      p b s y t x = ∫ z, (p b r z t x).comp (p b s y r z) := by
    refine Proofs.isCovHeatKernel_comp (higgsAct S) S.inner_rhoStar_left
      (hp b) hs hsr hrt ht ?_ y x
    exact (hFlow b).1.mono (fun _ hz => ⟨⟨(hs.trans hsr).trans_le hz.1.1, hz.1.2⟩, hz.2⟩)
  have hBQ (b : X) : ∀ b₀ ∈ Ioc (0 : ℝ) (cap b : ℝ), ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b₀ (cap b : ℝ) → δ ≤ t - s →
        ∀ x y : Torus2, ‖q b s y t x‖ ≤ M := by
    obtain ⟨G, hG⟩ := (hI b).exists_norm_isCovHeatKernelCurv_le_uniform hκ₁ (hq b)
    exact window_gapBound (hT₁ b) G.coe_nonneg (fun hs hst ht y x => hG _ _ hs hst ht y x)
  have hBP (b : X) := window_gapBound (K := p b) (G := 1) (hT₁ b) zero_le_one
    (fun {s t} hs hst ht y x => by
      simpa only [one_mul] using
        Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew (higgsAct S) S.inner_rhoStar_left
          (hp b) hs hst ht (fun r hr => contDiff_torusLift_slice (f := B b)
            ((hFlow b).1.of_le (by simp)) ⟨hs.trans hr.1, hr.2.le.trans ht⟩) y x)
  obtain ⟨A, GA, CA, hGA, hCA, hAm, hAc, hGAf, hA⟩ :=
    windowComponent.{uLaw} hκ hκ₂ hχ hρ cap q hm hT hqm hQ hCQ hBQ
  obtain ⟨H, GH, CH, hGH, hCH, hHm, _, hGHf, hH⟩ :=
    windowComponent.{uLaw} hκ hκ₂ hχ hρ cap p hm hT hpm hP hCP hBP
  let f (i : X × Path(Noise)) := (i.1, restartResponseRead (connectionNoiseEmbedding (V := V)) i.2)
  let g (i : X × Path(Noise)) := (i.1, restartResponseRead (higgsNoiseEmbedding (𝔤 := 𝔤)) i.2)
  let G : Set (X × Path(Noise)) := f ⁻¹' (GA ∩ CA) ∩ g ⁻¹' (GH ∩ CH)
  have hf : Measurable f :=
    measurable_fst.prodMk ((measurable_restartResponseRead _).comp measurable_snd)
  have hg : Measurable g :=
    measurable_fst.prodMk ((measurable_restartResponseRead _).comp measurable_snd)
  refine ⟨windowTestedLimit A, windowTestedLimit H, G, ((hGA.inter hCA).preimage hf).inter
    ((hGH.inter hCH).preimage hg), ?_, measurable_windowTestedLimit hAm,
    measurable_windowTestedLimit hHm, ?_, ?_⟩
  · intro Ω mΩ P hProb 𝓕 W hW b
    let Wc (x : Ω) (t : ℝ) := noiseConn (W x t)
    let Wh (x : Ω) (t : ℝ) := noiseHiggs (W x t)
    have hLim := Proofs.ae_cutoffLinearSum_closed_negHolderLimit S hW hκ hκ₁
      (hT b).1 (hT b).2 (hI b) (hq b) (hp b) hχ hρ
    filter_upwards [hGAf P 𝓕 Wc hW.noiseConn b, hGHf P 𝓕 Wh hW.noiseHiggs b, hLim]
      with x hxa hxh hx
    obtain ⟨a, h, U, Z, hStarts, hRep, hU, hU₀, hZ, hZ₀, hAL, hHL⟩ := hx
    obtain ⟨hARep, hAe⟩ := hA hW.noiseConn b x hxa
    obtain ⟨hHRep, hHe⟩ := hH hW.noiseHiggs b x hxh
    have ha (m : ℕ) : EqOn (fun t => A m t.toNNReal (b, testedWienerPath Wc x)) (a m)
        (Icc 0 (cap b : ℝ)) := by
      intro t ht
      rcases ht.1.eq_or_lt with ht₀ | ht₀
      · rw [← ht₀]
        exact (hARep m).1.trans (hStarts m).2.1.symm
      · apply ((hARep m).2.2 t ⟨ht₀, ht.2⟩).testDual_eq
        convert (hRep m t ⟨ht₀, ht.2⟩).1 using 1
        exact funext fun y => (windowCutoff_projections _ χ ρ _ _ (W x) m t y).1.symm
    have hh (m : ℕ) : EqOn (fun t => H m t.toNNReal (b, testedWienerPath Wh x)) (h m)
        (Icc 0 (cap b : ℝ)) := by
      intro t ht
      rcases ht.1.eq_or_lt with ht₀ | ht₀
      · rw [← ht₀]
        exact (hHRep m).1.trans (hStarts m).2.2.2.symm
      · apply ((hHRep m).2.2 t ⟨ht₀, ht.2⟩).testDual_eq
        convert (hRep m t ⟨ht₀, ht.2⟩).2 using 1
        exact funext fun y => (windowCutoff_projections _ χ ρ _ _ (W x) m t y).2.symm
    have hLa := CertificateSize.ordinaryUniformNegHolder_limit_congr_internal
      (fun m => (ha m).symm) hAL
    have hLh := CertificateSize.ordinaryUniformNegHolder_limit_congr_internal
      (fun m => (hh m).symm) hHL
    have haU : EqOn (fun t => windowTestedLimit A t.toNNReal (b, testedWienerPath Wc x)) U
        (Icc 0 (cap b : ℝ)) := fun t ht => windowTestedLimit_eq hκ hκ₂
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLa
        (fun _ => zero_le) (fun _ => le_iSup₂_of_le t ht le_rfl))
    have hhZ : EqOn (fun t => windowTestedLimit H t.toNNReal (b, testedWienerPath Wh x)) Z
        (Icc 0 (cap b : ℝ)) := fun t ht => windowTestedLimit_eq hκ hκ₂
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLh
        (fun _ => zero_le) (fun _ => le_iSup₂_of_le t ht le_rfl))
    unfold G f g
    rw [mem_inter_iff, mem_preimage, mem_preimage, windowRead_conn, windowRead_higgs]
    refine ⟨⟨hxa, hAe.2 ⟨CertificateSize.ordinaryContNegHolder_congr_internal haU.symm hU,
      (haU ⟨le_rfl, (hT b).1.le⟩).trans hU₀, hLa.congr fun m =>
        iSup_congr fun t => iSup_congr fun ht => by rw [haU ht]⟩⟩,
      ⟨hxh, hHe.2 ⟨CertificateSize.ordinaryContNegHolder_congr_internal hhZ.symm hZ,
        (hhZ ⟨le_rfl, (hT b).1.le⟩).trans hZ₀, hLh.congr fun m =>
          iSup_congr fun t => iSup_congr fun ht => by rw [hhZ ht]⟩⟩⟩
  · intro b x x' t hagree
    exact windowTestedLimit_congr fun m => hAc m b x x' t hagree
  · intro Ω mΩ P 𝓕 W hW b x i hi
    have ha : f i ∈ GA ∩ CA := hi.1
    have hh : g i ∈ GH ∩ CH := hi.2
    change (b, restartResponseRead _ (testedWienerPath W x)) ∈ GA ∩ CA at ha
    change (b, restartResponseRead _ (testedWienerPath W x)) ∈ GH ∩ CH at hh
    rw [windowRead_conn] at ha
    rw [windowRead_higgs] at hh
    obtain ⟨haRep, haC⟩ := hA hW.noiseConn b x ha.1
    obtain ⟨hhRep, hhC⟩ := hH hW.noiseHiggs b x hh.1
    obtain ⟨hu, hu₀, hAu⟩ := haC.1 ha.2
    obtain ⟨hz, hz₀, hHz⟩ := hhC.1 hh.2
    simp only [i, windowRead_conn, windowRead_higgs]
    refine ⟨hu, hu₀, hz, hz₀, _, _, fun m => ⟨(haRep m).1, (hhRep m).1,
      (haRep m).2.1, (hhRep m).2.1, ?_⟩, hAu, hHz⟩
    intro t ht
    exact ⟨(funext fun y => (windowCutoff_projections _ χ ρ _ _ (W x) m t y).1).symm ▸
      (haRep m).2.2 t ht,
      (funext fun y => (windowCutoff_projections _ χ ρ _ _ (W x) m t y).2).symm ▸
        (hhRep m).2.2 t ht⟩

end Joint

section Transfer

variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (#98; L14219–14222). Decode a continuous field from a countable dense set. -/
private theorem windowDecodeContinuous (u : X → Torus2 → E)
    (hm : ∀ y, Measurable[_, borel E] (fun x => u x y)) :
    ∃ U : X → C(Torus2, E), Measurable[_, borel C(Torus2, E)] U ∧
      ∀ x, Continuous (u x) → (U x : Torus2 → E) = u x := by
  borelize E
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense Torus2
  let : Countable s := hs.to_subtype
  let code (f : C(Torus2, E)) : s → E := fun y => f y.val
  have hcode : Measurable[borel C(Torus2, E), _] code := measurable_pi_iff.2 fun y =>
    (continuous_eval_const y.val).borel_measurable
  have hi : Function.Injective code := by
    intro f g he
    apply ContinuousMap.ext
    exact congrFun (Continuous.ext_on hd f.continuous g.continuous
      (fun y hy => congrFun he ⟨y, hy⟩))
  borelize C(Torus2, E)
  have he := hcode.measurableEmbedding hi
  obtain ⟨inv, hInv, hId⟩ := he.exists_measurable_extend (g := id) measurable_id (fun _ => ⟨0⟩)
  refine ⟨fun x => inv (fun y : s => u x y.val),
    hInv.comp (measurable_pi_iff.2 fun y => hm y.val), ?_⟩
  intro x hx
  exact congrArg DFunLike.coe (congrFun hId ⟨u x, hx⟩)

/-- Internal (#98; L14219–14222). Pair a measurable distribution with a smooth moving kernel. -/
private theorem windowMeasurablePair (K : X → Torus2 → E →L[ℝ] E)
    (hK : Measurable[_, borel (E →L[ℝ] E)] (fun p : X × Torus2 => K p.1 p.2))
    (hS : ∀ b, ContDiff ℝ (⊤ : ℕ∞) (K b ∘ torusProj))
    (u : X → TestDual E) (hu : ∀ φ, Measurable[_, borel E] (fun b => u b φ)) :
    ∃ f : X → E, Measurable[_, borel E] f ∧
      ∀ b, IsDistribution (u b) → f b = pairKernel (u b) (K b) := by
  borelize E (E →L[ℝ] E)
  let path (b : X) : Path(E) := fun j => inner ℝ (u b j.2.1) j.2.2
  have hm : Measurable path := measurable_pi_iff.2 fun j => (hu j.2.1).inner measurable_const
  let e := stdOrthonormalBasis ℝ E
  have hentry (i j : Fin (Module.finrank ℝ E)) (b : X) :
      (pairKernelEntry K i j b : Torus2 → ℝ) = fun y => inner ℝ (e j) (K b y (e i)) := by
    have hs : ContDiff ℝ (⊤ : ℕ∞) (fun z => inner ℝ (e j) (K b (torusProj z) (e i))) :=
      contDiff_const.inner ℝ ((hS b).clm_apply contDiff_const)
    have hmem : (fun y => inner ℝ (e j) (K b y (e i))) ∈ testFunctions := hs
    simp only [pairKernelEntry, e, dite_eq_left hmem]
  have hM (i j : Fin (Module.finrank ℝ E)) : Measurable
      (fun p : X × Torus2 => (pairKernelEntry K i j p.1 : Torus2 → ℝ) p.2) := by
    simp only [hentry]
    exact measurable_const.inner
      ((ContinuousLinearMap.apply ℝ E (e i)).continuous.measurable.comp hK)
  refine ⟨fun b => fourierPairKernel K 0 (b, path b), ?_, ?_⟩
  · exact (measurable_fourierPairKernel
      (fun i j k => measurable_testCosCoeff_of_measurable (hM i j) k)
      (fun i j k => measurable_testSinCoeff_of_measurable (hM i j) k) 0).comp
        (measurable_id.prodMk hm)
  · exact fun b hb => fourierPairKernel_eq hb fun _ _ => rfl

end Transfer

section Translate

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

/-- Internal (#98; L14213–14218). Translate the tested noise by a measured offset. -/
@[expose] noncomputable def windowShiftTests (s : X → ℝ≥0) (i : X × Path(Y)) : X × Path(Y) :=
  (i.1, fun j => timeEval j.2.1 j.2.2 (s i.1 + j.1, i.2) - timeEval j.2.1 j.2.2 (s i.1, i.2))

/-- Internal (#98; L14213–14218). The tested shift is jointly measurable. -/
private theorem measurable_windowShiftTests {s : X → ℝ≥0} (hm : Measurable s) :
    Measurable (windowShiftTests (Y := Y) s) :=
  measurable_fst.prodMk (measurable_pi_iff.2 fun j =>
    (measurable_timeEval_comp (hm.add_const j.1) j.2.1 j.2.2).sub
      (measurable_timeEval_comp hm j.2.1 j.2.2))

omit [MeasurableSpace X] in
/-- Internal (#98; L14213–14218). Translation correctly reads a continuous tested path. -/
private theorem windowShiftTests_eq (s : X → ℝ≥0) (b : X)
    {Ω : Type*} (W : Ω → ℝ → TestDual Y) (x : Ω)
    (hW : ∀ φ : testFunctions, Continuous (fun t : ℝ≥0 => W x t φ)) :
    windowShiftTests s (b, testedWienerPath W x) =
      (b, testedWienerPath (fun sample r => W sample ((s b : ℝ) + r) - W sample (s b)) x) := by
  refine Prod.ext rfl (funext fun j => ?_)
  have hc : Continuous (fun r : ℝ≥0 => testedWienerPath W x (r, j.2.1, j.2.2)) :=
    (hW j.2.1).inner continuous_const
  change timeEval j.2.1 j.2.2 (s b + j.1, testedWienerPath W x) -
    timeEval j.2.1 j.2.2 (s b, testedWienerPath W x) = _
  rw [timeEval_eq_of_continuous _ _ _ _ hc, timeEval_eq_of_continuous _ _ _ _ hc]
  simp only [testedWienerPath, NNReal.coe_add, LinearMap.sub_apply, inner_sub_left]

end Translate

section Windows

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type*} [MeasurableSpace X]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- Internal (#98; L14219–14222). A positive shift of the prepared flow is smooth
on its closed slab. -/
private theorem windowShiftedFlow {S : YMHSetting n 𝔤 V} {T h : ℝ} {B : ℝ → Torus2 → Conn}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hh : 0 < h) :
    IsYMFlowOn S (Icc 0 (T - h)) (fun t => B (h + t)) :=
  (hB.comp_const_add h).mono fun r hr =>
    show h + r ∈ Ioc 0 T from ⟨add_pos_of_pos_of_nonneg hh hr.1, by linarith [hr.2]⟩

/-- Internal (#98; L14219–14222). The propagated midpoint has a measurable prefix-only
version, obtained by testing the smooth positive-lag kernel. -/
private theorem windowTransfer (S : YMHSetting n 𝔤 V) {ϰ : ℝ}
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (cap mid : X → ℝ≥0) (hcap : Measurable cap) (hm : Measurable mid)
    (hT : ∀ b, (cap b : ℝ) ∈ Ioc 0 1) (hhT : ∀ b, mid b < cap b)
    (d : X → Prepared S) (hFlow : ∀ b, IsYMFlowOn S (Ioc 0 (cap b : ℝ)) (d b).B)
    (hq : ∀ b, IsCovHeatKernelCurv S S.bracket (cap b) (d b).B (d b).q)
    (hqm : Measurable[_, borel (Conn →L[ℝ] Conn)] (fun z : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d z.1).q z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2))
    (U : ℝ≥0 → X × Path(Conn) → TestDual Conn)
    (hUm : ∀ φ, Measurable[_, borel Conn] (fun i : ℝ≥0 × (X × Path(Conn)) => U i.1 i.2 φ))
    (hUc : ∀ b x x' (t : ℝ≥0), (∀ j : ℝ≥0 × testFunctions × Conn, j.1 ≤ t → x j = x' j) →
      U t (b, x) = U t (b, x')) :
    ∃ K : X × Path(Conn) → C(Torus2, Conn), Measurable[_, borel C(Torus2, Conn)] K ∧
      (∀ b x x', (∀ j : ℝ≥0 × testFunctions × Conn, j.1 ≤ mid b → x j = x' j) →
        K (b, x) = K (b, x')) ∧ (∀ b x, mid b = 0 → K (b, x) = 0) ∧
      ∀ b x, 0 < mid b → U (mid b) (b, x) ∈ negHolderSpace (-kappaOf ϰ) →
        ∃ v, IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) ((cap b : ℝ) - mid b)
          (fun s => (d b).B (mid b + s)) (U (mid b) (b, x)) v ∧
          v ((cap b : ℝ) - mid b) = ⇑(K (b, x)) := by
  classical
  borelize Conn (Conn →L[ℝ] Conn) C(Torus2, Conn)
  let J (p : (X × Path(Conn)) × Torus2) (y : Torus2) : Conn →L[ℝ] Conn :=
    if 0 < mid p.1.1 then (d p.1.1).q (mid p.1.1) y (cap p.1.1) p.2 else 0
  have hJ : Measurable (fun z : ((X × Path(Conn)) × Torus2) × Torus2 => J z.1 z.2) := by
    let b : ((X × Path(Conn)) × Torus2) × Torus2 → X := fun z => z.1.1.1
    have hb : Measurable b := measurable_fst.fst.fst
    exact Measurable.ite (measurableSet_lt measurable_const (hm.comp hb))
      (hqm.comp (hb.prodMk ((measurable_coe_nnreal_real.comp (hm.comp hb)).prodMk
        (measurable_snd.prodMk ((measurable_coe_nnreal_real.comp (hcap.comp hb)).prodMk
          measurable_fst.snd))))) measurable_const
  have hJs (z : (X × Path(Conn)) × Torus2) : ContDiff ℝ (⊤ : ℕ∞) (J z ∘ torusProj) := by
    obtain ⟨ξ, hξ⟩ := torusProj_surjective z.2
    by_cases hh : 0 < mid z.1.1
    · rw [← contDiffOn_univ]
      let arg (y : Fin 2 → ℝ) := ((mid z.1.1 : ℝ), y, (cap z.1.1 : ℝ), ξ)
      have ha : ContDiff ℝ (⊤ : ℕ∞) arg := contDiff_const.prodMk
        (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
      simpa only [J, ite_eq_left hh, Function.comp_def, hξ, arg] using
        (hq z.1.1).1.comp ha.contDiffOn (fun _ _ =>
          ⟨NNReal.coe_pos.mpr hh, NNReal.coe_lt_coe.mpr (hhT z.1.1), le_rfl⟩)
    · simpa only [J, ite_eq_right hh, Function.comp_def] using
        (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Fin 2 → ℝ => (0 : Conn →L[ℝ] Conn)))
  let input (z : (X × Path(Conn)) × Torus2) := U (mid z.1.1) z.1
  obtain ⟨v, hv, hvEq⟩ := windowMeasurablePair J hJ hJs input (fun φ =>
    (hUm φ).comp (((hm.comp measurable_fst.fst).prodMk measurable_fst)))
  obtain ⟨v₀, hv₀, hv₀Eq⟩ := windowDecodeContinuous (fun (p : X × Path(Conn)) y => v (p, y))
    (fun y => hv.comp (measurable_id.prodMk measurable_const))
  let cl (p : X × Path(Conn)) := (p.1, restartResponseClip (mid p.1) p.2)
  let K (p : X × Path(Conn)) : C(Torus2, Conn) := if mid p.1 = 0 then 0 else v₀ (cl p)
  have hCl : Measurable cl := measurable_fst.prodMk (measurable_restartResponseClip.comp
    ((hm.comp measurable_fst).prodMk measurable_snd))
  refine ⟨K, Measurable.ite (measurableSet_eq_fun (hm.comp measurable_fst) measurable_const)
    measurable_const (hv₀.comp hCl), ?_, ?_, ?_⟩
  · intro b x x' he
    have hc := restartResponseClip_congr he
    simp only [K, cl, hc]
  · intro b x hb
    simp only [K, hb, ite_true]
  · intro b x hh hu
    let lag : ℝ := (cap b : ℝ) - mid b
    have hlag : 0 < lag := sub_pos.mpr (NNReal.coe_lt_coe.mpr (hhT b))
    have hlag₁ : lag ≤ 1 := (sub_le_self _ (mid b).coe_nonneg).trans (hT b).2
    have hb := windowShiftedFlow (hFlow b) (NNReal.coe_pos.mpr hh)
    obtain ⟨f, hf⟩ := (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc S
      hκ hκ' hlag hlag₁ hb hu).1
    have hprefix : U (mid b) (cl (b, x)) = U (mid b) (b, x) := by
      apply hUc
      intro j hj
      exact ite_eq_left hj
    have hEq (y : Torus2) : v (cl (b, x), y) = f lag y := by
      have hdist : IsDistribution (input (cl (b, x), y)) := by
        change IsDistribution (U (mid b) (cl (b, x)))
        exact hprefix.symm ▸ hu.1
      have hF := lollipop_propagation_eq_pairKernel hb (hq b) (NNReal.coe_pos.mpr hh)
        (show ↑(mid b) + lag ≤ ↑(cap b) by dsimp [lag]; linarith) hκ (hκ'.le.trans (by norm_num))
        hf ⟨hlag, le_rfl⟩ y
      rw [hvEq _ hdist, hF]
      change pairKernel (U (mid b) (cl (b, x))) (J (cl (b, x), y)) = _
      rw [hprefix]
      congr 1
      funext z
      simp only [J, cl, ite_eq_left hh, lag, add_sub_cancel]
    have hfC : Continuous (f lag) := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hf.1.1 ⟨hlag, le_rfl⟩).continuous
    have hV := hv₀Eq (cl (b, x)) (hfC.congr fun y => (hEq y).symm)
    exact ⟨f, hf, by simp only [K, hh.ne', ite_false, hV]; exact funext fun y => (hEq y).symm⟩

end Windows

section Event

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type*} [MeasurableSpace X]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "XP(" P ")" => P × Path(Noise)

/-- Internal (#98; L14219–14222). The represented tests of a continuous field are measurable. -/
private theorem windowContinuousTest_measurable (φ : testFunctions) :
    Measurable[borel C(Torus2, Conn), borel Conn] (fun g : C(Torus2, Conn) =>
      torusContinuousTestDual g φ) := by
  let : CompleteSpace Conn := FiniteDimensional.complete ℝ Conn
  borelize Conn C(Torus2, Conn)
  have hEval : Measurable (fun z : C(Torus2, Conn) × Torus2 => z.1 z.2) :=
    (measurable_uncurry_of_continuous_of_measurable
      (u := fun y (g : C(Torus2, Conn)) => g y) (fun g => g.continuous)
      (fun y => (continuous_eval_const y).measurable)).comp measurable_swap
  have he (g : C(Torus2, Conn)) : restartResponseTestDual g = torusContinuousTestDual g :=
    IsRepresentedBy.testDual_eq
      (isRepresentedBy_restartResponseTestDual (integrable_of_continuous_torus g.continuous))
      (isRepresentedBy_torusContinuousTestDual g)
  simpa only [he] using measurable_restartResponseTestDual
    (F := fun g : C(Torus2, Conn) => ⇑g) hEval φ

/-- Internal (#98; L14209–14222). Select the whole and shifted window together with a
measurable connection-only transfer. The same event works for each fixed incoming state
and carries the law identifying the sum of the two connection windows. -/
theorem exists_modifiedWindowMaps_internal (S : YMHSetting n 𝔤 V) :
    ∀ χ ∈ dyadicCutoffClass, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∀ ρ ∈ mollifierClass,
    ∀ {X : Type*} [MeasurableSpace X] (cap mid : X → ℝ≥0) (d : X → Prepared S)
      (Bext : X → ℝ → Torus2 → Conn),
      Measurable cap → Measurable mid → MeasurablePreparation S d Bext →
      (∀ b, (cap b : ℝ) ∈ Ioc 0 T₀ ∧ mid b < cap b ∧
        IsInitialClassFlow S (kappaOf ϰ) (cap b) (d b).A₀ (d b).B ∧
        IsCovHeatKernelCurv S S.bracket (cap b) (d b).B (d b).q ∧
        IsCovHeatKernel (higgsAct S) (cap b) (d b).B (d b).p) →
      ∃ (A : XP(X) → ℝ → TestDual Conn) (H : XP(X) → ℝ → TestDual V)
        (U : XP(X) → ℝ → TestDual Conn) (v : XP(X) → C(Torus2, Conn))
        (K : X × Path(Conn) → C(Torus2, Conn)) (G : Set XP(X)),
        MeasurableSet G ∧ WienerFull.{uLaw, _, _, _} G ∧
        Measurable[_, borel C(Torus2, Conn)] v ∧ Measurable[_, borel C(Torus2, Conn)] K ∧
        (∀ i, v i = K (i.1, fun j => i.2 (min j.1 (mid i.1), j.2.1, WithLp.toLp 2 (j.2.2, 0)))) ∧
        ∀ b (w : ℝ → TestDual Noise), RegularNoisePath w →
          let i := (b, testedWienerPath (fun _ : Unit => w) ())
          i ∈ G → ModWindowData S ϰ (cap b) (mid b) χ ρ (d b) w (A i) (H i) (U i) (v i) ∧
            (0 < mid b → A i (cap b) = torusContinuousTestDual (v i)
              + U i ((cap b : ℝ) - mid b)) := by
  classical
  intro χ hχ
  filter_upwards [transferIdentity_internal S χ hχ,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ϰ hIdentity hϰ
  obtain ⟨T₁, hT₁, hIdentity⟩ := hIdentity
  refine ⟨min T₁ (1 / 128), ⟨lt_min hT₁ (by norm_num), min_le_right _ _⟩, ?_⟩
  intro ρ hρ X mX cap mid d Bext hcap hm hd hData
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ' : kappaOf ϰ < 1 / 2 := (pow_le_of_le_one hϰ.1.le
    (hϰ.2.le.trans (by norm_num)) (by decide : (64 : ℕ) ≠ 0)).trans_lt hϰ.2
  have hκ₁ : kappaOf ϰ < 1 := hκ'.trans (by norm_num)
  have hT (b : X) : (cap b : ℝ) ∈ Ioc 0 (1 / 128) :=
    ⟨(hData b).1.1, (hData b).1.2.trans (min_le_right _ _)⟩
  have hhT (b : X) := (hData b).2.1
  have hI (b : X) := (hData b).2.2.1
  have hFlow (b : X) := (hI b).1.2.1
  have hq (b : X) := (hData b).2.2.2.1
  have hp (b : X) := (hData b).2.2.2.2
  have hqm := hd.2.2.2.2.2.1 Prepared.q (Or.inl rfl)
  have hpm := hd.2.2.2.2.2.2
  obtain ⟨A₀, H₀, G₀, hG₀m, hG₀f, hA₀m, _, hA₀c, hG₀⟩ :=
    windowPair.{uLaw} S hκ hκ₁ hχ hρ cap hcap hT (fun b => (d b).B) (fun b => (d b).A₀)
      (fun b => (d b).q) (fun b => (d b).p) hI hq hp hqm hpm
  let lag (b : X) := cap b - mid b
  have hlag (b : X) : (lag b : ℝ) = (cap b : ℝ) - mid b := NNReal.coe_sub (hhT b).le
  have hLag (b : X) : (lag b : ℝ) ∈ Ioc 0 (1 / 128) := by
    rw [hlag]
    exact ⟨sub_pos.mpr (NNReal.coe_lt_coe.mpr (hhT b)),
      (sub_le_self _ (mid b).coe_nonneg).trans (hT b).2⟩
  have hLagM : Measurable lag := hcap.sub hm
  let B (b : X) (t : ℝ) := (d b).B (mid b + t)
  have hInit (b : X) : ∃ a, IsInitialClassFlow S (kappaOf ϰ) (lag b) a (B b) := by
    by_cases he : mid b = 0
    · exact ⟨(d b).A₀, by simpa only [B, lag, he, tsub_zero, NNReal.coe_zero, zero_add] using hI b⟩
    · have hClosed : IsYMFlowOn S (Icc 0 (lag b : ℝ)) (B b) := by
        rw [hlag]
        exact windowShiftedFlow (hFlow b) (NNReal.coe_pos.mpr (bot_lt_iff_ne_bot.mpr he))
      obtain ⟨a, _, ha⟩ := hClosed.exists_isInitialClassFlow_of_Icc hκ (hLag b).1
        ((hLag b).2.trans (by norm_num))
      exact ⟨a, ha⟩
  choose A₁ hA₁ using hInit
  have hQ (b : X) : IsCovHeatKernelCurv S S.bracket (lag b) (B b) (modWindowQ (d b) (mid b)) := by
    rw [hlag]
    exact IsCovHeatKernelCurv.comp_const_add S S.bracket (mid b).coe_nonneg (hq b)
  have hP (b : X) : IsCovHeatKernel (higgsAct S) (lag b) (B b) (modWindowP (d b) (mid b)) := by
    rw [hlag]
    exact IsFundamentalSolOn.comp_const_add (mid b).coe_nonneg (hp b)
  let time (z : X × ℝ × Torus2 × ℝ × Torus2) := (mid z.1 : ℝ)
  have ht : Measurable time := measurable_coe_nnreal_real.comp (hm.comp measurable_fst)
  let trans (z : X × ℝ × Torus2 × ℝ × Torus2) : X × ℝ × Torus2 × ℝ × Torus2 :=
    (z.1, time z + z.2.1, z.2.2.1, time z + z.2.2.2.1, z.2.2.2.2)
  have hTrans : Measurable trans := measurable_fst.prodMk ((ht.add measurable_snd.fst).prodMk
    (measurable_snd.snd.fst.prodMk
      ((ht.add measurable_snd.snd.snd.fst).prodMk measurable_snd.snd.snd.snd)))
  obtain ⟨A₂, H₂, G₂, hG₂m, hG₂f, hA₂m, _, _, hG₂⟩ := windowPair.{uLaw} S hκ hκ₁ hχ hρ
    lag hLagM hLag B A₁ (fun b => modWindowQ (d b) (mid b)) (fun b => modWindowP (d b) (mid b))
    hA₁ hQ hP (hqm.comp hTrans) (hpm.comp hTrans)
  obtain ⟨K, hKm, hKc, hK₀, hK⟩ := windowTransfer S hκ hκ' cap mid hcap hm
    (fun b => ⟨(hT b).1, (hT b).2.trans (by norm_num)⟩) hhT d hFlow hq hqm A₀ hA₀m hA₀c
  let c (i : XP(X)) := (i.1, restartResponseRead (connectionNoiseEmbedding (V := V)) i.2)
  let h (i : XP(X)) := (i.1, restartResponseRead (higgsNoiseEmbedding (𝔤 := 𝔤)) i.2)
  have hc : Measurable c :=
    measurable_fst.prodMk ((measurable_restartResponseRead _).comp measurable_snd)
  let s := windowShiftTests (Y := Noise) mid
  have hs : Measurable s := measurable_windowShiftTests hm
  let A (i : XP(X)) (t : ℝ) := A₀ t.toNNReal (c i)
  let H (i : XP(X)) (t : ℝ) := H₀ t.toNNReal (h i)
  let U (i : XP(X)) (t : ℝ) := A₂ t.toNNReal (c (s i))
  let v := K ∘ c
  have hv : Measurable[_, borel C(Torus2, Conn)] v := hKm.comp hc
  have hClip (i : XP(X)) : v i = K (i.1, fun j =>
      i.2 (min j.1 (mid i.1), j.2.1, WithLp.toLp 2 (j.2.2, 0))) := by
    apply hKc
    intro j hj
    rw [min_eq_left hj]
    rfl
  let good := G₀ ∩ s ⁻¹' G₂
  have hGood : ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}, IsCylindricalWiener 𝓕 P W →
      ∀ b x, let i := (b, testedWienerPath W x)
      i ∈ good → ModWindowData S ϰ (cap b) (mid b) χ ρ (d b) (W x) (A i) (H i) (U i) (v i) := by
    intro Ω mΩ P 𝓕 W hW b x i hx
    have hLin := hG₀ hW b x hx.1
    refine ⟨hLin, fun he => hK₀ b _ (NNReal.coe_eq_zero.mp he), fun hh => ?_⟩
    obtain ⟨F, _, hShift⟩ := roughJump_wiener_shift_internal hW (mid b)
    have hEq : s i =
        (b, testedWienerPath (fun sample r => modWindowNoise (W sample) (mid b) r) x) :=
      windowShiftTests_eq mid b W x (hW.continuous x)
    have hz := hG₂ hShift b x (hEq ▸ hx.2)
    refine ⟨⟨fun t => H₂ t.toNNReal (h (s i)), ?_⟩, ?_⟩
    · rw [hlag] at hz
      simp only [U, hEq, c, h]
      unfold modWindowNoise
      exact hz
    · have hr := hLin.1.1 (mid b : ℝ) ⟨(mid b).coe_nonneg, NNReal.coe_le_coe.mpr (hhT b).le⟩
      have hr' : A₀ (mid b) (c i) ∈ negHolderSpace (-kappaOf ϰ) := by
        simpa only [Real.toNNReal_coe] using hr
      simpa only [A, v, Function.comp_def, Real.toNNReal_coe] using
        hK b (c i).2 (NNReal.coe_pos.mp hh) hr'
  have hGoodFull : WienerFull.{uLaw, _, _, _} good := by
    intro Ω mΩ P hProb 𝓕 W hW b
    obtain ⟨F, _, hShift⟩ := roughJump_wiener_shift_internal hW (mid b)
    filter_upwards [hG₀f P 𝓕 W hW b, hG₂f P F _ hShift b] with x hx hxx
    refine ⟨hx, ?_⟩
    change s (b, testedWienerPath W x) ∈ G₂
    rw [show s (b, testedWienerPath W x) = _ from windowShiftTests_eq mid b W x (hW.continuous x)]
    exact hxx
  let check (i : XP(X)) := torusContinuousTestDual (v i) + U i ((cap i.1 : ℝ) - mid i.1)
  let Tst (φ : testFunctions) : Set XP(X) := {i | A i (cap i.1) φ = check i φ}
  have hTst (φ : testFunctions) : MeasurableSet (Tst φ) := by
    borelize Conn
    have hmA : Measurable (fun i : XP(X) => A i (cap i.1) φ) := by
      simpa only [A, Real.toNNReal_coe, Function.comp_def] using
        (hA₀m φ).comp ((hcap.comp measurable_fst).prodMk hc)
    have hmU : Measurable (fun i : XP(X) => U i ((cap i.1 : ℝ) - mid i.1) φ) := by
      simp only [← hlag, U, Real.toNNReal_coe]
      exact (hA₂m φ).comp ((hLagM.comp measurable_fst).prodMk (hc.comp hs))
    exact measurableSet_eq_fun hmA ((windowContinuousTest_measurable φ).comp hv |>.add hmU)
  let eqEvent : Set XP(X) := {i | mid i.1 = 0} ∪ ⋂ j : Fin 2 → ℤ, Tst (trigCos j) ∩ Tst (trigSin j)
  have heqM : MeasurableSet eqEvent :=
    (measurableSet_eq_fun (hm.comp measurable_fst) measurable_const).union
    (MeasurableSet.iInter fun j => (hTst (trigCos j)).inter (hTst (trigSin j)))
  obtain ⟨R, hRm, hRf, hR⟩ := exists_ordinaryRegularityEvent_internal.{_, uLaw, uLaw} (Y := Noise)
  by_cases hLaw : ∃ (Ω : Type uLaw) (mΩ : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := mΩ
    ∃ (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise), IsCylindricalWiener 𝓕 P W
  · obtain ⟨Ω₀, mΩ₀, P₀, hProb₀, 𝓕₀, W₀, hW₀⟩ := hLaw
    let G := (good ∩ eqEvent) ∩ Prod.snd ⁻¹' R
    refine ⟨A, H, U, v, K, G, (hG₀m.inter (hG₂m.preimage hs) |>.inter heqM).inter
      (hRm.preimage measurable_snd), ?_, hv, hKm, hClip, ?_⟩
    · intro Ω mΩ P hProb 𝓕 W hW b
      have hg := hGoodFull P 𝓕 W hW b
      by_cases hb : mid b = 0
      · exact hg.mono fun x hx => ⟨⟨hx, Or.inl hb⟩, hRf hW x⟩
      have hb' : 0 < (mid b : ℝ) := NNReal.coe_pos.mpr (bot_lt_iff_ne_bot.mpr hb)
      have hEq := hIdentity ρ hρ P 𝓕 W hW (T := cap b) (h := mid b) (d := d b)
        ((hData b).1.2.trans (min_le_left _ _)) hb' (NNReal.coe_lt_coe.mpr (hhT b))
        (hI b) (hq b) (fun x => A (b, testedWienerPath W x)) (fun x => H (b, testedWienerPath W x))
        (fun x => U (b, testedWienerPath W x)) (fun x => v (b, testedWienerPath W x))
        (hg.mono fun x hx => hGood hW b x hx)
      filter_upwards [hg, hEq] with x hx he
      exact ⟨⟨hx, Or.inr (mem_iInter.2 fun j =>
        ⟨congrArg (fun q : TestDual Conn => q (trigCos j)) he,
        congrArg (fun q : TestDual Conn => q (trigSin j)) he⟩)⟩, hRf hW x⟩
    · intro b w hw i hi
      let w' (_ : ULift.{uLaw} Unit) := w
      obtain ⟨hzero, hBound⟩ := hR w' (ULift.up ()) hw.1 hw.2 hi.2
      let : MeasurableSpace Ω₀ := mΩ₀
      let : IsProbabilityMeasure P₀ := hProb₀
      obtain ⟨F, W, hW, hEq⟩ := exists_ordinaryWienerWithPath_internal hW₀ w hBound hzero hw.2
      have hiEq : (b, testedWienerPath W (Sum.inr ())) = i := by
        refine Prod.ext rfl ?_
        funext j
        simp only [testedWienerPath, hEq, i]
      have hWin := hGood hW b (Sum.inr ()) (hiEq.symm ▸ hi.1.1)
      rw [hiEq, hEq] at hWin
      refine ⟨hWin, fun hPos => ?_⟩
      have hMem := (hWin.1.1.1 (cap b : ℝ) ⟨(cap b).coe_nonneg, le_rfl⟩).1
      obtain ⟨g, hg⟩ := (hWin.2.2 (NNReal.coe_pos.mpr hPos)).1
      have hAfter := (hg.1.1 _ ⟨(sub_pos.mpr (NNReal.coe_lt_coe.mpr (hhT b))).le, le_rfl⟩).1
      have hDist : IsDistribution (A i (cap b) - check i) :=
        hMem.sub ((isDistribution_torusContinuousTestDual (v i)).add hAfter)
      have hTests := hi.1.2.resolve_left hPos.ne'
      apply sub_eq_zero.mp
      exact IsDistribution.eq_zero_of_forall_trig_apply_zero hDist
        (fun j => sub_eq_zero.mpr (mem_iInter.1 hTests j).1)
        (fun j => sub_eq_zero.mpr (mem_iInter.1 hTests j).2)
  · refine ⟨A, H, U, v, K, ∅, MeasurableSet.empty, ?_, hv, hKm, hClip, ?_⟩
    · intro Ω mΩ P hProb 𝓕 W hW _
      exact (hLaw ⟨Ω, mΩ, P, hProb, 𝓕, W, hW⟩).elim
    · exact fun _ _ _ hi => False.elim hi

end Event

end YangMillsGlobal.Modified
