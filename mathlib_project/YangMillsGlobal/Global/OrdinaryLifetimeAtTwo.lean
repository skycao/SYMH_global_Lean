/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryLifetimeAt
public import YangMillsGlobal.Global.OrdinaryCertificateSize
public import YangMillsGlobal.Global.OrdinaryRestartResponse

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.UniformSpace.CompactConvergence
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Global.MeasurableDeterministicPair
import YangMillsGlobal.Global.OrdinaryCertificateClosure
import YangMillsGlobal.Global.OrdinaryCertificateMeasurabilityTwo
import YangMillsGlobal.Global.OrdinaryRestartCausalKernel
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.Stochastic.CutoffEnhancementRealizations
import YangMillsGlobal.Stochastic.CutoffPathwiseRegularityFour
import YangMillsGlobal.Stochastic.CutoffPathwiseRegularityTwo
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.CylindricalKernelCutoffScale
import YangMillsGlobal.Stochastic.NoiseProjectionWick
import YangMillsGlobal.Stochastic.TestedFieldDistribution

/-! # Joint observations and checkpoint transfer at an ordinary restart -/

public section

open Filter MeasureTheory Set
open scoped ContDiff NNReal ENNReal Topology

namespace YangMillsGlobal

universe uLaw

section Noise

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

local notation "Modes" => (Fin 2 → ℤ)
local notation "Path" => TestedWienerPath Y

/-- Internal (#100; C3). Read a vector from the tests against a fixed orthonormal basis. -/
private noncomputable def ordinaryReadVector_internal (x : Path) (t : ℝ≥0)
    (φ : testFunctions) : Y :=
  let e := stdOrthonormalBasis ℝ Y
  ∑ j, x (t, φ, e j) • e j

/-- Internal (#100; C3). The vector read is measurable at each deterministic test. -/
private theorem measurable_ordinaryReadVector_internal (t : ℝ≥0) (φ : testFunctions) :
    Measurable[_, borel Y] (fun x : Path => ordinaryReadVector_internal x t φ) := by
  borelize Y
  exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply _).smul measurable_const

/-- Internal (#100; C3). The vector read recovers the original evaluation. -/
private theorem ordinaryReadVector_tested_internal {Ω : Type*}
    (W : Ω → ℝ → TestDual Y) (x : Ω) (t : ℝ≥0) (φ : testFunctions) :
    ordinaryReadVector_internal (testedWienerPath W x) t φ = W x t φ := by
  simpa only [ordinaryReadVector_internal, testedWienerPath, OrthonormalBasis.repr_apply_apply,
    real_inner_comm] using (stdOrthonormalBasis ℝ Y).sum_repr (W x t φ)

/-- Internal (#100; C3). A measurable sequence of rational-time reads decodes to a continuous
time path on a measurable set that contains every continuous realization of the reads. -/
private theorem ordinaryDecodeContinuous_internal {X A : Type*} [mX : MeasurableSpace X]
    [TopologicalSpace A] [LocallyCompactSpace A] [SecondCountableTopology A]
    [SigmaCompactSpace A] [T2Space A]
    (f : X → A → Y) (hf : ∀ t, Measurable[mX, borel Y] (fun x => f x t)) :
    ∃ (g : X → C(A, Y)) (E : Set X), Measurable[mX, borel C(A, Y)] g ∧
      MeasurableSet[mX] E ∧
      ∀ x, Continuous (f x) → x ∈ E ∧ ∀ t, g x t = f x t := by
  classical
  borelize Y
  let : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  obtain ⟨s, hsc, hs⟩ := TopologicalSpace.exists_countable_dense A
  let : Countable s := hsc.to_subtype
  let encode (u : C(A, Y)) (q : s) := u q
  have hm : Measurable encode := measurable_pi_iff.2 fun q =>
    (continuous_eval_const (q : A)).measurable
  have hi : Function.Injective encode := by
    intro u v huv
    apply ContinuousMap.ext
    exact congrFun (hs.denseRange_val.equalizer u.continuous v.continuous huv)
  let r (x : X) (q : s) := f x q
  have hr : Measurable r := measurable_pi_iff.2 fun q => hf q
  have he := hm.measurableEmbedding hi
  obtain ⟨decode, hdm, hdi⟩ := he.exists_measurable_extend (g := id) measurable_id
    (fun _ => ⟨0⟩)
  refine ⟨decode ∘ r, r ⁻¹' range encode, hdm.comp hr, he.measurableSet_range.preimage hr, ?_⟩
  intro x hx
  let u : C(A, Y) := ⟨f x, hx⟩
  exact ⟨⟨u, rfl⟩, fun t => congrArg (fun v : C(A, Y) => v t) (congrFun hdi u)⟩

/-- Internal (#100; C3). A common polynomial bound on the Fourier coefficients defines a
continuous distribution-valued path on every compact time interval. -/
private theorem ordinaryFourierPath_internal (c s : Modes → C(ℝ≥0, Y))
    (h : ∀ N : ℕ, ∃ m M : ℕ, ∀ (t : ℝ≥0), t ≤ N → ∀ k : Modes,
      let K : ℝ := M * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m
      ‖c k t‖ ≤ K ∧ ‖s k t‖ ≤ K) :
    ∃ w : ℝ → TestDual Y,
      (∀ t : ℝ≥0, IsDistribution (w (t : ℝ))) ∧
      (∀ φ : testFunctions, Continuous (fun t : ℝ≥0 => w (t : ℝ) φ)) ∧
      ∀ (t : ℝ≥0) (φ : testFunctions),
        w (t : ℝ) φ = ∑' k, fourierSynthesisTerm (fun j => c j t) (fun j => s j t) φ k := by
  classical
  let : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  choose m M hb using h
  let n (t : ℝ≥0) := ⌈t⌉₊
  have hn (t : ℝ≥0) : t ≤ n t := Nat.le_ceil t
  let u (t : ℝ≥0) : TestDual Y :=
    fourierSynthesis (m := m (n t)) (C := M (n t)) (fun k => c k t) (fun k => s k t)
      (fun k => (hb (n t) t (hn t) k).1) (fun k => (hb (n t) t (hn t) k).2)
  let w (t : ℝ) := u (Real.toNNReal t)
  have he (t : ℝ≥0) : w (t : ℝ) = u t := by simp [w]
  have ha (t : ℝ≥0) (φ : testFunctions) :
      w (t : ℝ) φ = ∑' k, fourierSynthesisTerm (fun j => c j t) (fun j => s j t) φ k := by
    rw [he]
    rfl
  refine ⟨w, fun t => he t ▸ isDistribution_fourierSynthesis _ _, ?_, ha⟩
  intro φ
  apply continuous_iff_continuousAt.2
  intro t
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have hOn : ContinuousOn (fun r : ℝ≥0 =>
      ∑' k, fourierSynthesisTerm (fun j => c j r) (fun j => s j r) φ k) (Iic (N : ℝ≥0)) := by
    let a (k : Modes) := (|testCosCoeff φ k| + |testSinCoeff φ k|) *
      (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m N
    have hSum : Summable (fun k => (2 * Real.pi)⁻¹ ^ 2 * max (M N : ℝ) 0 * a k) :=
      (summable_abs_testCoeff_mul_pow φ (m N)).mul_left _
    refine continuousOn_tsum (fun k => ?_) hSum fun k r hr => ?_
    · exact (Continuous.const_smul
        (((c k).continuous.const_smul _).add ((s k).continuous.const_smul _)) _).continuousOn
    · exact norm_fourierSynthesisTerm_le (fun j => (hb N r hr j).1)
        (fun j => (hb N r hr j).2) φ k
  have hn' : Iic (N : ℝ≥0) ∈ 𝓝 t := Iic_mem_nhds hN
  simpa only [← ha] using (hOn t hN.le).continuousAt hn'

/-- Internal (#100; C3). Reconstruct regular paths from countably many tests. The measurable
event contains the tested paths of every cylindrical Wiener process, sample by sample. -/
theorem exists_ordinaryTestedPath_reconstructionWithBounds_internal :
    ∃ (E : Set Path) (w : Path → ℝ → TestDual Y), MeasurableSet E ∧
      (∀ t : ℝ≥0, ∀ φ, Measurable[_, borel Y] (fun x => w x (t : ℝ) φ)) ∧
      (∀ x ∈ E, (∀ t : ℝ≥0, IsDistribution (w x (t : ℝ))) ∧
        ∀ φ : testFunctions, Continuous (fun t : ℝ≥0 => w x (t : ℝ) φ)) ∧
      (∀ {Ω : Type*} (W : Ω → ℝ → TestDual Y) (a : Ω),
        (∀ t : ℝ≥0, IsDistribution (W a (t : ℝ))) →
        (∀ φ : testFunctions, Continuous (fun t : ℝ≥0 => W a (t : ℝ) φ)) →
        testedWienerPath W a ∈ E →
        ∀ N : ℝ≥0, ∃ k : ℕ, ∃ C : ℝ, ∀ t : ℝ≥0, t ≤ N → ∀ φ : testFunctions,
          ‖W a (t : ℝ) φ‖ ≤ C * cNorm k φ) ∧
      ∀ {Ω : Type*} (W : Ω → ℝ → TestDual Y) (a : Ω),
        (∀ N : ℝ≥0, ∃ k : ℕ, ∃ C : ℝ, ∀ t : ℝ≥0, t ≤ N → ∀ φ : testFunctions,
          ‖W a (t : ℝ) φ‖ ≤ C * cNorm k φ) →
        (∀ φ : testFunctions, Continuous (fun t : ℝ≥0 => W a (t : ℝ) φ)) →
        testedWienerPath W a ∈ E ∧
          ∀ t : ℝ≥0, w (testedWienerPath W a) (t : ℝ) = W a (t : ℝ) := by
  classical
  borelize Y
  let : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  choose c Ec hcm hEcm hc using fun k : Modes => ordinaryDecodeContinuous_internal
    (fun (x : Path) t => ordinaryReadVector_internal x t (trigCos k))
    (fun t => measurable_ordinaryReadVector_internal t (trigCos k))
  choose s Es hsm hEsm hs using fun k : Modes => ordinaryDecodeContinuous_internal
    (fun (x : Path) t => ordinaryReadVector_internal x t (trigSin k))
    (fun t => measurable_ordinaryReadVector_internal t (trigSin k))
  let bd (N m M : ℕ) (u : Modes → C(ℝ≥0, Y)) : Prop :=
    ∀ (t : ℝ≥0), t ≤ N → ∀ k : Modes, ‖u k t‖ ≤ M * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m
  have hbd (N m M : ℕ) : IsClosed {u | bd N m M u} := by
    simp only [bd, Set.ofPred_forall]
    refine isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun k => ?_
    exact isClosed_le ((continuous_eval_const t).comp (continuous_apply k)).norm
      continuous_const
  let C : Set Path := ⋂ k, Ec k ∩ Es k
  let B : Set Path := ⋂ N : ℕ, ⋃ m : ℕ, ⋃ M : ℕ,
    {x | bd N m M (fun k => c k x)} ∩ {x | bd N m M (fun k => s k x)}
  have hC : MeasurableSet C := MeasurableSet.iInter fun k => (hEcm k).inter (hEsm k)
  have hB : MeasurableSet B := MeasurableSet.iInter fun N => MeasurableSet.iUnion fun m =>
    MeasurableSet.iUnion fun M =>
      ((hbd N m M).measurableSet.preimage (measurable_pi_iff.2 hcm)).inter
        ((hbd N m M).measurableSet.preimage (measurable_pi_iff.2 hsm))
  have hPath (x : Path) (hx : x ∈ B) :=
    ordinaryFourierPath_internal (fun k => c k x) (fun k => s k x) (by
      intro N
      obtain ⟨m, hm⟩ := mem_iUnion.1 (mem_iInter.1 hx N)
      obtain ⟨M, hM⟩ := mem_iUnion.1 hm
      exact ⟨m, M, fun t ht k => ⟨hM.1 t ht k, hM.2 t ht k⟩⟩)
  let w (x : Path) : ℝ → TestDual Y := if h : x ∈ B then (hPath x h).choose else 0
  have hw (x : Path) (hx : x ∈ B) : w x = (hPath x hx).choose := dite_eq_left hx
  refine ⟨C ∩ B, w, hC.inter hB, ?_, ?_, ?_, ?_⟩
  · intro t φ
    have hEval (u : Modes → Path → C(ℝ≥0, Y))
        (hu : ∀ k, Measurable (u k)) (k : Modes) :
        Measurable (fun x => u k x t) := (continuous_eval_const t).measurable.comp (hu k)
    have hTerm (k : Modes) : Measurable (fun x =>
        fourierSynthesisTerm (fun j => c j x t) (fun j => s j x t) φ k) :=
      (((hEval c hcm k).const_smul _).add ((hEval s hsm k).const_smul _)).const_smul _
    have he (x : Path) : w x (t : ℝ) φ = B.indicator (fun x =>
        ∑' k, fourierSynthesisTerm (fun j => c j x t) (fun j => s j x t) φ k) x := by
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx, hw x hx]
        exact (hPath x hx).choose_spec.2.2 t φ
      · simp [w, hx]
    simp only [he]
    exact (Measurable.tsum hTerm).indicator hB
  · intro x hx
    rw [hw x hx.2]
    exact ⟨(hPath x hx.2).choose_spec.1, (hPath x hx.2).choose_spec.2.1⟩
  · intro Ω W a hDist hCont hx N
    let x := testedWienerPath W a
    have hCos (k : Modes) := (hc k x ((hCont _).congr fun t =>
      (ordinaryReadVector_tested_internal W a t (trigCos k)).symm)).2
    have hSin (k : Modes) := (hs k x ((hCont _).congr fun t =>
      (ordinaryReadVector_tested_internal W a t (trigSin k)).symm)).2
    obtain ⟨K, hK⟩ := exists_nat_ge N
    obtain ⟨k, hk⟩ := mem_iUnion.1 (mem_iInter.1 hx.2 K)
    obtain ⟨M, hM⟩ := mem_iUnion.1 hk
    refine ⟨k + 4, (2 * Real.pi)⁻¹ ^ 2 * max (M : ℝ) 0 * fourierSynthesisConst k, ?_⟩
    intro t ht φ
    have hce j := (hCos j t).trans (ordinaryReadVector_tested_internal W a t (trigCos j))
    have hse j := (hSin j t).trans (ordinaryReadVector_tested_internal W a t (trigSin j))
    have hcmode j := hM.1 t (ht.trans hK) j
    have hsmode j := hM.2 t (ht.trans hK) j
    have he := fourierSynthesis_eq_of_isDistribution hcmode hsmode (hDist t)
      (fun j => (hce j).symm) (fun j => (hse j).symm)
    rw [← he]
    exact (norm_fourierSynthesis_le hcmode hsmode φ).trans_eq (by ring)
  · intro Ω W a hD htc
    let x := testedWienerPath W a
    have hCos (k : Modes) := hc k x ((htc _).congr fun t =>
      (ordinaryReadVector_tested_internal W a t (trigCos k)).symm)
    have hSin (k : Modes) := hs k x ((htc _).congr fun t =>
      (ordinaryReadVector_tested_internal W a t (trigSin k)).symm)
    have hce k t := (hCos k).2 t |>.trans (ordinaryReadVector_tested_internal W a t (trigCos k))
    have hse k t := (hSin k).2 t |>.trans (ordinaryReadVector_tested_internal W a t (trigSin k))
    have hxB : x ∈ B := by
      apply mem_iInter.2
      intro N
      obtain ⟨k, A, hA⟩ := hD N
      obtain ⟨M, hM⟩ := exists_nat_gt (max A 0 * ((k : ℝ) + 1))
      have hle (t : ℝ≥0) (ht : t ≤ N) (f : Modes) (φ : testFunctions)
          (hφ : cNorm k φ ≤ ((k : ℝ) + 1) * (1 + |(f 0 : ℝ)| + |(f 1 : ℝ)|) ^ k) :
          ‖W a (t : ℝ) φ‖ ≤ M * (1 + |(f 0 : ℝ)| + |(f 1 : ℝ)|) ^ k := by
        calc
          _ ≤ max A 0 * cNorm k φ := (hA t ht φ).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (cNorm_nonneg _ _))
          _ ≤ (max A 0 * ((k : ℝ) + 1)) * (1 + |(f 0 : ℝ)| + |(f 1 : ℝ)|) ^ k := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hφ (le_max_right _ _)
          _ ≤ _ := mul_le_mul_of_nonneg_right hM.le (by positivity)
      refine mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨M, ?_, ?_⟩⟩
      · exact fun t ht f => hce f t ▸ hle t ht f _ (cNorm_trigCos_le k f)
      · exact fun t ht f => hse f t ▸ hle t ht f _ (cNorm_trigSin_le k f)
    refine ⟨⟨mem_iInter.2 fun k => ⟨(hCos k).1, (hSin k).1⟩, hxB⟩, ?_⟩
    intro t
    ext φ
    obtain ⟨k, A, hA⟩ := hD t
    have hdist : IsDistribution (W a (t : ℝ)) := ⟨k, A, hA t le_rfl⟩
    rw [hw x hxB, (hPath x hxB).choose_spec.2.2 t φ]
    convert (hdist.hasSum_apply_testFourierTerm φ).tsum_eq using 1
    congr 1
    funext j
    simp only [fourierSynthesisTerm, testFourierTerm, hce, hse, map_smul, map_add]

/-- Internal (#100; C3). Reconstruct regular paths from countably many tests. The measurable
event contains the tested paths of every cylindrical Wiener process, sample by sample. -/
theorem exists_ordinaryTestedPath_reconstruction_internal :
    ∃ (E : Set Path) (w : Path → ℝ → TestDual Y), MeasurableSet E ∧
      (∀ t : ℝ≥0, ∀ φ, Measurable[_, borel Y] (fun x => w x (t : ℝ) φ)) ∧
      (∀ x ∈ E, (∀ t : ℝ≥0, IsDistribution (w x (t : ℝ))) ∧
        ∀ φ : testFunctions, Continuous (fun t : ℝ≥0 => w x (t : ℝ) φ)) ∧
      ∀ {Ω : Type*} (W : Ω → ℝ → TestDual Y) (a : Ω),
        (∀ N : ℝ≥0, ∃ k : ℕ, ∃ C : ℝ, ∀ t : ℝ≥0, t ≤ N → ∀ φ : testFunctions,
          ‖W a (t : ℝ) φ‖ ≤ C * cNorm k φ) →
        (∀ φ : testFunctions, Continuous (fun t : ℝ≥0 => W a (t : ℝ) φ)) →
        testedWienerPath W a ∈ E ∧
          ∀ t : ℝ≥0, w (testedWienerPath W a) (t : ℝ) = W a (t : ℝ) := by
  obtain ⟨E, w, hE, hMeas, hReg, _, hRaw⟩ :=
    exists_ordinaryTestedPath_reconstructionWithBounds_internal.{_, 0, _} (Y := Y)
  exact ⟨E, w, hE, hMeas, hReg, hRaw⟩

/-- Internal (#100; C3). The countable regularity event supplies a uniform distribution
bound and a zero initial value for every regular path whose tests belong to the event. -/
theorem exists_ordinaryRegularityEvent_internal :
    ∃ E : Set Path, MeasurableSet E ∧
      (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
        {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y},
        IsCylindricalWiener 𝓕 P W → ∀ a, testedWienerPath W a ∈ E) ∧
      ∀ {Ω : Type*} (W : Ω → ℝ → TestDual Y) (a : Ω),
        (∀ t : ℝ≥0, IsDistribution (W a (t : ℝ))) →
        (∀ φ : testFunctions, Continuous (fun t : ℝ≥0 => W a (t : ℝ) φ)) →
        testedWienerPath W a ∈ E →
        W a 0 = 0 ∧ ∀ N : ℝ≥0, ∃ k : ℕ, ∃ C : ℝ, ∀ t : ℝ≥0, t ≤ N →
          ∀ φ : testFunctions, ‖W a (t : ℝ) φ‖ ≤ C * cNorm k φ := by
  obtain ⟨E, _, hE, _, _, hBounds, hRaw⟩ :=
    exists_ordinaryTestedPath_reconstructionWithBounds_internal (Y := Y)
  let C : Set Path := ⋂ k : Modes,
    {x | ordinaryReadVector_internal x 0 (trigCos k) = 0} ∩
    {x | ordinaryReadVector_internal x 0 (trigSin k) = 0}
  borelize Y
  have hC : MeasurableSet C := MeasurableSet.iInter fun k =>
    (measurableSet_eq_fun (measurable_ordinaryReadVector_internal 0 (trigCos k))
      measurable_const).inter
      (measurableSet_eq_fun (measurable_ordinaryReadVector_internal 0 (trigSin k))
        measurable_const)
  refine ⟨E ∩ C, hE.inter hC, ?_, ?_⟩
  · intro Ω mΩ P 𝓕 W hW a
    refine ⟨(hRaw W a (hW.isDistribution a) (hW.continuous a)).1, mem_iInter.2 fun k => ?_⟩
    refine ⟨?_, ?_⟩ <;>
      simp only [mem_ofPred_eq, ordinaryReadVector_tested_internal, NNReal.coe_zero,
        hW.zero a, LinearMap.zero_apply]
  · intro Ω W a hDist hCont ha
    refine ⟨?_, hBounds W a hDist hCont ha.1⟩
    have hZero (k : Modes) : W a 0 (trigCos k) = 0 ∧ W a 0 (trigSin k) = 0 := by
      simpa only [mem_inter_iff, mem_ofPred_eq, ordinaryReadVector_tested_internal,
        NNReal.coe_zero] using mem_iInter.1 ha.2 k
    apply LinearMap.ext
    intro φ
    have h := ((hDist 0).hasSum_apply_testFourierTerm φ).tsum_eq
    simpa only [NNReal.coe_zero, testFourierTerm, map_smul, map_add, (hZero _).1,
      (hZero _).2, smul_zero, add_zero, tsum_zero, LinearMap.zero_apply] using h.symm

/-- Internal (#100; C3). Adjoin one sample of measure zero with a prescribed regular path.
This lets samplewise lemmas for Wiener processes apply to that path. -/
theorem exists_ordinaryWienerWithPath_internal
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y}
    (hW : IsCylindricalWiener 𝓕 P W) (w : ℝ → TestDual Y)
    (hD : ∀ N : ℝ≥0, ∃ k : ℕ, ∃ C : ℝ, ∀ t : ℝ≥0, t ≤ N → ∀ φ : testFunctions,
      ‖w (t : ℝ) φ‖ ≤ C * cNorm k φ)
    (hZero : w 0 = 0) (hCont : ∀ φ : testFunctions, Continuous (fun t : ℝ≥0 => w (t : ℝ) φ)) :
    ∃ (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω ⊕ Unit)))
      (W' : Ω ⊕ Unit → ℝ → TestDual Y),
      IsCylindricalWiener F (P.map Sum.inl) W' ∧ W' (Sum.inr ()) = w := by
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω ⊕ Unit)) :=
    ⟨fun t => @Sum.instMeasurableSpace Ω Unit (𝓕 t) inferInstance,
      fun _ _ h => inf_le_inf (MeasurableSpace.map_mono (𝓕.mono h)) le_rfl,
      fun t => inf_le_inf (MeasurableSpace.map_mono (𝓕.le t)) le_rfl⟩
  let W' : Ω ⊕ Unit → ℝ → TestDual Y := Sum.elim W fun _ => w
  have hm : Measurable (Sum.inl : Ω → Ω ⊕ Unit) := measurable_inl
  let : IsProbabilityMeasure (P.map (Sum.inl : Ω → Ω ⊕ Unit)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hA (t : ℝ≥0) (φ : testFunctions) :
      Measurable[F t, borel Y] (fun a => W' a t φ) :=
    @Measurable.sumElim Ω Unit Y (𝓕 t) inferInstance (borel Y)
      (fun a => W a t φ) (fun _ => w t φ)
      (hW.adapted t φ) measurable_const
  refine ⟨F, W', ⟨?_, ?_, ?_, hA, ?_, ?_⟩, rfl⟩
  · intro a
    cases a with
    | inl a => exact hW.isDistribution a
    | inr _ => exact hD
  · intro a
    cases a with
    | inl a => exact hW.zero a
    | inr _ => exact hZero
  · intro a
    cases a with
    | inl a => exact hW.continuous a
    | inr _ => exact hCont
  · intro s t hst n φ v
    borelize Y
    have ha u i : Measurable (fun a => W' a (u : ℝ≥0) (φ i)) :=
      (hA u (φ i)).mono (F.le u) le_rfl
    have hi (i : Fin n) : Continuous (fun z : Y => inner ℝ z (v i)) :=
      continuous_id.inner continuous_const
    have hg : Measurable (fun a => ∑ i, inner ℝ (W' a t (φ i) - W' a s (φ i)) (v i)) :=
      Finset.measurable_sum Finset.univ fun i _ =>
        (hi i).measurable.comp ((ha t i).sub (ha s i))
    rw [Measure.map_map hg hm]
    exact hW.gaussian s t hst n φ v
  · intro s t hst
    let m₁ : MeasurableSpace (Ω ⊕ Unit) :=
      ⨆ φ : testFunctions, (borel Y).comap fun a => W' a t φ - W' a s φ
    have hm₁ : m₁ ≤ @Sum.instMeasurableSpace Ω Unit mΩ inferInstance := by
      borelize Y
      exact iSup_le fun φ => ((hA t φ).mono (F.le t) le_rfl |>.sub
        ((hA s φ).mono (F.le s) le_rfl)).comap_le
    have hPull : m₁.comap (Sum.inl : Ω → Ω ⊕ Unit) =
        ⨆ φ : testFunctions, (borel Y).comap fun a => W a t φ - W a s φ := by
      simp only [m₁, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      rfl
    have hF : Measurable[𝓕 s, F s] (Sum.inl : Ω → Ω ⊕ Unit) :=
      @measurable_inl Ω Unit (𝓕 s) inferInstance
    change ProbabilityTheory.Indep m₁ (F s) _
    apply (ProbabilityTheory.indep_iff_forall_indepSet _).2
    intro A B hAm hBm
    have hA' := hm₁ A hAm
    have hB' := F.le s B hBm
    apply (ProbabilityTheory.indepSet_iff_measure_inter_eq_mul hA' hB' _).2
    rw [Measure.map_apply hm (hA'.inter hB'), Measure.map_apply hm hA', Measure.map_apply hm hB']
    have hUp : MeasurableSet[(m₁.comap (Sum.inl : Ω → Ω ⊕ Unit))] (Sum.inl ⁻¹' A) :=
      hAm.preimage (Measurable.of_comap_le le_rfl)
    rw [hPull] at hUp
    exact ((hW.indep s t hst).indepSet_of_measurableSet hUp (hBm.preimage hF)).measure_inter_eq_mul

end Noise

section BandWindows

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
local notation "Cover" => (Fin 2 → ℝ)

/-- Internal (#100; C3). The approximating lower cutoffs stay positive. -/
private theorem ordinaryBandCut_pos_internal (n : ℕ) : 0 < (restartResponseCut n : ℝ) := by
  simp only [restartResponseCut, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  positivity

/-- Internal (#100; C3). The cutoffs tend to zero from above. -/
private theorem tendsto_ordinaryBandCut_internal :
    Tendsto (fun n => (restartResponseCut n : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨?_, Eventually.of_forall ordinaryBandCut_pos_internal⟩
  simpa only [restartResponseCut, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
    NNReal.coe_one] using tendsto_one_div_add_atTop_nhds_zero_nat

/-- Internal (#100; C3). Test the Cauchy bounds at rational window endpoints and terminal
coordinates in each positive slab. -/
private def ordinaryBandCauchy_internal (K : X → Kernel E) (cap : X → ℝ≥0) (ρ a : ℝ → ℝ) :
    Set (X × TestedWienerPath E) :=
  {z | ∀ k l : ℕ, ∃ N : ℕ, ∀ (r r' t : ℚ) (ξ : Fin 2 → ℚ),
    (r : ℝ) ∈ Ioo 0 (min (restartResponseCut k : ℝ) (restartResponseCut N : ℝ)) →
    (r' : ℝ) ∈ Ioo 0 (min (restartResponseCut k : ℝ) (restartResponseCut N : ℝ)) →
    (t : ℝ) ∈ Ioc (restartResponseCut k : ℝ) (cap z.1 : ℝ) →
    let x := torusProj (fun j => (ξ j : ℝ))
    dist (restartWeightedWindow K cap ρ a (r : ℝ).toNNReal
      ((z.1, (t : ℝ).toNNReal, x), z.2))
      (restartWeightedWindow K cap ρ a (r' : ℝ).toNNReal ((z.1, (t : ℝ).toNNReal, x), z.2)) ≤
        (restartResponseCut l : ℝ)}

/-- Internal (#100; C3). The rational Cauchy bounds are measurable. -/
private theorem measurableSet_ordinaryBandCauchy_internal [MeasurableSpace X]
    {K : X → Kernel E} {cap : X → ℝ≥0} (hcap : Measurable cap)
    (hKm : Measurable[_, borel _] (fun z : X × ℝ × Torus2 × ℝ × Torus2 =>
      K z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2))
    {L : X → ℝ → (Torus2 → E) → Torus2 → E}
    (hK : ∀ b, IsFundamentalSolOn (L b) (cap b) (K b))
    {ρ a : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0) :
    MeasurableSet (ordinaryBandCauchy_internal K cap ρ a) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  simp only [ordinaryBandCauchy_internal, ofPred_forall, ofPred_exists]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun l =>
    MeasurableSet.iUnion fun N => MeasurableSet.iInter fun r => MeasurableSet.iInter fun r' =>
    MeasurableSet.iInter fun t => MeasurableSet.iInter fun ξ =>
    MeasurableSet.iInter fun hr => MeasurableSet.iInter fun hr' => ?_
  let x := torusProj (fun j => (ξ j : ℝ))
  let param (z : X × TestedWienerPath E) := ((z.1, (t : ℝ).toNNReal, x), z.2)
  have hp : Measurable param :=
    (measurable_fst.prodMk (measurable_const.prodMk measurable_const)).prodMk measurable_snd
  have hm (u : ℝ) (hu : 0 < u) : Measurable (fun z =>
      restartWeightedWindow K cap ρ a u.toNNReal (param z)) :=
    (measurable_restartWeightedWindow hcap hKm hK hρ ha hδ ha₀
      (by rw [Real.coe_toNNReal _ hu.le]; exact hu)).comp hp
  have ht : MeasurableSet {z : X × TestedWienerPath E |
      (t : ℝ) ∈ Ioc (restartResponseCut k : ℝ) (cap z.1 : ℝ)} :=
    (measurableSet_lt measurable_const measurable_const).inter
      (measurableSet_le measurable_const (hcap.comp measurable_fst).coe_nnreal_real)
  have h := ht.compl.union (measurableSet_le ((hm r hr.1).dist (hm r' hr'.1))
    (measurable_const (a := (restartResponseCut l : ℝ))))
  convert h using 1
  ext z
  exact imp_iff_not_or

/-- Internal (#100; C3). The raw regulated response with a positive
lower cutoff, on lifted terminal coordinates. -/
private noncomputable def ordinaryBandWindow_internal (K : Kernel E) (a : ℝ → ℝ)
    (w : ℝ → TestDual E) (r : ℝ) (z : ℝ × Cover) : E :=
  noisePathIntegral w (fun s y => a (z.1 - s) • K s y z.1 (torusProj z.2)) r z.1

/-- Internal (#100; C3). The landed lower-cutoff limit implies the
measurable Cauchy tests on a section with frozen state. -/
private theorem ae_ordinaryBandCauchy_internal {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}
    (hW : IsCylindricalWiener 𝓕 P W) (K : X → Kernel E) (cap : X → ℝ≥0) (b : X)
    (hT : 0 < (cap b : ℝ)) {L : ℝ → (Torus2 → E) → Torus2 → E}
    (hK : IsFundamentalSolOn L (cap b) (K b))
    (hComp : ∀ {s r t : ℝ}, 0 < s → s < r → r < t → t ≤ cap b → ∀ y x,
      K b s y t x = ∫ z, (K b r z t x).comp (K b s y r z))
    (hBound : ∀ b₀ ∈ Ioc (0 : ℝ) (cap b : ℝ), ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b₀ (cap b : ℝ) → δ ≤ t - s →
        ∀ x y : Torus2, ‖K b s y t x‖ ≤ M)
    {ρ a : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0) :
    ∀ᵐ sample ∂P, (b, testedWienerPath W sample) ∈ ordinaryBandCauchy_internal K cap ρ a := by
  filter_upwards [Proofs.ae_exists_smooth_limit_weightedNoisePathIntegral
    hW hT hK hComp hBound a ha hδ ha₀] with sample hSample
  obtain ⟨U, _, hU⟩ := hSample
  intro k l
  let d := (restartResponseCut k : ℝ)
  by_cases hd : d ≤ (cap b : ℝ)
  swap
  · exact ⟨0, fun _ _ _ _ _ _ ht => False.elim (hd (ht.1.le.trans ht.2))⟩
  have hd₀ : 0 < d := ordinaryBandCut_pos_internal k
  let M := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × Cover) E
    (fun _ => (0 : ℝ × Cover))
  have hU₀ : TendstoUniformlyOn (ordinaryBandWindow_internal (K b) a (W sample)) U
      (𝓝[>] (0 : ℝ)) (Icc d (cap b : ℝ) ×ˢ univ) := by
    change TendstoUniformlyOn (fun (r : ℝ) (z : ℝ × Cover) =>
        ordinaryBandWindow_internal (K b) a (W sample) r z)
      (fun x => U x) (𝓝[>] (0 : ℝ)) (Icc d (cap b : ℝ) ×ˢ univ)
    simpa only [M, Function.comp_def, ContinuousMultilinearMap.apply_apply,
      iteratedFDerivWithin_zero_apply, ordinaryBandWindow_internal] using
      M.uniformContinuous.comp_tendstoUniformlyOn (hU d ⟨hd₀, hd⟩ 0)
  let ε := (restartResponseCut l : ℝ)
  have hClose := Metric.tendstoUniformlyOn_iff.mp hU₀ (ε / 2)
    (half_pos (ordinaryBandCut_pos_internal l))
  obtain ⟨d', hd', hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hClose
  obtain ⟨N, hN⟩ := (tendsto_ordinaryBandCut_internal.eventually
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd'))).exists
  refine ⟨N, fun r r' t ξ hr hr' ht => ?_⟩
  let z : ℝ × Cover := (t, fun j => (ξ j : ℝ))
  have hzc : z ∈ Icc d (cap b : ℝ) ×ˢ (univ : Set Cover) := ⟨⟨ht.1.le, ht.2⟩, mem_univ _⟩
  have hrr (u : ℚ) (hu : (u : ℝ) ∈ Ioo 0 (min d (restartResponseCut N : ℝ))) :
      dist (ordinaryBandWindow_internal (K b) a (W sample) u z) (U z) < ε / 2 := by
    rw [dist_comm]
    exact hsmall ⟨hu.1, (hu.2.trans_le (min_le_right _ _)).trans (show _ < d' from hN)⟩ z hzc
  have hWindow (u : ℚ) (hu : (u : ℝ) ∈ Ioo 0 (min d (restartResponseCut N : ℝ))) :
      restartWeightedWindow K cap ρ a (u : ℝ).toNNReal
        ((b, (t : ℝ).toNNReal, torusProj z.2), testedWienerPath W sample) =
        ordinaryBandWindow_internal (K b) a (W sample) u z := by
    have ht₀ : 0 ≤ (t : ℝ) := (hd₀.trans ht.1).le
    have hu₀ : 0 ≤ (u : ℝ) := hu.1.le
    have he := restartWeightedWindow_eq K cap hρ (ha₀ 0 ⟨le_rfl, hδ.le⟩)
      (r := (u : ℝ).toNNReal) (by simpa only [Real.coe_toNNReal _ hu₀] using hu.1)
      (b, (t : ℝ).toNNReal, torusProj z.2)
      (Real.toNNReal_le_toNNReal ((hu.2.trans_le (min_le_left _ _)).trans ht.1).le)
      (by exact_mod_cast (show ((t : ℝ).toNNReal : ℝ) ≤ (cap b : ℝ) by
        simpa only [Real.coe_toNNReal _ ht₀] using ht.2)) W sample (hW.isDistribution_apply sample)
      (hW.continuous sample)
    simpa only [ordinaryBandWindow_internal, z, Real.coe_toNNReal _ ht₀,
      Real.coe_toNNReal _ hu₀] using he
  change dist (restartWeightedWindow K cap ρ a (r : ℝ).toNNReal
      ((b, (t : ℝ).toNNReal, torusProj z.2), testedWienerPath W sample))
      (restartWeightedWindow K cap ρ a (r' : ℝ).toNNReal
        ((b, (t : ℝ).toNNReal, torusProj z.2), testedWienerPath W sample)) ≤ ε
  rw [hWindow r hr, hWindow r' hr']
  exact (dist_triangle _ (U z) _).trans ((add_lt_add (hrr r hr)
    (by rw [dist_comm]; exact hrr r' hr')).le.trans_eq (by ring))

/-- Internal (#100; C3). Approximate a real endpoint from below by
rationals that stay above a prescribed strictly smaller bound. -/
private theorem ordinaryBand_ratSeq_internal {l t : ℝ} (h : l < t) :
    ∃ u : ℕ → ℚ, (∀ n, (u n : ℝ) ∈ Ioo l t) ∧
      Tendsto (fun n => (u n : ℝ)) atTop (𝓝 t) := by
  obtain ⟨v, _, hv, hlim⟩ := Real.exists_seq_rat_strictMono_tendsto t
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (Ioi_mem_nhds h))
  refine ⟨fun n => v (n + N), fun n => ⟨hN _ (Nat.le_add_left _ _), hv _⟩, ?_⟩
  exact hlim.comp (tendsto_add_atTop_nat N)

/-- Internal (#100; C3). On a regular path, the rational tests imply the
same bound for all lower cutoffs and all terminal parameters in the slab. -/
private theorem ordinaryBand_cauchyBound_internal {K : X → Kernel E} {cap : X → ℝ≥0} {b : X}
    {L : ℝ → (Torus2 → E) → Torus2 → E} (hK : IsFundamentalSolOn L (cap b) (K b))
    {ρ a : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E} (sample : Ω)
    (hC : (b, testedWienerPath W sample) ∈ ordinaryBandCauchy_internal K cap ρ a)
    (hW : IsCylindricalWiener 𝓕 P W) (k l : ℕ) :
    ∃ N : ℕ, ∀ {r r' t : ℝ},
      r ∈ Ioo 0 (min (restartResponseCut k : ℝ) (restartResponseCut N : ℝ)) →
      r' ∈ Ioo 0 (min (restartResponseCut k : ℝ) (restartResponseCut N : ℝ)) →
      t ∈ Ioc (restartResponseCut k : ℝ) (cap b : ℝ) → ∀ ξ : Cover,
      dist (ordinaryBandWindow_internal (K b) a (W sample) r (t, ξ))
        (ordinaryBandWindow_internal (K b) a (W sample) r' (t, ξ)) ≤
          (restartResponseCut l : ℝ) := by
  obtain ⟨N, hN⟩ := hC k l
  refine ⟨N, fun {r r' t} hr hr' ht ξ => ?_⟩
  let d := (restartResponseCut k : ℝ)
  let r₀ := min r r' / 2
  have hr₀ : 0 < r₀ := half_pos (lt_min hr.1 hr'.1)
  have hrr : r < d := hr.2.trans_le (min_le_left _ _)
  have hrr' : r' < d := hr'.2.trans_le (min_le_left _ _)
  have hr₁ : r₀ < r := (half_lt_self (lt_min hr.1 hr'.1)).trans_le (min_le_left _ _)
  have hr₂ : r₀ < r' := (half_lt_self (lt_min hr.1 hr'.1)).trans_le (min_le_right _ _)
  let C : Set Cover := Icc (ξ - 1) ξ
  let A := Icc r₀ d × (Icc d (cap b : ℝ) × C)
  have hCont : Continuous
      (fun z : A => ordinaryBandWindow_internal (K b) a (W sample) z.1 (z.2.1, z.2.2)) :=
    Proofs.continuous_weightedNoisePathIntegral_positive_cutoffs hW sample hK ha hδ ha₀
      hr₀ (hr₁.trans hrr).le (ht.1.le.trans ht.2) isCompact_Icc
  obtain ⟨u, hu, hlu⟩ := ordinaryBand_ratSeq_internal hr₁
  obtain ⟨v, hv, hlv⟩ := ordinaryBand_ratSeq_internal hr₂
  obtain ⟨τ, hτ, hlτ⟩ := ordinaryBand_ratSeq_internal ht.1
  have hξ (j : Fin 2) : ξ j - 1 < ξ j := by linarith
  choose η hη hlη using fun j => ordinaryBand_ratSeq_internal (hξ j)
  let space (n : ℕ) : C := ⟨fun j => (η j n : ℝ),
    ⟨fun j => (hη j n).1.le, fun j => (hη j n).2.le⟩⟩
  let ξ₀ : C := ⟨ξ, ⟨fun j => (hξ j).le, le_rfl⟩⟩
  have hspace : Tendsto space atTop (𝓝 ξ₀) :=
    tendsto_subtype_rng.2 (tendsto_pi_nhds.2 hlη)
  let term (n : ℕ) : Icc d (cap b : ℝ) × C :=
    (⟨τ n, ⟨(hτ n).1.le, (hτ n).2.le.trans ht.2⟩⟩, space n)
  let term₀ : Icc d (cap b : ℝ) × C := (⟨t, ⟨ht.1.le, ht.2⟩⟩, ξ₀)
  have hterm : Tendsto term atTop (𝓝 term₀) := (tendsto_subtype_rng.2 hlτ).prodMk_nhds hspace
  let U (n : ℕ) : A := (⟨u n, ⟨(hu n).1.le, (hu n).2.le.trans hrr.le⟩⟩, term n)
  let V (n : ℕ) : A := (⟨v n, ⟨(hv n).1.le, (hv n).2.le.trans hrr'.le⟩⟩, term n)
  let U₀ : A := (⟨r, ⟨hr₁.le, hrr.le⟩⟩, term₀)
  let V₀ : A := (⟨r', ⟨hr₂.le, hrr'.le⟩⟩, term₀)
  have hU := (hCont.tendsto U₀).comp (show Tendsto U atTop (𝓝 U₀) from
    (tendsto_subtype_rng.2 hlu).prodMk_nhds hterm)
  have hV := (hCont.tendsto V₀).comp (show Tendsto V atTop (𝓝 V₀) from
    (tendsto_subtype_rng.2 hlv).prodMk_nhds hterm)
  refine le_of_tendsto' (hU.dist hV) fun n => ?_
  have hUn : (u n : ℝ) ∈ Ioo 0 (min d (restartResponseCut N : ℝ)) :=
    ⟨hr₀.trans (hu n).1, (hu n).2.trans hr.2⟩
  have hVn : (v n : ℝ) ∈ Ioo 0 (min d (restartResponseCut N : ℝ)) :=
    ⟨hr₀.trans (hv n).1, (hv n).2.trans hr'.2⟩
  have hTn : (τ n : ℝ) ∈ Ioc d (cap b : ℝ) := ⟨(hτ n).1, (hτ n).2.le.trans ht.2⟩
  have htn₀ : 0 ≤ (τ n : ℝ) := ((ordinaryBandCut_pos_internal k).trans hTn.1).le
  have hEq (q : ℚ) (hq : (q : ℝ) ∈ Ioo 0 (min d (restartResponseCut N : ℝ))) :
      restartWeightedWindow K cap ρ a (q : ℝ).toNNReal
        ((b, (τ n : ℝ).toNNReal, torusProj (space n)), testedWienerPath W sample) =
      noisePathIntegral (W sample)
        (fun s y => a ((τ n : ℝ) - s) • K b s y (τ n) (torusProj (space n))) q (τ n) := by
    have hPos : 0 < ((q : ℝ).toNNReal : ℝ) := by rw [Real.coe_toNNReal _ hq.1.le]; exact hq.1
    have hle : (τ n : ℝ).toNNReal ≤ cap b := by
      apply NNReal.coe_le_coe.mp
      rw [Real.coe_toNNReal _ htn₀]
      exact hTn.2
    have he := restartWeightedWindow_eq K cap hρ (ha₀ 0 ⟨le_rfl, hδ.le⟩) hPos
      (b, (τ n : ℝ).toNNReal, torusProj (space n))
      (Real.toNNReal_le_toNNReal ((hq.2.trans_le (min_le_left _ _)).trans hTn.1).le)
      hle W sample (hW.isDistribution_apply sample) (hW.continuous sample)
    simpa only [Real.coe_toNNReal _ htn₀, Real.coe_toNNReal _ hq.1.le] using he
  change dist (ordinaryBandWindow_internal (K b) a (W sample) (u n) (τ n, space n))
    (ordinaryBandWindow_internal (K b) a (W sample) (v n) (τ n, space n)) ≤ _
  rw [ordinaryBandWindow_internal, ordinaryBandWindow_internal, ← hEq _ hUn, ← hEq _ hVn]
  exact hN (u n) (v n) (τ n) (fun j => η j n) hUn hVn hTn

/-- Internal (#100; C3). The real bounds give uniform convergence
on every positive terminal slab. -/
private theorem ordinaryBand_uniformLimit_internal {K : X → Kernel E} {cap : X → ℝ≥0} {b : X}
    {L : ℝ → (Torus2 → E) → Torus2 → E} (hK : IsFundamentalSolOn L (cap b) (K b))
    {ρ a : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E} (sample : Ω)
    (hC : (b, testedWienerPath W sample) ∈ ordinaryBandCauchy_internal K cap ρ a)
    (hW : IsCylindricalWiener 𝓕 P W) (k : ℕ) :
    let F := ordinaryBandWindow_internal (K b) a (W sample)
    TendstoUniformlyOn F (fun z => limUnder (𝓝[>] (0 : ℝ)) (fun r => F r z)) (𝓝[>] (0 : ℝ))
      (Ioc (restartResponseCut k : ℝ) (cap b : ℝ) ×ˢ univ) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let F := ordinaryBandWindow_internal (K b) a (W sample)
  let P := Ioc (restartResponseCut k : ℝ) (cap b : ℝ) ×ˢ (univ : Set Cover)
  have hCau : UniformCauchySeqOn F (𝓝[>] (0 : ℝ)) P := by
    intro u hu
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.mp hu
    obtain ⟨l, hl⟩ := (tendsto_ordinaryBandCut_internal.eventually
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε))).exists
    obtain ⟨N, hN⟩ := ordinaryBand_cauchyBound_internal hK hρ ha hδ ha₀ sample hC hW k l
    let d := min (restartResponseCut k : ℝ) (restartResponseCut N : ℝ)
    have hd : 0 < d := lt_min (ordinaryBandCut_pos_internal k) (ordinaryBandCut_pos_internal N)
    have hn : Ioo (0 : ℝ) d ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hd
    filter_upwards [prod_mem_prod hn hn] with p hp z hz
    exact hεu ((hN hp.1 hp.2 hz.1 z.2).trans_lt hl)
  exact hCau.tendstoUniformlyOn_of_tendsto fun z hz => by
    obtain ⟨v, hv⟩ := cauchy_map_iff_exists_tendsto.mp (hCau.cauchy_map hz)
    rw [hv.limUnder_eq]
    exact hv

/-- Internal (#100; C3). A positive lower cutoff is continuous on compact terminal boxes. -/
private theorem ordinaryBand_continuousWindow_internal
    {T r d : ℝ} {C : Set Cover} (hC : IsCompact C)
    {K : Kernel E} {L : ℝ → (Torus2 → E) → Torus2 → E}
    (hK : IsFundamentalSolOn L T K) {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}
    (hW : IsCylindricalWiener 𝓕 P W) (sample : Ω)
    (hr : 0 < r) (hrd : r ≤ d) (hdT : d ≤ T) :
    ContinuousOn (ordinaryBandWindow_internal K a (W sample) r) (Ioc d T ×ˢ C) := by
  let U := Ioc d T ×ˢ C
  rw [continuousOn_iff_continuous_domRestrict]
  let f (p : U) : Icc r d × (Icc d T × C) :=
    (⟨r, le_rfl, hrd⟩, ⟨p.1.1, p.2.1.1.le, p.2.1.2⟩, ⟨p.1.2, p.2.2⟩)
  have hf : Continuous f := continuous_const.prodMk
    (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
  have hg : Continuous (fun p : Icc r d × (Icc d T × C) =>
      ordinaryBandWindow_internal K a (W sample) p.1 (p.2.1, p.2.2)) :=
    Proofs.continuous_weightedNoisePathIntegral_positive_cutoffs hW sample hK ha hδ ha₀
      hr hrd hdT hC
  have he (p : U) : ordinaryBandWindow_internal K a (W sample) r p.1 =
      ordinaryBandWindow_internal K a (W sample) (f p).1 ((f p).2.1, (f p).2.2) := rfl
  exact (hg.comp hf).congr he

/-- Internal (#100; C3). On the measured Cauchy event the raw response is continuous on
the whole positive slab, including the terminal face. -/
private theorem ordinaryBand_continuous_internal {K : X → Kernel E} {cap : X → ℝ≥0} {b : X}
    {L : ℝ → (Torus2 → E) → Torus2 → E} (hK : IsFundamentalSolOn L (cap b) (K b))
    {ρ a : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E} (sample : Ω)
    (hC : (b, testedWienerPath W sample) ∈ ordinaryBandCauchy_internal K cap ρ a)
    (hW : IsCylindricalWiener 𝓕 P W) :
    let F := ordinaryBandWindow_internal (K b) a (W sample)
    ContinuousOn (fun z => limUnder (𝓝[>] (0 : ℝ)) (fun r => F r z))
      (Ioc 0 (cap b : ℝ) ×ˢ (univ : Set Cover)) := by
  intro F
  apply continuousOn_of_locally_continuousOn
  intro z hz
  obtain ⟨k, hk⟩ := (tendsto_ordinaryBandCut_internal.eventually
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hz.1.1))).exists
  let d := (restartResponseCut k : ℝ)
  let T := (cap b : ℝ)
  let C := Metric.closedBall z.2 1
  have hd : d < z.1 := hk
  have hdT : d ≤ T := hd.le.trans hz.1.2
  have hcn : IsCompact C := isCompact_closedBall _ _
  let U := Ioc d T ×ˢ C
  have hConv : TendstoUniformlyOn F (fun z => limUnder (𝓝[>] (0 : ℝ)) (fun r => F r z))
      (𝓝[>] (0 : ℝ)) U :=
    (ordinaryBand_uniformLimit_internal hK hρ ha hδ ha₀ sample hC hW k).mono
      (prod_mono Subset.rfl (subset_univ _))
  have hCont : ∀ᶠ r in 𝓝[>] (0 : ℝ), ContinuousOn (F r) U := by
    filter_upwards [Ioc_mem_nhdsGT (ordinaryBandCut_pos_internal k)] with r hr
    exact ordinaryBand_continuousWindow_internal hcn hK ha hδ ha₀ hW sample hr.1 hr.2 hdT
  refine ⟨Ioi d ×ˢ Metric.ball z.2 1, isOpen_Ioi.prod Metric.isOpen_ball,
    ⟨hd, Metric.mem_ball_self zero_lt_one⟩, (hConv.continuousOn hCont.frequently).mono ?_⟩
  exact fun _ hp => ⟨⟨hp.2.1, hp.1.1.2⟩, Metric.ball_subset_closedBall hp.2.2⟩

/-- Internal (#100; C3). The measurable response reads the raw limit on the Cauchy event. -/
private theorem ordinaryBand_point_internal
    [MeasurableSpace X] {K : X → Kernel E} {cap : X → ℝ≥0} {b : X}
    {L : ℝ → (Torus2 → E) → Torus2 → E} (hK : IsFundamentalSolOn L (cap b) (K b))
    {ρ a : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W)
    (x : Ω) (hx : (b, testedWienerPath W x) ∈ ordinaryBandCauchy_internal K cap ρ a) :
    ∀ t : ℝ≥0, 0 < t → t ≤ cap b → ∀ y,
      restartWeightedResponse K cap ρ a ((b, t, y), testedWienerPath W x) =
        pathwiseResponse (W x) (fun s z => a ((t : ℝ) - s) • K b s z t y) t := by
  intro t ht htc y
  obtain ⟨k, hk⟩ := (tendsto_ordinaryBandCut_internal.eventually
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (NNReal.coe_pos.mpr ht)))).exists
  obtain ⟨v, rfl⟩ := torusProj_surjective y
  have hl := (ordinaryBand_uniformLimit_internal hK hρ ha hδ ha₀ x hx hW k).tendsto_at
    (x := ((t : ℝ), v)) ⟨⟨hk, NNReal.coe_le_coe.mpr htc⟩, mem_univ _⟩
  rw [restartWeightedResponse_eq_of_tendsto K cap hρ (ha₀ 0 ⟨le_rfl, hδ.le⟩)
    (b, t, torusProj v) ht htc W x (hW.isDistribution_apply x) (hW.continuous x) hl,
      pathwiseResponse, ite_eq_left (NNReal.coe_pos.mpr ht)]
  rfl

/-- Internal (#100; C3). The same raw limit at a terminal point on the spatial cover. -/
private theorem ordinaryBand_real_internal
    [MeasurableSpace X] {K : X → Kernel E} {cap : X → ℝ≥0} {b : X}
    {L : ℝ → (Torus2 → E) → Torus2 → E} (hK : IsFundamentalSolOn L (cap b) (K b))
    {ρ a : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W)
    (x : Ω) (hx : (b, testedWienerPath W x) ∈ ordinaryBandCauchy_internal K cap ρ a)
    (t : ℝ) (ht : t ∈ Ioc 0 (cap b : ℝ)) (v : Cover) :
    restartWeightedResponse K cap ρ a ((b, Real.toNNReal t, torusProj v),
      testedWienerPath W x) = limUnder (𝓝[>] (0 : ℝ))
        (fun r => ordinaryBandWindow_internal (K b) a (W x) r (t, v)) := by
  have he := ordinaryBand_point_internal hK hρ ha hδ ha₀ hW x hx
    (Real.toNNReal t) (Real.toNNReal_pos.mpr ht.1)
    (Real.toNNReal_le_iff_le_coe.mpr ht.2) (torusProj v)
  simpa only [Real.coe_toNNReal t ht.1.le, pathwiseResponse, ite_eq_left ht.1,
    ordinaryBandWindow_internal] using he

/-- Internal (#100; C3). The almost-sure smooth terminal-jet limit is the raw response. -/
private theorem ae_ordinaryBand_smooth_internal
    {T : ℝ} (hT : 0 < T) {K : Kernel E} {L : ℝ → (Torus2 → E) → Torus2 → E}
    (hK : IsFundamentalSolOn L T K)
    (hComp : ∀ {s r t : ℝ}, 0 < s → s < r → r < t → t ≤ T → ∀ y x,
      K s y t x = ∫ z, (K r z t x).comp (K s y r z))
    (hBound : ∀ t₀ ∈ Ioc (0 : ℝ) T, ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc t₀ T → δ ≤ t - s → ∀ x y : Torus2, ‖K s y t x‖ ≤ M)
    {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W) :
    ∀ᵐ x ∂P, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Cover => pathwiseResponse (W x)
        (fun s z => a (p.1 - s) • K s z p.1 (torusProj p.2)) p.1)
      (Ioc 0 T ×ˢ univ) := by
  filter_upwards [Proofs.ae_exists_smooth_limit_weightedNoisePathIntegral hW hT hK
    hComp hBound a ha hδ ha₀] with x hx
  obtain ⟨u, hu, hLim⟩ := hx
  refine hu.congr ?_
  intro p hp
  have h := (continuousMultilinearCurryFin0 ℝ (ℝ × Cover) E).continuous.continuousAt.tendsto.comp
    ((hLim p.1 hp.1 0).tendsto_at (x := p) ⟨⟨le_rfl, hp.1.2⟩, hp.2⟩)
  simp only [Function.comp_def, iteratedFDerivWithin_zero_eq_comp,
    LinearIsometryEquiv.apply_symm_apply] at h
  exact (ite_eq_left hp.1.1).trans h.limUnder_eq

/-- Internal (#100; C3). Decode the observed response and return to physical time. -/
private theorem ordinaryBand_decode_internal
    [MeasurableSpace X] {K : X → Kernel E} {cap : X → ℝ≥0} {b : X}
    {L : ℝ → (Torus2 → E) → Torus2 → E} (hK : IsFundamentalSolOn L (cap b) (K b))
    (hT : (cap b : ℝ) ∈ Ioc 0 1)
    {ρ a : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ t ∈ Icc 0 δ, a t = 0)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W)
    (x : Ω) (hx : (b, testedWienerPath W x) ∈ ordinaryBandCauchy_internal K cap ρ a)
    (u : C(Ioc (0 : ℝ) 1 × Torus2, E)) :
    let R (z : Ioc (0 : ℝ) 1 × Torus2) := restartWeightedResponse K cap ρ a
      ((b, Real.toNNReal ((cap b : ℝ) * (z.1 : ℝ)), z.2), testedWienerPath W x)
    (Continuous R → ∀ z, u z = R z) →
    EqOn (fun p : ℝ × Cover => deterministicPairPhysicalPath_internal ⟨cap b, hT⟩
      u p.1 (torusProj p.2))
      (fun p => pathwiseResponse (W x) (fun s z => a (p.1 - s) • K b s z p.1
        (torusProj p.2)) p.1) (Ioc 0 (cap b : ℝ) ×ˢ univ) := by
  intro R hu
  let U := Ioc (0 : ℝ) 1
  have hNorm (t : U) : (cap b : ℝ) * (t : ℝ) ∈ Ioc 0 (cap b : ℝ) :=
    ⟨mul_pos hT.1 t.2.1, mul_le_of_le_one_right hT.1.le t.2.2⟩
  have hLift : Continuous (fun p : U × Cover => R (p.1, torusProj p.2)) := by
    have h := ordinaryBand_continuous_internal hK hρ ha hδ ha₀ x hx hW
    have hf : Continuous (fun p : U × Cover => ((cap b : ℝ) * (p.1 : ℝ), p.2)) :=
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
    have hLf : Continuous (fun p : U × Cover => limUnder (𝓝[>] (0 : ℝ))
        (fun r => ordinaryBandWindow_internal (K b) a (W x) r
          ((cap b : ℝ) * (p.1 : ℝ), p.2))) :=
      h.comp_continuous hf (fun p => ⟨hNorm p.1, mem_univ _⟩)
    refine hLf.congr ?_
    intro p
    exact (ordinaryBand_real_internal hK hρ ha hδ ha₀ hW x hx _
      (hNorm p.1) p.2).symm
  have hQuot := (IsOpenQuotientMap.id (X := U)).prodMap torusProj_isOpenQuotientMap
  have hCont : Continuous (R) := hQuot.continuous_comp_iff.mp hLift
  intro p hp
  have hd : p.1 / (cap b : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hp.1.1 hT.1,
    (div_le_one hT.1).mpr hp.1.2⟩
  change deterministicPairPhysicalPath_internal ⟨cap b, hT⟩ u p.1 (torusProj p.2) = _
  simp only [deterministicPairPhysicalPath_internal, dite_eq_left hd]
  rw [hu hCont (⟨p.1 / (cap b : ℝ), hd⟩, torusProj p.2)]
  have ht : (cap b : ℝ) * (p.1 / (cap b : ℝ)) = p.1 := by
    rw [mul_comm, div_mul_cancel₀ _ hT.1.ne']
  change restartWeightedResponse K cap ρ a
    ((b, Real.toNNReal ((cap b : ℝ) * (p.1 / (cap b : ℝ))), torusProj p.2), _) = _
  rw [ht, ordinaryBand_point_internal hK hρ ha hδ ha₀ hW x hx _
    (Real.toNNReal_pos.mpr hp.1.1)
    (Real.toNNReal_le_iff_le_coe.mpr hp.1.2), Real.coe_toNNReal _ hp.1.1.le]

/-- Internal (#100; C3). Realize the measured response in the continuous path space
on the Cauchy event. -/
private theorem exists_decodedBand_internal [mX : MeasurableSpace X]
    (cap : X → ℝ≥0) (K : X → Kernel E)
    (hcap : Measurable[mX] cap) (hT : ∀ b, (cap b : ℝ) ∈ Ioc 0 1)
    (hKm : Measurable[_, borel (E →L[ℝ] E)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      K p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    {L : X → ℝ → (Torus2 → E) → Torus2 → E}
    (hK : ∀ b, IsFundamentalSolOn (L b) (cap b) (K b))
    {ρ a : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0) :
    let D := X × TestedWienerPath E
    let U := Ioc (0 : ℝ) 1
    ∃ F : D → C(U × Torus2, E), Measurable[_, borel C(U × Torus2, E)] F ∧
      ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
        {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}, IsCylindricalWiener 𝓕 P W →
        ∀ b x, (b, testedWienerPath W x) ∈ ordinaryBandCauchy_internal K cap ρ a →
          EqOn (fun p : ℝ × Cover => deterministicPairPhysicalPath_internal ⟨cap b, hT b⟩
            (F (b, testedWienerPath W x)) p.1 (torusProj p.2))
            (fun p => pathwiseResponse (W x) (fun s z => a (p.1 - s) • K b s z p.1
              (torusProj p.2)) p.1) (Ioc 0 (cap b : ℝ) ×ˢ univ) := by
  intro D U
  let : LocallyCompactSpace U := isLocallyClosed_Ioc.locallyCompactSpace
  let R (p : D) (z : U × Torus2) := restartWeightedResponse K cap ρ a
    ((p.1, Real.toNNReal ((cap p.1 : ℝ) * (z.1 : ℝ)), z.2), p.2)
  have hRm (z : U × Torus2) : Measurable[mX.prod MeasurableSpace.pi, borel E] (fun p => R p z) :=
    (measurable_restartWeightedResponse hcap hKm hK hρ ha hδ ha₀).comp
      ((measurable_fst.prodMk ((continuous_real_toNNReal.measurable.comp
        ((hcap.comp measurable_fst).coe_nnreal_real.mul_const (z.1 : ℝ))).prodMk
          measurable_const)).prodMk measurable_snd)
  obtain ⟨F, _, hFm, _, hF⟩ := ordinaryDecodeContinuous_internal R hRm
  refine ⟨F, hFm, ?_⟩
  intro Ω mΩ P 𝓕 W hW b x hx
  exact ordinaryBand_decode_internal (hK b) (hT b) hρ ha hδ ha₀ hW x hx _
    (fun h => (hF (b, testedWienerPath W x) h).2)

omit [FiniteDimensional ℝ E] in
/-- Internal (#100; C3). Smoothness transfers between a decoded path and its raw response. -/
private theorem ordinaryBandSmooth_iff_internal
    (T : Ioc (0 : ℝ) 1) (F : C(Ioc (0 : ℝ) 1 × Torus2, E)) (f : ℝ × Cover → E)
    (hEq : EqOn (fun p : ℝ × Cover =>
      deterministicPairPhysicalPath_internal T F p.1 (torusProj p.2)) f
      (Ioc 0 (T : ℝ) ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover =>
      deterministicPairPhysicalPath_internal ⟨1, zero_lt_one, le_rfl⟩ F p.1 (torusProj p.2))
      (Ioc 0 1 ×ˢ univ) ↔ ContDiffOn ℝ (⊤ : ℕ∞) f (Ioc 0 (T : ℝ) ×ˢ univ) :=
  (deterministicPairSmooth_iff_internal T F).symm.trans
    ⟨fun h => h.congr hEq.symm, fun h => h.congr hEq⟩

/-- Internal (#100; C3). A joint event verifies both the raw value and smoothness of a
regulated response on every positive terminal time of the prepared slab. -/
theorem exists_joint_ordinaryBand_internal [mX : MeasurableSpace X]
    (cap : X → ℝ≥0) (K : X → Kernel E)
    (hcap : Measurable[mX] cap) (hT : ∀ b, (cap b : ℝ) ∈ Ioc 0 1)
    (hKm : Measurable[_, borel (E →L[ℝ] E)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      K p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    {L : X → ℝ → (Torus2 → E) → Torus2 → E}
    (hK : ∀ b, IsFundamentalSolOn (L b) (cap b) (K b))
    (hComp : ∀ b {s r t : ℝ}, 0 < s → s < r → r < t → t ≤ cap b → ∀ y x,
      K b s y t x = ∫ z, (K b r z t x).comp (K b s y r z))
    (hBound : ∀ b, ∀ t₀ ∈ Ioc (0 : ℝ) (cap b : ℝ), ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc t₀ (cap b : ℝ) → δ ≤ t - s →
        ∀ x y : Torus2, ‖K b s y t x‖ ≤ M)
    {ρ a : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0) :
    ∃ G : Set (X × TestedWienerPath E), MeasurableSet G ∧
      (∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual E),
        IsCylindricalWiener 𝓕 P W → ∀ b, ∀ᵐ x ∂P, (b, testedWienerPath W x) ∈ G) ∧
      ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
        {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}, IsCylindricalWiener 𝓕 P W →
        ∀ b x, (b, testedWienerPath W x) ∈ G →
          let f (t : ℝ) (y : Torus2) :=
            pathwiseResponse (W x) (fun s z => a (t - s) • K b s z t y) t
          ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => f p.1 (torusProj p.2))
            (Ioc 0 (cap b : ℝ) ×ˢ univ) ∧
          ∀ t : ℝ≥0, 0 < t → t ≤ cap b → ∀ y,
            restartWeightedResponse K cap ρ a ((b, t, y), testedWienerPath W x) = f t y := by
  obtain ⟨F, hFm, hDecode⟩ := exists_decodedBand_internal cap K hcap hT hKm hK hρ ha hδ ha₀
  let U := Ioc (0 : ℝ) 1
  let cap' (b : X) : U := ⟨cap b, hT b⟩
  let C := ordinaryBandCauchy_internal K cap ρ a
  let A : Set C(U × Torus2, E) := {u | ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : ℝ × Cover => deterministicPairPhysicalPath_internal
      ⟨1, zero_lt_one, le_rfl⟩ u p.1 (torusProj p.2)) (U ×ˢ univ)}
  have hC : MeasurableSet C := measurableSet_ordinaryBandCauchy_internal hcap hKm hK hρ ha hδ ha₀
  have hAm : MeasurableSet[borel C(U × Torus2, E)] A :=
    measurableSet_deterministicPairSmooth_internal
  refine ⟨C ∩ F ⁻¹' A, hC.inter (hAm.preimage hFm), ?_, ?_⟩
  · intro Ω mΩ P hP 𝓕 W hW b
    filter_upwards [ae_ordinaryBandCauchy_internal hW K cap b (hT b).1 (hK b)
      (hComp b) (hBound b) hρ ha hδ ha₀,
      ae_ordinaryBand_smooth_internal (hT b).1 (hK b)
        (hComp b) (hBound b) ha hδ ha₀ hW] with x hx hRaw
    have hs := (ordinaryBandSmooth_iff_internal (cap' b) (F (b, testedWienerPath W x))
      _ (hDecode hW b x hx)).2 hRaw
    exact ⟨hx, hs⟩
  · intro Ω mΩ P 𝓕 W hW b x hx
    have hs := (ordinaryBandSmooth_iff_internal (cap' b) (F (b, testedWienerPath W x))
      _ (hDecode hW b x hx.1)).1 hx.2
    exact ⟨hs, ordinaryBand_point_internal (hK b) hρ ha hδ ha₀ hW x hx.1⟩

end BandWindows

section PreparedBands

open CertificateSize (Field)

variable {n : ℕ} {𝔤 V X : Type*} [mX : MeasurableSpace X]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Path" => TestedWienerPath
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
local notation "Cover" => (Fin 2 → ℝ)

/-- Internal (#100; C3). Read a component band on the joint tested path. -/
private noncomputable def ordinaryReadBand_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ι : E → Noise) (F : (X × ℝ≥0 × Torus2) × Path E → E)
    (hF : Measurable[_, borel E] F)
    (hC : ∀ b t y (x x' : Path E),
      (∀ i : ℝ≥0 × testFunctions × E, i.1 ≤ t → x i = x' i) →
      F ((b, t, y), x) = F ((b, t, y), x')) : Field X Noise E where
  value q t y := F ((q.1, Real.toNNReal t, y), restartResponseRead ι q.2)
  measured := hF.comp (Measurable.prodMk (measurable_fst.fst.prodMk
    ((continuous_real_toNNReal.measurable.comp measurable_snd.fst).prodMk measurable_snd.snd))
    ((measurable_restartResponseRead ι).comp measurable_fst.snd))
  causal b _x _x' _r h t ht := funext fun y =>
    hC b (Real.toNNReal t) y _ _ fun i hi =>
      h (i.1, i.2.1, ι i.2.2) (hi.trans (Real.toNNReal_le_iff_le_coe.mpr ht.2))

/-- Internal (#100; C3). A heat envelope gives a uniform positive-lag bound. -/
private theorem ordinaryBand_gapBound_internal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

/-- Internal (#100; C3). All connection and Higgs bands have jointly measurable, causal
fields and a common full-measure event of exact values and smoothness. -/
theorem exists_joint_ordinaryCutoffBands_internal
    (S : YMHSetting n 𝔤 V) (ϰ : ℝ) (hκ : kappaOf ϰ < 1) {χ ρ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (cap : X → ℝ≥0) (hcap : Measurable[mX, NNReal.measurableSpace] cap)
    (hShort : ∀ b, 0 < cap b ∧ (cap b : ℝ) ≤ 1 / 128)
    (z : X → Split 𝔤 V) (d : X → Prepared S) (hPrep : ∀ b, IsPrepared S ϰ (cap b) (z b) (d b))
    (hqm : Measurable[_, borel (Conn →L[ℝ] Conn)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).q p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (hpm : Measurable[_, borel (V →L[ℝ] V)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).p p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    ∃ A : ℕ → ℕ → Field X Noise Conn, ∃ H : ℕ → ℕ → Field X Noise V,
      ∃ E : Set (X × Path Noise), MeasurableSet E ∧ WienerFull.{uLaw, _, _, _} E ∧
      ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
        {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}, IsCylindricalWiener 𝓕 P W →
        ∀ b sample, (b, testedWienerPath W sample) ∈ E → ∀ m j,
          let a := cutoffLinearConn (d b).q χ ρ (W sample) m j
          let h := cutoffLinearHiggs (d b).p χ ρ (W sample) m j
          EqOn ((A m j).value (b, testedWienerPath W sample)) a (Ioc 0 (cap b : ℝ)) ∧
          EqOn ((H m j).value (b, testedWienerPath W sample)) h (Ioc 0 (cap b : ℝ)) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (fun v : ℝ × Cover => a v.1 (torusProj v.2))
            (Ioc 0 (cap b : ℝ) ×ˢ univ) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (fun v : ℝ × Cover => h v.1 (torusProj v.2))
            (Ioc 0 (cap b : ℝ) ×ˢ univ) := by
  have hData (b : X) : IsInitialClassFlow S (kappaOf ϰ) (cap b) (d b).A₀ (d b).B ∧
      IsCovHeatKernelCurv S S.bracket (cap b) (d b).B (d b).q ∧
      IsCovHeatKernel (higgsAct S) (cap b) (d b).B (d b).p := by
    obtain ⟨_, _, _, _, _, _, _, _, hf, _, _, _, _, _, _, hq, _, hp⟩ := hPrep b
    exact ⟨hf, hq, hp⟩
  have hQ (b : X) :
      IsFundamentalSolOn (fun t => covLapCurv S S.bracket ((d b).B t)) (cap b) (d b).q :=
    (hData b).2.1
  have hP (b : X) :
      IsFundamentalSolOn (fun t => covLap (higgsAct S) ((d b).B t)) (cap b) (d b).p :=
    (hData b).2.2
  have hFlow (b : X) : IsYMFlowOn S (Ioc 0 (cap b : ℝ)) (d b).B := (hData b).1.1.2.1
  have hCQ (b : X) {s r t : ℝ} (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ cap b) (y x) :
      (d b).q s y t x = ∫ z, ((d b).q r z t x).comp ((d b).q s y r z) :=
    Proofs.isCovHeatKernelCurv_bracket_comp S (hFlow b) (hData b).2.1 hs hsr hrt ht y x
  have hCP (b : X) {s r t : ℝ} (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ cap b) (y x) :
      (d b).p s y t x = ∫ z, ((d b).p r z t x).comp ((d b).p s y r z) := by
    refine Proofs.isCovHeatKernel_comp (higgsAct S) S.inner_rhoStar_left
      (hData b).2.2 hs hsr hrt ht ?_ y x
    exact (hFlow b).1.mono (fun _ hz => ⟨⟨(hs.trans hsr).trans_le hz.1.1, hz.1.2⟩, hz.2⟩)
  have hT₁ (b : X) : (cap b : ℝ) ≤ 1 := (hShort b).2.trans (by norm_num)
  have hBQ (b : X) : ∀ b₀ ∈ Ioc (0 : ℝ) (cap b : ℝ), ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b₀ (cap b : ℝ) → δ ≤ t - s →
        ∀ x y : Torus2, ‖(d b).q s y t x‖ ≤ M := by
    obtain ⟨G, hG⟩ := (hData b).1.exists_norm_isCovHeatKernelCurv_le_uniform hκ (hData b).2.1
    exact ordinaryBand_gapBound_internal (hT₁ b) G.coe_nonneg
      (fun hs hst ht y x => hG _ _ hs hst ht y x)
  have hBP (b : X) := ordinaryBand_gapBound_internal (K := (d b).p) (G := 1) (hT₁ b) zero_le_one
    (fun {s t} hs hst ht y x => by
      simpa only [one_mul] using
        Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew (higgsAct S) S.inner_rhoStar_left
          (hData b).2.2 hs hst ht (fun r hr => contDiff_torusLift_slice (f := (d b).B)
            ((hFlow b).1.of_le (by simp)) ⟨hs.trans hr.1, hr.2.le.trans ht⟩) y x)
  let a (m j : ℕ) (u : ℝ) := rhoEps ρ ((2 : ℝ) ^ m)⁻¹ u * dyadicCutoffN χ ((2 : ℝ) ^ j) u
  let Δ (m : ℕ) := (((2 : ℝ) ^ m)⁻¹) ^ 2
  have hΔ (m : ℕ) : 0 < Δ m := by dsimp [Δ]; positivity
  have ha (m j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a m j) :=
    (hρ.1.comp (contDiff_const.mul contDiff_id)).mul
      (hχ.1.comp (contDiff_const.mul contDiff_id))
  have ha₀ (m j : ℕ) : ∀ u ∈ Icc 0 (Δ m), a m j u = 0 := by
    intro u hu
    dsimp only [a]
    rw [rhoEps_eq_zero_of_mem_Icc_lag hρ (by positivity) hu, zero_mul]
  have hUnit (b : X) : (cap b : ℝ) ∈ Ioc 0 1 :=
    ⟨NNReal.coe_pos.mpr (hShort b).1, hT₁ b⟩
  choose G₁ hG₁ hFull₁ hRep₁ using fun m j : ℕ =>
    exists_joint_ordinaryBand_internal.{uLaw} cap (fun b => (d b).q) hcap hUnit
      hqm hQ hCQ hBQ hρ (ha m j) (hΔ m) (ha₀ m j)
  choose G₂ hG₂ hFull₂ hRep₂ using fun m j : ℕ =>
    exists_joint_ordinaryBand_internal.{uLaw} cap (fun b => (d b).p) hcap hUnit
      hpm hP hCP hBP hρ (ha m j) (hΔ m) (ha₀ m j)
  let f (q : X × Path Noise) := (q.1, restartResponseRead (connectionNoiseEmbedding (V := V)) q.2)
  let g (q : X × Path Noise) := (q.1, restartResponseRead (higgsNoiseEmbedding (𝔤 := 𝔤)) q.2)
  let E : Set (X × Path Noise) := ⋂ m : ℕ, ⋂ j : ℕ, f ⁻¹' G₁ m j ∩ g ⁻¹' G₂ m j
  let A (m j : ℕ) : Field X Noise Conn := ordinaryReadBand_internal
    (connectionNoiseEmbedding (V := V))
    (restartWeightedResponse (fun b => (d b).q) cap ρ (a m j))
    (measurable_restartWeightedResponse hcap hqm hQ hρ (ha m j) (hΔ m) (ha₀ m j))
    (fun b t y _ _ => restartWeightedResponse_congr _ cap ρ (a m j) (b, t, y))
  let H (m j : ℕ) : Field X Noise V := ordinaryReadBand_internal
    (higgsNoiseEmbedding (𝔤 := 𝔤))
    (restartWeightedResponse (fun b => (d b).p) cap ρ (a m j))
    (measurable_restartWeightedResponse hcap hpm hP hρ (ha m j) (hΔ m) (ha₀ m j))
    (fun b t y _ _ => restartWeightedResponse_congr _ cap ρ (a m j) (b, t, y))
  have haRead {Ω : Type uLaw} (W : Ω → ℝ → TestDual Noise) (sample : Ω) :
      restartResponseRead (connectionNoiseEmbedding (V := V))
      (testedWienerPath W sample) = testedWienerPath (fun s t => noiseConn (W s t)) sample := by
    funext i
    change inner ℝ (W sample i.1 i.2.1) (WithLp.toLp 2 (i.2.2, (0 : V))) =
      inner ℝ (W sample i.1 i.2.1).fst i.2.2
    simp only [WithLp.prod_inner_apply, inner_zero_right, add_zero, WithLp.fst]
  have hhRead {Ω : Type uLaw} (W : Ω → ℝ → TestDual Noise) (sample : Ω) :
      restartResponseRead (higgsNoiseEmbedding (𝔤 := 𝔤))
      (testedWienerPath W sample) = testedWienerPath (fun s t => noiseHiggs (W s t)) sample := by
    funext i
    change inner ℝ (W sample i.1 i.2.1) (WithLp.toLp 2 ((0 : Conn), i.2.2)) =
      inner ℝ (W sample i.1 i.2.1).snd i.2.2
    simp only [WithLp.prod_inner_apply, inner_zero_right, zero_add, WithLp.snd]
  refine ⟨A, H, E, ?_, ?_, ?_⟩
  · have hf : Measurable f := measurable_fst.prodMk
      ((measurable_restartResponseRead _).comp measurable_snd)
    have hg : Measurable g := measurable_fst.prodMk
      ((measurable_restartResponseRead _).comp measurable_snd)
    exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun j =>
      ((hG₁ m j).preimage hf).inter ((hG₂ m j).preimage hg)
  · intro Ω mΩ P hProb 𝓕 W hW b
    apply (ae_all_iff.2 fun m : ℕ => ae_all_iff.2 fun j : ℕ =>
      (hFull₁ m j P 𝓕 _ hW.noiseConn b).and (hFull₂ m j P 𝓕 _ hW.noiseHiggs b)).mono
    intro x hx
    refine mem_iInter.2 fun m => mem_iInter.2 fun j => ⟨?_, ?_⟩
    · change (b, restartResponseRead _ (testedWienerPath W x)) ∈ G₁ m j
      rw [haRead W x]
      exact (hx m j).1
    · change (b, restartResponseRead _ (testedWienerPath W x)) ∈ G₂ m j
      rw [hhRead W x]
      exact (hx m j).2
  · intro Ω mΩ P 𝓕 W hW b sample hE m j
    obtain ⟨hm₁, hm₂⟩ := mem_iInter.1 (mem_iInter.1 hE m) j
    have h₁ : (b, testedWienerPath (fun s t => noiseConn (W s t)) sample) ∈ G₁ m j := by
      change (b, restartResponseRead _ (testedWienerPath W sample)) ∈ G₁ m j at hm₁
      rwa [haRead W sample] at hm₁
    have h₂ : (b, testedWienerPath (fun s t => noiseHiggs (W s t)) sample) ∈ G₂ m j := by
      change (b, restartResponseRead _ (testedWienerPath W sample)) ∈ G₂ m j at hm₂
      rwa [hhRead W sample] at hm₂
    obtain ⟨hAs, hAe⟩ := hRep₁ m j hW.noiseConn b sample h₁
    obtain ⟨hHs, hHe⟩ := hRep₂ m j hW.noiseHiggs b sample h₂
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      funext y
      simpa only [A, ordinaryReadBand_internal, haRead W sample, Real.coe_toNNReal t ht.1.le,
        cutoffLinearConn, cutoffLinearBlock, a, dyadicKernel, smul_smul] using
        hAe (Real.toNNReal t) (Real.toNNReal_pos.mpr ht.1)
          (Real.toNNReal_le_iff_le_coe.mpr ht.2) y
    · intro t ht
      funext y
      simpa only [H, ordinaryReadBand_internal, hhRead W sample, Real.coe_toNNReal t ht.1.le,
        cutoffLinearHiggs, cutoffLinearBlock, a, dyadicKernel, smul_smul] using
        hHe (Real.toNNReal t) (Real.toNNReal_pos.mpr ht.1)
          (Real.toNNReal_le_iff_le_coe.mpr ht.2) y
    · simpa only [cutoffLinearConn, cutoffLinearBlock, a, dyadicKernel, smul_smul] using hAs
    · simpa only [cutoffLinearHiggs, cutoffLinearBlock, a, dyadicKernel, smul_smul] using hHs

end PreparedBands

section Checkpoints

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Path" => TestedWienerPath Noise

/-- Internal (#100; C3). The H5 approximants give a measurable event of uniform linear
convergence and identify both causal outgoing tests on that event. -/
theorem exists_ordinaryJointLinearTests_internal
    {X : Type*} [mX : MeasurableSpace X] (S : YMHSetting n 𝔤 V) (ϰ : ℝ)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (cap : X → ℝ≥0) (hcap : Measurable[mX] cap)
    (hShort : ∀ b, 0 < cap b ∧ (cap b : ℝ) ≤ 1 / 128)
    (z : X → Split 𝔤 V) (d : X → Prepared S) (hPrep : ∀ b, IsPrepared S ϰ (cap b) (z b) (d b))
    (Bext : X → ℝ → Torus2 → Conn)
    (hB : ∀ b, IsYMFlowOn S (Ioc 0 (2 * (cap b : ℝ))) (Bext b))
    (hBm : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => Bext p.1 p.2.1 p.2.2))
    (hqm : Measurable[_, borel (Conn →L[ℝ] Conn)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).q p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (hpm : Measurable[_, borel (V →L[ℝ] V)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).p p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (hFullLimit : ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
      {W : Ω → ℝ → TestDual Noise}, IsCylindricalWiener 𝓕 P W → ∀ b,
        ∀ᵐ sample ∂P, ∃ U Z, IsLinearLimit ϰ (cap b) χ ρ (d b).q (d b).p (W sample) U Z) :
    ∃ (NA NH : ℝ≥0 → X × Path → ℝ≥0∞) (C : Set (X × Path)),
      (∀ T, Measurable (NA T) ∧ Measurable (NH T)) ∧
      (∀ b (x x' : Path) (T : ℝ≥0),
        (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ T → x i = x' i) →
        NA T (b, x) = NA T (b, x') ∧ NH T (b, x) = NH T (b, x')) ∧
      MeasurableSet C ∧ WienerFull.{uLaw, _, _, _} C ∧
      ∀ {Ω : Type uLaw} (W : Ω → ℝ → TestDual Noise) (sample : Ω) (b : X),
        RegularNoisePath (W sample) → (b, testedWienerPath W sample) ∈ C →
        (∀ m, ContinuousOn (Function.uncurry
          (cutoffLinearSum (cap b) χ ρ (d b).q (d b).p (W sample) m)) (Ioc 0 (cap b : ℝ) ×ˢ univ)) →
        ∃ U Z, IsLinearLimit ϰ (cap b) χ ρ (d b).q (d b).p (W sample) U Z ∧
          ∀ T : ℝ≥0, 0 < T → T ≤ cap b →
            NA T (b, testedWienerPath W sample) = linearConnTest S ϰ (cap b) T (Bext b) U ∧
            NH T (b, testedWienerPath W sample) = linearHiggsTest S ϰ (cap b) T (Bext b) Z := by
  have hData (b : X) : IsInitialClassFlow S (kappaOf ϰ) (cap b) (d b).A₀ (d b).B ∧
      IsCovHeatKernelCurv S S.bracket (cap b) (d b).B (d b).q ∧
      IsCovHeatKernel (higgsAct S) (cap b) (d b).B (d b).p := by
    obtain ⟨_, _, _, _, _, _, _, _, hf, _, _, _, _, _, _, hq, _, hp⟩ := hPrep b
    exact ⟨hf, hq, hp⟩
  obtain ⟨A, H, C, hCm, hMeas, hCausal, hAE, hRep⟩ :=
    measurable_closed_restartResponse_internal_thm S cap (fun b => (d b).B) (fun b => (d b).A₀)
      (fun b => (d b).q) (fun b => (d b).p) ϰ χ ρ hκ (hκ'.trans (by norm_num)) hχ hρ hcap hqm hpm
      (fun b => ⟨(hShort b).1, (hShort b).2, hData b⟩)
  obtain ⟨_, U₀, Z₀, _, _, _, hM, hC, hLim, _⟩ :=
    measurable_causal_closedStep_internal_thm S ϰ χ ρ cap d Bext (fun _ => univ)
      (fun _ => MeasurableSet.univ) (fun _ _ _ _ _ _ _ _ => Iff.rfl)
      A H hMeas (fun b x x' t he m => hCausal m b x x' t he) hcap
  obtain ⟨NA, NH, hNm, hNc, hNeq⟩ :=
    exists_measurable_causal_certificateLinearTests_internal S ϰ hκ hκ' cap hcap
      (fun b => (hShort b).1) Bext hB hBm U₀ Z₀
      (fun t φ => ⟨((hM φ).1.comp (measurable_const.prodMk measurable_id)),
        ((hM φ).2.comp (measurable_const.prodMk measurable_id))⟩) hC
  classical
  let A' (m : ℕ) (t : ℝ≥0) (x : X × Path) := if t = 0 then 0 else A m t x
  let H' (m : ℕ) (t : ℝ≥0) (x : X × Path) := if t = 0 then 0 else H m t x
  let a (x : X × Path) (m : ℕ) (t : ℝ) := A' m t.toNNReal x
  let h (x : X × Path) (m : ℕ) (t : ℝ) := H' m t.toNNReal x
  have hZeroA (x : X × Path) (m : ℕ) : a x m 0 = 0 := by simp [a, A']
  have hZeroH (x : X × Path) (m : ℕ) : h x m 0 = 0 := by simp [h, H']
  let : CompleteSpace Conn := FiniteDimensional.complete ℝ Conn
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hp (x : X × Path) : 0 < (cap x.1 : ℝ) := NNReal.coe_pos.mpr (hShort x.1).1
  have hκ₂ : kappaOf ϰ ≤ 2 := hκ'.le.trans (by norm_num)
  obtain ⟨CA, hCA, hCAe⟩ := CertificateSize.exists_ordinaryLinearCauchyEvent_internal hκ hκ₂
    (cap ∘ Prod.fst) (hcap.comp measurable_fst) hp A' (fun m t φ => by
      by_cases ht : t = 0
      · simpa only [A', ite_eq_left ht, LinearMap.zero_apply] using
          (measurable_const : Measurable[_, borel Conn] (fun _ : X × Path => 0))
      · simpa only [A', ite_eq_right ht, Function.comp_def, id_eq] using
          (hMeas m φ).1.comp (measurable_const.prodMk measurable_id))
  obtain ⟨CH, hCH, hCHe⟩ := CertificateSize.exists_ordinaryLinearCauchyEvent_internal hκ hκ₂
    (cap ∘ Prod.fst) (hcap.comp measurable_fst) hp H' (fun m t φ => by
      by_cases ht : t = 0
      · simpa only [H', ite_eq_left ht, LinearMap.zero_apply] using
          (measurable_const : Measurable[_, borel V] (fun _ : X × Path => 0))
      · simpa only [H', ite_eq_right ht, Function.comp_def, id_eq] using
          (hMeas m φ).2.comp (measurable_const.prodMk measurable_id))
  have hRep' {Ω : Type uLaw} (W : Ω → ℝ → TestDual Noise) (sample : Ω) (b : X)
      (hw : RegularNoisePath (W sample)) (hx : (b, testedWienerPath W sample) ∈ C)
      (m : ℕ) (t : ℝ) (ht : t ∈ Ioc 0 (cap b : ℝ)) :
      let x := (b, testedWienerPath W sample)
      let f := cutoffLinearSum (cap b) χ ρ (d b).q (d b).p (W sample) m
      IsRepresentedBy (a x m t) (fun y => (f t y).fst) ∧
        IsRepresentedBy (h x m t) (fun y => (f t y).snd) := by
    have ht₀ := Real.toNNReal_pos.mpr ht.1
    simpa only [a, h, A', H', ite_eq_right ht₀.ne', Real.coe_toNNReal _ ht.1.le] using
      hRep W sample b hx hw.1 hw.2 m t.toNNReal ht₀ (Real.toNNReal_le_iff_le_coe.mpr ht.2)
  refine ⟨NA, NH, C ∩ (CA ∩ CH), hNm, hNc, hCm.inter (hCA.inter hCH), ?_, ?_⟩
  · intro Ω mΩ P hP 𝓕 W hW b
    filter_upwards [hAE hW b, hFullLimit hW b] with sample hC ⟨U, Z, hLin⟩
    let x := (b, testedWienerPath W sample)
    obtain ⟨hU, hU₀, hZ, hZ₀, A₁, H₁, hApp, hLA, hLH⟩ := hLin
    have hEq (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (cap b : ℝ)) :
        A₁ m t = a x m t ∧ H₁ m t = h x m t := by
      rcases ht.1.eq_or_lt with h₀ | hpos
      · rw [← h₀, hZeroA, hZeroH, (hApp m).1, (hApp m).2.1]
        exact ⟨rfl, rfl⟩
      · have hr := hRep' W sample b ⟨hW.isDistribution_apply sample, hW.continuous sample⟩
          hC m t ⟨hpos, ht.2⟩
        have hh := (hApp m).2.2.2.2 t ⟨hpos, ht.2⟩
        exact ⟨hh.1.testDual_eq hr.1, hh.2.testDual_eq hr.2⟩
    refine ⟨hC, (hCAe x (fun m => CertificateSize.ordinaryContNegHolder_congr_internal
      (fun t ht => (hEq m t ht).1) (hApp m).2.2.1) (hZeroA x)).2
      ⟨U, hU, hU₀, CertificateSize.ordinaryUniformNegHolder_limit_congr_internal
        (fun m t ht => (hEq m t ht).1) hLA⟩, ?_⟩
    exact (hCHe x (fun m => CertificateSize.ordinaryContNegHolder_congr_internal
      (fun t ht => (hEq m t ht).2) (hApp m).2.2.2.1) (hZeroH x)).2
      ⟨Z, hZ, hZ₀, CertificateSize.ordinaryUniformNegHolder_limit_congr_internal
        (fun m t ht => (hEq m t ht).2) hLH⟩
  · intro Ω W sample b hw hx hf
    let x := (b, testedWienerPath W sample)
    let f := cutoffLinearSum (cap b) χ ρ (d b).q (d b).p (W sample)
    have hEarly (m : ℕ) (t : ℝ) (ht : t ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2) (y : Torus2) :
        f m t y = 0 := by
      unfold f cutoffLinearSum linSum
      exact Finset.sum_eq_zero fun k _ => by
        simp only [cutoffLinearConn, cutoffLinearHiggs,
          Proofs.CutoffEnhancement.cutoffLinearBlock_eq_zero_of_early _ _ hρ m k ht y,
          map_zero, add_zero]
    have ha (m : ℕ) : IsContNegHolderOn (-kappaOf ϰ) (Icc 0 (cap b : ℝ)) (a x m) :=
      CertificateSize.ordinaryContNegHolder_of_representations_internal
        (f := fun t y => (f m t y).fst) (neg_lt_zero.mpr hκ)
        (by positivity : 0 < (((2 : ℝ) ^ m)⁻¹) ^ 2)
        ((WithLp.prodContinuousLinearEquiv 2 ℝ Conn V).continuous.fst.comp_continuousOn (hf m))
        (fun t ht y => by rw [hEarly m t ht y]; rfl) (hZeroA x m)
        (fun t ht => (hRep' W sample b hw hx.1 m t ht).1)
    have hh (m : ℕ) : IsContNegHolderOn (-kappaOf ϰ) (Icc 0 (cap b : ℝ)) (h x m) :=
      CertificateSize.ordinaryContNegHolder_of_representations_internal
        (f := fun t y => (f m t y).snd) (neg_lt_zero.mpr hκ)
        (by positivity : 0 < (((2 : ℝ) ^ m)⁻¹) ^ 2)
        ((WithLp.prodContinuousLinearEquiv 2 ℝ Conn V).continuous.snd.comp_continuousOn (hf m))
        (fun t ht y => by rw [hEarly m t ht y]; rfl) (hZeroH x m)
        (fun t ht => (hRep' W sample b hw hx.1 m t ht).2)
    obtain ⟨U, hU, hU₀, hUA⟩ := (hCAe x ha (hZeroA x)).1 hx.2.1
    obtain ⟨Z, hZ, hZ₀, hZH⟩ := (hCHe x hh (hZeroH x)).1 hx.2.2
    refine ⟨U, Z, ⟨hU, hU₀, hZ, hZ₀, a x, h x, fun m =>
      ⟨hZeroA x m, hZeroH x m, ha m, hh m, hRep' W sample b hw hx.1 m⟩, hUA, hZH⟩, ?_⟩
    intro T hT hTC
    have hSub : Icc (0 : ℝ) (T : ℝ) ⊆ Icc 0 (cap b : ℝ) :=
      Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hTC)
    apply hNeq b _ T U Z hT hTC
      ⟨fun t ht => hU.1 t (hSub ht), fun t ht => (hU.2 t (hSub ht)).mono_left
        (nhdsWithin_mono _ hSub)⟩
      ⟨fun t ht => hZ.1 t (hSub ht), fun t ht => (hZ.2 t (hSub ht)).mono_left
        (nhdsWithin_mono _ hSub)⟩
    intro t ht
    have htcc := hSub (Ioc_subset_Icc_self ht)
    have ht₀ := (Real.toNNReal_pos.mpr ht.1).ne'
    apply hLim b _ t.toNNReal (U t) (Z t) (hU.1 _ htcc) (hZ.1 _ htcc)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUA (fun _ => zero_le)
        (fun m => by simpa only [a, A', ite_eq_right ht₀, Function.comp_def, x] using
          (le_iSup₂_of_le t htcc le_rfl : negHolderNorm (-kappaOf ϰ) (a x m t - U t) ≤ _))
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hZH (fun _ => zero_le)
        (fun m => by simpa only [h, H', ite_eq_right ht₀, Function.comp_def, x] using
          (le_iSup₂_of_le t htcc le_rfl : negHolderNorm (-kappaOf ϰ) (h x m t - Z t) ≤ _))

/-- Internal (#100; C3). Joint checkpoints and the common cap convergence event needed for
pathwise identification of the attained raw lifetime. -/
@[expose] def ordinaryJointCheckpoints_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∀ ρ ∈ mollifierClass,
    ∀ {X : Type uLaw} [mX : MeasurableSpace X] (T : X → ℝ≥0), Measurable[mX] T →
      (∀ b, (T b : ℝ) ∈ Ioc 0 T₀) →
      ∀ (z : X → Split 𝔤 V) (d : X → Prepared S) (Bext : X → ℝ → Torus2 → Conn),
        (∀ b, IsCapPreparation S C₀ ϰ (T b) (z b) (d b) (Bext b)) →
        MeasurablePreparation S d Bext →
        ∃ (G : ℚ → Set (X × Path)) (E : Set (X × Path)),
          (∀ q, MeasurableSet (G q)) ∧
          (∀ b x x' (r : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ r → x i = x' i) →
            ∀ q : ℚ, 0 < q → (q : ℝ) ≤ r → ((b, x) ∈ G q ↔ (b, x') ∈ G q)) ∧
          MeasurableSet E ∧ WienerFull.{uLaw, _, _, uLaw} E ∧
          ∀ {Ω : Type uLaw} (W : Ω → ℝ → TestDual Noise) (x : Ω) (b : X),
            RegularNoisePath (W x) → (b, testedWienerPath W x) ∈ E →
            (∀ q : ℚ, 0 < q → (q : ℝ) ≤ T b →
              ((b, testedWienerPath W x) ∈ G q ↔
                certifiedAt S ϰ (T b) (Real.toNNReal q) χ ρ (d b) (Bext b) (W x))) ∧
            (sizeAt S ϰ (T b) χ ρ (d b) (W x) < ⊤ ∧
              ∃ U Z, IsLinearLimit ϰ (T b) χ ρ (d b).q (d b).p (W x) U Z ∧
                Tendsto (distanceAt S ϰ (T b) χ ρ (d b) (W x)) atTop (𝓝 0))

/-- Internal (#100; C3). Joint checkpoints give the stopped raw lifetime conclusion by
transferring on their common full-measure event. -/
theorem universalLifetimeAtSmallCap_of_jointCheckpoints_internal (S : YMHSetting n 𝔤 V)
    (hJoint : ordinaryJointCheckpoints_internal.{uLaw, _, _} S) :
    universalLifetimeAtSmallCap_internal.{uLaw, _, _} S := by
  intro χ hχ
  filter_upwards [exists_ordinaryLifetimeAtVersion_internal S hχ, hJoint χ hχ] with C₀ hV hJ
  filter_upwards [hV, hJ] with ϰ hV hJ
  obtain ⟨T₁, hT₁, c, hc, hV⟩ := hV
  obtain ⟨T₂, hT₂, hJ⟩ := hJ
  have hMin : min T₁ T₂ ∈ Ioc (0 : ℝ) (1 / 128) :=
    ⟨lt_min hT₁.1 hT₂.1, (min_le_left ..).trans hT₁.2⟩
  refine ⟨_, hMin, c, hc, ?_⟩
  intro ρ hρ a ε δ γ₀ hε _hδ Ω mΩ P hP 𝓕 hRC W hW hComplete σ hσ hfin b hb T hT d Bext hPrep hMd
  have hTm : Measurable[hσ.measurableSpace] T := (measurable_stateCap_internal S hε.le).comp hb
  have hid : Measurable[hσ.measurableSpace, hσ.measurableSpace] (id : Ω → Ω) :=
    @measurable_id Ω hσ.measurableSpace
  obtain ⟨D, hDm, hFixed, hStop, hPos, hTail⟩ :=
    hV ρ hρ (mX := hσ.measurableSpace) T hTm
      (fun x => ⟨(hT x).1, (hT x).2.trans (min_le_left ..)⟩) _ d Bext hPrep hMd
      P 𝓕 W hW σ hσ hfin id hid
  obtain ⟨G, E, hG, hGc, hEm, hEf, hE⟩ := hJ ρ hρ (mX := hσ.measurableSpace) T hTm
    (fun x => ⟨(hT x).1, (hT x).2.trans (min_le_right ..)⟩) _ d Bext hPrep hMd
  have hStep : measurable_causal_closedStep_internal S :=
    measurable_causal_closedStep_internal_thm S
  obtain ⟨D', _, _, hD'm, _, _, _, _, _, hD'⟩ := @hStep Ω hσ.measurableSpace
    ϰ χ ρ T d Bext G hG hGc (fun _ _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ => ⟨measurable_const, measurable_const⟩)
    (fun _ _ _ _ _ _ => ⟨rfl, rfl⟩) hTm
  have hIdentify {Z : Type uLaw} (U : Z → ℝ → TestDual Noise) (x : Z) (y : Ω)
      (hReg : RegularNoisePath (U x)) (hy : (y, testedWienerPath U x) ∈ E) :
      let τ := ordinaryLifetime S ϰ (T y) χ ρ (d y) (Bext y) (U x)
      D' (y, testedWienerPath U x) = τ ∧
        (0 < τ → certifiedAt S ϰ (T y) τ χ ρ (d y) (Bext y) (U x)) := by
    obtain ⟨hGrep, hCap⟩ := hE U x y hReg hy
    obtain ⟨hDown, hAttain⟩ := certifiedAt_mono_and_closed_of_finite_cap_internal S
      ((hT y).2.trans hMin.2) hχ (hPrep y).1 (hPrep y).2.2.1 (Or.inr hCap)
    exact ⟨hD' y (U x) (testedWienerPath U x) hGrep hDown, hAttain⟩
  let E' : Set (Ω × Path) := E ∩ {p | D p = D' p}
  have hE'm : MeasurableSet[(hσ.measurableSpace.prod MeasurableSpace.pi)] E' :=
    hEm.inter (measurableSet_eq_fun hDm hD'm)
  have hE' (y : Ω) : ∀ᵐ x ∂P, (y, testedWienerPath W x) ∈ E' := by
    filter_upwards [hEf P 𝓕 W hW y, hFixed y] with x hx hD
    exact ⟨hx, hD.1.trans (hIdentify W x y ⟨hW.isDistribution_apply x, hW.continuous x⟩ hx).1.symm⟩
  have hSec (y : Ω) : MeasurableSet ((Prod.mk y) ⁻¹' E') := by
    let : MeasurableSpace Ω := hσ.measurableSpace
    exact hE'm.preimage measurable_prodMk_left
  have hShift := @IsCylindricalWiener.ae_ordinaryRestart_mem_of_ae_ae Ω Noise Ω mΩ
    _ _ _ hσ.measurableSpace 𝓕 P W σ id hW hP hσ hfin hid E' hE'm
    (Eventually.of_forall fun y => (ae_map_iff hW.measurable_testedWienerPath.aemeasurable
      (hSec y)).2 (hE' y))
  refine lifetimeAtConclusion_of_version_internal (c := c) hσ hComplete hTm hStop hPos hTail ?_
  filter_upwards [hShift] with x hx
  have h := hIdentify (shiftNoise W σ) x x
    ⟨hW.isDistribution_shiftNoise σ x, hW.continuous_shiftNoise σ x⟩ hx.1
  exact ⟨hx.2.trans h.1, h.2⟩

end Checkpoints

end YangMillsGlobal

end
