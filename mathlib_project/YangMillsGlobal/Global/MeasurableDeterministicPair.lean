/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section5.DeterministicSystemExistence
public import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.Frozen.Section5.DeterministicSystemUniqueness
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Gauge.NegHolderCompleteness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-! # Measurable deterministic pair -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#100; H7 deterministic pair). There is a finite-continuity solution at
the full cap with a strong represented Higgs trace and the original smallness constant. -/
theorem eventually_exists_deterministicPair_finite_with_trace_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∃ c₁ ∈ Ioc (0 : ℝ) 1,
        ∀ {T : ℝ}, T ∈ Ioc 0 1 →
        ∀ {A₀ : TestDual Conn} {B : ℝ → Torus2 → Conn},
        IsDeterministicBackground S κ T A₀ B →
        ∀ {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
        IsHiggsDataSplit r H₀ h₀ Hrough₀ →
        deterministicSmallness S C₀ κ r T B h₀ Hrough₀ ≤ ENNReal.ofReal c₁ →
        ∃ (C : ℝ → Torus2 → Conn) (H : ℝ → Torus2 → V),
          IsDeterministicSystemSol S T B C H H₀ ∧
          deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
          deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ ∧
          ∃ W : ℝ → TestDual V, IsContNegHolderOn (-κ) (Icc 0 T) W ∧ W 0 = H₀ ∧
            ∀ t ∈ Ioc 0 T, IsRepresentedBy (W t) (H t) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), exists_deterministicSystemSol_with_estimates S]
    with C₀ hC₀ hExists
  filter_upwards [hExists] with ϰ hExists
  dsimp only at hExists ⊢
  obtain ⟨c₁, hc₁, K, _, hExists⟩ := hExists
  refine ⟨c₁, hc₁, ?_⟩
  intro T hT A₀ B hBg H₀ Hrough₀ h₀ hSplit hSmall
  obtain ⟨C, H, hSol, _, hTrace, hCN, hHN, _⟩ := hExists hT.1 hT.2 hBg hSplit hSmall
  obtain ⟨hCfin, hHfin⟩ :=
    Proofs.deterministicSystem_estimate_rhs_lt_top (K := K) hC₀ hT.1 hSmall
  exact ⟨C, H, hSol, hCN.trans_lt hCfin, hHN.trans_lt hHfin, hTrace⟩

local notation "UnitTimes" => Ioc (0 : ℝ) 1
local notation "SlabPath(" E ")" => C(UnitTimes × Torus2, E)
local notation "Modes" => Fin 2 → ℤ

/-- Internal (#100; H7 deterministic pair). The fixed normalized time interval is
locally compact, including its terminal point. -/
private local instance deterministicPairUnitTimesLocallyCompact : LocallyCompactSpace UnitTimes :=
  isLocallyClosed_Ioc.locallyCompactSpace

/-- Internal (#100; H7 deterministic pair). Uniform convergence to zero through
positive times on the normalized slab is a Borel condition. -/
theorem measurableSet_deterministicPair_uniformZeroTrace_internal {E : Type*}
    [NormedAddCommGroup E] :
    MeasurableSet[borel SlabPath(E)]
      {u | Tendsto (fun s : ℝ => ⨆ (hs : s ∈ UnitTimes) (y : Torus2), ‖u (⟨s, hs⟩, y)‖ₑ)
        (𝓝[>] (0 : ℝ)) (𝓝 0)} := by
  let a (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have ha (j : ℕ) : 0 < a j := by dsimp [a]; positivity
  let K (n m : ℕ) (s : UnitTimes) (y : Torus2) :=
    {u : SlabPath(E) | (s : ℝ) < a m → ‖u (s, y)‖ₑ ≤ ENNReal.ofReal (a n)}
  have hK (n m : ℕ) (s : UnitTimes) (y : Torus2) : IsClosed (K n m s y) := by
    by_cases h : (s : ℝ) < a m
    · simpa only [K, h, true_implies] using
        isClosed_le ((continuous_eval_const (s, y) : Continuous (fun u : SlabPath(E) =>
          u (s, y))).enorm) (continuous_const (y := ENNReal.ofReal (a n)))
    · simp [K, h]
  rw [show {u : SlabPath(E) | Tendsto
      (fun s : ℝ => ⨆ (hs : s ∈ UnitTimes) (y : Torus2), ‖u (⟨s, hs⟩, y)‖ₑ)
      (𝓝[>] (0 : ℝ)) (𝓝 0)} = ⋂ n, ⋃ m, ⋂ s, ⋂ y, K n m s y from ?_]
  · let : MeasurableSpace SlabPath(E) := borel SlabPath(E)
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
      (isClosed_iInter fun s => isClosed_iInter fun y => hK n m s y).measurableSet
  ext u
  simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, K]
  rw [ENNReal.tendsto_nhds_zero]
  constructor
  · intro h n
    obtain ⟨δ, hδ, hgood⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (h _ (ENNReal.ofReal_pos.mpr (ha n)))
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨m, fun s y hs => ?_⟩
    have hb : (⨆ (hr : (s : ℝ) ∈ UnitTimes) (x : Torus2), ‖u (⟨s, hr⟩, x)‖ₑ) ≤
        ENNReal.ofReal (a n) := hgood ⟨s.2.1, hs.trans hm⟩
    exact (le_iSup_of_le s.2 (le_iSup (fun x : Torus2 => ‖u (s, x)‖ₑ) y)).trans hb
  · intro h ε hε
    obtain ⟨e, _, he, heε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.ofReal_pos.mp he)
    obtain ⟨m, hm⟩ := h n
    refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨a m, ha m, fun s hs => ?_⟩
    exact ((iSup₂_le fun hs' y => hm ⟨s, hs'⟩ y hs.2).trans_lt
      ((ENNReal.ofReal_le_ofReal hn.le).trans_lt heε)).le

/-- Internal (#100; H7 deterministic pair). In the topology of continuous torus
fields a negative Hölder sublevel is the intersection of closed heat tests. -/
private theorem isClosed_deterministicPair_negHolderSublevel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {α : ℝ} (hα : α < 0)
    (ε : ℝ≥0∞) : IsClosed {f : C(Torus2, E) | negHolderNorm α (torusContinuousTestDual f) ≤ ε} := by
  let K (s : UnitTimes) (x : Torus2) := {f : C(Torus2, E) |
    ENNReal.ofReal ((s : ℝ) ^ (-α / 2)) * ‖flatHeatEvolution (Real.toNNReal s) f x‖ₑ ≤ ε}
  rw [show {f : C(Torus2, E) | negHolderNorm α (torusContinuousTestDual f) ≤ ε} =
      ⋂ s : UnitTimes, ⋂ x : Torus2, K s x from ?_]
  · refine isClosed_iInter fun s => isClosed_iInter fun x => isClosed_le ?_ continuous_const
    have hf : Continuous (fun f : C(Torus2, E) => flatHeatEvolution (Real.toNNReal s) f x) :=
      (continuous_eval_const x).comp (flatHeatEvolution (E := E) (Real.toNNReal s)).continuous
    exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp hf.enorm
  · ext f
    simp only [mem_ofPred_eq, mem_iInter, K, negHolderNorm]
    rw [ite_eq_left ⟨hα, isDistribution_torusContinuousTestDual f⟩]
    simp only [iSup_le_iff]
    constructor
    · intro h s x
      rw [flatHeatEvolution_eq_heatFlow s.2.1 f (isRepresentedBy_torusContinuousTestDual f)]
      exact h s s.2 x
    · intro h s hs x
      simpa only [flatHeatEvolution_eq_heatFlow hs.1 f (isRepresentedBy_torusContinuousTestDual f)]
        using h ⟨s, hs⟩ x

/-- Internal (#100; H7 deterministic pair). Pairwise negative Hölder Cauchy bounds
at the initial face form a Borel condition on the normalized path. -/
theorem measurableSet_deterministicPair_negHolderCauchy_internal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {α : ℝ} (hα : α < 0) :
    MeasurableSet[borel SlabPath(E)]
      {u | ∀ n : ℕ, ∃ m : ℕ, ∀ s t : UnitTimes,
        (s : ℝ) < 1 / ((m : ℝ) + 1) → (t : ℝ) < 1 / ((m : ℝ) + 1) →
          negHolderNorm α (torusContinuousTestDual (u.curry s - u.curry t)) ≤
            ENNReal.ofReal (1 / ((n : ℝ) + 1))} := by
  let K (n m : ℕ) (s t : UnitTimes) := {u : SlabPath(E) |
    (s : ℝ) < 1 / ((m : ℝ) + 1) → (t : ℝ) < 1 / ((m : ℝ) + 1) →
      negHolderNorm α (torusContinuousTestDual (u.curry s - u.curry t)) ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1))}
  have hK (n m : ℕ) (s t : UnitTimes) : IsClosed (K n m s t) := by
    by_cases hs : (s : ℝ) < 1 / ((m : ℝ) + 1) <;>
      by_cases ht : (t : ℝ) < 1 / ((m : ℝ) + 1)
    · simp only [K, hs, ht, true_implies]
      let eval (r : UnitTimes) : C(Torus2, UnitTimes × Torus2) :=
        ⟨fun x => (r, x), continuous_const.prodMk continuous_id⟩
      have h (r : UnitTimes) : Continuous (fun u : SlabPath(E) => u.curry r) :=
        ContinuousMap.continuous_precomp (eval r)
      exact (isClosed_deterministicPair_negHolderSublevel hα _).preimage ((h s).sub (h t))
    · simp only [K, ht, false_implies, implies_true, ofPred_true, isClosed_univ]
    · simp only [K, hs, false_implies, ofPred_true, isClosed_univ]
    · simp only [K, hs, false_implies, ofPred_true, isClosed_univ]
  simp_rw [Set.ofPred_forall, Set.ofPred_exists]
  let : MeasurableSpace SlabPath(E) := borel SlabPath(E)
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => ?_
  convert (isClosed_iInter fun s => isClosed_iInter fun t => hK n m s t).measurableSet using 1
  ext u
  simp only [mem_ofPred_eq, mem_iInter, K]

/-- Internal (#100; H7 deterministic pair). Extend a normalized path by zero outside
its physical slab. -/
@[expose] noncomputable def deterministicPairPhysicalPath_internal {E : Type*}
    [TopologicalSpace E] [Zero E] (T : UnitTimes) (u : SlabPath(E)) (t : ℝ) (y : Torus2) : E :=
  if h : t / (T : ℝ) ∈ UnitTimes then u (⟨t / (T : ℝ), h⟩, y) else 0

/-- Internal (#100; H7 deterministic pair). The physical uniform zero trace is
equivalent to the Borel condition on the normalized path. -/
theorem deterministicPair_uniformZeroTrace_iff_internal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : UnitTimes) (u : SlabPath(E)) :
    HasUniformZeroInitialTrace T (deterministicPairPhysicalPath_internal T u) ↔
      Tendsto (fun s : ℝ => ⨆ (hs : s ∈ UnitTimes) (y : Torus2), ‖u (⟨s, hs⟩, y)‖ₑ)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [HasUniformZeroInitialTrace, nhdsWithin_Ioc_eq_nhdsGT T.2.1]
  let F (s : ℝ) := ⨆ (hs : s ∈ UnitTimes) (y : Torus2), ‖u (⟨s, hs⟩, y)‖ₑ
  let G (t : ℝ) := ⨆ y, ‖deterministicPairPhysicalPath_internal T u t y‖ₑ
  have hF (s : ℝ) (hs : s ∈ UnitTimes) : F s = ⨆ y : Torus2, ‖u (⟨s, hs⟩, y)‖ₑ :=
    ciSup_pos hs
  have hG (s : ℝ) (hs : s ∈ UnitTimes) : G ((T : ℝ) * s) = F s := by
    rw [hF s hs]
    simp only [G, deterministicPairPhysicalPath_internal, mul_div_cancel_left₀ _ T.2.1.ne',
      dite_eq_left hs]
  have hMul : Tendsto (fun s : ℝ => (T : ℝ) * s) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Filter.Eventually.mono self_mem_nhdsWithin fun s hs => mul_pos T.2.1 hs⟩
    have hc : Continuous fun s : ℝ => (T : ℝ) * s := continuous_const.mul continuous_id
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hDiv : Tendsto (fun t : ℝ => t / (T : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hc : Continuous fun s : ℝ => s / (T : ℝ) := continuous_id.div_const _
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · exact Filter.Eventually.mono self_mem_nhdsWithin fun t ht => div_pos ht T.2.1
  change Tendsto G (𝓝[>] 0) (𝓝 0) ↔ Tendsto F (𝓝[>] 0) (𝓝 0)
  constructor
  · intro h
    refine (h.comp hMul).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with s hpos hlt
    exact hG s ⟨hpos, hlt.le⟩
  · intro h
    refine (h.comp hDiv).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds T.2.1)] with t hpos hlt
    have h := hG (t / (T : ℝ)) ⟨div_pos hpos T.2.1, (div_le_one T.2.1).2 hlt.le⟩
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ T.2.1.ne'] at h
    exact h.symm

/-- Internal (#100; H7 deterministic pair). A torus path continuous through its
positive terminal face yields a continuous path on the fixed slab. -/
private def normalizeDeterministicPairPath {E : Type*} [TopologicalSpace E]
    (T : UnitTimes) (u : ℝ → Torus2 → E)
    (hu : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Ioc 0 (T : ℝ) ×ˢ univ)) : SlabPath(E) := by
  let s (r : UnitTimes) : Ioc 0 (T : ℝ) :=
    ⟨(T : ℝ) * (r : ℝ), mul_pos T.2.1 r.2.1, mul_le_of_le_one_right T.2.1.le r.2.2⟩
  have hs : Continuous s := (continuous_const.mul continuous_subtype_val).subtype_mk _
  exact ⟨fun p => u ((T : ℝ) * p.1) p.2,
    (continuous_torusLift_slab hu).comp (hs.prodMap continuous_id)⟩

/-- Internal (#100; H7 deterministic pair). Normalizing and evaluating back at a physical
time in the closed-right slab recovers the original spatial slice. -/
private theorem physical_normalizeDeterministicPairPath {E : Type*}
    [TopologicalSpace E] [Zero E] (T : UnitTimes) (u : ℝ → Torus2 → E)
    (hu : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Ioc 0 (T : ℝ) ×ˢ univ)) (t : ℝ) (ht : t ∈ Ioc 0 (T : ℝ)) :
    deterministicPairPhysicalPath_internal T (normalizeDeterministicPairPath T u hu) t = u t := by
  have h : t / (T : ℝ) ∈ UnitTimes :=
    ⟨div_pos ht.1 T.2.1, (div_le_one T.2.1).2 ht.2⟩
  funext y
  simp only [deterministicPairPhysicalPath_internal, dite_eq_left h]
  change u ((T : ℝ) * (t / (T : ℝ))) y = u t y
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ T.2.1.ne']

/-- Internal (#100; H7 deterministic pair). The tested Fourier coordinates of a
distribution determine all of its test evaluations. -/
private theorem deterministicPairTrace_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u v : TestDual E} (hu : IsDistribution u) (hv : IsDistribution v)
    (hc : ∀ k : Modes, u (trigCos k) = v (trigCos k))
    (hs : ∀ k : Modes, u (trigSin k) = v (trigSin k)) : u = v := by
  have hneg : (-1 : ℝ) < 0 := by norm_num
  have hz (t : ℝ) (y : Torus2) : heatFlow t (u - v) y = 0 := by
    simp [heatFlow, LinearMap.sub_apply, hc, hs]
  refine sub_eq_zero.mp ((negHolderNorm_eq_zero_iff hneg).mp ?_)
  simp [negHolderNorm, hneg, hu.sub hv, hz]

/-- Internal (#100; H7 deterministic pair). Positive-slab agreement transfers the
classical solution, including both time-zero traces. -/
private theorem deterministicPairSol_congr (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B B' C C' : ℝ → Torus2 → Conn} {H H' : ℝ → Torus2 → V} {H₀ : TestDual V}
    (hB : EqOn B' B (Ioc 0 T)) (hC : EqOn C' C (Ioc 0 T))
    (hH : EqOn H' H (Ioc 0 T)) (h : IsDeterministicSystemSol S T B C H H₀) :
    IsDeterministicSystemSol S T B' C' H' H₀ := by
  have hnear {t : ℝ} (ht : t ∈ interior (Ioc 0 T)) : Ioc 0 T ∈ 𝓝 t :=
    mem_interior_iff_mem_nhds.mp ht
  obtain ⟨hT, ⟨hCs, hCp⟩, ⟨hHs, hHp⟩, hC₀, hH₀⟩ := h
  refine ⟨hT, ⟨hCs.congr ?_, ?_⟩, ⟨hHs.congr ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    rw [hC hp.1]
  · intro t ht y
    have htm := interior_subset ht
    dsimp only
    rw [hB htm, hC htm, hH htm]
    exact (hCp t ht y).congr_of_eventuallyEq
      (Filter.Eventually.mono (hnear ht) fun s hs => congrFun (hC hs) y)
  · intro p hp
    rw [hH hp.1]
  · intro t ht y
    have htm := interior_subset ht
    dsimp only
    rw [hB htm, hC htm, hH htm]
    exact (hHp t ht y).congr_of_eventuallyEq
      (Filter.Eventually.mono (hnear ht) fun s hs => congrFun (hH hs) y)
  · exact hC₀.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun s hs => by
      dsimp only
      rw [hC hs])
  · intro φ
    exact (hH₀ φ).congr' (Filter.Eventually.mono self_mem_nhdsWithin fun s hs => by
      dsimp only
      rw [hH hs])

/-- Internal (#100; H7 deterministic pair). Positive-slab agreement transfers the
background certificate with its original represented trace. -/
private theorem deterministicPairBackground_congr (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    {B B' : ℝ → Torus2 → Conn} {A₀ : TestDual Conn} (heq : EqOn B' B (Ioc 0 T))
    (hB : IsDeterministicBackground S κ T A₀ B) :
    IsDeterministicBackground S κ T A₀ B' := by
  obtain ⟨⟨hT, ⟨hBs, hBp⟩, W, hW, hW₀, hRep⟩, hF, hDF⟩ := hB
  refine ⟨⟨hT, ⟨hBs.congr ?_, ?_⟩, W, hW, hW₀, ?_⟩, ?_, ?_⟩
  · intro p hp
    rw [heq hp.1]
  · intro t ht y
    rw [heq (interior_subset ht)]
    exact (hBp t ht y).congr_of_eventuallyEq
      (Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp ht) fun s hs => congrFun (heq hs) y)
  · intro t ht
    simpa only [heq ht] using hRep t ht
  · convert hF using 1
    refine iSup_congr fun t => iSup_congr fun ht => ?_
    rw [heq ht]
  · convert hDF using 1
    refine Finset.sum_congr rfl fun i _ => iSup_congr fun t => iSup_congr fun ht => ?_
    rw [heq ht]

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; H7 deterministic pair). Positive-slab agreement transfers the
continuity norm with the same covariant action and time weights. -/
private theorem deterministicPairNorm_congr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {T a : ℝ} {B B' : ℝ → Torus2 → Conn} {u u' : ℝ → Torus2 → E}
    (hB : EqOn B' B (Ioc 0 T)) (hu : EqOn u' u (Ioc 0 T)) :
    deterministicContinuityNorm act B' T a u' = deterministicContinuityNorm act B T a u := by
  unfold deterministicContinuityNorm weightedDerivativeMixedNorm weightedWordMixedNorm
  refine iSup_congr fun j => congrArg List.sum (List.map_congr_left fun w _ => ?_)
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [hB hs, hu hs]

local notation "Physical" => deterministicPairPhysicalPath_internal
local notation "PairData" => UnitTimes × SlabPath(Conn) × (Modes → V) × (Modes → V)
local notation "PairPaths" => SlabPath(Conn) × SlabPath(V)

/-- Internal (#100; H7 deterministic pair). The graph uses the background path and
tested total Higgs datum as coordinates. Its witnesses retain the strong Higgs trace. -/
@[expose] def deterministicPairGraph_internal (S : YMHSetting n 𝔤 V) (κ : ℝ) :
    Set (PairData × PairPaths) :=
  {z |
    let T := z.1.1
    let B := Physical T z.1.2.1
    let C := Physical T z.2.1
    let H := Physical T z.2.2
    (∃ A₀ : TestDual Conn, IsDeterministicBackground S κ T A₀ B) ∧
    ∃ H₀ : TestDual V,
      (∀ k : Modes, H₀ (trigCos k) = z.1.2.2.1 k ∧ H₀ (trigSin k) = z.1.2.2.2 k) ∧
      IsDeterministicSystemSol S T B C H H₀ ∧
      deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
      deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ ∧
      ∃ W : ℝ → TestDual V, IsContNegHolderOn (-κ) (Icc 0 (T : ℝ)) W ∧ W 0 = H₀ ∧
        ∀ t ∈ Ioc 0 (T : ℝ), IsRepresentedBy (W t) (H t)}

/-- Internal (#100; H7 deterministic pair). Sealed uniqueness identifies any two
normalized paths over the same graph data. -/
private theorem eventually_injOn_deterministicPairGraph (S : YMHSetting n 𝔤 V) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      InjOn Prod.fst (deterministicPairGraph_internal S (kappaOf ϰ)) := by
  filter_upwards [deterministicSystemSol_eqOn_of_continuityNorm_lt_top S] with ϰ hUniq
  rintro ⟨d, p⟩ hp ⟨_, q⟩ hq (rfl : d = _)
  rcases hp with ⟨⟨A₀, hB⟩, H₀, hFourier, hp, hCp, hHp, W, hW, hW₀, _⟩
  rcases hq with ⟨_, H₀', hFourier', hq, hCq, hHq, W', hW', hW₀', _⟩
  have h₀ : H₀ = H₀' := deterministicPairTrace_eq
    (hW₀ ▸ (hW.1 0 ⟨le_rfl, d.1.2.1.le⟩).1) (hW₀' ▸ (hW'.1 0 ⟨le_rfl, d.1.2.1.le⟩).1)
    (fun k => (hFourier k).1.trans (hFourier' k).1.symm)
    (fun k => (hFourier k).2.trans (hFourier' k).2.symm)
  rw [← h₀] at hq
  have heq := hUniq d.1.2.1 d.1.2.2 hB hp hq hCp hCq hHp hHq
  refine Prod.ext rfl (Prod.ext (ContinuousMap.ext ?_) (ContinuousMap.ext ?_))
  all_goals
    rintro ⟨s, y⟩
    let t := (d.1 : ℝ) * (s : ℝ)
    have ht : t ∈ Ioc 0 (d.1 : ℝ) :=
      ⟨mul_pos d.1.2.1 s.2.1, mul_le_of_le_one_right d.1.2.1.le s.2.2⟩
    have hts : t / (d.1 : ℝ) = (s : ℝ) := mul_div_cancel_left₀ _ d.1.2.1.ne'
  · have h := congrFun (heq t ht).1 y
    change Physical d.1 p.1 t y = Physical d.1 q.1 t y at h
    simpa [deterministicPairPhysicalPath_internal, hts, s.2] using h
  · have h := congrFun (heq t ht).2 y
    change Physical d.1 p.2 t y = Physical d.1 q.2 t y at h
    simpa [deterministicPairPhysicalPath_internal, hts, s.2] using h

/-- Internal (#100; H7 deterministic pair). A measurable graph with injective data
projection determines a measurable family over any measurable parameter space. -/
private theorem measurable_deterministicPairGraphSection
    {X D U : Type*} [mX : MeasurableSpace X] [mD : MeasurableSpace D] [mU : MeasurableSpace U]
    [StandardBorelSpace (D × U)] [MeasurableSpace.CountablySeparated D]
    {G : Set (D × U)} (hG : MeasurableSet[mD.prod mU] G)
    (hi : InjOn Prod.fst G) {a : X → D} {u : X → U} (ha : Measurable[mX, mD] a)
    (hu : ∀ x, (a x, u x) ∈ G) : Measurable[mX, mU] u := by
  intro A hA
  let W := G ∩ Prod.snd ⁻¹' A
  have hm : MeasurableSet[mD.prod mU] W := hG.inter (measurable_snd hA)
  have hImage := hm.image_of_measurable_injOn measurable_fst (hi.mono inter_subset_left)
  have hEq : u ⁻¹' A = a ⁻¹' (Prod.fst '' W) := by
    ext x
    constructor
    · intro hx
      exact ⟨(a x, u x), ⟨hu x, hx⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzA⟩, hza⟩
      rw [hi hz (hu x) hza] at hzA
      exact hzA
  rw [hEq]
  exact ha hImage

/-- Internal (#100; H7 deterministic pair). Joint evaluation of a measurable normalized
path at moving physical times, with the measurable zero extension. -/
private theorem measurable_deterministicPairPhysicalPath
    {X E : Type*} [mX : MeasurableSpace X] [NormedAddCommGroup E] [mE : MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (T : X → UnitTimes) (u : X → SlabPath(E))
    (hT : Measurable T) (hu : Measurable u) :
    Measurable[_, mE] (fun p : X × ℝ × Torus2 => Physical (T p.1) (u p.1) p.2.1 p.2.2) := by
  let r (p : X × ℝ × Torus2) := p.2.1 / (T p.1 : ℝ)
  have hr : Measurable r := measurable_snd.fst.div
    (measurable_subtype_coe.comp (hT.comp measurable_fst))
  have hs : MeasurableSet {p | r p ∈ UnitTimes} := hr measurableSet_Ioc
  let f : {p | r p ∈ UnitTimes} → E := fun p =>
    u p.val.1 (⟨r p.val, p.property⟩, p.val.2.2)
  have hf : Measurable f := by
    exact continuous_eval.measurable.comp
      (((hu.comp measurable_fst).comp measurable_subtype_coe).prodMk
      (((hr.comp measurable_subtype_coe).subtype_mk).prodMk
        (measurable_snd.snd.comp measurable_subtype_coe)))
  exact hf.dite (g := fun _ => 0) measurable_const hs

/-- Internal (#100; H7 deterministic pair). The fixed-slab graph's measurability
would give the measurable family at the exact cap by sealed existence and uniqueness. -/
theorem measurable_deterministicSystem_of_graph_internal (S : YMHSetting n 𝔤 V)
    (hGraph : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      MeasurableSet[borel (PairData × PairPaths)] (deterministicPairGraph_internal S (kappaOf ϰ))) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∃ c₁ ∈ Ioc (0 : ℝ) 1,
        ∀ {X : Type*} [MeasurableSpace X] (T : X → ℝ) (B : X → ℝ → Torus2 → Conn)
          (A₀ : X → TestDual Conn) (H₀ Hrough₀ : X → TestDual V) (h₀ : X → Torus2 → V),
          Measurable T →
          (∀ x, T x ∈ Ioc 0 1 ∧ IsDeterministicBackground S κ (T x) (A₀ x) (B x) ∧
            IsHiggsDataSplit r (H₀ x) (h₀ x) (Hrough₀ x) ∧
            deterministicSmallness S C₀ κ r (T x) (B x) (h₀ x) (Hrough₀ x) ≤
              ENNReal.ofReal c₁) →
          Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2) →
          (∀ φ, Measurable[_, borel V] (fun x => H₀ x φ) ∧
            Measurable[_, borel V] (fun x => Hrough₀ x φ)) →
          Measurable[_, borel V] (fun p : X × Torus2 => h₀ p.1 p.2) →
          ∃ (C : X → ℝ → Torus2 → Conn) (H : X → ℝ → Torus2 → V),
            (∀ x, IsDeterministicSystemSol S (T x) (B x) (C x) (H x) (H₀ x) ∧
              deterministicContinuityNorm (oneFormAct S.bracket) (B x) (T x) 0 (C x) < ⊤ ∧
              deterministicContinuityNorm (higgsAct S) (B x) (T x) κ (H x) < ⊤) ∧
            Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => C p.1 p.2.1 p.2.2) ∧
            Measurable[_, borel V] (fun p : X × ℝ × Torus2 => H p.1 p.2.1 p.2.2) := by
  filter_upwards [eventually_exists_deterministicPair_finite_with_trace_internal S]
    with C₀ hExists
  filter_upwards [hExists, eventually_injOn_deterministicPairGraph S, hGraph]
    with ϰ hEx hInj hG
  dsimp only at hEx ⊢
  obtain ⟨c₁, hc₁, hPointwise⟩ := hEx
  refine ⟨c₁, hc₁, ?_⟩
  intro X _ T B A₀ H₀ Hrough₀ h₀ hTm hData hBm hHm _hRegm
  let time (x : X) : UnitTimes := ⟨T x, (hData x).1⟩
  have hmTime : Measurable time := hTm.subtype_mk
  let bg (x : X) : SlabPath(Conn) :=
    normalizeDeterministicPairPath (time x) (B x) ((hData x).2.1.1.2.1.1.continuousOn)
  have hBg (x : X) : EqOn (Physical (time x) (bg x)) (B x) (Ioc 0 (T x)) :=
    fun t ht => physical_normalizeDeterministicPairPath _ _ _ t ht
  choose C H hSol hCN hHN W hW hW₀ hRep using fun x =>
    hPointwise (hData x).1 (hData x).2.1 (hData x).2.2.1 (hData x).2.2.2
  let c (x : X) : SlabPath(Conn) :=
    normalizeDeterministicPairPath (time x) (C x) (hSol x).2.1.1.continuousOn
  let h (x : X) : SlabPath(V) :=
    normalizeDeterministicPairPath (time x) (H x) (hSol x).2.2.1.1.continuousOn
  have hC (x : X) : EqOn (Physical (time x) (c x)) (C x) (Ioc 0 (T x)) :=
    fun t ht => physical_normalizeDeterministicPairPath _ _ _ t ht
  have hH (x : X) : EqOn (Physical (time x) (h x)) (H x) (Ioc 0 (T x)) :=
    fun t ht => physical_normalizeDeterministicPairPath _ _ _ t ht
  let datum (x : X) : PairData :=
    (time x, bg x, (fun k => H₀ x (trigCos k)), (fun k => H₀ x (trigSin k)))
  let pair (x : X) : PairPaths := (c x, h x)
  have hmem (x : X) : (datum x, pair x) ∈ deterministicPairGraph_internal S (kappaOf ϰ) := by
    refine ⟨⟨A₀ x, deterministicPairBackground_congr S (hBg x) (hData x).2.1⟩,
      H₀ x, fun _ => ⟨rfl, rfl⟩, deterministicPairSol_congr S (hBg x) (hC x) (hH x) (hSol x),
      ?_, ?_, W x, hW x, hW₀ x, ?_⟩
    · rw [deterministicPairNorm_congr _ (hBg x) (hC x)]
      exact hCN x
    · rw [deterministicPairNorm_congr _ (hBg x) (hH x)]
      exact hHN x
    · intro t ht
      change IsRepresentedBy (W x t) (Physical (time x) (h x) t)
      rw [hH x ht]
      exact hRep x t ht
  borelize Conn V
  have : FiniteDimensional ℝ Conn :=
    Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (Fin 2 → 𝔤)).symm
  have : SecondCountableTopology Conn := inferInstance
  have : CompleteSpace Conn := inferInstance
  have : PolishSpace UnitTimes :=
    (isOpen_Ioi.isGδ.inter isClosed_Iic.isGδ : IsGδ UnitTimes).polishSpace
  have : PolishSpace SlabPath(Conn) := inferInstance
  have : PolishSpace SlabPath(V) := inferInstance
  have : Countable Modes := inferInstance
  have : SecondCountableTopology (Modes → V) :=
    inferInstanceAs (SecondCountableTopology (∀ _ : Modes, V))
  have : BorelSpace (Modes → V) := @Pi.borelSpace Modes (fun _ => V) _ _ _ _ _
  have : PolishSpace (Modes → V) := inferInstance
  have : BorelSpace UnitTimes := inferInstance
  have : BorelSpace SlabPath(Conn) := inferInstance
  have : BorelSpace SlabPath(V) := inferInstance
  have : SecondCountableTopology SlabPath(Conn) := inferInstance
  have : SecondCountableTopology SlabPath(V) := inferInstance
  have : SecondCountableTopology ((Modes → V) × (Modes → V)) := inferInstance
  have : BorelSpace ((Modes → V) × (Modes → V)) := inferInstance
  have : SecondCountableTopology (SlabPath(Conn) × (Modes → V) × (Modes → V)) := inferInstance
  have : BorelSpace (SlabPath(Conn) × (Modes → V) × (Modes → V)) := inferInstance
  have : SecondCountableTopology PairData := inferInstance
  have : BorelSpace PairData := inferInstance
  have : BorelSpace PairPaths := inferInstance
  have : BorelSpace (PairData × PairPaths) := inferInstance
  have : MeasurableSpace.CountablySeparated PairData := inferInstance
  have hDatum : Measurable datum := by
    refine hmTime.prodMk ((ContinuousMap.measurable_iff_eval.2 fun p => ?_).prodMk ?_)
    · exact hBm.comp (measurable_id.prodMk
        ((hTm.mul_const (p.1 : ℝ)).prodMk measurable_const))
    · exact (Measurable.of_eval fun k => (hHm (trigCos k)).1).prodMk
        (Measurable.of_eval fun k => (hHm (trigSin k)).1)
  have hG' : MeasurableSet (deterministicPairGraph_internal S (kappaOf ϰ)) :=
    (BorelSpace.measurable_eq (α := PairData × PairPaths) ▸ hG)
  have hp : Measurable pair := measurable_deterministicPairGraphSection hG' hInj hDatum hmem
  refine ⟨fun x => Physical (time x) (c x), fun x => Physical (time x) (h x), fun x => ?_,
    measurable_deterministicPairPhysicalPath time c hmTime (measurable_fst.comp hp),
    measurable_deterministicPairPhysicalPath time h hmTime (measurable_snd.comp hp)⟩
  refine ⟨deterministicPairSol_congr S (fun _ _ => rfl) (hC x) (hH x) (hSol x), ?_, ?_⟩
  · rw [deterministicPairNorm_congr _ (fun _ _ => rfl) (hC x)]
    exact hCN x
  · rw [deterministicPairNorm_congr _ (fun _ _ => rfl) (hH x)]
    exact hHN x

section DerivativeGraph

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [ProperSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set D}

/-- Internal (#100; H7 deterministic pair). Extend a continuous field on a closed
domain by zero for use with within-set differentiation. -/
private noncomputable def pairExtendField (f : C(s, E)) : D → E := by
  classical
  exact fun x => if hx : x ∈ s then f ⟨x, hx⟩ else 0

omit [NormedSpace ℝ D] [ProperSpace D] [NormedSpace ℝ E] in
/-- Internal (#100; H7 deterministic pair). The zero extension agrees on the domain. -/
private theorem pairExtendField_apply (f : C(s, E)) (x : s) : pairExtendField f x = f x := by
  simp [pairExtendField, x.2]

/-- Internal (#100; H7 deterministic pair). A continuous field of linear maps is the
within-set derivative exactly when the Taylor remainder is uniformly small on bounded sets. -/
private theorem pairDerivative_iff_uniformRemainder (hs : IsClosed s) (hconv : Convex ℝ s)
    (f : C(s, E)) (G : C(s, D →L[ℝ] E)) :
    (∀ x : s, HasFDerivWithinAt (pairExtendField f) (G x) s x) ↔
      ∀ n k : ℕ, ∃ m : ℕ, ∀ x y : s,
        ‖(x : D)‖ ≤ n → ‖(y : D)‖ ≤ n → ‖(y : D) - x‖ < 1 / ((m : ℝ) + 1) →
          ‖f y - f x - G x ((y : D) - x)‖ ≤ (1 / ((k : ℝ) + 1)) * ‖(y : D) - x‖ := by
  classical
  have hGc : ContinuousOn (pairExtendField G) s := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact G.continuous.congr (fun x => (pairExtendField_apply G x).symm)
  constructor
  · intro h n k
    let K := s ∩ Metric.closedBall (0 : D) n
    have hK : IsCompact K := (isCompact_closedBall _ _).inter_left hs
    have hGu := hK.uniformContinuousOn_of_continuous (hGc.mono inter_subset_left)
    obtain ⟨δ, hδ, hGδ⟩ := Metric.uniformContinuousOn_iff.mp hGu
      (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨m, fun x y hx hy hxy => ?_⟩
    let U := K ∩ Metric.ball (x : D) δ
    have hU : Convex ℝ U := (hconv.inter (convex_closedBall _ _)).inter (convex_ball _ _)
    have hxK : (x : D) ∈ K := ⟨x.2, by simpa [Metric.mem_closedBall, dist_zero_right]⟩
    have hxU : (x : D) ∈ U := ⟨hxK, Metric.mem_ball_self hδ⟩
    have hyU : (y : D) ∈ U :=
      ⟨⟨y.2, by simpa [Metric.mem_closedBall, dist_zero_right]⟩,
        by simpa only [Metric.mem_ball, dist_eq_norm] using hxy.trans hm⟩
    have hF (z : D) (hz : z ∈ U) : HasFDerivWithinAt
        (fun w => pairExtendField f w - G x (w - x)) (G ⟨z, hz.1.1⟩ - G x) U z := by
      have hl := (G x).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const (x : D))
      rw [ContinuousLinearMap.comp_id] at hl
      have hsub : U ⊆ s := fun _ hw => hw.1.1
      exact ((h ⟨z, hz.1.1⟩).mono hsub).sub hl.hasFDerivWithinAt
    have hbound (z : D) (hz : z ∈ U) : ‖G ⟨z, hz.1.1⟩ - G x‖ ≤ 1 / ((k : ℝ) + 1) := by
      have hclose := hGδ z hz.1 x hxK hz.2
      rw [dist_eq_norm, pairExtendField_apply G ⟨z, hz.1.1⟩, pairExtendField_apply G x] at hclose
      exact hclose.le
    have hmv := hU.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun w => pairExtendField f w - G x (w - x))
      (f' := fun z => G (if hz : z ∈ s then ⟨z, hz⟩ else x) - G x)
      (fun z hz => by simpa only [dite_eq_left hz.1.1] using hF z hz)
      (fun z hz => by simpa only [dite_eq_left hz.1.1] using hbound z hz) hxU hyU
    rw [pairExtendField_apply f y, pairExtendField_apply f x, sub_self, map_zero, sub_zero,
      sub_right_comm] at hmv
    exact hmv
  · intro h x
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (‖(x : D)‖ + 1)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨m, hm⟩ := h n k
    have hpos : 0 < (1 / ((m : ℝ) + 1)) := by positivity
    have hNear := Metric.ball_mem_nhds (x : D) (lt_min zero_lt_one hpos)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hNear, self_mem_nhdsWithin] with y hy hys
    have hy' : ‖y - (x : D)‖ < min 1 (1 / ((m : ℝ) + 1)) := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hy
    have hnorm : ‖y‖ ≤ n := calc
      ‖y‖ = ‖y - (x : D) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - (x : D)‖ + ‖(x : D)‖ := norm_add_le _ _
      _ ≤ n := by linarith [hy'.trans_le (min_le_left _ _)]
    have hxx : ‖(x : D)‖ ≤ n := by linarith
    have hb := hm x ⟨y, hys⟩ hxx hnorm (hy'.trans_le (min_le_right _ _))
    simpa only [pairExtendField_apply f (⟨y, hys⟩ : s), pairExtendField_apply f x] using
      hb.trans (mul_le_mul_of_nonneg_right hk.le (norm_nonneg (y - (x : D))))

/-- Internal (#100; H7 deterministic pair). Within-set differentiation between
continuous fields is a Borel relation on a closed convex domain. -/
private theorem measurableSet_pairDerivativeGraph {P : Type*} [TopologicalSpace P]
    [MeasurableSpace P] [OpensMeasurableSpace P] (hs : IsClosed s) (hconv : Convex ℝ s)
    {f : P → C(s, E)} {G : P → C(s, D →L[ℝ] E)} (hf : Continuous f) (hG : Continuous G) :
    MeasurableSet {p : P | ∀ x : s, HasFDerivWithinAt (pairExtendField (f p)) (G p x) s x} := by
  let K (n k m : ℕ) (x y : s) : Set P :=
    {p | (‖(x : D)‖ ≤ n ∧ ‖(y : D)‖ ≤ n ∧ ‖(y : D) - x‖ < 1 / ((m : ℝ) + 1)) →
      ‖f p y - f p x - G p x ((y : D) - x)‖ ≤ (1 / ((k : ℝ) + 1)) * ‖(y : D) - x‖}
  have hClosed (n k m : ℕ) (x y : s) : IsClosed (K n k m x y) := by
    by_cases hxy : ‖(x : D)‖ ≤ n ∧ ‖(y : D)‖ ≤ n ∧ ‖(y : D) - x‖ < 1 / ((m : ℝ) + 1)
    · simp only [K, hxy, true_and, true_implies]
      have hfx := (continuous_eval_const x).comp hf
      have hfy := (continuous_eval_const y).comp hf
      have hgx := (continuous_eval_const x).comp hG
      exact isClosed_le ((hfy.sub hfx).sub (hgx.clm_apply continuous_const)).norm continuous_const
    · simp only [K, hxy, false_implies, ofPred_true, isClosed_univ]
  have hEq : {p : P | ∀ x : s, HasFDerivWithinAt (pairExtendField (f p)) (G p x) s x} =
      ⋂ n, ⋂ k, ⋃ m, ⋂ x, ⋂ y, K n k m x y := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, K, and_imp]
    exact pairDerivative_iff_uniformRemainder hs hconv (f p) (G p)
  rw [hEq]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
    MeasurableSet.iUnion fun m => (isClosed_iInter fun x =>
      isClosed_iInter fun y => hClosed n k m x y).measurableSet

end DerivativeGraph

local notation "Lift" => ℝ × (Fin 2 → ℝ)
local notation "HalfSpace" => Set.prod (Ici (0 : ℝ)) (univ : Set (Fin 2 → ℝ))

/-- Internal (#100; H7 deterministic pair). The closed lifted half-space is locally compact. -/
private local instance halfSpaceLocallyCompact : LocallyCompactSpace HalfSpace :=
  (isClosed_Ici.prod isClosed_univ).locallyCompactSpace

/-- Internal (#100; H7 deterministic pair). Each Taylor coefficient lives in a
finite-dimensional space when the fields do. -/
private local instance taylorCoefficientFiniteDimensional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) :
    FiniteDimensional ℝ (Lift [×k]→L[ℝ] E) :=
  FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
    ContinuousMultilinearMap.toMultilinearMap_injective

/-- Internal (#100; H7 deterministic pair). Reverse time from the closed half-line to
the normalized positive slab. -/
private noncomputable def pairReverseTime (s : ℝ) : UnitTimes :=
  ⟨Real.exp (-max 0 s), Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _))⟩

section TaylorGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Internal (#100; H7 deterministic pair). Continuous Taylor coefficients on
the closed half-space of lifted space-time points. -/
private abbrev DeterministicPairJets (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (k : ℕ) → C(HalfSpace, Lift [×k]→L[ℝ] E)

local notation "Jets" => DeterministicPairJets

/-- Internal (#100; H7 deterministic pair). Interpret the continuous coefficients
as a formal Taylor series on the space-time lift. -/
private noncomputable def pairTaylorSeries (J : Jets E) (z : Lift) :
    FormalMultilinearSeries ℝ Lift E :=
  fun k => pairExtendField (J k) z

/-- Internal (#100; H7 deterministic pair). The graph pairing paths with their
space-time Taylor coefficients. -/
private def deterministicPairTaylorGraph (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (SlabPath(E) × Jets E) :=
  {p | HasFTaylorSeriesUpToOn (⊤ : ℕ∞)
    (fun z => p.1 (pairReverseTime z.1, torusProj z.2)) (pairTaylorSeries p.2) HalfSpace}

/-- Internal (#100; H7 deterministic pair). The continuous Taylor coefficients
of a continuous torus path are specified by a Borel graph. -/
private theorem measurableSet_deterministicPairTaylorGraph [FiniteDimensional ℝ E] :
    MeasurableSet (deterministicPairTaylorGraph E) := by
  have : SecondCountableTopology E := inferInstance
  have (k : ℕ) : SecondCountableTopology (Lift [×k]→L[ℝ] E) := inferInstance
  have (k : ℕ) : SecondCountableTopology C(HalfSpace, Lift [×k]→L[ℝ] E) :=
    inferInstance
  have : SecondCountableTopology (Jets E) := inferInstance
  have : OpensMeasurableSpace (SlabPath(E) × Jets E) := inferInstance
  rw [show deterministicPairTaylorGraph E =
      {p | (∀ z : HalfSpace, (p.2 0 z).curry0 = p.1 (pairReverseTime z.1.1, torusProj z.1.2)) ∧
        (∀ k (z : HalfSpace), HasFDerivWithinAt (pairExtendField (p.2 k))
          (p.2 (k + 1) z).curryLeft HalfSpace z)} from by
    ext p
    change HasFTaylorSeriesUpToOn _ _ _ _ ↔ _
    rw [hasFTaylorSeriesUpToOn_top_iff' le_rfl]
    constructor
    · rintro ⟨h₀, hD⟩
      refine ⟨fun ⟨z, hz⟩ => ?_, fun k ⟨z, hz⟩ => ?_⟩
      · simpa only [pairTaylorSeries, pairExtendField_apply _ (⟨z, hz⟩ : HalfSpace)] using h₀ z hz
      · simpa only [pairTaylorSeries, pairExtendField_apply _ (⟨z, hz⟩ : HalfSpace)] using hD k z hz
    · rintro ⟨h₀, hD⟩
      refine ⟨fun z hz => ?_, fun k z hz => ?_⟩
      · simpa only [pairTaylorSeries, pairExtendField_apply _ (⟨z, hz⟩ : HalfSpace)]
          using h₀ ⟨z, hz⟩
      · simpa only [pairTaylorSeries, pairExtendField_apply _ (⟨z, hz⟩ : HalfSpace)]
          using hD k ⟨z, hz⟩]
  rw [Set.ofPred_and]
  refine MeasurableSet.inter (IsClosed.measurableSet ?_) ?_
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun z => isClosed_eq ?_ ?_
    · exact (continuousMultilinearCurryFin0 ℝ Lift E).continuous.comp
        ((continuous_eval_const z).comp ((continuous_apply 0).comp continuous_snd))
    · exact (continuous_eval_const _).comp continuous_fst
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun k => ?_
    let c := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Lift) E
    let f : C(Lift [×(k + 1)]→L[ℝ] E, Lift →L[ℝ] (Lift [×k]→L[ℝ] E)) :=
      ⟨ContinuousMultilinearMap.curryLeft, c.continuous⟩
    have hc : Continuous (fun p : SlabPath(E) × Jets E => f.comp (p.2 (k + 1))) :=
      (ContinuousMap.continuous_postcomp f).comp ((continuous_apply (k + 1)).comp continuous_snd)
    have hd := measurableSet_pairDerivativeGraph (isClosed_Ici.prod isClosed_univ)
      ((convex_Ici _).prod convex_univ) ((continuous_apply k).comp continuous_snd) hc
    have hEval (p : SlabPath(E) × Jets E) (z : HalfSpace) :
        (f.comp (p.2 (k + 1))) z = (p.2 (k + 1) z).curryLeft := rfl
    simpa only [Set.ofPred_forall, Function.comp_def, hEval] using hd

end TaylorGraph

/-- Internal (#100; H7 deterministic pair). Smoothness through the positive terminal
face is invariant under the fixed change of time from the closed half-line. -/
private theorem contDiffOn_deterministicPairPhysicalPath_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : UnitTimes) (u : SlabPath(E)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Lift => deterministicPairPhysicalPath_internal T u p.1 (torusProj p.2))
        (Ioc 0 (T : ℝ) ×ˢ univ) ↔
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Lift => u (pairReverseTime p.1, torusProj p.2)) HalfSpace := by
  let f (p : Lift) : Lift := ((T : ℝ) * Real.exp (-p.1), p.2)
  let g (p : Lift) : Lift := (-Real.log (p.1 / (T : ℝ)), p.2)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    (contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst.neg)).prodMk contDiff_snd
  have hfm : MapsTo f HalfSpace (Ioc 0 (T : ℝ) ×ˢ univ) := by
    intro p hp
    refine ⟨⟨mul_pos T.2.1 (Real.exp_pos _), ?_⟩, mem_univ _⟩
    exact mul_le_of_le_one_right T.2.1.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp.1))
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Ioc 0 (T : ℝ) ×ˢ univ) := by
    refine (Real.contDiffOn_log.comp (contDiff_fst.div_const (T : ℝ)).contDiffOn ?_).neg.prodMk
      contDiff_snd.contDiffOn
    intro p hp
    exact div_ne_zero hp.1.1.ne' T.2.1.ne'
  have hgm : MapsTo g (Ioc 0 (T : ℝ) ×ˢ univ) HalfSpace := by
    intro p hp
    exact ⟨neg_nonneg.mpr (Real.log_nonpos (div_pos hp.1.1 T.2.1).le
      ((div_le_one T.2.1).mpr hp.1.2)), mem_univ _⟩
  constructor
  · intro h
    refine (h.comp hf.contDiffOn hfm).congr fun p hp => ?_
    have hs : p.1 ∈ Ici (0 : ℝ) := hp.1
    have he : Real.exp (-p.1) ∈ UnitTimes :=
      ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)⟩
    simp only [Function.comp_apply, f, deterministicPairPhysicalPath_internal, pairReverseTime,
      mul_div_cancel_left₀ _ T.2.1.ne', max_eq_right hs, dite_eq_left he]
  · intro h
    refine (h.comp hg hgm).congr fun p hp => ?_
    have hpos : 0 < p.1 / (T : ℝ) := div_pos hp.1.1 T.2.1
    have he : p.1 / (T : ℝ) ∈ UnitTimes := ⟨hpos, (div_le_one T.2.1).mpr hp.1.2⟩
    have hlog : 0 ≤ -Real.log (p.1 / (T : ℝ)) := (hgm hp).1
    simp [g, deterministicPairPhysicalPath_internal, pairReverseTime, max_eq_right hlog,
      Real.exp_log hpos, he]

universe uPair

/-- Internal (#100; H7 deterministic pair). Smooth normalized paths form a Borel set
by projection of their uniquely determined continuous Taylor coefficients. -/
private theorem measurableSet_deterministicPairSmooth {E : Type uPair} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    MeasurableSet {u : SlabPath(E) | ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Lift => u (pairReverseTime p.1, torusProj p.2)) HalfSpace} := by
  have : SecondCountableTopology E := inferInstance
  have : CompleteSpace E := inferInstance
  have : PolishSpace SlabPath(E) := inferInstance
  have : SigmaCompactSpace HalfSpace := (isClosed_Ici.prod isClosed_univ).sigmaCompactSpace
  have : SecondCountableTopology HalfSpace := inferInstance
  have : LocallyCompactSpace HalfSpace := inferInstance
  have polishFields {F : Type uPair} [NormedAddCommGroup F] [CompleteSpace F]
      [SecondCountableTopology F] : PolishSpace C(HalfSpace, F) := inferInstance
  have (k : ℕ) : CompleteSpace (Lift [×k]→L[ℝ] E) := inferInstance
  have (k : ℕ) : SecondCountableTopology (Lift [×k]→L[ℝ] E) := inferInstance
  have (k : ℕ) : PolishSpace C(HalfSpace, Lift [×k]→L[ℝ] E) := polishFields
  have hd : UniqueDiffOn ℝ HalfSpace := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hi : InjOn Prod.fst (deterministicPairTaylorGraph E) := by
    intro p hp q hq heq
    have hP (k : ℕ) (z : HalfSpace) :=
      hp.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) (by simp) hd z.2
    have hQ (k : ℕ) (z : HalfSpace) :=
      hq.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) (by simp) hd z.2
    refine Prod.ext heq (funext fun k => ContinuousMap.ext fun z => ?_)
    have h := hP k z
    rw [heq] at h
    exact (pairExtendField_apply (p.2 k) z).symm.trans
      (h.trans ((hQ k z).symm.trans (pairExtendField_apply (q.2 k) z)))
  have hImage : Prod.fst '' deterministicPairTaylorGraph E =
      {u : SlabPath(E) | ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Lift => u (pairReverseTime p.1, torusProj p.2)) HalfSpace} := by
    ext u
    constructor
    · rintro ⟨⟨f, J⟩, hJ, rfl⟩
      exact hJ.contDiffOn
    · intro h
      let f (z : Lift) := u (pairReverseTime z.1, torusProj z.2)
      have htay := h.ftaylorSeriesWithin hd
      let J : DeterministicPairJets E := fun k => ⟨fun z => ftaylorSeriesWithin ℝ f HalfSpace z k,
        continuousOn_iff_continuous_domRestrict.mp (htay.cont k (by simp))⟩
      exact ⟨(u, J), htay.congr_series fun k _ z hz =>
        (pairExtendField_apply (J k) ⟨z, hz⟩).symm, rfl⟩
  rw [← hImage]
  exact measurableSet_deterministicPairTaylorGraph.image_of_measurable_injOn measurable_fst hi

/-- Internal (#100; H7 deterministic pair). The smoothness test on the normalized
slab is Borel, including smoothness within the slab at the terminal time. -/
theorem measurableSet_deterministicPairSmooth_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    MeasurableSet[borel SlabPath(E)] {u : SlabPath(E) | ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => Physical ⟨1, zero_lt_one, le_rfl⟩ u p.1 (torusProj p.2))
      (UnitTimes ×ˢ univ)} := by
  have : SecondCountableTopology E := inferInstance
  rw [← BorelSpace.measurable_eq (α := SlabPath(E))]
  convert measurableSet_deterministicPairSmooth (E := E) using 1
  ext u
  exact contDiffOn_deterministicPairPhysicalPath_iff ⟨1, zero_lt_one, le_rfl⟩ u

/-- Internal (#100; H7 deterministic pair). The normalized and physical smoothness
conditions are equivalent at each positive cap. -/
theorem deterministicPairSmooth_iff_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : UnitTimes) (u : SlabPath(E)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => Physical T u p.1 (torusProj p.2))
        (Ioc 0 (T : ℝ) ×ˢ univ) ↔
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × (Fin 2 → ℝ) => Physical ⟨1, zero_lt_one, le_rfl⟩ u p.1 (torusProj p.2))
        (UnitTimes ×ˢ univ) := by
  rw [contDiffOn_deterministicPairPhysicalPath_iff, contDiffOn_deterministicPairPhysicalPath_iff]

/-- Internal (#100; H7 deterministic pair). The positive normalized times used to
test the trace, and the radii used in the Cauchy condition. -/
private noncomputable def pairTraceTime (n : ℕ) : UnitTimes :=
  ⟨1 / ((n : ℝ) + 1), by positivity,
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))⟩

/-- Internal (#100; H7 deterministic pair). Uniform Cauchy control of represented
spatial slices in the negative Hölder norm near the normalized initial face. -/
private abbrev PairTraceCauchy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (κ : ℝ) (u : SlabPath(E)) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ s t : UnitTimes,
    (s : ℝ) < pairTraceTime m → (t : ℝ) < pairTraceTime m →
      negHolderNorm (-κ) (torusContinuousTestDual (u.curry s - u.curry t)) ≤
        ENNReal.ofReal (pairTraceTime n)

/-- Internal (#100; H7 deterministic pair). The canonical continuous spatial slice,
with zero assigned to times outside the positive physical slab. -/
private noncomputable def pairTraceField {E : Type*} [NormedAddCommGroup E]
    (T : UnitTimes) (u : SlabPath(E)) (t : ℝ) : C(Torus2, E) :=
  if h : t / (T : ℝ) ∈ UnitTimes then u.curry ⟨t / (T : ℝ), h⟩ else 0

/-- Internal (#100; H7 deterministic pair). The spatial slice agrees with the
physical field as a function. -/
private theorem pairTraceField_coe {E : Type*} [NormedAddCommGroup E]
    (T : UnitTimes) (u : SlabPath(E)) (t : ℝ) :
    (pairTraceField T u t : Torus2 → E) = Physical T u t := by
  funext y
  by_cases ht : t / (T : ℝ) ∈ UnitTimes
  · rw [pairTraceField, deterministicPairPhysicalPath_internal, dite_eq_left ht, dite_eq_left ht]
    rfl
  · rw [pairTraceField, deterministicPairPhysicalPath_internal, dite_eq_right ht, dite_eq_right ht]
    rfl

/-- Internal (#100; H7 deterministic pair). The canonical spatial slices vary
continuously in the uniform norm at strictly positive times through the cap. -/
private theorem continuousOn_pairTraceField {E : Type*} [NormedAddCommGroup E]
    (T : UnitTimes) (u : SlabPath(E)) : ContinuousOn (pairTraceField T u) (Ioc 0 (T : ℝ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let q (t : Ioc 0 (T : ℝ)) : UnitTimes :=
    ⟨(t : ℝ) / (T : ℝ), div_pos t.2.1 T.2.1, (div_le_one T.2.1).mpr t.2.2⟩
  have hq : Continuous q := (continuous_subtype_val.div_const (T : ℝ)).subtype_mk _
  refine (u.curry.continuous.comp hq).congr fun t => ?_
  change u.curry (q t) = pairTraceField T u t
  rw [pairTraceField, dite_eq_left (q t).2]

/-- Internal (#100; H7 deterministic pair). On the positive slab the represented
distribution is uniquely specified by the continuous spatial slice. -/
private theorem pairTrace_eq_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : UnitTimes) (u : SlabPath(E))
    {t : ℝ} {W : TestDual E} (h : IsRepresentedBy W (Physical T u t)) :
    W = torusContinuousTestDual (pairTraceField T u t) := by
  rw [← pairTraceField_coe] at h
  exact h.testDual_eq (isRepresentedBy_torusContinuousTestDual _)

/-- Internal (#100; H7 deterministic pair). Countable Cauchy bounds are equivalent
to the existence of a strong represented trace on the entire physical slab. -/
private theorem pairTraceCauchy_iff_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) (T : UnitTimes) (u : SlabPath(E)) :
    PairTraceCauchy κ u ↔ ∃ W : ℝ → TestDual E, IsContNegHolderOn (-κ) (Icc 0 (T : ℝ)) W ∧
      ∀ t ∈ Ioc 0 (T : ℝ), IsRepresentedBy (W t) (Physical T u t) := by
  classical
  let P := torusContinuousTestDual (E := E)
  let D := fun s : UnitTimes => P (u.curry s)
  let a := pairTraceTime
  let F := pairTraceField T u
  have hα : -κ < 0 := neg_lt_zero.mpr hκ
  have hF (s : UnitTimes) : F ((T : ℝ) * s) = u.curry s := by
    simp only [F, pairTraceField, mul_div_cancel_left₀ _ T.2.1.ne', dite_eq_left s.2]
  have hTri {d e f : TestDual E} (hd : IsDistribution d) (he : IsDistribution e)
      (hf : IsDistribution f) : negHolderNorm (-κ) (d - f) ≤
        negHolderNorm (-κ) (d - e) + negHolderNorm (-κ) (e - f) := by
    simpa only [sub_add_sub_cancel] using
      negHolderNorm_add_le_of_isDistribution hα (hd.sub he) (he.sub hf)
  have hdom (s : UnitTimes) : (T : ℝ) * s ∈ Ioc 0 (T : ℝ) :=
    ⟨mul_pos T.2.1 s.2.1, mul_le_of_le_one_right T.2.1.le s.2.2⟩
  have ha : Tendsto (fun k => (a k : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  constructor
  · intro hC
    obtain ⟨v, hv, hlim⟩ := exists_mem_negHolderSpace_limit_of_cauchy hκ hκ₂
      (fun n => D (a n)) (fun n => torusContinuousTestDual_mem_negHolderSpace hα _) (by
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        obtain ⟨m, hm⟩ := hC n
        obtain ⟨N, hN⟩ := eventually_atTop.mp (ha.eventually (Iio_mem_nhds (a m).2.1))
        refine ⟨N, fun j hj k hk => ?_⟩
        simpa only [D, ← map_sub] using (hm (a j) (a k) (hN j hj) (hN k hk)).trans
          (ENNReal.ofReal_le_ofReal hn.le))
    let W (t : ℝ) := if t ∈ Ioc 0 (T : ℝ) then P (F t) else v
    have hW₀ : W 0 = v := ite_eq_right (fun ht => (lt_irrefl 0) ht.1)
    have hW (t : ℝ) (ht : t ∈ Ioc 0 (T : ℝ)) : W t = P (F t) := ite_eq_left ht
    refine ⟨W, ⟨?_, ?_⟩, ?_⟩
    · intro t ht
      rcases ht.1.eq_or_lt with he | hpos
      · rwa [← he, hW₀]
      · rw [hW t ⟨hpos, ht.2⟩]
        exact torusContinuousTestDual_mem_negHolderSpace hα _
    · intro t ht
      rcases ht.1.eq_or_lt with he | hpos
      · subst t
        rw [hW₀, ENNReal.tendsto_nhds_zero]
        intro ε hε
        obtain ⟨e, _, he, heε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
        have hepos := ENNReal.ofReal_pos.mp he
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hepos)
        obtain ⟨m, hm⟩ := hC n
        obtain ⟨j, hj, hj'⟩ := ((ha.eventually (Iio_mem_nhds (a m).2.1)).and
          (ENNReal.tendsto_nhds_zero.mp hlim _ (ENNReal.ofReal_pos.mpr (a n).2.1))).exists
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds (mul_pos T.2.1 (a m).2.1))] with t ht htm
        by_cases htpos : 0 < t
        · let s : UnitTimes :=
            ⟨t / (T : ℝ), div_pos htpos T.2.1, (div_le_one T.2.1).mpr ht.2⟩
          have hs : (s : ℝ) < a m := (div_lt_iff₀ T.2.1).mpr (by simpa [mul_comm] using htm)
          have hWt : W t = D s := (hW t ⟨htpos, ht.2⟩).trans
            (congrArg P (dite_eq_left s.2))
          rw [hWt]
          have h := hTri (isDistribution_torusContinuousTestDual (u.curry s))
            (isDistribution_torusContinuousTestDual (u.curry (a j))) hv.1
          have hjBound : negHolderNorm (-κ) (D s - D (a j)) ≤ ENNReal.ofReal (a n) := by
            simpa only [D, ← map_sub] using hm s (a j) hs hj
          refine (h.trans (add_le_add hjBound hj')).trans ?_
          rw [← ENNReal.ofReal_add (a n).2.1.le (a n).2.1.le]
          have han : (a n : ℝ) < e / 2 := hn
          exact (ENNReal.ofReal_le_ofReal (show (a n : ℝ) + a n ≤ e by linarith)).trans heε.le
        · have heq : t = 0 := le_antisymm (le_of_not_gt htpos) ht.1
          simp only [heq, hW₀, sub_self, (negHolderNorm_eq_zero_iff hα).mpr rfl, zero_le]
      · have hnear : Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds hpos
        have hc : ContinuousWithinAt F (Icc 0 (T : ℝ)) t :=
          (continuousWithinAt_inter hnear).mp
            ((continuousOn_pairTraceField T u t ⟨hpos, ht.2⟩).mono fun _ hs => ⟨hs.2, hs.1.2⟩)
        refine (tendsto_negHolderNorm_sub_of_isRepresentedBy hα hc.tendsto
          (fun s => isRepresentedBy_torusContinuousTestDual (F s))
          (isRepresentedBy_torusContinuousTestDual (F t))).congr' ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnear] with s hs hs₀
        rw [hW s ⟨hs₀, hs.2⟩, hW t ⟨hpos, ht.2⟩]
    · intro t ht
      rw [hW t ht, ← pairTraceField_coe]
      exact isRepresentedBy_torusContinuousTestDual _
  · rintro ⟨W, hW, hRep⟩ n
    have hWd := hW.1 0 ⟨le_rfl, T.2.1.le⟩
    have hlim := (hW.2 0 ⟨le_rfl, T.2.1.le⟩).mono_left
      (nhdsWithin_mono 0 (Ioc_subset_Icc_self : Ioc 0 (T : ℝ) ⊆ Icc 0 T))
    rw [nhdsWithin_Ioc_eq_nhdsGT T.2.1, ENNReal.tendsto_nhds_zero] at hlim
    have hn : 0 < (a n : ℝ) / 2 := half_pos (a n).2.1
    obtain ⟨δ, hδ, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hlim _ (ENNReal.ofReal_pos.mpr hn))
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hδ T.2.1)
    have hsmall (s : UnitTimes) (hs : (s : ℝ) < a m) :
        negHolderNorm (-κ) (D s - W 0) ≤ ENNReal.ofReal ((a n : ℝ) / 2) := by
      have heq : W ((T : ℝ) * s) = P (F ((T : ℝ) * s)) :=
        pairTrace_eq_slice T u (hRep _ (hdom s))
      rw [hF] at heq
      have ht : (T : ℝ) * s < δ := by
        rw [mul_comm, ← lt_div_iff₀ T.2.1]
        exact hs.trans hm
      have h := hb (show (T : ℝ) * s ∈ Ioo 0 δ from ⟨(hdom s).1, ht⟩)
      change negHolderNorm (-κ) (W ((T : ℝ) * s) - W 0) ≤ _ at h
      simpa only [heq, D] using h
    refine ⟨m, fun s t hs ht => ?_⟩
    rw [map_sub]
    have h := hTri (isDistribution_torusContinuousTestDual (u.curry s)) hWd.1
      (isDistribution_torusContinuousTestDual (u.curry t))
    rw [← neg_sub (D t) (W 0), negHolderNorm_neg] at h
    refine h.trans ((add_le_add (hsmall s hs) (hsmall t ht)).trans ?_)
    rw [← ENNReal.ofReal_add hn.le hn.le, add_halves]

/-- Internal (#100; H7 deterministic pair). The existence of a strong represented
trace is a Borel condition on the cap and normalized path. -/
theorem measurableSet_deterministicPairStrongTrace_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) :
    MeasurableSet[borel (UnitTimes × SlabPath(E))]
      {z | ∃ W : ℝ → TestDual E, IsContNegHolderOn (-κ) (Icc 0 (z.1 : ℝ)) W ∧
        ∀ t ∈ Ioc 0 (z.1 : ℝ), IsRepresentedBy (W t) (Physical z.1 z.2 t)} := by
  have : SecondCountableTopology E := inferInstance
  simp_rw [← pairTraceCauchy_iff_exists hκ hκ₂]
  exact continuous_snd.borel_measurable (measurableSet_deterministicPair_negHolderCauchy_internal
    (E := E) (neg_lt_zero.mpr hκ))

/-- Internal (#100; H7 deterministic pair). Strong convergence of the represented
Higgs trace implies its weak trace on all test functions. -/
theorem deterministicPairWeakTrace_internal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) (T : UnitTimes) (u : SlabPath(E))
    {W : ℝ → TestDual E} (hW : IsContNegHolderOn (-κ) (Icc 0 (T : ℝ)) W)
    (hRep : ∀ t ∈ Ioc 0 (T : ℝ), IsRepresentedBy (W t) (Physical T u t)) :
    HasWeakInitialTrace (T : ℝ) (Physical T u) (W 0) := by
  intro φ
  have hN := (hW.2 0 ⟨le_rfl, T.2.1.le⟩).mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
  have hFin : ∀ᶠ s in 𝓝[Ioc 0 (T : ℝ)] (0 : ℝ), negHolderNorm (-κ) (W s - W 0) ≠ ⊤ :=
    (hN.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))).mono fun _ hs => hs.ne
  have hReal : Tendsto (fun s => (negHolderNorm (-κ) (W s - W 0)).toReal)
      (𝓝[Ioc 0 (T : ℝ)] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hN
  have hEval : Tendsto (fun s => (W s - W 0) φ) (𝓝[Ioc 0 (T : ℝ)] (0 : ℝ)) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun s =>
      negNormOrderConst * (negHolderNorm (-κ) (W s - W 0)).toReal * cNorm 6 φ)
    · exact hFin.mono fun s hs => norm_apply_le_negHolderNorm_mul_cNorm hκ hκ₂ hs φ
    · simpa only [mul_zero, zero_mul] using (hReal.const_mul negNormOrderConst).mul_const
        (cNorm 6 (φ : Torus2 → ℝ))
  have hLimit := hEval.add (tendsto_const_nhds (x := W 0 φ))
  rw [zero_add] at hLimit
  refine hLimit.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [LinearMap.sub_apply, sub_add_cancel, hRep s hs φ]

/-- Internal (#100; H7 deterministic pair). Every strong represented trace gives
the tested limits of the normalized spatial slices. -/
private theorem tendsto_deterministicPairTraceCoordinate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) (T : UnitTimes)
    (u : SlabPath(E)) {W : ℝ → TestDual E} (hW : IsContNegHolderOn (-κ) (Icc 0 (T : ℝ)) W)
    (hRep : ∀ t ∈ Ioc 0 (T : ℝ), IsRepresentedBy (W t) (Physical T u t)) (φ : testFunctions) :
    Tendsto (fun j => torusContinuousTestDual (u.curry (pairTraceTime j)) φ) atTop (𝓝 (W 0 φ)) := by
  have hmem (j : ℕ) : (T : ℝ) * pairTraceTime j ∈ Ioc 0 (T : ℝ) :=
    ⟨mul_pos T.2.1 (pairTraceTime j).2.1, mul_le_of_le_one_right T.2.1.le (pairTraceTime j).2.2⟩
  have ha : Tendsto (fun j => (T : ℝ) * pairTraceTime j) atTop (𝓝[Ioc 0 (T : ℝ)] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hmem⟩
    have ht : Tendsto (fun j => (pairTraceTime j : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [mul_zero] using ht.const_mul (T : ℝ)
  refine ((deterministicPairWeakTrace_internal hκ hκ₂ T u hW hRep φ).comp ha).congr fun j => ?_
  have he := pairTrace_eq_slice T u (hRep _ (hmem j))
  rw [pairTraceField, mul_div_cancel_left₀ _ T.2.1.ne', dite_eq_left (pairTraceTime j).2] at he
  exact (hRep _ (hmem j) φ).symm.trans (congrFun (congrArg DFunLike.coe he) φ)

/-- Internal (#100; H7 deterministic pair). Convergence to a tested coordinate is a
Borel condition when each term and the candidate limit are measurable. -/
private theorem measurableSet_pairCoordinateLimit {X E : Type*} [mX : MeasurableSpace X]
    [PseudoMetricSpace E] [SecondCountableTopology E] [mE : MeasurableSpace E] [BorelSpace E]
    {f : ℕ → X → E} {g : X → E} (hf : ∀ j, Measurable[mX, mE] (f j))
    (hg : Measurable[mX, mE] g) :
    MeasurableSet[mX] {x | Tendsto (fun j => f j x) atTop (𝓝 (g x))} := by
  let K (n j : ℕ) := {x | dist (f j x) (g x) < (pairTraceTime n : ℝ)}
  have hK : {x | Tendsto (fun j => f j x) atTop (𝓝 (g x))} =
      ⋂ n, ⋃ N : ℕ, ⋂ j : ℕ, {x | N ≤ j → x ∈ K n j} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, K, Metric.tendsto_nhds, eventually_atTop]
    constructor
    · intro h n
      exact h _ (pairTraceTime n).2.1
    · intro h ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h n
      exact ⟨N, fun j hj => (hN j hj).trans hn⟩
  rw [hK]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun j => ?_
  by_cases h : N ≤ j
  · simpa only [K, mem_ofPred_eq, h, true_implies] using measurableSet_lt ((hf j).dist hg)
      (measurable_const (a := (pairTraceTime n : ℝ)))
  · simp only [h, false_implies, ofPred_true, MeasurableSet.univ]

/-- Internal (#100; H7 deterministic pair). A represented trace with prescribed
Fourier coordinates is a Borel condition on the cap, path, and coordinates. -/
theorem measurableSet_deterministicPairTestedTrace_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) :
    MeasurableSet[borel (UnitTimes × SlabPath(E) × (Modes → E) × (Modes → E))]
      {z | ∃ W : ℝ → TestDual E, IsContNegHolderOn (-κ) (Icc 0 (z.1 : ℝ)) W ∧
        (∀ t ∈ Ioc 0 (z.1 : ℝ), IsRepresentedBy (W t) (Physical z.1 z.2.1 t)) ∧
        ∀ k : Modes, W 0 (trigCos k) = z.2.2.1 k ∧ W 0 (trigSin k) = z.2.2.2 k} := by
  let Z := UnitTimes × SlabPath(E) × (Modes → E) × (Modes → E)
  let : MeasurableSpace Z := borel Z
  have : SecondCountableTopology E := inferInstance
  borelize E
  have hPair : Measurable[borel Z, borel (UnitTimes × SlabPath(E))]
      (fun z : Z => (z.1, z.2.1)) :=
    (continuous_fst.prodMk continuous_snd.fst).borel_measurable
  let L (φ : testFunctions) (z : Z) (j : ℕ) :=
    torusContinuousTestDual (z.2.1.curry (pairTraceTime j)) φ
  have hPath : Measurable fun z : Z => z.2.1 := by
    rw [BorelSpace.measurable_eq (α := SlabPath(E))]
    exact (continuous_snd.fst : Continuous (fun z : Z => z.2.1)).borel_measurable
  have hL (φ : testFunctions) (j : ℕ) : Measurable fun z : Z => L φ z j := by
    have hm : Measurable fun p : Z × Torus2 => p.1.2.1 (pairTraceTime j, p.2) :=
      continuous_eval.measurable.comp ((hPath.comp measurable_fst).prodMk
        (measurable_const.prodMk measurable_snd))
    have hg := ((continuous_testFunction φ).measurable.comp measurable_snd).smul hm
    exact (hg.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Torus2))).measurable
  let A : Set Z := {z | ∃ W : ℝ → TestDual E, IsContNegHolderOn (-κ) (Icc 0 (z.1 : ℝ)) W ∧
    ∀ t ∈ Ioc 0 (z.1 : ℝ), IsRepresentedBy (W t) (Physical z.1 z.2.1 t)}
  let B : Set Z := {z | ∀ k : Modes,
    Tendsto (L (trigCos k) z) atTop (𝓝 (z.2.2.1 k)) ∧
    Tendsto (L (trigSin k) z) atTop (𝓝 (z.2.2.2 k))}
  have hA : MeasurableSet A := hPair (measurableSet_deterministicPairStrongTrace_internal hκ hκ₂)
  have hB : MeasurableSet B := by
    simp only [B, Set.ofPred_forall, Set.ofPred_and]
    refine MeasurableSet.iInter fun k => (measurableSet_pairCoordinateLimit (hL (trigCos k))
      ?_).inter (measurableSet_pairCoordinateLimit (hL (trigSin k)) ?_)
    · exact ((continuous_apply k).comp continuous_snd.snd.fst).borel_measurable
    · exact ((continuous_apply k).comp continuous_snd.snd.snd).borel_measurable
  convert hA.inter hB using 1
  ext z
  constructor
  · rintro ⟨W, hW, hRep, hCoord⟩
    refine ⟨⟨W, hW, hRep⟩, fun k => ⟨?_, ?_⟩⟩
    · rw [← (hCoord k).1]
      exact tendsto_deterministicPairTraceCoordinate hκ hκ₂ z.1 z.2.1 hW hRep _
    · rw [← (hCoord k).2]
      exact tendsto_deterministicPairTraceCoordinate hκ hκ₂ z.1 z.2.1 hW hRep _
  · rintro ⟨⟨W, hW, hRep⟩, hCoord⟩
    refine ⟨W, hW, hRep, fun k => ⟨?_, ?_⟩⟩
    · exact tendsto_nhds_unique (tendsto_deterministicPairTraceCoordinate hκ hκ₂ z.1 z.2.1
        hW hRep (trigCos k)) (hCoord k).1
    · exact tendsto_nhds_unique (tendsto_deterministicPairTraceCoordinate hκ hκ₂ z.1 z.2.1
        hW hRep (trigSin k)) (hCoord k).2

end YangMillsGlobal

end
