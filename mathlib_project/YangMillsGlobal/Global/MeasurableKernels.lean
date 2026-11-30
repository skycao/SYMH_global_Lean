/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatKernel
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatKernelCurv
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeEvolutionKernelComposition
import YangMillsGlobal.Heat.PositiveTimeEvolutionKernelSmooth
import YangMillsGlobal.Heat.RoughPropagationUniqueness
import YangMillsGlobal.InvNorm.GaugeInvNormMeasurability
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.Uniformity

/-! # Joint measurability of the positive-time covariant heat kernels -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology NNReal

namespace YangMillsGlobal

local notation "UnitTime" => Icc (0 : ℝ) 1
local notation "Lift" => ℝ × (Fin 2 → ℝ)
local notation "Kernel" E:arg => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#100; H7 kernels). The strictly ordered endpoints of a time slab. -/
private abbrev KernelSlab := {z : ℝ × ℝ // z.1 < z.2}

/-- Internal (#100; H7 kernels). The affine time map from the unit interval. -/
private def slabTime (a : KernelSlab) (r : UnitTime) : Icc a.val.1 a.val.2 :=
  ⟨a.val.1 + (a.val.2 - a.val.1) * (r : ℝ), by
    have h := sub_nonneg.mpr a.property.le
    exact ⟨le_add_of_nonneg_right (mul_nonneg h r.2.1), by
      linarith [mul_le_of_le_one_right h r.2.2]⟩⟩

/-- Internal (#100; H7 kernels). Normalize a physical time and clamp to the unit interval. -/
private noncomputable def slabCoordinate (a : KernelSlab) (s : ℝ) : UnitTime :=
  projIcc 0 1 zero_le_one ((s - a.val.1) / (a.val.2 - a.val.1))

/-- Internal (#100; H7 kernels). The clamped inverse is exact on the closed slab. -/
private theorem slabTime_coordinate (a : KernelSlab) (s : Icc a.val.1 a.val.2) :
    slabTime a (slabCoordinate a s) = s := by
  have h := sub_pos.mpr a.property
  have hs : ((s : ℝ) - a.val.1) / (a.val.2 - a.val.1) ∈ UnitTime :=
    ⟨div_nonneg (sub_nonneg.mpr s.2.1) h.le, (div_le_one h).2 (sub_le_sub_right s.2.2 _)⟩
  rw [slabCoordinate, projIcc_of_mem _ hs]
  apply Subtype.ext
  change a.val.1 + (a.val.2 - a.val.1) * ((↑s - a.val.1) / (a.val.2 - a.val.1)) = ↑s
  rw [mul_comm (a.val.2 - a.val.1), div_mul_cancel₀ _ h.ne', add_sub_cancel]

/-- Internal (#100; H7 kernels). The affine time map is a left inverse of normalization. -/
private theorem slabCoordinate_time (a : KernelSlab) (r : UnitTime) :
    slabCoordinate a (slabTime a r) = r := by
  have h := (sub_pos.mpr a.property).ne'
  have he : ((slabTime a r : ℝ) - a.val.1) / (a.val.2 - a.val.1) = (r : ℝ) := by
    change (a.val.1 + (a.val.2 - a.val.1) * (r : ℝ) - a.val.1) / _ = _
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h]
  rw [slabCoordinate, he, projIcc_of_mem _ r.2]

/-- Internal (#100; H7 kernels). Clamped normalization is jointly measurable. -/
private theorem measurable_slabCoordinate :
    Measurable (fun z : KernelSlab × ℝ => slabCoordinate z.1 z.2) := by
  apply continuous_projIcc.measurable.comp
  exact (measurable_snd.sub (measurable_subtype_coe.comp measurable_fst).fst).div
    ((measurable_subtype_coe.comp measurable_fst).snd.sub
      (measurable_subtype_coe.comp measurable_fst).fst)

section MildGraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

local notation "Field" => C(Torus2, E)
local notation "Path" => C(UnitTime, Field)
local notation "Coefficient" => C(UnitTime × Torus2, E →L[ℝ] E)
local notation "Parameters" => (KernelSlab × (Option (Fin 2) → Coefficient) × Field)

/-- Internal (#100; H7 kernels). Pull a continuous unit-slab coefficient to physical time. -/
private noncomputable def physicalCoefficient (a : KernelSlab) (C₀ : Coefficient) :
    C(Icc a.val.1 a.val.2 × Torus2, E →L[ℝ] E) :=
  ⟨fun z => C₀ (slabCoordinate a z.1, z.2), C₀.continuous.comp
    ((continuous_projIcc.comp (((continuous_subtype_val.comp continuous_fst).sub
      continuous_const).div_const _)).prodMk continuous_snd)⟩

/-- Internal (#100; H7 kernels). Pull a continuous unit-slab path to physical time. -/
private noncomputable def physicalPath (a : KernelSlab) (u : Path) :
    C(Icc a.val.1 a.val.2, Field) :=
  ⟨fun s => u (slabCoordinate a s), u.continuous.comp (continuous_projIcc.comp
    ((continuous_subtype_val.sub continuous_const).div_const _))⟩

/-- Internal (#100; H7 kernels). The flat operator for the potential or a drift term. -/
private noncomputable def slabHeatOperator (i : Option (Fin 2)) (r : ℝ) : Field →L[ℝ] Field :=
  i.elim (flatHeatEvolution (Real.toNNReal r)) (fun j => flatHeatEvolutionPartial j r)

/-- Internal (#100; H7 kernels). Joint strong continuity at positive delays. -/
private theorem continuous_slabHeatOperator (i : Option (Fin 2)) :
    Continuous (fun z : Ioi (0 : ℝ) × Field => slabHeatOperator i z.1 z.2) := by
  cases i with
  | none =>
    exact continuous_flatHeatEvolution_apply.comp
      ((continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd)
  | some j => exact continuous_flatHeatEvolutionPartial_apply j

/-- Internal (#100; H7 kernels). The flat operators have an integrable delay bound. -/
private theorem slabHeatOperator_bound (i : Option (Fin 2)) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ r : ℝ, 0 < r →
      ‖slabHeatOperator (E := E) i r‖ ≤ C₀ * (1 + r ^ (-(1 / 2 : ℝ))) := by
  cases i with
  | none =>
    refine ⟨1, zero_le_one, fun r hr => (norm_flatHeatEvolution_le_one _).trans ?_⟩
    rw [one_mul]
    exact le_add_of_nonneg_right (Real.rpow_nonneg hr.le _)
  | some j =>
    obtain ⟨C₀, hC, h⟩ := exists_norm_flatHeatEvolutionPartial_le (E := E) j
    exact ⟨C₀, hC, fun r hr => (h r hr).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC)⟩

/-- Internal (#100; H7 kernels). View the rate-zero mild right-hand side in unit time. -/
private noncomputable def unitMildRhs (p : Parameters) (u : Path) (r : UnitTime) : Field :=
  weightedHeatSlabRhs p.1.property.le (fun j => physicalCoefficient p.1 (p.2.1 (some j)))
    (physicalCoefficient p.1 (p.2.1 none)) 0 p.2.2 (physicalPath p.1 u) (slabTime p.1 r)

/-- Internal (#100; H7 kernels). Each term of the mild right-hand side is continuous in time. -/
private theorem continuous_unitMildRhs (p : Parameters) (u : Path) :
    Continuous (unitMildRhs p u) := by
  let a := p.1
  let V (i : Option (Fin 2)) :=
    heatSlabCoefficientCLM (physicalCoefficient a (p.2.1 i)) (physicalPath a u)
  have ht : Continuous (slabTime a) := (continuous_const.add
    (continuous_subtype_val.const_mul _)).subtype_mk _
  have hVolterra (i : Option (Fin 2)) : ContinuousOn
      (weightedHeatVolterraIntegral (slabHeatOperator i) 0 a.val.1 (IccExtend a.property.le (V i)))
      (Icc a.val.1 a.val.2) := by
    obtain ⟨C₀, hC, hK⟩ := slabHeatOperator_bound (E := E) i
    exact continuousOn_weightedHeatVolterraIntegral (continuous_slabHeatOperator i) hC hK
      le_rfl a.property.le ((V i).continuous.Icc_extend' (h := a.property.le)) (norm_nonneg _)
      (fun s => (V i).norm_coe_le_norm (projIcc _ _ a.property.le s))
  have hterm (i : Option (Fin 2)) : Continuous (fun r : UnitTime =>
      weightedHeatVolterraIntegral (slabHeatOperator i) 0 a.val.1
        (IccExtend a.property.le (V i)) (slabTime a r)) :=
    (hVolterra i).comp_continuous (continuous_subtype_val.comp ht) (fun r => (slabTime a r).2)
  have hflat : Continuous (fun r : UnitTime =>
      flatHeatEvolution (Real.toNNReal ((slabTime a r : ℝ) - a.val.1)) p.2.2) :=
    continuous_flatHeatEvolution_apply.comp
      ((continuous_real_toNNReal.comp ((continuous_subtype_val.comp ht).sub continuous_const))
        |>.prodMk continuous_const)
  convert (hflat.add (hterm none)).add ((hterm (some 0)).add (hterm (some 1))) using 1
  funext r
  simp only [Pi.add_apply, unitMildRhs, weightedHeatSlabRhs, zero_mul, neg_zero, Real.exp_zero,
    one_smul, Fin.sum_univ_two, show slabHeatOperator (E := E) none =
      (fun r => flatHeatEvolution (Real.toNNReal r)) from rfl,
    show ∀ j, slabHeatOperator (E := E) (some j) = flatHeatEvolutionPartial j from fun _ => rfl,
    V, a]

/-- Internal (#100; H7 kernels). Each mild equation at a fixed unit time is Borel. -/
private theorem measurable_unitMildRhs (r : UnitTime) :
    Measurable (fun p : Parameters × Path => unitMildRhs p.1 p.2 r) := by
  borelize E (E →L[ℝ] E)
  let a (p : Parameters × Path) := p.1.1
  let time (p : Parameters × Path) : ℝ := slabTime (a p) r
  have ha : Measurable a := measurable_fst.fst
  have hleft : Measurable (fun p => (a p).val.1) := (measurable_subtype_coe.comp ha).fst
  have hright : Measurable (fun p => (a p).val.2) := (measurable_subtype_coe.comp ha).snd
  have ht : Measurable time := hleft.add ((hright.sub hleft).mul_const (r : ℝ))
  let g (i : Option (Fin 2)) (z : (Parameters × Path) × ℝ) : Field :=
    IccExtend (a z.1).property.le (heatSlabCoefficientCLM
      (physicalCoefficient (a z.1) (z.1.1.2.1 i)) (physicalPath (a z.1) z.1.2)) z.2
  have hgm (i : Option (Fin 2)) : Measurable (g i) := by
    apply ContinuousMap.measurable_iff_eval.2
    intro x
    let w (z : (Parameters × Path) × ℝ) := slabCoordinate (a z.1)
      (projIcc _ _ (a z.1).property.le z.2)
    have hclamp : Measurable (fun z : (Parameters × Path) × ℝ =>
        (projIcc _ _ (a z.1).property.le z.2 : ℝ)) :=
      (hleft.comp measurable_fst).max ((hright.comp measurable_fst).min measurable_snd)
    have hw : Measurable w := measurable_slabCoordinate.comp
      ((ha.comp measurable_fst).prodMk hclamp)
    have hC : Measurable (fun z : (Parameters × Path) × ℝ => z.1.1.2.1 i (w z, x)) :=
      continuous_eval.measurable.comp
        (((measurable_pi_apply i).comp measurable_fst.fst.snd.fst).prodMk
          (hw.prodMk measurable_const))
    have hU : Measurable (fun z : (Parameters × Path) × ℝ => z.1.2 (w z) x) :=
      (ContinuousMap.measurable_eval x).comp
        (continuous_eval.measurable.comp (measurable_fst.snd.prodMk hw))
    have happly : Continuous (fun z : (E →L[ℝ] E) × E => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    change Measurable (fun z : (Parameters × Path) × ℝ => g i z x)
    simpa only [g, IccExtend_apply, heatSlabCoefficientCLM_apply, physicalCoefficient,
      physicalPath, ContinuousMap.coe_mk, w, Function.comp_def, projIcc] using
      happly.measurable.comp (hC.prodMk hU)
  have hVolterra (i : Option (Fin 2)) : Measurable (fun p : Parameters × Path =>
      weightedHeatVolterraIntegral (slabHeatOperator i) 0 (a p).val.1
        (fun s => g i (p, s)) (time p)) := by
    let A : Set ((Parameters × Path) × ℝ) := {z | (a z.1).val.1 < z.2 ∧ z.2 < time z.1}
    let B : Set ((Parameters × Path) × ℝ) := {z | (a z.1).val.1 < z.2 ∧ z.2 ≤ time z.1}
    have hA : MeasurableSet A := (measurableSet_lt (hleft.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (ht.comp measurable_fst))
    have hB : MeasurableSet B :=
      (measurableSet_lt (hleft.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (ht.comp measurable_fst))
    let H (z : A) : Field := slabHeatOperator i (time z.val.1 - z.val.2) (g i z.val)
    have hm : Measurable H := (continuous_slabHeatOperator i).measurable.comp
      ((((ht.comp measurable_fst).sub measurable_snd).comp measurable_subtype_coe).subtype_mk
        (h := fun z : A => sub_pos.mpr z.property.2) |>.prodMk
          ((hgm i).comp measurable_subtype_coe))
    classical
    let F (z : (Parameters × Path) × ℝ) : Field := if hz : z ∈ A then H ⟨z, hz⟩ else 0
    have hF : Measurable F := hm.dite measurable_const hA
    have hIntegral := ((hF.indicator hB).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable
    convert hIntegral using 1
    funext p
    have hle := (slabTime (a p) r).2.1
    have he : (fun s => B.indicator F (p, s)) =
        (Ioc (a p).val.1 (time p)).indicator (fun s => F (p, s)) := rfl
    rw [he, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hle,
      weightedHeatVolterraIntegral]
    apply intervalIntegral.integral_congr_Ioo_of_le hle
    intro s hs
    have hsA : (p, s) ∈ A := hs
    simp only [zero_mul, neg_zero, Real.exp_zero, one_smul, F, dite_eq_left hsA, H]
  have hflat : Measurable (fun p : Parameters × Path =>
      flatHeatEvolution (Real.toNNReal (time p - (a p).val.1)) p.1.2.2) :=
    continuous_flatHeatEvolution_apply.measurable.comp
      ((continuous_real_toNNReal.measurable.comp (ht.sub hleft)).prodMk measurable_fst.snd.snd)
  convert (hflat.add (hVolterra none)).add ((hVolterra (some 0)).add (hVolterra (some 1))) using 1
  funext p
  simp only [Pi.add_apply, unitMildRhs, weightedHeatSlabRhs, zero_mul, neg_zero, Real.exp_zero,
    one_smul, Fin.sum_univ_two, show slabHeatOperator (E := E) none =
      (fun r => flatHeatEvolution (Real.toNNReal r)) from rfl,
    show ∀ j, slabHeatOperator (E := E) (some j) = flatHeatEvolutionPartial j from fun _ => rfl,
    g, a, time]

/-- Internal (#100; H7 kernels). The continuous mild path is specified by a Borel graph. -/
private theorem measurableSet_unitMildGraph : MeasurableSet {z : Parameters × Path |
    ∀ r, z.2 r = unitMildRhs z.1 z.2 r} := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq UnitTime
  rw [show {z : Parameters × Path | ∀ r, z.2 r = unitMildRhs z.1 z.2 r} =
      ⋂ k, {z : Parameters × Path | z.2 (d k) = unitMildRhs z.1 z.2 (d k)} from by
    ext z
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h k => h (d k), fun h r =>
      (isClosed_eq z.2.continuous (continuous_unitMildRhs z.1 z.2)).closure_subset_iff.mpr
        (Set.range_subset_iff.mpr h) (hd r)⟩]
  exact MeasurableSet.iInter fun k => measurableSet_eq_fun
    ((ContinuousMap.measurable_eval (d k)).comp measurable_snd) (measurable_unitMildRhs (d k))

/-- Internal (#100; H7 kernels). A family of mild paths is measurable once its endpoints,
continuous coefficients, and initial datum are measurable. -/
private theorem measurable_unitMildPath {P : Type*} [mP : MeasurableSpace P]
    {p : P → Parameters} {u : P → Path} (hp : Measurable[mP, _] p)
    (hu : ∀ x r, u x r = unitMildRhs (p x) (u x) r) : Measurable[mP, _] u := by
  let G : Set (Parameters × Path) := {z | ∀ r, z.2 r = unitMildRhs z.1 z.2 r}
  let proj : G → Parameters := fun z => z.val.1
  have hG : MeasurableSet G := measurableSet_unitMildGraph
  have hEnds : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have : StandardBorelSpace KernelSlab := hEnds.standardBorel
  have : SecondCountableTopology Torus2 := inferInstance
  have : LocallyCompactSpace Torus2 := inferInstance
  have : LocallyCompactSpace UnitTime := isClosed_Icc.locallyCompactSpace
  have : CompactSpace UnitTime := isCompact_iff_compactSpace.mp isCompact_Icc
  have : CompactSpace (UnitTime × Torus2) := inferInstance
  have : SecondCountableTopology E := inferInstance
  have : FiniteDimensional ℝ (E →L[ℝ] E) := ContinuousLinearMap.finiteDimensional
  have : SecondCountableTopology (E →L[ℝ] E) := inferInstance
  have : CompleteSpace (E →L[ℝ] E) := inferInstance
  have : SecondCountableTopology Field := inferInstance
  have : SecondCountableTopology Coefficient := inferInstance
  have : CompleteSpace Coefficient := inferInstance
  have : TopologicalSpace.IsCompletelyMetrizableSpace Coefficient :=
    @MetricSpace.toIsCompletelyMetrizableSpace Coefficient
      (ContinuousMap.instMetricSpace (UnitTime × Torus2))
      ‹CompleteSpace Coefficient›
  have : PolishSpace Field := inferInstance
  have : PolishSpace Coefficient := inferInstance
  have : PolishSpace Path := inferInstance
  have : StandardBorelSpace Path := inferInstance
  have : StandardBorelSpace Field := inferInstance
  have : StandardBorelSpace Coefficient := inferInstance
  have : MeasurableSpace.CountablySeparated KernelSlab := inferInstance
  have : MeasurableSpace.CountablySeparated Field := inferInstance
  have : MeasurableSpace.CountablySeparated Coefficient := inferInstance
  have : StandardBorelSpace G := hG.standardBorel
  have hProj : Measurable proj := measurable_fst.comp measurable_subtype_coe
  have hInj : Injective proj := by
    intro ⟨⟨a, v⟩, hv⟩ ⟨⟨b, w⟩, hw⟩ h
    change a = b at h
    subst b
    have hEquation {v : Path} (hv : ∀ r, v r = unitMildRhs a v r)
        (s : Icc a.1.val.1 a.1.val.2) := hv (slabCoordinate a.1 s)
    have he := heatSlabMild_unique a.1.property.le
      (fun j => physicalCoefficient a.1 (a.2.1 (some j))) (physicalCoefficient a.1 (a.2.1 none))
      a.2.2 (u := physicalPath a.1 v) (v := physicalPath a.1 w)
      (fun s => by simpa only [physicalPath, ContinuousMap.coe_mk, unitMildRhs,
        slabTime_coordinate] using hEquation hv s)
      (fun s => by simpa only [physicalPath, ContinuousMap.coe_mk, unitMildRhs,
        slabTime_coordinate] using hEquation hw s)
    apply Subtype.ext
    refine Prod.ext rfl (ContinuousMap.ext fun r => ?_)
    have h := congrArg (fun q : C(Icc a.1.val.1 a.1.val.2, Field) => q (slabTime a.1 r)) he
    simpa only [physicalPath, ContinuousMap.coe_mk, slabCoordinate_time] using h
  let F (x : P) : G := ⟨(p x, u x), hu x⟩
  have hF : Measurable[mP, _] F := (hProj.measurableEmbedding hInj).measurable_comp_iff.1 hp
  exact measurable_snd.comp (measurable_subtype_coe.comp hF)

/-- Internal (#100; H7 kernels). The lifted endpoint acts measurably on measurable data
and coefficients on moving closed slabs. -/
private theorem measurable_liftedEndpoint {P : Type*} [mP : MeasurableSpace P]
    (a : P → KernelSlab) (ha : Measurable[mP, _] a)
    (C₀ : P → Option (Fin 2) → ℝ → Torus2 → E →L[ℝ] E)
    (hC : ∀ p i, ContDiffOn ℝ ∞ (fun z : Lift => C₀ p i z.1 (torusProj z.2))
      (Icc (a p).val.1 (a p).val.2 ×ˢ univ))
    (hm : ∀ i r x, Measurable[mP, borel _] (fun p => C₀ p i (slabTime (a p) r) x))
    (f : P → Field) (hf : Measurable[mP, _] f) :
    Measurable[mP, _] (fun p => liftedHeatEndpointCLM (a p).property
      (fun j => C₀ p (some j)) (C₀ p none) (fun j => (hC p (some j)).of_le (by simp))
      ((hC p none).of_le (by simp)) (f p)) := by
  borelize (E →L[ℝ] E)
  let C₁ (p : P) (i : Option (Fin 2)) : Coefficient :=
    ⟨fun z => C₀ p i (slabTime (a p) z.1) z.2,
      (continuous_torusLift_slab (hC p i).continuousOn).comp
        (((continuous_const.add (continuous_subtype_val.const_mul _)).subtype_mk _).prodMap
          continuous_id)⟩
  let param (p : P) : Parameters := (a p, C₁ p, f p)
  have hparam : Measurable[mP, _] param := ha.prodMk
    ((Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.2
      fun z => hm i z.1 z.2).prodMk hf)
  let U (p : P) := liftedHeatPathCLM (a p).property (fun j => C₀ p (some j)) (C₀ p none)
    (fun j => (hC p (some j)).of_le (by simp)) ((hC p none).of_le (by simp)) (f p)
  let u (p : P) : Path :=
    ⟨fun r => U p (slabTime (a p) r), (U p).continuous.comp
      ((continuous_const.add (continuous_subtype_val.const_mul _)).subtype_mk _)⟩
  have hU (p : P) : physicalPath (a p) (u p) = U p := by
    apply ContinuousMap.ext
    intro s
    change U p (slabTime (a p) (slabCoordinate (a p) s)) = U p s
    rw [slabTime_coordinate]
  have hCoe (p : P) (i : Option (Fin 2)) : physicalCoefficient (a p) (C₁ p i) =
      torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn (a p).property
        ((hC p i).of_le (by simp))) := by
    apply ContinuousMap.ext
    rintro ⟨s, x⟩
    rw [torusC1SlabCoefficientValue_apply, torusC1SlabOfContDiffOn_apply]
    change C₀ p i (slabTime (a p) (slabCoordinate (a p) s)) x = C₀ p i s x
    rw [slabTime_coordinate]
  have hu (p : P) (r : UnitTime) : u p r = unitMildRhs (param p) (u p) r := by
    change U p (slabTime (a p) r) = weightedHeatSlabRhs _
      (fun j => physicalCoefficient (a p) (C₁ p (some j)))
      (physicalCoefficient (a p) (C₁ p none)) 0 (f p) (physicalPath (a p) (u p)) _
    simp only [hCoe, hU]
    exact isLiftedHeatSlabMild_liftedHeatPathCLM (a p).property
      (fun j => C₀ p (some j)) (C₀ p none) _ _ (f p) (slabTime (a p) r)
  have htime (p : P) : slabTime (a p) ⟨1, zero_le_one, le_rfl⟩ =
      ⟨(a p).val.2, (a p).property.le, le_rfl⟩ := by
    apply Subtype.ext
    change (a p).val.1 + ((a p).val.2 - (a p).val.1) * 1 = (a p).val.2
    rw [mul_one, add_sub_cancel]
  have heval (p : P) : u p ⟨1, zero_le_one, le_rfl⟩ =
      liftedHeatEndpointCLM (a p).property (fun j => C₀ p (some j)) (C₀ p none)
        (fun j => (hC p (some j)).of_le (by simp)) ((hC p none).of_le (by simp)) (f p) := by
    rw [liftedHeatEndpointCLM_apply]
    change U p (slabTime (a p) _) = U p _
    rw [htime]
  simp_rw [← heval]
  exact (ContinuousMap.measurable_eval _).comp (measurable_unitMildPath hparam hu)

/-- Internal (#100; H7 kernels). Operator-norm measurability follows from measurability
on each vector of a finite basis. -/
private theorem measurable_kernelEndomorphism {P : Type*} [mP : MeasurableSpace P]
    (A : P → E →L[ℝ] E) (hA : ∀ v, Measurable[mP, borel E] (fun p => A p v)) :
    Measurable[mP, borel _] A := by
  classical
  borelize E (E →L[ℝ] E)
  let b := Module.finBasis ℝ E
  let coord (i : Fin (Module.finrank ℝ E)) :=
    (ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap
  have hEq : A = fun p => ∑ i, (coord i).smulRight (A p (b i)) := by
    funext p
    ext v
    calc
      _ = A p (∑ i, (coord i) v • b i) := congrArg (A p) (b.sum_equivFun v).symm
      _ = _ := by simp only [map_sum, map_smul, sum_apply, ContinuousLinearMap.smulRight_apply]
  rw [hEq]
  exact Finset.measurable_sum _ fun i _ =>
    ((ContinuousLinearMap.smulRightL ℝ E E) (coord i)).continuous.measurable.comp (hA (b i))

/-- Internal (#100; H7 kernels). The lifted kernel is measurable as a continuous spatial
kernel. Testing against the flat heat mollifier recovers every point evaluation. -/
private theorem measurable_liftedKernel {P : Type*} [mP : MeasurableSpace P]
    (a : P → KernelSlab) (ha : Measurable[mP, _] a)
    (C₀ : P → Option (Fin 2) → ℝ → Torus2 → E →L[ℝ] E)
    (hC : ∀ p i, ContDiffOn ℝ ∞ (fun z : Lift => C₀ p i z.1 (torusProj z.2))
      (Icc (a p).val.1 (a p).val.2 ×ˢ univ))
    (hm : ∀ i r x, Measurable[mP, borel _] (fun p => C₀ p i (slabTime (a p) r) x)) :
    Measurable[mP, _] (fun p => liftedHeatKernel (a p).property
      (fun j => C₀ p (some j)) (C₀ p none) (fun j => (hC p (some j)).of_le (by simp))
      ((hC p none).of_le (by simp))) := by
  borelize E (E →L[ℝ] E)
  have : FiniteDimensional ℝ (E →L[ℝ] E) := ContinuousLinearMap.finiteDimensional
  have : SecondCountableTopology (E →L[ℝ] E) := inferInstance
  apply ContinuousMap.measurable_iff_eval.2
  rintro ⟨y, x⟩
  apply measurable_kernelEndomorphism
  intro e
  let K (p : P) := liftedHeatKernel (a p).property (fun j => C₀ p (some j)) (C₀ p none)
    (fun j => (hC p (some j)).of_le (by simp)) ((hC p none).of_le (by simp))
  let δ (k : ℕ) : ℝ≥0 := 1 / ((k : ℝ≥0) + 1)
  have hδ (k : ℕ) : (0 : ℝ) < δ k := by
    rw [NNReal.coe_pos]
    exact div_pos zero_lt_one (add_pos_of_nonneg_of_pos zero_le zero_lt_one)
  let test (k : ℕ) : Field := ⟨fun z => torusHeatKernel (δ k) (z - y) • e,
    ((continuous_torusHeatKernel (hδ k)).comp (continuous_id.sub continuous_const)).smul
      continuous_const⟩
  let u (k : ℕ) (p : P) := liftedHeatEndpointCLM (a p).property
    (fun j => C₀ p (some j)) (C₀ p none) (fun j => (hC p (some j)).of_le (by simp))
    ((hC p none).of_le (by simp)) (test k) x
  have hum (k : ℕ) : Measurable[mP, borel E] (u k) :=
    (ContinuousMap.measurable_eval x).comp
      (measurable_liftedEndpoint a ha C₀ hC hm (fun _ => test k) measurable_const)
  change Measurable[mP, borel E] (fun p => K p (y, x) e)
  refine measurable_of_tendsto_metrizable hum (tendsto_pi_nhds.2 fun p => ?_)
  let v : Field := ⟨fun z => K p (z, x) e,
    ((K p).continuous.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const⟩
  have hu (k : ℕ) : u k p = flatHeatEvolution (δ k) v y := by
    have hK := isTorusIntegralKernel_liftedHeatKernel (a p).property
      (fun j => C₀ p (some j)) (C₀ p none) (fun j => (hC p (some j)).of_le (by simp))
      ((hC p none).of_le (by simp)) (test k) x
    change u k p = ∫ z, K p (z, x) (test k z) at hK
    rw [hK, flatHeatEvolution_apply_pos_kernel_sub (hδ k)]
    apply integral_congr_ae
    filter_upwards with z
    change K p (z, x) (torusHeatKernel (δ k) (z - y) • e) =
      torusHeatKernel (δ k) (y - z) • K p (z, x) e
    rw [map_smul, ← neg_sub z y, torusHeatKernel_neg (hδ k)]
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := (continuous_eval_const y : Continuous (fun f : Field => f y)).continuousAt.tendsto
    |>.comp ((continuousAt_flatHeatEvolution_zero v).tendsto.comp hδlim)
  simp_rw [hu]
  simpa only [Function.comp_def, flatHeatEvolution_zero, ContinuousLinearMap.id_apply,
    v, ContinuousMap.coe_mk] using hlim

end MildGraph

section KernelIdentification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Internal (#100; H7 kernels). A fundamental solution agrees on each closed positive
window with the lifted evolution's spatial kernel, by uniqueness of the mild path. -/
private theorem eq_liftedKernel_of_fundamental {L : ℝ → (Torus2 → E) → Torus2 → E}
    {T s t : ℝ} {K : Kernel E} (hK : IsFundamentalSolOn L T K)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (D : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hD : ∀ j, ContDiffOn ℝ ∞ (fun z : Lift => D j z.1 (torusProj z.2)) (Icc s t ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun z : Lift => c z.1 (torusProj z.2)) (Icc s t ×ˢ univ))
    (hL : ∀ r ∈ Icc s t, ∀ f : Torus2 → E, ContDiff ℝ 2 (f ∘ torusProj) → ∀ x,
      L r f x = torusDivergenceHeatOperator D c r f x) (y x : Torus2) :
    K s y t x = liftedHeatKernel hst D c (fun j => (hD j).of_le (by simp))
      (hc.of_le (by simp)) (y, x) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let Q := liftedHeatKernel hst D c (fun j => (hD j).of_le (by simp)) (hc.of_le (by simp))
  let z₁ (η : Fin 2 → ℝ) : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) := (s, η, t, ξ)
  have hz₁ : ContDiff ℝ ∞ z₁ :=
    contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
  have hKs : ContDiff ℝ ∞ ((fun z => K s z t (torusProj ξ)) ∘ torusProj) :=
    hK.1.comp_contDiff hz₁ (fun _ => ⟨hs, hst, ht⟩)
  let z₂ (η : Fin 2 → ℝ) : Lift × Lift := ((s, η), (t, ξ))
  have hz₂ : ContDiff ℝ ∞ z₂ :=
    (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
  have hQs : ContDiff ℝ ∞ ((fun z => Q (z, torusProj ξ)) ∘ torusProj) := by
    have h := (contDiffOn_infty_liftedHeatKernelOnRealTimeSpace D c hD hc).comp_contDiff hz₂
      (fun _ => ⟨le_rfl, hst, le_rfl⟩)
    simpa only [Function.comp_def, z₂, liftedHeatKernelOnRealTimeSpace,
      dite_eq_left (show s ≤ s ∧ s < t ∧ t ≤ t from ⟨le_rfl, hst, le_rfl⟩),
      liftedHeatKernelAtTimeGap, Q] using h
  have hTest (f : Torus2 → E) (hf : ContDiff ℝ ∞ (f ∘ torusProj)) :
      (∫ z, K s z t (torusProj ξ) (f z)) = ∫ z, Q (z, torusProj ξ) (f z) := by
    obtain ⟨u, hu, hu₀, huK⟩ := (hK.mono_horizon ht).2 s ⟨hs, hst⟩ f hf
    have hu' : IsClassicalSolOn (torusDivergenceHeatOperator D c) (Icc s t) u := by
      refine ⟨hu.1, fun r hr z => ?_⟩
      have hr' := interior_subset hr
      have hSlice := contDiff_torusLift_slice (hu.1.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)) hr'
      rw [← hL r hr' (u r) hSlice z]
      exact hu.2 r hr z
    obtain ⟨U, hU, hUMild⟩ :=
      exists_isLiftedDivergenceHeatSlabMild_of_classical hst D c hD hc u hu'
    let f₀ : C(Torus2, E) := ⟨f, continuous_of_continuous_comp_torusProj hf.continuous⟩
    have hInit : U ⟨s, le_rfl, hst.le⟩ = f₀ := ContinuousMap.ext fun z => by
      rw [hU, hu₀]
      rfl
    rw [hInit] at hUMild
    have hEq : U = liftedHeatPathCLM hst D c (fun j => (hD j).of_le (by simp))
        (hc.of_le (by simp)) f₀ :=
      heatSlabMild_unique hst.le _ _ f₀ hUMild
        (isLiftedHeatSlabMild_liftedHeatPathCLM hst D c _ _ f₀)
    rw [← huK t ⟨hst, le_rfl⟩, ← hU ⟨t, hst.le, le_rfl⟩, hEq,
      ← liftedHeatEndpointCLM_apply]
    exact isTorusIntegralKernel_liftedHeatKernel hst D c
      (fun j => (hD j).of_le (by simp)) (hc.of_le (by simp)) f₀ (torusProj ξ)
  exact congrFun (eq_of_integral_kernel_apply_eq hKs hQs hTest) y

/-- Internal (#100; H7 kernels). Set the kernel to zero away from strict positive gaps. -/
private noncomputable def kernelZeroExtend (T : ℝ) (K : Kernel E) : Kernel E := by
  classical
  exact fun s y t x => if 0 < s ∧ s < t ∧ t ≤ T then K s y t x else 0

/-- Internal (#100; H7 kernels). The fixed off-domain value preserves the kernel predicate. -/
private theorem isFundamental_kernelZeroExtend {L : ℝ → (Torus2 → E) → Torus2 → E}
    {T : ℝ} {K : Kernel E} (hK : IsFundamentalSolOn L T K) :
    IsFundamentalSolOn L T (kernelZeroExtend T K) := by
  refine ⟨hK.1.congr (fun _ hz => ite_eq_left hz), fun s hs f hf => ?_⟩
  obtain ⟨u, hu, hInit, hEq⟩ := hK.2 s hs f hf
  refine ⟨u, hu, hInit, fun t ht x => ?_⟩
  have hGap : 0 < s ∧ s < t ∧ t ≤ T := ⟨hs.1, ht.1, ht.2⟩
  simpa only [kernelZeroExtend, ite_eq_left hGap] using hEq t ht x

/-- Internal (#100; H7 kernels). A family of fundamental solutions is jointly measurable
after zero extension, given measurable smooth divergence-form coefficient evaluations. -/
private theorem measurable_fundamentalKernel {X : Type*} [mX : MeasurableSpace X]
    (T : X → ℝ) (hT : Measurable[mX, _] T)
    (L : X → ℝ → (Torus2 → E) → Torus2 → E) (K : X → Kernel E)
    (hK : ∀ x, IsFundamentalSolOn (L x) (T x) (K x))
    (C₀ : X → Option (Fin 2) → ℝ → Torus2 → E →L[ℝ] E)
    (hC : ∀ x {s t : ℝ}, 0 < s → s < t → t ≤ T x → ∀ i,
      ContDiffOn ℝ ∞ (fun z : Lift => C₀ x i z.1 (torusProj z.2)) (Icc s t ×ˢ univ))
    (hm : ∀ i y, Measurable[_, borel _]
      (fun w : {w : X × ℝ // w.2 ∈ Ioc 0 (T w.1)} => C₀ w.val.1 i w.val.2 y))
    (hL : ∀ x r, r ∈ Ioc 0 (T x) → ∀ f : Torus2 → E, ContDiff ℝ 2 (f ∘ torusProj) → ∀ y,
      L x r f y = torusDivergenceHeatOperator (fun j => C₀ x (some j)) (C₀ x none) r f y) :
    Measurable[_, borel _] (fun z : X × ℝ × Torus2 × ℝ × Torus2 =>
      kernelZeroExtend (T z.1) (K z.1) z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  borelize (E →L[ℝ] E)
  let Z := X × ℝ × Torus2 × ℝ × Torus2
  let mZ : MeasurableSpace Z := (inferInstance : MeasurableSpace (X × ℝ × Torus2 × ℝ × Torus2))
  let A : Set Z := {z | 0 < z.2.1 ∧ z.2.1 < z.2.2.2.1 ∧ z.2.2.2.1 ≤ T z.1}
  have hA : MeasurableSet[mZ] A :=
    (measurableSet_lt measurable_const measurable_snd.fst).inter
      ((measurableSet_lt measurable_snd.fst measurable_snd.snd.snd.fst).inter
        (measurableSet_le measurable_snd.snd.snd.fst (hT.comp measurable_fst)))
  let a (z : A) : KernelSlab := ⟨(z.val.2.1, z.val.2.2.2.1), z.property.2.1⟩
  have ha : Measurable a :=
    ((measurable_snd.fst.prodMk measurable_snd.snd.snd.fst).comp measurable_subtype_coe).subtype_mk
  let F (z : A) (i : Option (Fin 2)) := C₀ z.val.1 i
  have hSmooth (z : A) (i : Option (Fin 2)) :
      ContDiffOn ℝ ∞ (fun w : Lift => F z i w.1 (torusProj w.2))
        (Icc (a z).val.1 (a z).val.2 ×ˢ univ) :=
    hC z.val.1 z.property.1 z.property.2.1 z.property.2.2 i
  have hMeas (i : Option (Fin 2)) (r : UnitTime) (y : Torus2) :
      Measurable[_, borel _] (fun z : A => F z i (slabTime (a z) r) y) := by
    have ha₁ := (measurable_subtype_coe.comp ha).fst
    have ha₂ := (measurable_subtype_coe.comp ha).snd
    have ht₀ : Measurable (fun z : A => (slabTime (a z) r : ℝ)) :=
      ha₁.add ((ha₂.sub ha₁).mul_const (r : ℝ))
    exact (hm i y).comp (((measurable_fst.comp measurable_subtype_coe).prodMk ht₀).subtype_mk
      (h := fun z : A => ⟨z.property.1.trans_le (slabTime (a z) r).2.1,
        (slabTime (a z) r).2.2.trans z.property.2.2⟩))
  let U (z : A) := liftedHeatKernel (a z).property (fun j => F z (some j)) (F z none)
    (fun j => (hSmooth z (some j)).of_le (by simp)) ((hSmooth z none).of_le (by simp))
  have hU : Measurable U := measurable_liftedKernel a ha F hSmooth hMeas
  have hEval : Measurable[_, borel _] (fun z : A => U z (z.val.2.2.1, z.val.2.2.2.2)) :=
    continuous_eval.measurable.comp (hU.prodMk
      ((measurable_snd.snd.fst.prodMk measurable_snd.snd.snd.snd).comp measurable_subtype_coe))
  classical
  convert hEval.dite (measurable_const (a := (0 : E →L[ℝ] E))) hA using 1
  funext z
  by_cases hz : z ∈ A
  · rw [dite_eq_left hz]
    have hz' : 0 < z.2.1 ∧ z.2.1 < z.2.2.2.1 ∧ z.2.2.2.1 ≤ T z.1 := hz
    rw [kernelZeroExtend, ite_eq_left hz']
    exact eq_liftedKernel_of_fundamental (hK z.1) hz'.1 hz'.2.1 hz'.2.2 _ _
      (fun j => hSmooth ⟨z, hz⟩ (some j)) (hSmooth ⟨z, hz⟩ none)
      (fun r hr => hL z.1 r ⟨hz'.1.trans_le hr.1, hr.2.trans hz'.2.2⟩) _ _
  · have hz' : ¬ (0 < z.2.1 ∧ z.2.1 < z.2.2.2.1 ∧ z.2.2.2.1 ≤ T z.1) := hz
    rw [dite_eq_right hz, kernelZeroExtend, ite_eq_right hz']

end KernelIdentification

section CovariantCoefficients

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Internal (#100; H7 kernels). Moving the derivative from the drift to the flat heat
operator subtracts the divergence of the drift from the potential. -/
private noncomputable def divergenceCoefficients
    (D : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (d : ℝ → Torus2 → E →L[ℝ] E) :
    Option (Fin 2) → ℝ → Torus2 → E →L[ℝ] E :=
  fun i => i.elim (fun r y => d r y - ∑ j, torusPartial j (D j r) y) D

omit [FiniteDimensional ℝ E] in
/-- Internal (#100; H7 kernels). Smooth ordinary coefficients yield smooth corrected
coefficients on the same closed slab. -/
private theorem contDiffOn_divergenceCoefficients {s t : ℝ} (hst : s < t)
    {D : Fin 2 → ℝ → Torus2 → E →L[ℝ] E} {d : ℝ → Torus2 → E →L[ℝ] E}
    (hD : ∀ j, ContDiffOn ℝ ∞ (fun z : Lift => D j z.1 (torusProj z.2)) (Icc s t ×ˢ univ))
    (hd : ContDiffOn ℝ ∞ (fun z : Lift => d z.1 (torusProj z.2)) (Icc s t ×ˢ univ))
    (i : Option (Fin 2)) :
    ContDiffOn ℝ ∞ (fun z : Lift => divergenceCoefficients D d i z.1 (torusProj z.2))
      (Icc s t ×ˢ univ) := by
  cases i with
  | some j => exact hD j
  | none =>
    rw [contDiffOn_infty]
    intro k
    have hTerm (j : Fin 2) := contDiffOn_torusPartial_lift (f := D j) hst
      (m := (k : ℕ∞ω)) (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp (hD j)) k.succ) j
    simpa only [divergenceCoefficients, Option.elim_none, Fin.sum_univ_two] using
      ((contDiffOn_infty.mp hd) k).sub ((hTerm 0).add (hTerm 1))

/-- Internal (#100; H7 kernels). Joint kernel measurability for the ordinary coordinate
expansion of a parabolic generator. -/
private theorem measurable_ordinaryKernel {X : Type*} [mX : MeasurableSpace X]
    (T : X → ℝ) (hT : Measurable[mX, _] T)
    (L : X → ℝ → (Torus2 → E) → Torus2 → E) (K : X → Kernel E)
    (hK : ∀ x, IsFundamentalSolOn (L x) (T x) (K x))
    (D : X → Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (d : X → ℝ → Torus2 → E →L[ℝ] E)
    (hD : ∀ x j, ContDiffOn ℝ ∞ (fun z : Lift => D x j z.1 (torusProj z.2))
      (Ioc 0 (T x) ×ˢ univ))
    (hd : ∀ x {s t : ℝ}, 0 < s → s < t → t ≤ T x →
      ContDiffOn ℝ ∞ (fun z : Lift => d x z.1 (torusProj z.2)) (Icc s t ×ˢ univ))
    (hDm : ∀ j y, Measurable[_, borel _]
      (fun w : {w : X × ℝ // w.2 ∈ Ioc 0 (T w.1)} => D w.val.1 j w.val.2 y))
    (hdm : ∀ y, Measurable[_, borel _]
      (fun w : {w : X × ℝ // w.2 ∈ Ioc 0 (T w.1)} => d w.val.1 w.val.2 y))
    (hL : ∀ x r, r ∈ Ioc 0 (T x) → ∀ f : Torus2 → E, ContDiff ℝ 2 (f ∘ torusProj) → ∀ y,
      L x r f y = (∑ j, (torusPartial j (torusPartial j f) y +
        D x j r y (torusPartial j f y))) + d x r y (f y)) :
    Measurable[_, borel _] (fun z : X × ℝ × Torus2 × ℝ × Torus2 =>
      kernelZeroExtend (T z.1) (K z.1) z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  borelize (E →L[ℝ] E)
  have : FiniteDimensional ℝ (E →L[ℝ] E) := ContinuousLinearMap.finiteDimensional
  have : SecondCountableTopology (E →L[ℝ] E) := inferInstance
  apply measurable_fundamentalKernel T hT L K hK (fun x => divergenceCoefficients (D x) (d x))
  · intro x s t hs hst ht i
    exact contDiffOn_divergenceCoefficients hst
      (fun j => (hD x j).mono (Set.prod_mono (fun _ hr => ⟨hs.trans_le hr.1, hr.2.trans ht⟩)
        Subset.rfl)) (hd x hs hst ht) i
  · intro i y
    cases i with
    | some j => exact hDm j y
    | none =>
      exact (hdm y).sub (Finset.measurable_sum _ fun j _ =>
        measurable_torusPartial (hDm j) (fun w =>
          (contDiff_torusLift_slice (hD w.val.1 j) w.property).differentiable (by simp)) j y)
  · intro x r hr f hf y
    rw [hL x r hr f hf y]
    simp only [divergenceCoefficients, Option.elim_some, Option.elim_none,
      torusDivergenceHeatOperator, sub_add_cancel, Finset.sum_add_distrib, add_assoc]

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#100; H7 kernels). The one-form value space is finite-dimensional. -/
private local instance kernelConnFiniteDimensional : FiniteDimensional ℝ Conn :=
  Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (Fin 2 → 𝔤)).symm

/-- Internal (#100; H7 kernels). The scalar covariant drift and potential depend
measurably on the connection evaluations and their spatial derivatives. -/
private theorem measurable_scalarCoefficients {P : Type*} [mP : MeasurableSpace P]
    (act : 𝔤 →L[ℝ] E →L[ℝ] E) (A : P → Torus2 → Conn)
    (hA : ∀ y, Measurable[mP, borel Conn] (fun p => A p y))
    (hDiff : ∀ p, Differentiable ℝ (A p ∘ torusProj)) (y : Torus2) :
    (∀ j, Measurable[mP, borel _] (fun p => covLapFirstOrder act (A p) j y)) ∧
      Measurable[mP, borel _] (fun p => covLapZerothOrder act (A p) y) := by
  borelize 𝔤 Conn (E →L[ℝ] E)
  let proj (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hVal (j : Fin 2) (z : Torus2) : Measurable[mP, borel 𝔤] (fun p => A p z j) :=
    (proj j).continuous.measurable.comp (hA z)
  have hEntry (j : Fin 2) : Measurable[mP, borel _] (fun p => act (A p y j)) :=
    act.continuous.measurable.comp (hVal j y)
  refine ⟨fun j => (hEntry j).const_smul (2 : ℝ), ?_⟩
  unfold covLapZerothOrder
  apply Finset.measurable_sum
  intro j _
  have hPartial := measurable_torusPartial (hVal j) (fun p =>
    (proj j).differentiable.comp (hDiff p)) j y
  have hComp : Continuous (fun q : (E →L[ℝ] E) × (E →L[ℝ] E) => q.1.comp q.2) :=
    continuous_fst.clm_comp continuous_snd
  exact (act.continuous.measurable.comp hPartial).add
    (hComp.measurable.comp ((hEntry j).prodMk (hEntry j)))

/-- Internal (#100; H7 kernels). The curved drift is componentwise and the potential
has a measurable curvature contribution. -/
private theorem measurable_curvedCoefficients {P : Type*} [mP : MeasurableSpace P]
    (S : YMHSetting n 𝔤 V) (A : P → Torus2 → Conn)
    (hA : ∀ y, Measurable[mP, borel Conn] (fun p => A p y))
    (hDiff : ∀ p, Differentiable ℝ (A p ∘ torusProj)) (y : Torus2) :
    (∀ j, Measurable[mP, borel _] (fun p =>
      covLapCurvFirstOrder S.bracket.toContinuousBilinearMap (A p) j y)) ∧
      Measurable[mP, borel _] (fun p =>
        covLapCurvZerothOrder S S.bracket.toContinuousBilinearMap (A p) y) := by
  borelize 𝔤 Conn (𝔤 →L[ℝ] 𝔤)
  let act := S.bracket.toContinuousBilinearMap
  have hCoeff := measurable_scalarCoefficients act A hA hDiff y
  have hVal (z : Torus2) (j : Fin 2) : Measurable[mP, borel 𝔤] (fun p => A p z j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.measurable.comp (hA z)
  have hEval (M : P → 𝔤 →L[ℝ] 𝔤) (hM : Measurable[mP, borel _] M) (v : 𝔤) :
      Measurable[mP, borel 𝔤] (fun p => M p v) :=
    (ContinuousLinearMap.apply ℝ 𝔤 v).continuous.measurable.comp hM
  have hConn (F : P → Conn) (hF : ∀ j, Measurable[mP, borel 𝔤] (fun p => F p j)) :
      Measurable[mP, borel Conn] F :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.continuous.measurable.comp
      (Measurable.of_eval hF)
  constructor
  · intro j
    apply measurable_kernelEndomorphism
    intro v
    apply hConn
    intro i
    simp only [covLapCurvFirstOrder_apply]
    exact hEval _ (hCoeff.1 j) (v i)
  · apply measurable_kernelEndomorphism
    intro v
    apply hConn
    intro i
    simp only [covLapCurvZerothOrder_apply]
    refine (hEval _ hCoeff.2 (v i)).add (Finset.measurable_sum _ fun j _ => ?_)
    exact (hEval _ (act.continuous.measurable.comp
      (measurable_curvature_apply S hVal hDiff y i j)) (v j)).const_smul (2 : ℝ)

/-- Internal (#100; H7 kernels). A pointwise scalar covariant kernel family with a
measurable background becomes jointly measurable with its off-domain values fixed. -/
private theorem measurable_scalarKernel {X : Type*} [mX : MeasurableSpace X]
    (T : X → ℝ) (hT : Measurable[mX, _] T) (B : X → ℝ → Torus2 → Conn)
    (hB : ∀ x, ContDiffOn ℝ ∞ (fun z : Lift => B x z.1 (torusProj z.2)) (Ioc 0 (T x) ×ˢ univ))
    (hBm : ∀ y, Measurable[_, borel Conn]
      (fun w : {w : X × ℝ // w.2 ∈ Ioc 0 (T w.1)} => B w.val.1 w.val.2 y))
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (K : X → Kernel E)
    (hK : ∀ x, IsCovHeatKernel act (T x) (B x) (K x)) :
    Measurable[_, borel _] (fun z : X × ℝ × Torus2 × ℝ × Torus2 =>
      kernelZeroExtend (T z.1) (K z.1) z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  let A := act.toContinuousBilinearMap
  let D (x : X) (j : Fin 2) (r : ℝ) := covLapFirstOrder A (B x r) j
  let d (x : X) (r : ℝ) := covLapZerothOrder A (B x r)
  have hA : (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap = act := by
    ext X₀ v
    exact act.toContinuousBilinearMap_apply X₀ v
  have hm (y : Torus2) := measurable_scalarCoefficients A
    (fun w : {w : X × ℝ // w.2 ∈ Ioc 0 (T w.1)} => B w.val.1 w.val.2) hBm
    (fun w => (contDiff_torusLift_slice (hB w.val.1) w.property).differentiable (by simp)) y
  apply measurable_ordinaryKernel T hT (fun x r => covLap act (B x r)) K hK D d
  · exact fun x j => contDiffOn_covLapFirstOrder_lift A (hB x) j
  · intro x s t hs hst ht
    have hsub : Icc s t ⊆ Ioc 0 (T x) := fun _ hr => ⟨hs.trans_le hr.1, hr.2.trans ht⟩
    have hSlab := (hB x).mono (Set.prod_mono hsub Subset.rfl)
    rw [contDiffOn_infty]
    intro k
    exact contDiffOn_covLapZerothOrder_lift A hst (m := (k : ℕ∞ω))
      (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp hSlab) k.succ)
  · exact fun j y => (hm y).1 j
  · exact fun y => (hm y).2
  · intro x r hr f hf y
    have hSlice := (contDiff_torusLift_slice (hB x) hr).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    simpa only [hA, D, d] using covLap_eq_sum_torusPartial_add A hSlice hf y

/-- Internal (#100; H7 kernels). Choose the curvature, one-form, and Higgs heat kernels
jointly measurably for a measurable family of Yang–Mills backgrounds. -/
theorem measurable_preparationKernels_internal (S : YMHSetting n 𝔤 V) :
    ∀ {X : Type*} [MeasurableSpace X] (T : X → ℝ) (B : X → ℝ → Torus2 → Conn),
      Measurable T →
      (∀ x, 0 < T x ∧ IsYMFlowOn S (Ioc 0 (T x)) (B x)) →
      Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2) →
      ∃ (q p' : X → Kernel Conn) (p : X → Kernel V),
        (∀ x, IsCovHeatKernelCurv S S.bracket (T x) (B x) (q x) ∧
          IsCovHeatKernel (oneFormAct S.bracket) (T x) (B x) (p' x) ∧
          IsCovHeatKernel (higgsAct S) (T x) (B x) (p x)) ∧
        (∀ D : X → Kernel Conn, D = q ∨ D = p' →
          Measurable[_, borel _] (fun z : X × ℝ × Torus2 × ℝ × Torus2 =>
            D z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)) ∧
        Measurable[_, borel _] (fun z : X × ℝ × Torus2 × ℝ × Torus2 =>
          p z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  intro X mX T B hT hB hBm
  choose q hq using fun x => (existsUnique_isCovHeatKernelCurv S (hB x).1 (hB x).2).1
  choose p hp using fun x => (existsUnique_isCovHeatKernel S (hB x).1 (hB x).2).1
  choose p' hp' using fun x => (exists_isCovHeatKernel_and_unique_on_of_smooth_skewAction
    (oneFormAct S.bracket) (Proofs.oneFormAct_skew S.bracket S.inner_bracket_left) (hB x).2.1).1
  let P := {w : X × ℝ // w.2 ∈ Ioc 0 (T w.1)}
  have hm (y : Torus2) : Measurable[_, borel Conn] (fun w : P => B w.val.1 w.val.2 y) :=
    hBm.comp ((measurable_fst.prodMk (measurable_snd.prodMk measurable_const)).comp
      measurable_subtype_coe)
  have hSmooth (x : X) := (hB x).2.1
  have hSlice (w : P) := contDiff_torusLift_slice (hSmooth w.val.1) w.property
  let A := S.bracket.toContinuousBilinearMap
  let drift (x : X) (j : Fin 2) (r : ℝ) := covLapCurvFirstOrder A (B x r) j
  let potential (x : X) (r : ℝ) := covLapCurvZerothOrder S A (B x r)
  have hA : (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap = S.bracket := by
    ext X₀ v
    exact S.bracket.toContinuousBilinearMap_apply X₀ v
  have hCoeff (y : Torus2) := measurable_curvedCoefficients S
    (fun w : P => B w.val.1 w.val.2) hm (fun w => (hSlice w).differentiable (by simp)) y
  have hqm : Measurable[_, borel _] (fun z : X × ℝ × Torus2 × ℝ × Torus2 =>
      kernelZeroExtend (T z.1) (q z.1) z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
    apply measurable_ordinaryKernel T hT (fun x r => covLapCurv S S.bracket (B x r))
      q hq drift potential
    · exact fun x j => contDiffOn_covLapCurvFirstOrder_lift A (hSmooth x) j
    · intro x s t hs hst ht
      have hsub : Icc s t ⊆ Ioc 0 (T x) := fun _ hr => ⟨hs.trans_le hr.1, hr.2.trans ht⟩
      have hSlab := (hSmooth x).mono (Set.prod_mono hsub Subset.rfl)
      rw [contDiffOn_infty]
      intro k
      exact contDiffOn_covLapCurvZerothOrder_lift S A hst (m := (k : ℕ∞ω))
        (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp hSlab) k.succ)
    · exact fun j y => (hCoeff y).1 j
    · exact fun y => (hCoeff y).2
    · intro x r hr f hf y
      have h := (hSlice ⟨(x, r), hr⟩).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      simpa only [hA, drift, potential] using covLapCurv_eq_sum_torusPartial_add S A h hf y
  refine ⟨fun x => kernelZeroExtend (T x) (q x), fun x => kernelZeroExtend (T x) (p' x),
    fun x => kernelZeroExtend (T x) (p x), fun x => ⟨isFundamental_kernelZeroExtend (hq x),
      isFundamental_kernelZeroExtend (hp' x), isFundamental_kernelZeroExtend (hp x)⟩, ?_, ?_⟩
  · rintro D (rfl | rfl)
    · exact hqm
    · exact measurable_scalarKernel T hT B hSmooth hm (oneFormAct S.bracket) p' hp'
  · exact measurable_scalarKernel T hT B hSmooth hm (higgsAct S) p hp

end CovariantCoefficients

end YangMillsGlobal
