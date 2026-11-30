/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Gauge.GaugeMatrix
public import YangMillsGlobal.Frozen.Gauge.GaugeMatrixSpace
public import YangMillsGlobal.Frozen.Gauge.MatrixOf
public import YangMillsGlobal.Frozen.Analysis.HolderNormLtOne
public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Gauge.MatrixGaugeAction
public import YangMillsGlobal.Frozen.Section5.BackgroundCovDivergence
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Initial.CovariantHeatJetOrderTwoNormCurv
public import YangMillsGlobal.Frozen.Section5.RoughAdmissibleWitness
public import YangMillsGlobal.Heat.CurvatureGradientLocalization
public import YangMillsGlobal.Heat.HigherCurvatureKernelGradients
public import Mathlib.Analysis.CStarAlgebra.Matrix

import YangMillsGlobal.Gauge.MatrixRepresentation
import YangMillsGlobal.Gauge.FourierDensity
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Gauge.TestDualLinearMap
import YangMillsGlobal.InvNorm.GaugeInvNormMeasurability
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Global.MeasurableSmoothFlow
import YangMillsGlobal.Global.MeasurableRoughRestart
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
import YangMillsGlobal.InvNorm.RelativeGaugeTemporal
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import YangMillsGlobal.YMFlow.RoughBackgroundLinearJetBounds
import YangMillsGlobal.YMFlow.GlobalSmooth
import YangMillsGlobal.YMFlow.SmoothUniqueness
import YangMillsGlobal.YMFlow.Gauge.BackgroundTemporalODE
import YangMillsGlobal.YMFlow.Gauge.ChartUniqueness
import YangMillsGlobal.YMFlow.Gauge.ParameterDependence
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Measurable terminal-value gauge evolution -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal

local notation "UnitSlab" => Icc (0 : ℝ) 1

/-- Internal (#100; H7 terminal gauge). Identify a solution of the reversed equation with
the Volterra solution on the unit interval. -/
private theorem eq_linearSolution_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (c : C(UnitSlab, E →L[ℝ] E)) (z : E) (v : ℝ → E) (hv₀ : v 0 = z)
    (hv : ∀ r, ∀ hr : r ∈ UnitSlab, HasDerivWithinAt v (c ⟨r, hr⟩ (v r)) UnitSlab r) :
    v 1 = TemporalGauge.linearSolution zero_le_one c z ⟨1, zero_le_one, le_rfl⟩ := by
  let q := TemporalGauge.linearSolution zero_le_one c z
  let C := TemporalGauge.extendCurve zero_le_one c
  let Q := TemporalGauge.extendCurve zero_le_one q
  have hode (r : ℝ) (hr : r ∈ UnitSlab) : HasDerivWithinAt v (C r (v r)) UnitSlab r := by
    rw [show C r = c ⟨r, hr⟩ from TemporalGauge.extendCurve_of_mem zero_le_one _ hr]
    exact hv r hr
  have hqode (r : ℝ) (hr : r ∈ UnitSlab) :
      HasDerivWithinAt Q (C r (Q r)) UnitSlab r := by
    have hC : C r = c ⟨r, hr⟩ := TemporalGauge.extendCurve_of_mem zero_le_one _ hr
    have hQ : Q r = q ⟨r, hr⟩ := TemporalGauge.extendCurve_of_mem zero_le_one _ hr
    rw [hC, hQ]
    exact TemporalGauge.hasDerivWithinAt_linearSolution zero_le_one c z r hr
  have hinit : v 0 = Q 0 := by
    have hzero : (0 : ℝ) ∈ UnitSlab := ⟨le_rfl, zero_le_one⟩
    rw [hv₀, show Q 0 = q ⟨0, hzero⟩ from TemporalGauge.extendCurve_of_mem zero_le_one _ hzero]
    exact (TemporalGauge.linearSolution_initial zero_le_one c z).symm
  have hOne : (1 : ℝ) ∈ UnitSlab := ⟨zero_le_one, le_rfl⟩
  exact (TemporalGauge.linearODE_Icc_unique C
    (TemporalGauge.continuous_extendCurve zero_le_one c).continuousOn v Q
    hode hqode hinit hOne).trans (TemporalGauge.extendCurve_of_mem zero_le_one q hOne)

/-- Internal (#100; H7 terminal gauge). The affine time reversal maps the unit
interval to the original closed interval, including when the endpoints coincide. -/
private theorem mapsTo_reverseUnitSlab {a b : ℝ} (hab : a ≤ b) :
    MapsTo (fun r : ℝ => b - (b - a) * r) UnitSlab (Icc a b) := by
  intro r hr
  have hd := sub_nonneg.mpr hab
  have hle : (b - a) * r ≤ b - a := mul_le_of_le_one_right hd hr.2
  exact ⟨by linarith, sub_le_self _ (mul_nonneg hd hr.1)⟩

/-- Internal (#100; H7 terminal gauge). A solution on the physical interval agrees
with the fixed unit-interval solution for the reversed coefficient. -/
private theorem eq_linearSolution_reversed {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) (A : ℝ → E →L[ℝ] E)
    (c : C(UnitSlab, E →L[ℝ] E))
    (hc : ∀ r : UnitSlab, c r = (-(b - a)) • A (b - (b - a) * r))
    (z : E) (v : ℝ → E) (hz : v b = z)
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (A t (v t)) (Icc a b) t) :
    v a = TemporalGauge.linearSolution zero_le_one c z ⟨1, zero_le_one, le_rfl⟩ := by
  let rev (r : ℝ) := b - (b - a) * r
  have hrev : MapsTo rev UnitSlab (Icc a b) := mapsTo_reverseUnitSlab hab
  have hode (r : ℝ) (hr : r ∈ UnitSlab) :
      HasDerivWithinAt (v ∘ rev) (c ⟨r, hr⟩ (v (rev r))) UnitSlab r := by
    have ht : HasDerivWithinAt rev (-(b - a)) UnitSlab r := by
      simpa only [rev, id_eq, mul_one] using
        (((hasDerivAt_id r).const_mul (b - a)).const_sub b).hasDerivWithinAt
    rw [hc, smul_apply]
    exact (hv _ (hrev hr)).scomp r ht hrev
  have hz' : (v ∘ rev) 0 = z := by
    simpa only [Function.comp_apply, rev, mul_zero, sub_zero] using hz
  simpa only [Function.comp_apply, rev, mul_one, sub_sub_cancel] using
    eq_linearSolution_one c z (v ∘ rev) hz' hode

/-- Internal (#100; H7 terminal gauge). Package the reversed coefficient as a
continuous path, including the time-rescaling factor. -/
private noncomputable def reversedCoefficient {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
    (hab : a ≤ b) (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b)) :
    C(UnitSlab, E →L[ℝ] E) :=
  ⟨fun r => (-(b - a)) • A (b - (b - a) * r), by
    have hT : Continuous (fun r : ℝ => b - (b - a) * r) :=
      continuous_const.sub (continuous_const.mul continuous_id)
    have hC : Continuous (fun r : UnitSlab => A (b - (b - a) * r)) :=
      (hA.comp hT.continuousOn (mapsTo_reverseUnitSlab hab)).domRestrict
    exact (continuous_const (y := -(b - a))).smul hC⟩

/-- Internal (#100; H7 terminal gauge). The fixed Volterra solution evaluated at
the right endpoint is measurable in the coefficient path and initial value. -/
private theorem measurable_linearSolution_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [SecondCountableTopology (E →L[ℝ] E)] [MeasurableSpace E] [BorelSpace E] :
    Measurable (fun p : C(UnitSlab, E →L[ℝ] E) × E =>
      TemporalGauge.linearSolution zero_le_one p.1 p.2 ⟨1, zero_le_one, le_rfl⟩) := by
  have hQ : Continuous (fun p : C(UnitSlab, E →L[ℝ] E) × E =>
      TemporalGauge.linearSolution zero_le_one p.1 p.2) :=
    (TemporalGauge.contDiff_linearSolution (m := 0) zero_le_one).continuous
  exact ((continuous_eval_const (⟨1, zero_le_one, le_rfl⟩ : UnitSlab)).comp hQ).measurable

/-- Internal (#100; H7 terminal gauge). Reverse an interval and rescale it to the unit
interval. Pointwise measurable coefficients give measurable terminal-value evolution. -/
theorem measurable_linearTerminalValue_internal {X E : Type*} [mX : MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [SecondCountableTopology (E →L[ℝ] E)]
    (a b : X → ℝ) (ha : Measurable a) (hb : Measurable b) (hab : ∀ x, a x ≤ b x)
    (A : X → ℝ → E →L[ℝ] E)
    (hAm : ∀ r : UnitSlab, Measurable[mX, borel (E →L[ℝ] E)]
      (fun x => A x (b x - (b x - a x) * r)))
    (hA : ∀ x, ContinuousOn (A x) (Icc (a x) (b x)))
    (z : X → E) (hz : Measurable[mX, borel E] z)
    (v : X → ℝ → E) (hEnd : ∀ x, v x (b x) = z x)
    (hv : ∀ x t, t ∈ Icc (a x) (b x) →
      HasDerivWithinAt (v x) (A x t (v x t)) (Icc (a x) (b x)) t) :
    Measurable[mX, borel E] (fun x => v x (a x)) := by
  borelize E
  let c (x : X) : C(UnitSlab, E →L[ℝ] E) := reversedCoefficient (hab x) (A x) (hA x)
  have hcm : Measurable c := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro r
    change Measurable (fun x => (-(b x - a x)) • A x (b x - (b x - a x) * r))
    have hd : Measurable (fun x => -(b x - a x)) := (hb.sub ha).neg
    exact hd.smul (hAm r)
  have heq (x : X) :
      v x (a x) = TemporalGauge.linearSolution zero_le_one (c x) (z x) ⟨1, zero_le_one, le_rfl⟩ :=
    eq_linearSolution_reversed (hab x) (A x) (c x) (fun _ => rfl) (z x) (v x) (hEnd x) (hv x)
  let f (x : X) := TemporalGauge.linearSolution zero_le_one (c x) (z x) ⟨1, zero_le_one, le_rfl⟩
  let data (x : X) : C(UnitSlab, E →L[ℝ] E) × E := (c x, z x)
  have hmData : Measurable data := hcm.prodMk hz
  let solve (p : C(UnitSlab, E →L[ℝ] E) × E) : E :=
    TemporalGauge.linearSolution zero_le_one p.1 p.2 ⟨1, zero_le_one, le_rfl⟩
  have hmSolve : Measurable solve := measurable_linearSolution_one
  have hf : Measurable f := Measurable.comp (f := data) (g := solve) hmSolve hmData
  have hEq : (fun x => v x (a x)) = f := funext heq
  exact Eq.mpr (congrArg (fun g : X → E => Measurable[mX, borel E] g) hEq) hf

section MatrixGauge

open scoped Matrix.Norms.Operator

/-- Internal (#100; H7 terminal gauge). Use the topology associated to the
operator norm in the matrix transport equation. -/
private noncomputable local instance matrixGaugeOperatorTopology (n : ℕ) :
    TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Mat" => GaugeMatrixSpace n

/-- Internal (#100; H7 terminal gauge). Joint measurability of the terminal gauge matrix
on the moving positive cylinder follows from the right-multiplication equation. -/
theorem measurable_matrixTerminalGauge_pos_internal {X : Type*} [mX : MeasurableSpace X]
    (S : YMHSetting n 𝔤 V) (T : X → ℝ) (hT : Measurable T)
    (w : X → ℝ → Torus2 → 𝔤)
    (hw : Measurable[mX.prod inferInstance, borel 𝔤]
      (fun p : X × ℝ × Torus2 => w p.1 p.2.1 p.2.2))
    (hwc : ∀ x y, ContinuousOn (fun t => w x t y) (Ioc 0 (T x)))
    (g : X → ℝ → Torus2 → S.G) (hEnd : ∀ x y, g x (T x) y = 1)
    (hODE : ∀ x t, t ∈ Ioc 0 (T x) → ∀ y,
      HasDerivWithinAt (fun s => S.matrixOf (g x s y))
        (S.matrixOf (g x t y) * S.ι (w x t y)) (Ioc 0 (T x)) t) :
    Measurable[_, borel Mat]
      (fun p : {p : X × ℝ × Torus2 | p.2.1 ∈ Ioc 0 (T p.1)} =>
        gaugeMatrix S (g p.1.1 p.1.2.1) p.1.2.2) := by
  let P := {p : X × ℝ × Torus2 | p.2.1 ∈ Ioc 0 (T p.1)}
  let a (p : P) := p.1.2.1
  let b (p : P) := T p.1.1
  have ha : Measurable a := measurable_snd.fst.comp measurable_subtype_coe
  have hb : Measurable b := hT.comp (measurable_fst.comp measurable_subtype_coe)
  have hab (p : P) : a p ≤ b p := p.2.2
  have hsub (p : P) : Icc (a p) (b p) ⊆ Ioc 0 (T p.1.1) :=
    fun _ ht => ⟨p.2.1.trans_le ht.1, ht.2⟩
  let R : 𝔤 →L[ℝ] Mat →L[ℝ] Mat :=
    (ContinuousLinearMap.mul ℝ Mat).flip.comp S.ι.toContinuousLinearMap
  let A (p : P) (t : ℝ) := R (w p.1.1 t p.1.2.2)
  let v (p : P) (t : ℝ) : Mat := S.matrixOf (g p.1.1 t p.1.2.2)
  have hAm (r : UnitSlab) : Measurable[_, borel (Mat →L[ℝ] Mat)]
      (fun p => A p (b p - (b p - a p) * r)) := by
    have ht : Measurable (fun p => b p - (b p - a p) * r) :=
      hb.sub ((hb.sub ha).mul_const (r : ℝ))
    have hx : Measurable (fun p : P => p.1.1) := measurable_fst.comp measurable_subtype_coe
    have hy : Measurable (fun p : P => p.1.2.2) :=
      measurable_snd.snd.comp measurable_subtype_coe
    exact R.continuous.borel_measurable.comp (hw.comp (hx.prodMk (ht.prodMk hy)))
  have hAc (p : P) : ContinuousOn (A p) (Icc (a p) (b p)) :=
    R.continuous.comp_continuousOn ((hwc p.1.1 p.1.2.2).mono (hsub p))
  have hLast (p : P) : v p (b p) = 1 := by
    dsimp [v, b]
    rw [hEnd, S.matrixOf_one]
  have hv (p : P) (t : ℝ) (ht : t ∈ Icc (a p) (b p)) :
      HasDerivWithinAt (v p) (A p t (v p t)) (Icc (a p) (b p)) t :=
    (hODE p.1.1 t (hsub p ht) p.1.2.2).mono (hsub p)
  have : FiniteDimensional ℝ Mat := Matrix.finiteDimensional
  have : CompleteSpace Mat := FiniteDimensional.complete ℝ Mat
  have : ProperSpace Mat := FiniteDimensional.proper ℝ Mat
  have : SecondCountableTopology Mat := secondCountable_of_proper
  have : SecondCountableTopology (Mat →L[ℝ] Mat) := inferInstance
  exact measurable_linearTerminalValue_internal a b ha hb hab A hAm hAc
    (fun _ => 1) measurable_const v hLast hv

end MatrixGauge

section MatrixGaugeTrace

open scoped Matrix.Norms.Elementwise

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Mat" => GaugeMatrixSpace n

/-- Internal (#100; H7 terminal gauge). A Hölder-norm trace yields the same
pointwise matrix trace along every sequence approaching zero within the cap. -/
private theorem tendsto_eval_of_holderTrace {E I : Type*} [NormedAddCommGroup E]
    {l : Filter I} {α : ℝ} (hα : 0 < α ∧ α < 1) {f : I → Torus2 → E}
    {f₀ : Torus2 → E} (hf : Tendsto (fun i => holderNormLtOne α (f i - f₀)) l (𝓝 0))
    (y : Torus2) : Tendsto (fun i => f i y) l (𝓝 (f₀ y)) := by
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf
    (fun _ => bot_le) (fun i => ?_)
  rw [edist_eq_enorm_sub, holderNormLtOne, ite_eq_left hα]
  exact (le_iSup (fun x : Torus2 => ‖(f i - f₀) x‖ₑ) y).trans le_self_add

/-- Internal (#100; H7 terminal gauge). Extend the measurable positive matrix field
to the same trace at zero. Outside the cap the selected gauge is the identity. -/
theorem exists_measurable_matrixTerminalGauge_closed_internal
    {X : Type*} [mX : MeasurableSpace X] (S : YMHSetting n 𝔤 V)
    (T : X → ℝ) (hT : Measurable T) (hT₀ : ∀ x, 0 < T x)
    (α : ℝ) (hα : 0 < α ∧ α < 1) (g : X → ℝ → Torus2 → S.G)
    (hg : Measurable[_, borel Mat]
      (fun p : {p : X × ℝ × Torus2 | p.2.1 ∈ Ioc 0 (T p.1)} =>
        gaugeMatrix S (g p.1.1 p.1.2.1) p.1.2.2))
    (hTrace : ∀ x, Tendsto
      (fun t => holderNormLtOne α (gaugeMatrix S (g x t) - gaugeMatrix S (g x 0)))
      (𝓝[Icc 0 (T x)] 0) (𝓝 0)) :
    ∃ g' : X → ℝ → Torus2 → S.G, (∀ x, EqOn (g' x) (g x) (Icc 0 (T x))) ∧
      Measurable[mX.prod inferInstance, borel Mat]
        (fun p : X × ℝ × Torus2 => gaugeMatrix S (g' p.1 p.2.1) p.2.2) := by
  classical
  borelize Mat
  have hMetric : TopologicalSpace.PseudoMetrizableSpace Mat :=
    @PseudoEMetricSpace.pseudoMetrizableSpace Mat inferInstance
  have : SecondCountableTopology Mat := by
    change SecondCountableTopology (Fin n → Fin n → ℝ)
    infer_instance
  let q (x : X) (k : ℕ) := T x * (1 / ((k : ℝ) + 1))
  have hq (x : X) (k : ℕ) : q x k ∈ Ioc 0 (T x) := by
    refine ⟨mul_pos (hT₀ x) (by positivity), mul_le_of_le_one_right (hT₀ x).le ?_⟩
    exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have hqLim (x : X) : Tendsto (q x) atTop (𝓝[Icc 0 (T x)] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => ?_⟩
    · simpa only [q, mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (T x)
    · exact Ioc_subset_Icc_self (hq x k)
  have hgm₀ : Measurable (fun p : X × Torus2 => gaugeMatrix S (g p.1 0) p.2) := by
    have hm (k : ℕ) : Measurable (fun p : X × Torus2 => gaugeMatrix S (g p.1 (q p.1 k)) p.2) := by
      have hqm : Measurable (fun x => q x k) := hT.mul_const _
      have hp : Measurable (fun p : X × Torus2 => (p.1, q p.1 k, p.2)) :=
        measurable_fst.prodMk ((hqm.comp measurable_fst).prodMk measurable_snd)
      exact hg.comp (hp.subtype_mk (h := fun p => hq p.1 k))
    apply measurable_of_tendsto_metrizable hm
    exact tendsto_pi_nhds.mpr fun p =>
      tendsto_eval_of_holderTrace hα ((hTrace p.1).comp (hqLim p.1)) p.2
  let g' (x : X) (t : ℝ) := if t ∈ Icc 0 (T x) then g x t else fun _ => 1
  refine ⟨g', fun x t ht => ite_eq_left ht, ?_⟩
  let D : Set (X × ℝ × Torus2) := {p | p.2.1 ∈ Ioc 0 (T p.1)}
  have hD : MeasurableSet D := (measurableSet_lt measurable_const measurable_snd.fst).inter
    (measurableSet_le measurable_snd.fst (hT.comp measurable_fst))
  let F (p : X × ℝ × Torus2) := gaugeMatrix S (g' p.1 p.2.1) p.2.2
  have hF : F = fun p => if h : p ∈ D then gaugeMatrix S (g p.1 p.2.1) p.2.2
      else if p.2.1 = 0 then gaugeMatrix S (g p.1 0) p.2.2 else 1 := by
    funext p
    by_cases hp : p ∈ D
    · rw [dite_eq_left hp]
      simp only [F, g', ite_eq_left (Ioc_subset_Icc_self hp)]
    · rw [dite_eq_right hp]
      by_cases h0 : p.2.1 = 0
      · have hmem : (0 : ℝ) ∈ Icc 0 (T p.1) := ⟨le_rfl, (hT₀ p.1).le⟩
        simp only [F, g', h0, ite_eq_left hmem, ite_true]
      · have hnot : p.2.1 ∉ Icc 0 (T p.1) := fun h =>
          hp ⟨lt_of_le_of_ne h.1 (Ne.symm h0), h.2⟩
        simp only [F, g', ite_eq_right hnot, ite_eq_right h0]
        exact S.matrixOf_one
  have hElse : Measurable (fun p : X × ℝ × Torus2 =>
      if p.2.1 = 0 then gaugeMatrix S (g p.1 0) p.2.2 else 1) :=
    (hgm₀.comp (measurable_fst.prodMk measurable_snd.snd)).ite
      (measurableSet_eq_fun measurable_snd.fst measurable_const) measurable_const
  change Measurable F
  rw [hF]
  exact hg.dite (hElse.comp measurable_subtype_coe) hD

end MatrixGaugeTrace

/-- Internal (#100; H7 terminal gauge). Smooth spatial slices give jointly
measurable torus derivatives from their measurable evaluations. -/
private theorem measurable_torusPartial_joint {X E : Type*} [mX : MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [mE : MeasurableSpace E] [BorelSpace E] (f : X → Torus2 → E)
    (hf : ∀ y, Measurable[mX, mE] fun x => f x y)
    (hc : ∀ x, ContDiff ℝ 1 (f x ∘ torusProj)) (j : Fin 2) :
    Measurable[mX.prod inferInstance, mE]
      (fun p : X × Torus2 => torusPartial j (f p.1) p.2) := by
  exact (measurable_uncurry_of_continuous_of_measurable
    (u := fun y x => torusPartial j (f x) y)
    (fun x => continuous_torusPartial (hc x) j)
    (fun y => measurable_torusPartial hf (fun x => (hc x).differentiable (by simp)) j y)).comp
    measurable_swap

section SmoothGaugeAction

open scoped Matrix.Norms.Elementwise

attribute [local instance] gaugeMatrixTopology

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Mat" => GaugeMatrixSpace n
local notation "Conn" => OneFormVal 𝔤

/-- Internal (#100; H7 terminal gauge). On positive-time slices the matrix formula
for the gauged connection is measurable in the gauge matrix and original connection. -/
theorem measurable_matrixGaugeActionConn_internal {X : Type*} [mX : MeasurableSpace X]
    (S : YMHSetting n 𝔤 V) (g : X → Torus2 → S.G) (A : X → Torus2 → Conn)
    (hg : ∀ x, IsSmoothGauge S (g x))
    (hgm : Measurable[mX.prod inferInstance, borel Mat]
      (fun p : X × Torus2 => gaugeMatrix S (g p.1) p.2))
    (hAm : Measurable[mX.prod inferInstance, borel Conn]
      (fun p : X × Torus2 => A p.1 p.2)) :
    Measurable[mX.prod inferInstance, borel Conn]
      (fun p : X × Torus2 => S.matrixGaugeActionConn (g p.1) (A p.1) p.2) := by
  borelize Mat 𝔤 Conn
  have : FiniteDimensional ℝ Mat := Matrix.finiteDimensional
  have : SecondCountableTopology Mat := by
    change SecondCountableTopology (Fin n → Fin n → ℝ)
    infer_instance
  let G (p : X × Torus2) := gaugeMatrix S (g p.1) p.2
  have hG : Measurable G := hgm
  have hTranspose : Continuous (Matrix.transpose : Mat → Mat) := by
    change Continuous (fun A : Fin n → Fin n → ℝ => fun i j => A j i)
    exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply i).comp (continuous_apply j)
  have hGi : Measurable (fun p => (G p).transpose) := hTranspose.measurable.comp hG
  let compA (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hA (j : Fin 2) : Measurable (fun p : X × Torus2 => A p.1 p.2 j) :=
    (compA j).continuous.measurable.comp hAm
  have hD (j : Fin 2) : Measurable (fun p : X × Torus2 =>
      torusPartial j (gaugeMatrix S (g p.1)) p.2) :=
    measurable_torusPartial_joint _ (fun y => hG.comp (measurable_id.prodMk measurable_const))
      (fun x => (hg x).of_le (by simp)) j
  have hLie := S.iotaLeftInverse.toContinuousLinearMap.continuous.measurable
  have hiota := S.ι.toContinuousLinearMap.continuous.measurable
  have hMul {f h : X × Torus2 → Mat} (hf : Measurable f) (hh : Measurable h) :
      Measurable (fun p => f p * h p) :=
    ((gaugeMatrixMulCLM.continuous.comp continuous_fst).clm_apply continuous_snd).measurable.comp
      (hf.prodMk hh)
  unfold YMHSetting.matrixGaugeActionConn
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.continuous.measurable.comp
  apply Measurable.of_eval
  intro j
  have hAdj (p : X × Torus2) :
      S.matrixAdjointOperator (g p.1 p.2) (A p.1 p.2 j) =
        S.iotaLeftInverse (G p * S.ι (A p.1 p.2 j) * (G p).transpose) := by
    rw [← S.gaugeMatrix_inv_eq_transpose (g p.1) p.2]
    change _ = S.iotaLeftInverse
      ((g p.1 p.2).1 * S.ι (A p.1 p.2 j) * ((g p.1 p.2)⁻¹).1)
    rw [← S.iota_matrixAdjointOperator, S.iotaLeftInverse_iota]
  simp only [hAdj, S.matrixRightLieOperator_apply, S.gaugeMatrix_inv_eq_transpose]
  exact (hLie.comp (hMul (hMul hG (hiota.comp (hA j))) hGi)).sub
    (hLie.comp (hMul (hD j) hGi))

/-- Internal (#100; H7 terminal gauge). Apply the measured gauge on positive
slices only, where its spatial derivative in the connection action exists. -/
theorem exists_measurable_matrixGaugeActionConn_on_cap_internal
    {X : Type*} [mX : MeasurableSpace X]
    (S : YMHSetting n 𝔤 V) (T : X → ℝ) (hTm : Measurable T)
    (g : X → ℝ → Torus2 → S.G) (A : X → ℝ → Torus2 → Conn)
    (hg : ∀ x t, t ∈ Ioc 0 (T x) → IsSmoothGauge S (g x t))
    (hgm : Measurable[mX.prod inferInstance, borel Mat]
      (fun p : X × ℝ × Torus2 => gaugeMatrix S (g p.1 p.2.1) p.2.2))
    (hAm : Measurable[mX.prod inferInstance, borel Conn]
      (fun p : X × ℝ × Torus2 => A p.1 p.2.1 p.2.2)) :
    ∃ B : X → ℝ → Torus2 → Conn,
      (∀ x, EqOn (B x) (fun t => S.matrixGaugeActionConn (g x t) (A x t)) (Ioc 0 (T x))) ∧
      Measurable[mX.prod inferInstance, borel Conn]
        (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2) := by
  classical
  borelize Conn
  let I : Set (X × ℝ) := {p | p.2 ∈ Ioc 0 (T p.1)}
  let D : Set (X × ℝ × Torus2) := {p | p.2.1 ∈ Ioc 0 (T p.1)}
  let B (x : X) (t : ℝ) := if t ∈ Ioc 0 (T x) then
    S.matrixGaugeActionConn (g x t) (A x t) else 0
  have hD : MeasurableSet D := (measurableSet_lt measurable_const measurable_snd.fst).inter
    (measurableSet_le measurable_snd.fst (hTm.comp measurable_fst))
  let emb (q : I × Torus2) : X × ℝ × Torus2 := (q.1.1.1, q.1.1.2, q.2)
  have hP : Measurable (fun q : I × Torus2 => q.1.1) :=
    measurable_subtype_coe.comp measurable_fst
  have he : Measurable emb := hP.fst.prodMk (hP.snd.prodMk measurable_snd)
  let act (q : I × Torus2) := S.matrixGaugeActionConn (g q.1.1.1 q.1.1.2)
    (A q.1.1.1 q.1.1.2) q.2
  have hAct : Measurable act :=
    measurable_matrixGaugeActionConn_internal S (fun q : I => g q.1.1 q.1.2)
      (fun q : I => A q.1.1 q.1.2) (fun q => hg q.1.1 q.1.2 q.2)
      (hgm.comp he) (hAm.comp he)
  let r (p : D) : I × Torus2 := (⟨(p.1.1, p.1.2.1), p.2⟩, p.1.2.2)
  have hr : Measurable r := by
    have hp : Measurable (Subtype.val : D → X × ℝ × Torus2) := measurable_subtype_coe
    exact ((hp.fst.prodMk hp.snd.fst).subtype_mk (h := fun p => p.2)).prodMk hp.snd.snd
  refine ⟨B, fun x t ht => ite_eq_left ht, ?_⟩
  have hm := (hAct.comp hr).dite (measurable_const (a := (0 : Conn))) hD
  have heq : (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2) =
      fun p => if h : p ∈ D then act (r ⟨p, h⟩) else 0 := by
    funext p
    by_cases hp : p ∈ D
    · rw [dite_eq_left hp]
      exact congrFun (ite_eq_left hp) p.2.2
    · rw [dite_eq_right hp]
      exact congrFun (ite_eq_right hp) p.2.2
  rwa [heq]

end SmoothGaugeAction

section BackgroundGauge

open scoped Matrix.Norms.Elementwise

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Mat" => GaugeMatrixSpace n
local notation "Conn" => OneFormVal 𝔤
local notation "MatrixDerivWithinAt" =>
  @HasDerivWithinAt ℝ _ (GaugeMatrixSpace _)
    Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
    (@UniformSpace.toTopologicalSpace _
      Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace) _

/-- Internal (#100; H7 terminal gauge). The true covariant-divergence coefficient
is measurable from the background and the differentiable perturbation slices. -/
theorem measurable_backgroundCovDivergence_internal {X : Type*} [mX : MeasurableSpace X]
    (S : YMHSetting n 𝔤 V) (B U : X → Torus2 → Conn)
    (hBm : Measurable[mX.prod inferInstance, borel Conn]
      (fun p : X × Torus2 => B p.1 p.2))
    (hUm : Measurable[mX.prod inferInstance, borel Conn]
      (fun p : X × Torus2 => U p.1 p.2))
    (hU : ∀ x, ContDiff ℝ 1 (U x ∘ torusProj)) :
    Measurable[mX.prod inferInstance, borel 𝔤]
      (fun p : X × Torus2 => backgroundCovDivergence S (B p.1) (U p.1) p.2) := by
  borelize 𝔤 Conn
  let e (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hB (j : Fin 2) : Measurable (fun p : X × Torus2 => B p.1 p.2 j) :=
    (e j).continuous.measurable.comp hBm
  have hV (j : Fin 2) : Measurable (fun p : X × Torus2 => U p.1 p.2 j) :=
    (e j).continuous.measurable.comp hUm
  unfold backgroundCovDivergence covD
  refine Finset.measurable_sum _ fun j _ => Measurable.add ?_ ?_
  · exact measurable_torusPartial_joint (fun x y => U x y j)
      (fun y => (hV j).comp (measurable_id.prodMk measurable_const))
      (fun x => (e j).contDiff.comp (hU x)) j
  · have hc : Continuous (fun p : 𝔤 × 𝔤 => S.bracket p.1 p.2) :=
      (S.bracket.toContinuousBilinearMap.continuous.comp continuous_fst).clm_apply continuous_snd
    exact hc.measurable.comp ((hB j).prodMk (hV j))

/-- Internal (#100; H7 terminal gauge). The terminal gauge of a measurable
background perturbation is measurable on the entire closed cap. -/
theorem exists_measurable_backgroundTerminalGauge_internal {X : Type*} [mX : MeasurableSpace X]
    (S : YMHSetting n 𝔤 V) (T : X → ℝ) (hTm : Measurable T) (hT : ∀ x, 0 < T x)
    (B U : X → ℝ → Torus2 → Conn)
    (hBm : Measurable[mX.prod inferInstance, borel Conn]
      (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2))
    (hUm : Measurable[mX.prod inferInstance, borel Conn]
      (fun p : X × ℝ × Torus2 => U p.1 p.2.1 p.2.2))
    (hB : ∀ x, ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => B x p.1 (torusProj p.2))
      (Ioc 0 (T x) ×ˢ univ))
    (hU : ∀ x, ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => U x p.1 (torusProj p.2))
      (Ioc 0 (T x) ×ˢ univ))
    (α : ℝ) (hα : 0 < α ∧ α < 1) (g : X → ℝ → Torus2 → S.G)
    (hEnd : ∀ x y, g x (T x) y = 1)
    (hODE : ∀ x t, t ∈ Ioc 0 (T x) → ∀ y, MatrixDerivWithinAt (fun s => S.matrixOf (g x s y))
      (S.matrixOf (g x t y) * S.ι (backgroundCovDivergence S (B x t) (U x t) y)) (Ioc 0 (T x)) t)
    (hTrace : ∀ x, Tendsto
      (fun t => holderNormLtOne α (gaugeMatrix S (g x t) - gaugeMatrix S (g x 0)))
      (𝓝[Icc 0 (T x)] 0) (𝓝 0)) :
    ∃ g' : X → ℝ → Torus2 → S.G, (∀ x, EqOn (g' x) (g x) (Icc 0 (T x))) ∧
      Measurable[mX.prod inferInstance, borel Mat]
        (fun p : X × ℝ × Torus2 => gaugeMatrix S (g' p.1 p.2.1) p.2.2) := by
  classical
  borelize 𝔤
  let I : Set (X × ℝ) := {p | p.2 ∈ Ioc 0 (T p.1)}
  let D : Set (X × ℝ × Torus2) := {p | p.2.1 ∈ Ioc 0 (T p.1)}
  let w (x : X) (t : ℝ) (y : Torus2) :=
    if t ∈ Ioc 0 (T x) then backgroundCovDivergence S (B x t) (U x t) y else 0
  have hD : MeasurableSet D := (measurableSet_lt measurable_const measurable_snd.fst).inter
    (measurableSet_le measurable_snd.fst (hTm.comp measurable_fst))
  let B' (q : I) := B q.1.1 q.1.2
  let U' (q : I) := U q.1.1 q.1.2
  let emb (q : I × Torus2) : X × ℝ × Torus2 := (q.1.1.1, q.1.1.2, q.2)
  have he : Measurable emb := by
    have h := measurable_subtype_coe.comp (measurable_fst : Measurable (Prod.fst (α := I)
      (β := Torus2)))
    exact h.fst.prodMk (h.snd.prodMk measurable_snd)
  have hW := measurable_backgroundCovDivergence_internal S B' U' (hBm.comp he) (hUm.comp he)
    (fun q => (contDiff_torusLift_slice (hU q.1.1) q.2).of_le (by simp))
  have hw : Measurable[_, borel 𝔤] (fun p : X × ℝ × Torus2 => w p.1 p.2.1 p.2.2) := by
    let r (p : D) : I × Torus2 := (⟨(p.1.1, p.1.2.1), p.2⟩, p.1.2.2)
    have hR : Measurable r := by
      have hp : Measurable (Subtype.val : D → X × ℝ × Torus2) := measurable_subtype_coe
      exact ((hp.fst.prodMk hp.snd.fst).subtype_mk (h := fun p => p.2)).prodMk hp.snd.snd
    apply measurable_of_restrict_of_restrict_compl hD
    · change Measurable (fun p : D => w p.1.1 p.1.2.1 p.1.2.2)
      have hf : (fun p : D => w p.1.1 p.1.2.1 p.1.2.2) =
          (fun p => backgroundCovDivergence S (B' p.1) (U' p.1) p.2) ∘ r := by
        funext p
        exact ite_eq_left p.2
      rw [hf]
      exact hW.comp hR
    · change Measurable (fun p : ↥(Dᶜ) => w p.1.1 p.1.2.1 p.1.2.2)
      have hf : (fun p : ↥(Dᶜ) => w p.1.1 p.1.2.1 p.1.2.2) = fun _ => 0 := by
        funext p
        exact ite_eq_right p.2
      rw [hf]
      exact measurable_const
  have hwc (x : X) (y : Torus2) : ContinuousOn (fun t => w x t y) (Ioc 0 (T x)) := by
    obtain ⟨v, rfl⟩ := torusProj_surjective y
    refine ((S.contDiffOn_backgroundCovDivergence_Ioc (hB x) (hU x)).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht, mem_univ v⟩)).congr ?_
    intro t ht
    exact ite_eq_left ht
  have hODE' (x : X) (t : ℝ) (ht : t ∈ Ioc 0 (T x)) (y : Torus2) :
      MatrixDerivWithinAt (fun s => S.matrixOf (g x s y))
        (S.matrixOf (g x t y) * S.ι (w x t y)) (Ioc 0 (T x)) t := by
    rw [show w x t y = _ from ite_eq_left ht]
    exact hODE x t ht y
  exact exists_measurable_matrixTerminalGauge_closed_internal S T hTm hT α hα g
    (measurable_matrixTerminalGauge_pos_internal S T hTm w hw hwc g hEnd hODE') hTrace

end BackgroundGauge

section SmoothContinuation

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#100; H7 terminal gauge). Extend the same measured rough Yang–Mills
flow to twice its cap using the smooth solution on an overlapping positive interval. -/
theorem exists_measurable_roughYMFlow_extend_internal {X : Type*} [mX : MeasurableSpace X]
    (S : YMHSetting n 𝔤 V) (T : X → ℝ) (hTm : Measurable T) (hT : ∀ x, 0 < T x)
    (B : X → ℝ → Torus2 → Conn) (hB : ∀ x, IsYMFlowOn S (Ioc 0 (T x)) (B x))
    (hBm : Measurable[mX.prod inferInstance, borel Conn]
      (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2)) :
    ∃ B' : X → ℝ → Torus2 → Conn, (∀ x, IsYMFlowOn S (Ioc 0 (2 * T x)) (B' x)) ∧
      (∀ x, EqOn (B' x) (B x) (Ioc 0 (T x))) ∧
      Measurable[mX.prod inferInstance, borel Conn]
        (fun p : X × ℝ × Torus2 => B' p.1 p.2.1 p.2.2) := by
  let a (x : X) := T x / 2
  have ham : Measurable a := hTm.div_const 2
  have ha (x : X) : a x ∈ Ioc 0 (T x) := ⟨half_pos (hT x), (half_lt_self (hT x)).le⟩
  obtain ⟨U, hU, hUm⟩ := measurable_smoothYMFlow_internal S (fun x => B x (a x))
    (fun x => contDiff_torusLift_slice (hB x).1 (ha x))
    (fun y => hBm.comp (measurable_id.prodMk (ham.prodMk measurable_const)))
  let W (x : X) (t : ℝ) := U x (t - a x)
  let B' (x : X) (t : ℝ) := if t ≤ a x then B x t else W x t
  have hWm : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => W p.1 p.2.1 p.2.2) :=
    hUm.comp (measurable_fst.prodMk
      ((measurable_snd.fst.sub (ham.comp measurable_fst)).prodMk measurable_snd.snd))
  have hB'm : Measurable[_, borel Conn]
      (fun p : X × ℝ × Torus2 => B' p.1 p.2.1 p.2.2) := by
    have hCut : MeasurableSet {p : X × ℝ × Torus2 | p.2.1 ≤ a p.1} :=
      measurableSet_le measurable_snd.fst (ham.comp measurable_fst)
    have h : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 =>
        if p.2.1 ≤ a p.1 then B p.1 p.2.1 p.2.2 else W p.1 p.2.1 p.2.2) :=
      hBm.ite hCut hWm
    simpa only [B', ite_apply] using h
  have hAgree (x : X) :
      IsYMFlowOn S (Ioc 0 (2 * T x)) (B' x) ∧ EqOn (B' x) (B x) (Ioc 0 (T x)) := by
    let d := 2 * T x - a x
    have hT' : T x ≤ 2 * T x := by linarith [hT x]
    have hW : IsYMFlowOn S (Icc (a x) (2 * T x)) (W x) := by
      have hU' : IsYMFlowOn S (Icc 0 d) (U x) :=
        S.isYMFlowOn_mono_chart (hU x).1 (fun _ ht => ht.1)
      have hadd : a x + d = 2 * T x := by dsimp [d]; ring
      exact hadd ▸ hU'.timeShift_Icc (a x)
    have hStart : B x (a x) = W x (a x) := by simpa only [W, sub_self] using (hU x).2.symm
    have hEq : EqOn (B x) (W x) (Icc (a x) (T x)) :=
      isYMFlowOn_Icc_unique S
        (S.isYMFlowOn_mono_chart (hB x) (fun _ ht => ⟨(ha x).1.trans_le ht.1, ht.2⟩))
        (S.isYMFlowOn_mono_chart hW (Icc_subset_Icc_right hT')) hStart
    have hOld : EqOn (B' x) (B x) (Ioc 0 (T x)) := by
      intro t ht
      by_cases h : t ≤ a x
      · exact ite_eq_left h
      · exact (ite_eq_right h).trans (hEq ⟨(lt_of_not_ge h).le, ht.2⟩).symm
    have hNew : EqOn (B' x) (W x) (Icc (a x) (2 * T x)) := by
      intro t ht
      by_cases h : t ≤ a x
      · obtain rfl : t = a x := le_antisymm h ht.1
        exact (ite_eq_left le_rfl).trans hStart
      · exact ite_eq_right h
    refine ⟨IsYMFlowOn.of_locally_eqOn ?_, hOld⟩
    intro t ht
    by_cases h : t < T x
    · have hsub : Ioc 0 (2 * T x) ∩ Iio (T x) ⊆ Ioc 0 (T x) :=
        fun _ hs => ⟨hs.1.1, hs.2.le⟩
      exact ⟨Iio (T x), isOpen_Iio, h, B x, S.isYMFlowOn_mono_chart (hB x) hsub, hOld.mono hsub⟩
    · have hsub : Ioc 0 (2 * T x) ∩ Ioi (a x) ⊆ Icc (a x) (2 * T x) :=
        fun _ hs => ⟨hs.2.le, hs.1.2⟩
      refine ⟨Ioi (a x), isOpen_Ioi, ?_, W x, S.isYMFlowOn_mono_chart hW hsub, hNew.mono hsub⟩
      exact (half_lt_self (hT x)).trans_le (le_of_not_gt h)
  exact ⟨B', fun x => (hAgree x).1, fun x => (hAgree x).2, hB'm⟩

end SmoothContinuation

/-- Internal (#100; H7 terminal gauge). Recover the tested initial trace of a
measurable field by pairing at positive times and passing to zero in negative Hölder norm. -/
theorem measurable_testedTrace_of_negHolder_internal {X E : Type*} [mX : MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    (T : X → ℝ) (hTm : Measurable T) (hT : ∀ x, 0 < T x)
    (B : X → ℝ → Torus2 → E) (hBm : Measurable[mX.prod inferInstance, borel E]
      (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2))
    (W : X → ℝ → TestDual E) (hW : ∀ x, IsContNegHolderOn (-κ) (Icc 0 (T x)) (W x))
    (hRep : ∀ x t, t ∈ Ioc 0 (T x) → IsRepresentedBy (W x t) (B x t))
    (φ : testFunctions) : Measurable[mX, borel E] (fun x => W x 0 φ) := by
  borelize E
  let t (x : X) (k : ℕ) := T x * (1 / ((k : ℝ) + 1))
  have ht (x : X) (k : ℕ) : t x k ∈ Ioc 0 (T x) :=
    ⟨mul_pos (hT x) (by positivity),
      mul_le_of_le_one_right (hT x).le ((div_le_one (by positivity)).2
        (le_add_of_nonneg_left (Nat.cast_nonneg k)))⟩
  have hm (k : ℕ) : Measurable (fun x => W x (t x k) φ) := by
    have htm : Measurable (fun x => t x k) := hTm.mul_const _
    have hp : Measurable (fun p : X × Torus2 => B p.1 (t p.1 k) p.2) :=
      hBm.comp (measurable_fst.prodMk ((htm.comp measurable_fst).prodMk measurable_snd))
    have hf : Measurable (fun p : X × Torus2 => (φ : Torus2 → ℝ) p.2) :=
      (continuous_testFunction φ).measurable.comp measurable_snd
    have he : (fun x => W x (t x k) φ) =
        fun x => ∫ y, (φ : Torus2 → ℝ) y • B x (t x k) y :=
      funext fun x => hRep x (t x k) (ht x k) φ
    rw [he]
    exact (hf.smul hp).stronglyMeasurable.integral_prod_right'.measurable
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro x
  have hTime : Tendsto (t x) atTop (𝓝[Icc 0 (T x)] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => ?_⟩
    · simpa only [t, mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (T x)
    · exact Ioc_subset_Icc_self (ht x k)
  have hN := ((hW x).2 0 ⟨le_rfl, (hT x).le⟩).comp hTime
  have hFinite : ∀ᶠ k in atTop, negHolderNorm (-κ) (W x (t x k) - W x 0) ≠ ⊤ :=
    (hN.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))).mono fun _ hk => hk.ne
  have hReal : Tendsto (fun k => (negHolderNorm (-κ) (W x (t x k) - W x 0)).toReal)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hN
  have hEval : Tendsto (fun k => (W x (t x k) - W x 0) φ) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun k => negNormOrderConst *
      (negHolderNorm (-κ) (W x (t x k) - W x 0)).toReal * cNorm 6 φ)
    · exact hFinite.mono fun _ hk => norm_apply_le_negHolderNorm_mul_cNorm hκ hκ₂ hk φ
    · simpa only [mul_zero, zero_mul] using
        (hReal.const_mul negNormOrderConst).mul_const (cNorm 6 φ)
  simpa only [LinearMap.sub_apply, sub_add_cancel, zero_add] using
    hEval.add (tendsto_const_nhds (x := W x 0 φ))

section ScaledPropagation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Internal (#100; H7 terminal background). A fixed bounded linear map preserves
the little negative Hölder trace, including its approximation by smooth fields. -/
private theorem contNegHolderOn_map_for_linearization (A : E →L[ℝ] E)
    {α : ℝ} (hα : α < 0) {I : Set ℝ} {W : ℝ → TestDual E} (hW : IsContNegHolderOn α I W) :
    IsContNegHolderOn α I (fun t => testDualMapCLM A (W t)) := by
  have hlim {ι : Type} {l : Filter ι} {u : ι → TestDual E}
      (hu : ∀ᶠ j in l, IsDistribution (u j))
      (h : Tendsto (fun j => negHolderNorm α (u j)) l (𝓝 0)) :
      Tendsto (fun j => negHolderNorm α (testDualMapCLM A (u j))) l (𝓝 0) := by
    have hBound : Tendsto (fun j => ENNReal.ofReal ‖A‖ * negHolderNorm α (u j)) l (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound
      (.of_forall fun _ => bot_le) (hu.mono fun _ hj => negHolderNorm_testDualMapCLM_le A hα hj)
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨hu, f, v, hv, hV⟩ := hW.1 t ht
    have hInt (k : ℕ) : Integrable (f k) :=
      (continuous_of_continuous_comp_torusProj (hv k).1.continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    refine ⟨hu.mapCLM A, fun k z => A (f k z), fun k => testDualMapCLM A (v k),
      fun k => ⟨A.contDiff.comp (hv k).1, (hv k).2.mapCLM A (hInt k)⟩, ?_⟩
    simpa only [testDualMapCLM_sub] using
      hlim (.of_forall fun k => hu.sub ((hv k).2.isDistribution (hInt k))) hV
  · have hDist : ∀ᶠ s in 𝓝[I] t, IsDistribution (W s - W t) :=
      eventually_mem_nhdsWithin.mono fun s hs => (hW.1 s hs).1.sub (hW.1 t ht).1
    simpa only [testDualMapCLM_sub] using hlim hDist (hW.2 t ht)

end ScaledPropagation

section CurvatureLinearization

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#100; H7 terminal background). A constant scalar commutes with
the covariant derivative on each torus component. -/
private theorem covD_const_smul_linearization (S : YMHSetting n 𝔤 V)
    (B : Torus2 → Conn) (c : ℝ) (u : Torus2 → 𝔤) (j : Fin 2) :
    covD S.bracket B j (fun y => c • u y) = fun y => c • covD S.bracket B j u y := by
  funext y
  simp only [covD, torusPartial, deriv_fun_const_smul_field, map_smul, smul_add]

/-- Internal (#100; H7 terminal background). The curvature-coupled linear
propagation scales with its initial distribution. -/
private theorem isCovHeatPropagationCurv_const_smul (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : 0 < κ) (c : ℝ) {B v : ℝ → Torus2 → Conn} {u : TestDual Conn}
    (h : IsCovHeatPropagationCurv S S.bracket κ T B u v) :
    IsCovHeatPropagationCurv S S.bracket κ T B (c • u) (fun t y => c • v t y) := by
  obtain ⟨hv, ⟨W, hW, hW₀, hRep⟩, C, hC⟩ := h
  let A : Conn →L[ℝ] Conn := c • ContinuousLinearMap.id ℝ Conn
  have hA (u : TestDual Conn) : testDualMapCLM A u = c • u := rfl
  have hAx (v : Conn) : A v = c • v := rfl
  have hOp (t : ℝ) (y : Torus2) :
      covLapCurv S S.bracket (B t) (fun z => c • v t z) y =
        c • covLapCurv S S.bracket (B t) (v t) y := by
    apply PiLp.ext
    intro i
    simp only [covLapCurv, covLapOneForm, curvAct, PiLp.add_apply, PiLp.smul_apply,
      covLap, covD_const_smul_linearization, map_smul, Finset.smul_sum, smul_add,
      smul_comm c (2 : ℝ)]
  refine ⟨⟨hv.1.const_smul c, fun t ht y => ?_⟩,
    ⟨fun t => c • W t, ?_, congrArg (fun q : TestDual Conn => c • q) hW₀, fun t ht => ?_⟩,
    ‖c‖ * C, fun t ht y => ?_⟩
  · change HasDerivAt (fun s => c • v s y) (covLapCurv S S.bracket (B t) _ y) t
    rw [hOp]
    exact (hv.2 t ht y).const_smul c
  · simpa only [hA] using contNegHolderOn_map_for_linearization A (neg_lt_zero.mpr hκ) hW
  · have hInt : Integrable (v t) := (continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hv.1 ht).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    simpa only [hA, hAx] using (hRep t ht).mapCLM A hInt
  · change t ^ (κ / 2) * ‖c • v t y‖ ≤ ‖c‖ * C
    rw [norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC t ht y) (norm_nonneg c)

/-- Internal (#100; H7 terminal background). The first-exit comparison sees
the scaled value, gradient, and Hessian with exactly the scaled bound. -/
private theorem covariantJets_const_smul_linearization (S : YMHSetting n 𝔤 V)
    (B v : Torus2 → Conn) (c : ℝ) :
    (∀ y, covariantGradientOneForm S.bracket B (fun z => c • v z) y =
      c • covariantGradientOneForm S.bracket B v y) ∧
    ∀ y, covariantHessianOneForm S.bracket B (fun z => c • v z) y =
      c • covariantHessianOneForm S.bracket B v y := by
  constructor
  · intro y
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    simp only [covariantGradientOneForm, covariantGradient, PiLp.smul_apply, PiLp.toLp_apply,
      covD_const_smul_linearization]
  · intro y
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    apply PiLp.ext
    intro k
    simp only [covariantHessianOneForm, covariantHessian, covariantGradientOneForm,
      covariantGradient, PiLp.smul_apply, PiLp.toLp_apply, covD_const_smul_linearization]

/-- Internal (#100; H7 terminal background). Recover the curvature-coupled linear
comparison as the small-amplitude limit of the measured nonlinear perturbations.
The quadratic first-exit remainder gives the limit on the entire positive cap. -/
theorem exists_measurable_curvaturePropagation_of_firstExit_internal
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ Cstar : ℝ, 0 ≤ Cstar ∧ ∀ {X : Type*} [mX : MeasurableSpace X]
      (C₀ : ℝ) (_hC₀ : 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
      (T K : X → ℝ) (_hT : ∀ x, T x ∈ Ioc 0 1) (_hTm : Measurable T)
      (_hK : ∀ x, 0 < K x)
      (B v : X → ℝ → Torus2 → Conn) (_hB : ∀ x, IsYMFlowOn S (Icc 0 (T x)) (B x))
      (_hBm : Measurable[mX.prod inferInstance, borel Conn]
        (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2))
      (u₀ : X → TestDual Conn) (_hu₀m : ∀ φ, Measurable[mX, borel Conn] (fun x => u₀ x φ))
      (_hv : ∀ x, IsCovHeatPropagationCurv S S.bracket κ (T x) (B x) (u₀ x) (v x))
      (_hJet : ∀ x t, t ∈ Ioc 0 (T x) → ∀ y,
        t ^ (κ / 2) * ‖v x t y‖ ≤ K x ∧
        t ^ ((1 + κ) / 2) * ‖covariantGradientOneForm S.bracket (B x t) (v x t) y‖ ≤ K x ∧
        t ^ (1 + κ / 2) * ‖covariantHessianOneForm S.bracket (B x t) (v x t) y‖ ≤ K x)
      (_hSmall : ∀ x, (Cstar + 1) * (gronwallPertLoss S C₀ (T x) (B x) 2).toReal *
        (T x) ^ ((1 - κ) / 2) * K x ≤ 1 / 10000),
      Measurable[_, borel Conn] (fun p : {p : X × ℝ × Torus2 | p.2.1 ∈ Ioc 0 (T p.1)} =>
        v p.1.1 p.1.2.1 p.1.2.2) := by
  obtain ⟨Cstar, hCstar, hExit⟩ :=
    runningJet_classical_firstExit_on_prescribed_horizon_with_flatMildJet_internal S hκ hκ'
  refine ⟨Cstar, hCstar, ?_⟩
  intro X _ C₀ hC₀ T K hT hTm hK B v hB hBm u₀ hu₀m hv hJet hSmall
  let a (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have ha (k : ℕ) : 0 < a k := one_div_pos.mpr (by positivity)
  have ha₁ (k : ℕ) : a k ≤ 1 :=
    (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg k))
  let h (k : ℕ) (x : X) := isCovHeatPropagationCurv_const_smul S hκ (a k) (hv x)
  have hNeg (k : ℕ) (x : X) : a k • u₀ x ∈ negHolderSpace (-κ) := by
    obtain ⟨W, hW, hW₀, _⟩ := (h k x).2.1
    rw [← hW₀]
    exact hW.1 0 ⟨le_rfl, (hT x).1.le⟩
  have hPoint (k : ℕ) (x : X) :
      ∃ u : ℝ → Torus2 → Conn,
        HasBackgroundRoughFlatMildJet_internal S κ (T x) (hT x).1 (B x) (a k • u₀ x) u ∧
        ∀ t ∈ Ioc 0 (T x), ∀ y,
          t ^ (κ / 2) * ‖u t y - a k • v x t y‖ ≤
            12 * (Cstar * (gronwallPertLoss S C₀ (T x) (B x) 2).toReal) *
              t ^ ((1 - κ) / 2) * (a k * K x) ^ 2 := by
    have hBpos : IsYMFlowOn S (Ioc 0 (T x)) (B x) :=
      S.isYMFlowOn_mono_chart (hB x) Ioc_subset_Icc_self
    obtain ⟨q, hq⟩ := (existsUnique_isCovHeatKernelCurv_of_liftedEvolution S (hT x).1 hBpos).1
    have hJetScaled (t : ℝ) (ht : t ∈ Ioc 0 (T x)) (y : Torus2) :
        t ^ (κ / 2) * ‖a k • v x t y‖ ≤ a k * K x ∧
        t ^ ((1 + κ) / 2) *
          ‖covariantGradientOneForm S.bracket (B x t) (fun z => a k • v x t z) y‖ ≤ a k * K x ∧
        t ^ (1 + κ / 2) *
          ‖covariantHessianOneForm S.bracket (B x t) (fun z => a k • v x t z) y‖ ≤ a k * K x := by
      obtain ⟨h₁, h₂⟩ := covariantJets_const_smul_linearization S (B x t) (v x t) (a k)
      rw [h₁, h₂]
      simp only [norm_smul, Real.norm_of_nonneg (ha k).le, mul_left_comm _ (a k)]
      exact ⟨mul_le_mul_of_nonneg_left (hJet x t ht y).1 (ha k).le,
        mul_le_mul_of_nonneg_left (hJet x t ht y).2.1 (ha k).le,
        mul_le_mul_of_nonneg_left (hJet x t ht y).2.2 (ha k).le⟩
    have hSmall' : (Cstar + 1) * (gronwallPertLoss S C₀ (T x) (B x) 2).toReal *
        (T x) ^ ((1 - κ) / 2) * (a k * K x) ≤ 1 / 10000 := by
      calc
        _ = a k * ((Cstar + 1) * (gronwallPertLoss S C₀ (T x) (B x) 2).toReal *
          (T x) ^ ((1 - κ) / 2) * K x) := by ring
        _ ≤ a k * (1 / 10000) := mul_le_mul_of_nonneg_left (hSmall x) (ha k).le
        _ ≤ _ := mul_le_of_le_one_left (by norm_num) (ha₁ k)
    obtain ⟨u, _, _, _, _, _, _, hFlat, _, _, _, _, _, _, _, _, _, _, _, _, _, hRem, _⟩ :=
      hExit (hT x).1 (hT x).2 (hB x) hq (hNeg k x) (h k x) hC₀ (mul_pos (ha k) (hK x))
        (fun t ht y => (hJetScaled t ht y).1) (fun t ht y => (hJetScaled t ht y).2.1)
        (fun t ht y => (hJetScaled t ht y).2.2) hSmall'
    exact ⟨fun t => u t, hFlat, fun t ht y => (hRem t ht y).1⟩
  choose U hFlat hRem using hPoint
  borelize Conn
  let P := {p : X × ℝ × Torus2 | p.2.1 ∈ Ioc 0 (T p.1)}
  have hU (k : ℕ) : Measurable (fun p : P => U k p.1.1 p.1.2.1 p.1.2.2) :=
    measurable_backgroundFlatHistory_pos_internal S hκ hκ' T hT hTm B hB hBm
      (fun x => a k • u₀ x) (hNeg k) (fun φ => (hu₀m φ).const_smul (a k)) (U k) (hFlat k)
  refine measurable_of_tendsto_metrizable (fun k => (hU k).const_smul (a k)⁻¹)
    (tendsto_pi_nhds.mpr fun p => ?_)
  let x := p.1.1
  let t := p.1.2.1
  let y := p.1.2.2
  let b := 12 * (Cstar * (gronwallPertLoss S C₀ (T x) (B x) 2).toReal) * t ^ ((1 - κ) / 2)
  have hPow : 0 < t ^ (κ / 2) := Real.rpow_pos_of_pos p.2.1 _
  have hLim : Tendsto (fun k => (a k)⁻¹ • U k x t y - v x t y) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun k => a k * (b * K x ^ 2 / t ^ (κ / 2)))
    · exact Eventually.of_forall fun k => by
        have hR : ‖U k x t y - a k • v x t y‖ ≤ b * (a k * K x) ^ 2 / t ^ (κ / 2) := by
          apply (le_div_iff₀ hPow).2
          rw [mul_comm]
          exact hRem k x t p.2 y
        have hEq : (a k)⁻¹ • U k x t y - v x t y = (a k)⁻¹ • (U k x t y - a k • v x t y) := by
          rw [smul_sub, inv_smul_smul₀ (ha k).ne']
        rw [hEq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ha k).le)]
        refine (mul_le_mul_of_nonneg_left hR (inv_nonneg.mpr (ha k).le)).trans_eq ?_
        field_simp [(ha k).ne', hPow.ne']
    · simpa only [a, zero_mul] using
        tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (b * K x ^ 2 / t ^ (κ / 2))
  simpa only [Pi.smul_apply, sub_add_cancel, zero_add] using hLim.add
    (tendsto_const_nhds (x := v x t y))

end CurvatureLinearization

section AdmissibleWitness

open scoped Interval Matrix.Norms.Elementwise

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

namespace Proofs

/-- Internal (#100; H7 terminal background). Express the square-root integral as an L² norm. -/
private theorem ofReal_sqrt_integral_norm_sq {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {f : X → E}
    (hf : AEStronglyMeasurable f μ) (hInt : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)) = eLpNorm f 2 μ := by
  rw [ofReal_sqrt_integral_eq_lintegral_rpow_half hInt
    (.of_forall fun _ => sq_nonneg _),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm]

/-- Internal (#100; H7 terminal background). Compare the integrated gradient energy
with the frozen mixed norm of the first derivative words. -/
private theorem ofReal_sqrt_curvatureGradient_energy_le
    (S : YMHSetting n 𝔤 V) {t : ℝ} (ht : 0 < t)
    {Bs : ℝ → Torus2 → OneFormVal 𝔤} (hBs : IsYMFlowOn S (Icc 0 t) Bs) :
    let F := fun s x => curvature S (Bs s) x 0 1
    let D := fun s => covariantGradient S.bracket (Bs s) (F s)
    ENNReal.ofReal (Real.sqrt (∫ s in 0..t, ∫ x, ‖D s x‖ ^ 2)) ≤
      weightedDerivativeMixedNorm S.bracket Bs t 2 2 (fun _ => 1) F 1 := by
  intro F D
  let d (i : Fin 2) (s : ℝ) := covD S.bracket (Bs s) i (F s)
  let J (i : Fin 2) (s : ℝ) : ℝ := ∫ x, ‖d i s x‖ ^ 2
  have hF : ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin 2 → ℝ) => F z.1 (torusProj z.2)) (Icc 0 t ×ˢ univ) :=
    contDiffOn_curvature_torusLift S ht (m := ∞) (by simpa using hBs.1) 0 1
  have hd (i : Fin 2) :
      Continuous (fun z : Icc 0 t × Torus2 => d i z.1 z.2) :=
    continuous_torusLift_slab (f := d i)
      (contDiffOn_covD_torusLift S.bracket ht (m := ∞) hBs.1
        (by simpa using hF) i).continuousOn
  have hds (i : Fin 2) {s : ℝ} (hs : s ∈ Icc 0 t) : Continuous (d i s) :=
    (hd i).comp (continuous_const (y := (⟨s, hs⟩ : Icc 0 t)) |>.prodMk continuous_id)
  have hJ (i : Fin 2) : ContinuousOn (J i) (Icc 0 t) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun s : Icc 0 t => ∫ x, ‖d i s x‖ ^ 2)
    simpa only [setIntegral_univ] using
      continuous_parametric_integral_of_continuous (μ := (volume : Measure Torus2))
        (s := univ) (f := fun (s : Icc 0 t) x => ‖d i s x‖ ^ 2)
        (show Continuous (fun z : Icc 0 t × Torus2 => ‖d i z.1 z.2‖ ^ 2) from
          (hd i).norm.pow 2) isCompact_univ
  have hJ₀ (i : Fin 2) (s : ℝ) : 0 ≤ J i s := integral_nonneg fun _ => sq_nonneg _
  have hSplit : (∫ s in 0..t, ∫ x, ‖D s x‖ ^ 2) =
      (∫ s in 0..t, J 0 s) + ∫ s in 0..t, J 1 s := by
    rw [← intervalIntegral.integral_add ((hJ 0).intervalIntegrable_of_Icc ht.le)
      ((hJ 1).intervalIntegrable_of_Icc ht.le)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.le] at hs
    have hi (i : Fin 2) : Integrable (fun x => ‖d i s x‖ ^ 2) volume :=
      ((hds i hs).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← integral_add (hi 0) (hi 1)]
    congr 1
    funext x
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    rfl
  have hWord (i : Fin 2) : ENNReal.ofReal (Real.sqrt (∫ s in 0..t, J i s)) =
      weightedWordMixedNorm S.bracket Bs t 2 2 (fun _ => 1) F [i] := by
    rw [intervalIntegral.integral_of_le ht.le]
    let μ := (volume : Measure ℝ).restrict (Ioc 0 t)
    let a := fun s => Real.sqrt (J i s)
    have ha (s : ℝ) : ‖a s‖ ^ 2 = J i s := by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hJ₀ i s)]
    have hAi : Integrable (fun s => ‖a s‖ ^ 2) μ := by
      simp_rw [ha]
      exact ((hJ i).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hAc : AEStronglyMeasurable a μ :=
      (((hJ i).sqrt).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    change ENNReal.ofReal (Real.sqrt (∫ s, J i s ∂μ)) = _
    simp_rw [← ha]
    rw [ofReal_sqrt_integral_norm_sq hAc hAi, ← eLpNorm_enorm a hAc]
    unfold weightedWordMixedNorm
    simp only [one_smul, covariantDerivativeWord]
    apply eLpNorm_congr_ae
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
    change ‖a s‖ₑ = eLpNorm (d i s) 2 volume
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact ofReal_sqrt_integral_norm_sq (hds i (Ioc_subset_Icc_self hs)).aestronglyMeasurable
      (((hds i (Ioc_subset_Icc_self hs)).norm.pow 2).integrable_of_hasCompactSupport
        (.of_compactSpace _))
  rw [hSplit, weightedDerivativeMixedNorm]
  simp only [covariantDerivativeWords, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [← hWord 0, ← hWord 1, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  let a := ∫ s in 0..t, J 0 s
  let b := ∫ s in 0..t, J 1 s
  have ha : 0 ≤ a := intervalIntegral.integral_nonneg ht.le fun s _ => hJ₀ 0 s
  have hb : 0 ≤ b := intervalIntegral.integral_nonneg ht.le fun s _ => hJ₀ 1 s
  change Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b
  rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity), Real.sq_sqrt (add_nonneg ha hb)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- Internal (#100; H7 terminal background). Package the prescribed-horizon estimates
with the physical flat certificate and terminal identity of the same witness. -/
private theorem exists_roughAdmissibleWitness_flatHistory (S : YMHSetting n 𝔤 V) :
  ∀ᶠ C₀ : ℝ in atTop, ∀ κ : ℝ, 0 < κ → κ < 1 / 2 →
  ∃ c₀ ∈ Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    ∀ (T : ℝ) (hT : T ∈ Ioc 0 1),
    ∀ (Bs : ℝ → Torus2 → Conn), IsYMFlowOn S (Icc 0 T) Bs →
    ∀ (u₀ : TestDual (Conn)), u₀ ∈ negHolderSpace (-κ) →
    ∀ K : ℝ, 1 ≤ K →
    gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) ≤
      ENNReal.ofReal c₀ →
    covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal K →
    ∃ (B U L : ℝ → Torus2 → Conn) (g : ℝ → Torus2 → S.G),
      RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g (g 0) ∧ (∀ y, g T y = 1) ∧
      HasBackgroundRoughFlatMildJet_internal S κ T hT.1 Bs u₀ U ∧
      EqOn B (fun t => S.matrixGaugeActionConn (g t) (Bs t + U t)) (Ioc 0 T) := by
  let b : ℝ := ‖S.bracket.toContinuousBilinearMap‖
  have hb : 0 ≤ b := norm_nonneg S.bracket.toContinuousBilinearMap
  filter_upwards [eventually_ge_atTop (108 * b)] with C₀ hC₀
  intro κ hκ hκ'
  obtain ⟨c₀, Cstar, Cenergy, hc₀, hc₀₁, hCstar, hCenergy, hSolve⟩ :=
    S.exists_rough_yangMills_on_admissible_horizon_with_gauge_velocity_and_flatMildJet_internal
      hκ hκ'
  let mass := eLpNorm (fun _ : Torus2 => (1 : ℝ)) 2 volume
  have hmass : mass ≠ ⊤ :=
    ((eLpNorm_const_lt_top_iff (by norm_num) (by simp)).2
      (Or.inr (measure_lt_top _ _))).ne
  let v := max 1 mass.toReal
  have hv : 0 ≤ v := zero_le_one.trans (le_max_left _ _)
  have hvp (p : ℝ≥0∞) (hp : p = 2 ∨ p = ⊤) :
      eLpNorm (fun _ : Torus2 => (1 : ℝ)) p volume ≤ ENNReal.ofReal v := by
    rcases hp with rfl | rfl
    · change mass ≤ ENNReal.ofReal v
      exact (ENNReal.ofReal_toReal hmass).ge.trans
        (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    · rw [eLpNorm_exponent_top aestronglyMeasurable_const,
        eLpNormEssSup_const _ (NeZero.ne (volume : Measure Torus2))]
      simpa only [enorm_one, ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (le_max_left 1 mass.toReal)
  let Ccurv := 2 * (2 + b) * v
  let Cgrad := 4 * (2 + 4 * b + b ^ 2) * v
  let Cmix := 4 * b
  have hCcurv : 0 ≤ Ccurv := by positivity
  have hCgrad : 0 ≤ Cgrad := by positivity
  have hCmix : 0 ≤ Cmix := by positivity
  let C := 1 + 48 * Cstar + Cenergy + Ccurv + Cgrad + Cmix
  have hC : 0 < C := by positivity
  have hCrem : 48 * Cstar ≤ C := by dsimp only [C]; linarith
  have hC₁ : Ccurv ≤ C := by dsimp only [C]; linarith
  have hC₂ : Cgrad ≤ C := by dsimp only [C]; linarith
  have hC₃ : Cmix ≤ C := by dsimp only [C]; linarith
  have hCe : Cenergy ≤ C := by dsimp only [C]; linarith
  refine ⟨c₀, ⟨hc₀, hc₀₁⟩, C, hC, ?_⟩
  intro T hT Bs hBs u₀ hu₀ K hK hSmall hNorm
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hM₂ := gronwallPertLoss_ne_top_of_isYMFlowOn (C₀ := C₀) S hT.1 hBs
  have hM₃ : gronwallPertLoss S C₀ T Bs 3 ≠ ⊤ := by
    unfold gronwallPertLoss at hM₂ ⊢
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, ← mul_assoc]
    exact ENNReal.mul_ne_top hM₂ (ENNReal.add_ne_top.2
      ⟨ENNReal.one_ne_top, curvNorm_ne_top_of_isYMFlowOn S hT.1 hBs⟩)
  have hSmallReal :
      (gronwallPertLoss S C₀ T Bs 2).toReal * T ^ ((1 - κ) / 2) * K ≤ c₀ := by
    rw [mul_assoc, ← ENNReal.ofReal_le_ofReal_iff hc₀.le,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hM₂]
    exact hSmall
  obtain ⟨L, u, g, f, Z, _, hFlat, _, _, _, hL, hU, hg, hEnd, hODE, hHolder, hCont, hYM, hf, hZ,
    hGauge, hRep, _hTrace, _hJets, _hRem, hRemNorm, hCurv, hDirs, hEnergy⟩ :=
    hSolve hT.1 hT.2 hBs hu₀ hC₀ hK hNorm hSmallReal
  let U (t : ℝ) : Torus2 → Conn := u t
  let B (t : ℝ) := S.matrixGaugeActionConn (g t) (Bs t + U t)
  have hRep₀ : IsRepresentedBy (torusContinuousTestDual f) (Bs 0) := by
    rw [← hf]
    exact isRepresentedBy_torusContinuousTestDual f
  refine ⟨B, U, L, g, ?_, hEnd, hFlat, fun _ _ => rfl⟩
  refine ⟨rfl, hHolder, hCont, hg, hODE,
    ⟨torusContinuousTestDual f, Z 0, hRep₀, hGauge, hT.1, hYM, Z, hZ, rfl, hRep⟩,
    hU, ?_, hL, ?_, ?_, ?_⟩
  · intro t ht
    have hgt : IsSmoothGauge S (g t) :=
      contDiff_torus_slice (f := fun s => gaugeMatrix S (g s)) hg ht
    have hinv : S.matrixGaugeActionConn (g t)⁻¹ (B t) = Bs t + U t :=
      S.matrixGaugeActionConn_inv hgt _
    rw [← hinv]
    exact S.isSmoothGaugeActionConn_matrixGaugeActionConn _ (S.isSmoothGauge_inv hgt) _
  · intro t₀ ht₀
    refine (hRemNorm t₀ ht₀).trans ?_
    conv_rhs => rw [← ENNReal.ofReal_toReal hM₂, ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    have hr : 0 ≤ t₀ ^ ((1 - κ) / 2) := Real.rpow_nonneg ht₀.1.le _
    calc
      _ = (48 * Cstar) * K ^ 2 * t₀ ^ ((1 - κ) / 2) *
          (gronwallPertLoss S C₀ T Bs 2).toReal := by ring
      _ ≤ _ := by gcongr
  · intro t ht p hp F G
    have hp₁ : 1 ≤ p := hp.elim (fun h => h ▸ by norm_num) (fun h => h ▸ le_top)
    have ht₀ := ht.1
    have hpow (j : ℝ) : t ^ (-((j + κ) / 2)) = t ^ (-(κ / 2)) * t ^ (-(j / 2)) := by
      rw [← Real.rpow_add ht₀]
      congr 1
      ring
    have hpow₁ : t ^ (-((1 + κ) / 2)) = t ^ (-(κ / 2)) * t ^ (-(1 / 2 : ℝ)) :=
      hpow 1
    have hpow₂ : t ^ (-((2 + κ) / 2)) = t ^ (-(κ / 2)) * t ^ (-1 : ℝ) := by
      rw [hpow, show (2 : ℝ) / 2 = 1 by norm_num]
    let N := eLpNorm (fun _ : Torus2 => (1 : ℝ)) p volume
    let W := K * t ^ (-(κ / 2))
    have hW : 0 ≤ W := by positivity
    have hValue : ENNReal.ofReal ((2 + b) * (2 * K * t ^ (-((1 + κ) / 2)))) * N ≤
        ENNReal.ofReal (C * K * t ^ (-(κ / 2)) * (t ^ (-(1 / 2 : ℝ)) + 1)) := by
      refine (mul_le_mul_right (hvp p hp) _).trans ?_
      rw [← ENNReal.ofReal_mul' hv, hpow₁]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = Ccurv * W * t ^ (-(1 / 2 : ℝ)) := by dsimp only [Ccurv, W]; ring
        _ ≤ C * W * (t ^ (-(1 / 2 : ℝ)) + 1) := by
          gcongr
          exact le_add_of_nonneg_right zero_le_one
        _ = _ := by dsimp only [W]; ring
    have hDerivative :
        2 * (ENNReal.ofReal ((2 + 4 * b + b ^ 2) * (2 * K * t ^ (-((2 + κ) / 2)))) * N +
            ENNReal.ofReal (b * (2 * K * t ^ (-(κ / 2)))) * eLpNorm F p volume) ≤
          ENNReal.ofReal (C * K * t ^ (-(κ / 2))) *
            (ENNReal.ofReal (t ^ (-1 : ℝ)) + eLpNorm F p volume) := by
      rw [mul_add, mul_add]
      apply add_le_add
      · rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
        refine (mul_le_mul_right (hvp p hp) _).trans ?_
        rw [← ENNReal.ofReal_mul' hv, hpow₂]
        conv_rhs => rw [← ENNReal.ofReal_mul' (Real.rpow_nonneg ht₀.le _)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = Cgrad * W * t ^ (-1 : ℝ) := by dsimp only [Cgrad, W]; ring
          _ ≤ C * W * t ^ (-1 : ℝ) := by gcongr
          _ = _ := by dsimp only [W]; ring
      · rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
        apply mul_le_mul_left
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = Cmix * W := by dsimp only [Cmix, W]; ring
          _ ≤ C * W := by gcongr
          _ = _ := by dsimp only [W]; ring
    exact ⟨((hCurv t ht).2 p hp₁).1.trans (add_le_add le_rfl hValue),
      (hDirs t ht p hp₁).trans (add_le_add le_rfl hDerivative)⟩
  · intro t ht F J Q
    have ht₀ := ht.1
    have hBs' : IsYMFlowOn S (Icc 0 t) Bs :=
      ⟨hBs.1.mono (prod_mono_left (Icc_subset_Icc_right ht.2)),
        fun s hs => hBs.2 s (interior_mono (Icc_subset_Icc_right ht.2) hs)⟩
    have hGrad := ofReal_sqrt_curvatureGradient_energy_le S ht₀ hBs'
    have hFc : Continuous (F t) := continuous_of_continuous_comp_torusProj
      (contDiff_curvature S (m := 0)
        ((contDiff_torus_slice hBs.1 (Ioc_subset_Icc_self ht)).of_le (by simp)) 0 1).continuous
    have hF₂ := ofReal_sqrt_integral_norm_sq (μ := volume) hFc.aestronglyMeasurable
      ((hFc.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    refine (ENNReal.ofReal_le_ofReal (hEnergy t ht)).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hCenergy ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul hCenergy, ENNReal.ofReal_toReal hM₃,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ K ^ 2 * t ^ (-κ)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ K ^ 3 * t ^ ((1 - 3 * κ) / 2)), hF₂]
    exact mul_le_mul'
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCe) _)
      (add_le_add (add_le_add (mul_le_mul_right hGrad _) le_rfl) le_rfl)

end Proofs

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; H7 terminal background). Extend a measured positive field by
zero away from the cap, preserving the field throughout the positive cylinder. -/
private theorem exists_measurable_extend_positiveField {X : Type*} [mX : MeasurableSpace X]
    (T : X → ℝ) (hTm : Measurable T) (U : X → ℝ → Torus2 → Conn)
    (hU : Measurable[_, borel Conn]
      (fun p : {p : X × ℝ × Torus2 | p.2.1 ∈ Ioc 0 (T p.1)} => U p.1.1 p.1.2.1 p.1.2.2)) :
    ∃ U' : X → ℝ → Torus2 → Conn, (∀ x, EqOn (U' x) (U x) (Ioc 0 (T x))) ∧
      Measurable[mX.prod inferInstance, borel Conn]
        (fun p : X × ℝ × Torus2 => U' p.1 p.2.1 p.2.2) := by
  classical
  let D : Set (X × ℝ × Torus2) := {p | p.2.1 ∈ Ioc 0 (T p.1)}
  have hD : MeasurableSet D := (measurableSet_lt measurable_const measurable_snd.fst).inter
    (measurableSet_le measurable_snd.fst (hTm.comp measurable_fst))
  let U' (x : X) (t : ℝ) := if t ∈ Ioc 0 (T x) then U x t else 0
  refine ⟨U', fun x t ht => ite_eq_left ht, ?_⟩
  have hf : (fun p : X × ℝ × Torus2 => U' p.1 p.2.1 p.2.2) =
      fun p => if h : p ∈ D then U p.1 p.2.1 p.2.2 else 0 := by
    funext p
    by_cases hp : p ∈ D
    · rw [dite_eq_left hp]
      exact congrFun (ite_eq_left hp) p.2.2
    · rw [dite_eq_right hp]
      exact congrFun (ite_eq_right hp) p.2.2
  rw [hf]
  exact hU.dite measurable_const hD

/-- Internal (#100; H7 terminal background). Equality on the positive cylinder
preserves the curvature propagation and its original distributional initial value. -/
private theorem curvaturePropagation_congr_positive (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B L L' : ℝ → Torus2 → Conn} {u₀ : TestDual Conn}
    (h : IsCovHeatPropagationCurv S S.bracket κ T B u₀ L) (he : EqOn L' L (Ioc 0 T)) :
    IsCovHeatPropagationCurv S S.bracket κ T B u₀ L' := by
  obtain ⟨⟨hs, hd⟩, ⟨W, hW, h₀, hRep⟩, C, hC⟩ := h
  refine ⟨⟨hs.congr (fun z hz => congrFun (he hz.1) (torusProj z.2)),
    fun t ht y => ?_⟩, ⟨W, hW, h₀, fun t ht => (he ht).symm ▸ hRep t ht⟩,
    C, fun t ht y => ?_⟩
  · rw [he (interior_subset ht)]
    apply (hd t ht y).congr_of_eventuallyEq
    filter_upwards [mem_nhds_iff.mpr ⟨interior (Ioc (0 : ℝ) T), interior_subset,
      isOpen_interior, ht⟩] with s hs'
    exact congrFun (he hs') y
  · rw [he ht]
    exact hC t ht y

/-- Internal (#100; H7 terminal background). The witness depends only on the
positive fields and the closed-cap values of its terminal gauge. -/
private theorem roughAdmissibleWitness_congr_cap (S : YMHSetting n 𝔤 V)
    {κ C₀ T K C : ℝ} {Bs B U L B' U' L' : ℝ → Torus2 → Conn} {u₀ : TestDual Conn}
    {g g' : ℝ → Torus2 → S.G}
    (h : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g (g 0))
    (hB : EqOn B' B (Ioc 0 T)) (hU : EqOn U' U (Ioc 0 T)) (hL : EqOn L' L (Ioc 0 T))
    (hg : EqOn g' g (Icc 0 T)) :
    RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B' U' L' g' (g' 0) := by
  obtain ⟨_, hHolder, hTrace, hSmooth, hODE,
    ⟨A₀s, A₀, hRep, hAction, hT, hYM, W, hW, hW₀, hWrep⟩, hUS, hGauge, hProp, hRem,
    hCurv, hEnergy⟩ := h
  have hg0 : g' 0 = g 0 := hg ⟨le_rfl, hT.le⟩
  have hg' {t : ℝ} (ht : t ∈ Ioc 0 T) : g' t = g t := hg (Ioc_subset_Icc_self ht)
  refine ⟨rfl, fun t ht => (hg ht).symm ▸ hHolder t ht, ?_,
    hSmooth.congr (fun z hz => by rw [hg' hz.1]), ?_, ?_,
    hUS.congr (fun z hz => congrFun (hU hz.1) _),
    fun t ht => by rw [hg' ht, hB ht, hU ht]; exact hGauge t ht,
    curvaturePropagation_congr_positive S hProp hL, ?_, ?_, ?_⟩
  · intro t ht
    rw [hg ht]
    apply (hTrace t ht).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hg hs]
  · intro t ht y
    rw [hg' ht, hU ht]
    exact (hODE t ht y).congr_of_mem (fun s hs => by rw [hg' hs]) ht
  · refine ⟨A₀s, A₀, hRep, hg0.symm ▸ hAction, hT, ?_, W, hW, hW₀,
      fun t ht => (hB ht).symm ▸ hWrep t ht⟩
    apply IsYMFlowOn.of_locally_eqOn
    intro t _
    exact ⟨univ, isOpen_univ, mem_univ t, B, by simpa only [inter_univ],
      by simpa only [inter_univ] using hB⟩
  · intro t ht
    have he : ∀ s ∈ Ioc 0 t, (U' - L') s = (U - L) s := by
      intro s hs
      have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      simp only [Pi.sub_apply, hU hs', hL hs']
    have heq : covariantHeatJetOrderTwoNormOf S (-κ) t Bs (U' - L') =
        covariantHeatJetOrderTwoNormOf S (-κ) t Bs (U - L) := by
      unfold covariantHeatJetOrderTwoNormOf
      refine congrArg₂ (max : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) ?_ ?_
      · exact covHolderNormOf_congr_Ioc _ (-κ) t he
      · exact iSup_congr fun s => iSup_congr fun hs => by rw [he s hs]
    rw [heq]
    exact hRem t ht
  · intro t ht p hp
    simpa only [hB ht] using hCurv t ht p hp
  · intro t ht
    simpa only [hB ht, hL ht] using hEnergy t ht

/-- Internal (#100; H7 terminal background). Choose the terminally normalized
rough admissible background jointly in the measured smooth background and rough datum. -/
theorem measurable_terminalRoughBackground_internal (S : YMHSetting n 𝔤 V) :
  ∀ᶠ C₀ : ℝ in atTop, ∀ κ : ℝ, 0 < κ → κ < 1 / 2 →
    ∃ c₀ ∈ Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
      ∀ {X : Type*} [MeasurableSpace X]
        (T K : X → ℝ) (Bs : X → ℝ → Torus2 → Conn) (u₀ : X → TestDual Conn),
        Measurable T → Measurable K →
        (∀ x, T x ∈ Ioc 0 1 ∧ IsYMFlowOn S (Icc 0 (T x)) (Bs x) ∧
          u₀ x ∈ negHolderSpace (-κ) ∧ 1 ≤ K x ∧
          gronwallPertLoss S C₀ (T x) (Bs x) 2 *
            ENNReal.ofReal (T x ^ ((1 - κ) / 2) * K x) ≤ ENNReal.ofReal c₀ ∧
          covariantHeatJetOrderTwoNormCurv S κ (-κ) (T x) (Bs x) (u₀ x) ≤ ENNReal.ofReal (K x)) →
        Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => Bs p.1 p.2.1 p.2.2) →
        (∀ φ, Measurable[_, borel Conn] (fun x => u₀ x φ)) →
        ∃ (B U L : X → ℝ → Torus2 → Conn) (g : X → ℝ → Torus2 → S.G),
          (∀ x, RoughAdmissibleWitness S κ C₀ (T x) (K x) C
            (Bs x) (u₀ x) (B x) (U x) (L x) (g x) (g x 0) ∧ ∀ y, g x (T x) y = 1) ∧
          (∀ D : X → ℝ → Torus2 → Conn, D = B ∨ D = U ∨ D = L →
            Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => D p.1 p.2.1 p.2.2)) ∧
          Measurable[_, borel _] (fun p : X × ℝ × Torus2 => gaugeMatrix S (g p.1 p.2.1) p.2.2) := by
  filter_upwards [Proofs.exists_roughAdmissibleWitness_flatHistory S,
    eventually_ge_atTop (108 * ‖S.bracket.toContinuousBilinearMap‖)] with C₀ hPoint hC₀
  intro κ hκ hκ'
  obtain ⟨c₁, hc₁, C, hC, hWitness⟩ := hPoint κ hκ hκ'
  obtain ⟨Cstar, hCstar, hLinear⟩ :=
    exists_measurable_curvaturePropagation_of_firstExit_internal S hκ hκ'
  let c₂ := (1 / 10000 : ℝ) / (Cstar + 1)
  have hc₂ : 0 < c₂ := div_pos (by norm_num) (by positivity)
  let c₀ := min c₁ c₂
  have hc₀ : c₀ ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hc₁.1 hc₂, (min_le_left ..).trans hc₁.2⟩
  refine ⟨c₀, hc₀, C, hC, ?_⟩
  intro X _ T K Bs u₀ hTm _hKm hData hBm hu₀m
  have hT (x : X) := (hData x).1
  have hBs (x : X) := (hData x).2.1
  have hu₀ (x : X) := (hData x).2.2.1
  have hK (x : X) := (hData x).2.2.2.1
  have hSmall (x : X) := (hData x).2.2.2.2.1
  have hNorm (x : X) := (hData x).2.2.2.2.2
  choose B U L g hW hEnd hFlat hForm using fun x =>
    hWitness (T x) (hT x) (Bs x) (hBs x) (u₀ x) (hu₀ x) (K x) (hK x)
      ((hSmall x).trans (ENNReal.ofReal_le_ofReal (min_le_left ..))) (hNorm x)
  have hL (x : X) : IsCovHeatPropagationCurv S S.bracket κ (T x) (Bs x) (u₀ x) (L x) := by
    obtain ⟨_, _, _, _, _, _, _, _, hL, _⟩ := hW x
    exact hL
  have hJet (x : X) := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le
    S hκ.le (hT x).2 (zero_le_one.trans (hK x)) (by
      have h := hNorm x
      rw [covariantHeatJetOrderTwoNormCurv_eq_of_isCovHeatPropagationCurv
        S hκ hκ' (hT x).1 (hT x).2 (hBs x) (hu₀ x) (hL x)] at h
      exact h)
  have hLoss (x : X) : (Cstar + 1) * (gronwallPertLoss S C₀ (T x) (Bs x) 2).toReal *
      T x ^ ((1 - κ) / 2) * K x ≤ 1 / 10000 := by
    have hf := gronwallPertLoss_ne_top_of_isYMFlowOn (C₀ := C₀) S (hT x).1 (hBs x)
    have hReal : (gronwallPertLoss S C₀ (T x) (Bs x) 2).toReal *
        (T x ^ ((1 - κ) / 2) * K x) ≤ c₀ := by
      rw [← ENNReal.ofReal_le_ofReal_iff hc₀.1.le,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf]
      exact hSmall x
    have h := hReal.trans (min_le_right c₁ c₂)
    have h' := (le_div_iff₀ (show 0 < Cstar + 1 by positivity)).1 h
    calc
      _ = (gronwallPertLoss S C₀ (T x) (Bs x) 2).toReal *
          (T x ^ ((1 - κ) / 2) * K x) * (Cstar + 1) := by ring
      _ ≤ _ := h'
  obtain ⟨L', hLe, hLm⟩ := exists_measurable_extend_positiveField T hTm L
    (hLinear C₀ hC₀ T K hT hTm (fun x => zero_lt_one.trans_le (hK x))
      Bs L hBs hBm u₀ hu₀m hL hJet hLoss)
  obtain ⟨U', hUe, hUm⟩ := exists_measurable_extend_positiveField T hTm U
    (measurable_backgroundFlatHistory_pos_internal S hκ hκ' T hT hTm Bs hBs hBm u₀ hu₀ hu₀m U hFlat)
  obtain ⟨g', hge, hgm⟩ := exists_measurable_backgroundTerminalGauge_internal S T hTm
    (fun x => (hT x).1) Bs U' hBm hUm
    (fun x => (hBs x).1.mono (prod_mono_left Ioc_subset_Icc_self))
    (fun x => ((hW x).2.2.2.2.2.2.1).congr (fun z hz => congrFun (hUe x hz.1) _))
    (1 - κ) ⟨by linarith, by linarith⟩ g hEnd
    (fun x t ht y => by
      rw [hUe x ht]
      exact (hW x).2.2.2.2.1 t ht y)
    (fun x => (hW x).2.2.1 0 ⟨le_rfl, (hT x).1.le⟩)
  have hgs (x : X) (t : ℝ) (ht : t ∈ Ioc 0 (T x)) : IsSmoothGauge S (g' x t) := by
    rw [hge x (Ioc_subset_Icc_self ht)]
    exact contDiff_torus_slice (f := fun s => gaugeMatrix S (g x s)) (hW x).2.2.2.1 ht
  borelize Conn
  obtain ⟨B₁, hB₁, hB₁m⟩ := exists_measurable_matrixGaugeActionConn_on_cap_internal S T hTm
    g' (fun x t => Bs x t + U' x t) hgs hgm (hBm.add hUm)
  have hSame (x : X) : EqOn (B₁ x) (B x) (Ioc 0 (T x)) := by
    intro t ht
    rw [hB₁ x ht, hForm x ht]
    change S.matrixGaugeActionConn (g' x t) (Bs x t + U' x t) =
      S.matrixGaugeActionConn (g x t) (Bs x t + U x t)
    rw [hge x (Ioc_subset_Icc_self ht), hUe x ht]
  have hB₁Flow (x : X) : IsYMFlowOn S (Ioc 0 (T x)) (B₁ x) := by
    obtain ⟨_, _, _, _, _, ⟨_, _, _, _, _, hFlow, _⟩, _⟩ := hW x
    apply IsYMFlowOn.of_locally_eqOn
    intro t _
    exact ⟨univ, isOpen_univ, mem_univ t, B x, by simpa only [inter_univ],
      by simpa only [inter_univ] using hSame x⟩
  obtain ⟨B', _, hExtend, hB'm⟩ :=
    exists_measurable_roughYMFlow_extend_internal S T hTm (fun x => (hT x).1) B₁ hB₁Flow hB₁m
  refine ⟨B', U', L', g', fun x => ⟨?_, ?_⟩, ?_, hgm⟩
  · exact roughAdmissibleWitness_congr_cap S (hW x)
      (fun t ht => (hExtend x ht).trans (hSame x ht)) (hUe x) (hLe x) (hge x)
  · intro y
    rw [hge x ⟨(hT x).1.le, le_rfl⟩, hEnd]
  · rintro D (rfl | rfl | rfl)
    · exact hB'm
    · exact hUm
    · exact hLm

end AdmissibleWitness


end YangMillsGlobal

end
