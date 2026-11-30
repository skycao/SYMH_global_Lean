/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryCertificateMeasurabilityTwo

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import YangMillsGlobal.Global.OrdinaryCertificateClosure
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.Global.OrdinaryRestartResponse
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.Stochastic.CutoffEnhancementRealizations
import YangMillsGlobal.Stochastic.CutoffPathwiseRegularityFour
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.CylindricalKernelCutoffScale
import YangMillsGlobal.Stochastic.NoiseProjectionWick
import YangMillsGlobal.Stochastic.CylindricalScalarTimeIntegral

/-! # Measurable enhanced fields for the ordinary certificate -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal TensorProduct Topology

namespace YangMillsGlobal

namespace CertificateSize

variable {X Y : Type*} [mX : MeasurableSpace X]

local notation "Path" => TestedWienerPath
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
local notation "Input" => (X × Path Y)

/-- Internal (#100; H13 concrete). A measurable field whose positive-time values depend
only on the observed prefix. -/
structure Field (X Y E : Type*) [mX : MeasurableSpace X] [TopologicalSpace E] where
  value : X × Path Y → ℝ → Torus2 → E
  measured : Measurable[_, borel E]
    (fun p : (X × Path Y) × ℝ × Torus2 => value p.1 p.2.1 p.2.2)
  causal : ∀ b (x x' : Path Y) (r : ℝ≥0),
    (∀ i : ℝ≥0 × testFunctions × Y, i.1 ≤ r → x i = x' i) →
    EqOn (value (b, x)) (value (b, x')) (Ioc 0 (r : ℝ))

variable {A B E : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E]

/-- Internal (#100; H13 concrete). A fixed function of a measured field remains causal. -/
@[expose] noncomputable def Field.map (f : A → E) (hf : Measurable[borel A, borel E] f)
    (U : Field X Y A) : Field X Y E where
  value p t x := f (U.value p t x)
  measured := hf.comp U.measured
  causal b x x' r h := fun _ ht => funext fun z =>
    congrArg f (congrFun (U.causal b x x' r h ht) z)

/-- Internal (#100; H13 concrete). A continuous operation preserves field measurability. -/
@[expose] noncomputable def Field.mapContinuous (f : A → E) (hf : Continuous f)
    (U : Field X Y A) : Field X Y E := by
  borelize A
  borelize E
  exact U.map f hf.measurable

/-- Internal (#100; H13 concrete). A fixed binary operation combines measured fields. -/
@[expose] noncomputable def Field.zip (f : A → B → E)
    (hf : Measurable[(borel A).prod (borel B), borel E] (Function.uncurry f))
    (U : Field X Y A) (V : Field X Y B) : Field X Y E where
  value p t x := f (U.value p t x) (V.value p t x)
  measured := hf.comp (U.measured.prodMk V.measured)
  causal b x x' r h := fun _ ht => funext fun z =>
    congrArg₂ f (congrFun (U.causal b x x' r h ht) z) (congrFun (V.causal b x x' r h ht) z)

/-- Internal (#100; H13 concrete). Continuous binary operations preserve field measurability. -/
@[expose] noncomputable def Field.zipContinuous
    [SecondCountableTopology A] [SecondCountableTopology B]
    (f : A → B → E) (hf : Continuous (Function.uncurry f))
    (U : Field X Y A) (V : Field X Y B) : Field X Y E := by
  borelize A
  borelize B
  borelize E
  exact U.zip f hf.measurable V

/-- Internal (#100; H13 concrete). Deterministic measured fields are causal. -/
@[expose] def Field.deterministic (f : X → ℝ → Torus2 → E)
    (hf : Measurable[_, borel E] (fun p : X × ℝ × Torus2 => f p.1 p.2.1 p.2.2)) :
    Field X Y E where
  value p := f p.1
  measured := hf.comp (measurable_fst.fst.prodMk measurable_snd)
  causal _ _ _ _ _ := fun _ _ => rfl

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [SecondCountableTopology V]

/-- Internal (#100; H13 concrete). Constant fields are measured and causal. -/
@[expose] noncomputable def Field.const (v : V) : Field X Y V :=
  Field.deterministic (fun _ _ _ => v) measurable_const

/-- Internal (#100; H13 concrete). Finite sums of measured fields are measured. -/
noncomputable def Field.sum {ι : Type*} (s : Finset ι) (F : ι → Field X Y V) : Field X Y V := by
  borelize V
  exact ⟨fun p t x => ∑ j ∈ s, (F j).value p t x,
    Finset.measurable_sum _ (fun j _ => (F j).measured),
    fun b x x' r h t ht => funext fun z => Finset.sum_congr rfl fun j _ =>
      congrFun ((F j).causal b x x' r h ht) z⟩

/-- Internal (#100; H13 concrete). Countable sums of measured fields are measured. -/
@[expose] noncomputable def Field.tsum {ι : Type*} [Countable ι] [CompleteSpace V]
    (F : ι → Field X Y V) : Field X Y V := by
  borelize V
  exact ⟨fun p t x => ∑' j, (F j).value p t x,
    Measurable.tsum (fun j => (F j).measured),
    fun b x x' r h t ht => funext fun z => tsum_congr fun j =>
      congrFun ((F j).causal b x x' r h ht) z⟩

/-- Internal (#100; H13 concrete). Pointwise addition of measured fields. -/
@[expose] noncomputable def Field.add (F G : Field X Y V) : Field X Y V := by
  borelize V
  exact F.zip (· + ·) (continuous_fst.add continuous_snd).measurable G

/-- Internal (#100; H13 concrete). Pointwise subtraction of measured fields. -/
@[expose] noncomputable def Field.sub (F G : Field X Y V) : Field X Y V := by
  borelize V
  exact F.zip (· - ·) (continuous_fst.sub continuous_snd).measurable G

/-- Internal (#100; H13 concrete). Scalar multiplication of measured fields. -/
noncomputable def Field.smul (c : ℝ) (F : Field X Y V) : Field X Y V := by
  borelize V
  exact F.map (c • ·) (continuous_const_smul c).measurable

/-- Internal (#100; H13 concrete). The source slab of a dyadic integral lies in its prefix. -/
noncomputable def Field.duhamel [CompleteSpace V]
    (K : X → Kernel V) (hK : Measurable[_, borel (V →L[ℝ] V)]
      (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
        K p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (χ : ℝ → ℝ) (hχ : Measurable[borel ℝ, borel ℝ] χ) (N : ℝ) (F : Field X Y V) :
    Field X Y V := by
  borelize V
  borelize (V →L[ℝ] V)
  let P := Input × ℝ × Torus2
  let Src := ℝ × Torus2
  let integrand (q : P × Src) :=
    dyadicKernel (K q.1.1.1) χ N q.1.2.1 q.1.2.2 q.2.1 q.2.2
      (F.value q.1.1 q.2.1 q.2.2)
  have hVal : Measurable[_, borel V] integrand := by
    have hmK : Measurable[_, borel (V →L[ℝ] V)] (fun q : P × Src =>
        K q.1.1.1 q.2.1 q.2.2 q.1.2.1 q.1.2.2) :=
      hK.comp (measurable_fst.fst.fst.prodMk
        (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst.snd)))
    have hmF : Measurable[_, borel V] (fun q : P × Src => F.value q.1.1 q.2.1 q.2.2) :=
      F.measured.comp (measurable_fst.fst.prodMk measurable_snd)
    have ht : Measurable[_, borel ℝ] (fun q : P × Src => N ^ 2 * (q.1.2.1 - q.2.1)) :=
      measurable_const.mul (measurable_fst.snd.fst.sub measurable_snd.fst)
    have hApply : Continuous (fun p : (V →L[ℝ] V) × V => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    change Measurable[_, borel V] (fun q : P × Src =>
      (χ (N ^ 2 * (q.1.2.1 - q.2.1)) • K q.1.1.1 q.2.1 q.2.2 q.1.2.1 q.1.2.2)
        (F.value q.1.1 q.2.1 q.2.2))
    simp only [smul_apply]
    exact (hχ.comp ht).smul (hApply.measurable.comp (hmK.prodMk hmF))
  let S : Set (P × Src) := {q | q.2.1 ∈ Ioo (0 : ℝ) q.1.2.1}
  have hS : MeasurableSet[_] S :=
    (measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurableSet_lt measurable_snd.fst measurable_fst.snd.fst)
  refine ⟨fun p => dyadicDuhamel (K p.1) χ N (F.value p), ?_, ?_⟩
  · convert ((hVal.indicator hS).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure Src))).measurable using 1
    funext p
    rw [dyadicDuhamel, ← integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    change (Ioo 0 p.2.1 ×ˢ (univ : Set Torus2)).indicator (fun z => integrand (p, z)) z =
      S.indicator integrand (p, z)
    by_cases hz : z.1 ∈ Ioo 0 p.2.1
    · have hmem : z ∈ Ioo 0 p.2.1 ×ˢ (univ : Set Torus2) := ⟨hz, mem_univ _⟩
      rw [indicator_of_mem hmem, indicator_of_mem (show (p, z) ∈ S from hz)]
    · have hmem : z ∉ Ioo 0 p.2.1 ×ˢ (univ : Set Torus2) := fun hm => hz hm.1
      rw [indicator_of_notMem hmem, indicator_of_notMem (show (p, z) ∉ S from hz)]
  · intro b x x' r h t ht
    exact funext (dyadicDuhamel_congr_Ioo _ _ _ fun s hs =>
      F.causal b x x' r h ⟨hs.1, hs.2.le.trans ht.2⟩)

/-- Internal (#100; H13 concrete). Agreement on the slab identifies the measured integral. -/
theorem Field.duhamel_eq [CompleteSpace V]
    (K : X → Kernel V) (hK : Measurable[_, borel (V →L[ℝ] V)]
      (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
        K p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (χ : ℝ → ℝ) (hχ : Measurable[borel ℝ, borel ℝ] χ) (N : ℝ)
    (F : Field X Y V) {p : Input} {T : ℝ} {f : ℝ → Torus2 → V}
    (hf : EqOn (F.value p) f (Ioc 0 T)) :
    EqOn ((F.duhamel K hK χ hχ N).value p) (dyadicDuhamel (K p.1) χ N f) (Ioc 0 T) := by
  intro t ht
  exact funext (dyadicDuhamel_congr_Ioo _ _ _ fun s hs =>
    hf ⟨hs.1, hs.2.le.trans ht.2⟩)

/-- Internal (#100; H13 concrete). A finite tuple of measured fields is measured. -/
noncomputable def Field.pi {ι : Type*} [Fintype ι] (F : ι → Field X Y V) :
    Field X Y (ι → V) := by
  borelize V
  have hm : Measurable[_, (inferInstance : MeasurableSpace (ι → V))]
      (fun q : Input × ℝ × Torus2 => fun i => (F i).value q.1 q.2.1 q.2.2) :=
    Measurable.of_eval fun i => (F i).measured
  refine ⟨fun p t x i => (F i).value p t x, ?_, ?_⟩
  · rwa [← BorelSpace.measurable_eq (α := ι → V)]
  · intro b x x' r h t ht
    exact funext fun z => funext fun i => congrFun ((F i).causal b x x' r h ht) z

end Normed

section Derivatives

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [SecondCountableTopology V]

/-- Internal (#100; H13 concrete). The sequence limit with zero fallback is causal. -/
noncomputable def Field.limit (F : ℕ → Field X Y V) : Field X Y V := by
  borelize V
  let P := Input × ℝ × Torus2
  let f (n : ℕ) (p : P × Path Unit) := (F n).value p.1.1 p.1.2.1 p.1.2.2
  refine ⟨fun p t x => restartLimitKernel f ((p, t, x), 0), ?_, ?_⟩
  · exact (measurable_restartLimitKernel fun n => (F n).measured.comp measurable_fst).comp
      (measurable_id.prodMk measurable_const)
  · intro b x x' r h t ht
    funext v
    have he : (fun n => f n (((b, x), t, v), 0)) = fun n => f n (((b, x'), t, v), 0) :=
      funext fun n => congrFun ((F n).causal b x x' r h ht) v
    change restartLimitKernel f (((b, x), t, v), 0) =
      restartLimitKernel f (((b, x'), t, v), 0)
    have hc : (((b, x), t, v), 0) ∈ restartConvergenceSet f ↔
        (((b, x'), t, v), 0) ∈ restartConvergenceSet f := by
      change (∃ a, Tendsto (fun n => f n (((b, x), t, v), 0)) atTop (𝓝 a)) ↔
        (∃ a, Tendsto (fun n => f n (((b, x'), t, v), 0)) atTop (𝓝 a))
      rw [he]
    unfold restartLimitKernel
    by_cases hmem : (((b, x), t, v), 0) ∈ restartConvergenceSet f
    · rw [indicator_of_mem hmem, indicator_of_mem (hc.mp hmem)]
      exact congrArg (limUnder atTop) he
    · rw [indicator_of_notMem hmem, indicator_of_notMem (mt hc.mpr hmem)]

omit [NormedSpace ℝ V] in
/-- Internal (#100; H13 concrete). A genuine convergent sequence determines the fallback limit. -/
theorem Field.limit_eq (F : ℕ → Field X Y V) {p : Input} {t : ℝ} {x : Torus2} {a : V}
    (h : Tendsto (fun n => (F n).value p t x) atTop (𝓝 a)) :
    (Field.limit F).value p t x = a := by
  borelize V
  exact restartLimitKernel_eq_of_tendsto h

/-- Internal (#100; H13 concrete). Positive difference steps below the unit scale. -/
private noncomputable def diffStep (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

/-- Internal (#100; H13 concrete). The difference steps vanish along the sequence. -/
private theorem diffStep_tendsto : Tendsto diffStep atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr tendsto_one_div_add_atTop_nhds_zero_nat
  convert h using 1
  funext n
  simp only [diffStep, Nat.cast_add, Nat.cast_one]
  ring

/-- Internal (#100; H13 concrete). Each time sample for a derivative lies strictly earlier. -/
private theorem diffTime_mem {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t - diffStep n * t ∈ Ioo 0 t := by
  have hs : 0 < diffStep n := by unfold diffStep; positivity
  have hs₁ : diffStep n < 1 := by
    unfold diffStep
    exact (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact ⟨sub_pos.mpr (by simpa using mul_lt_mul_of_pos_right hs₁ ht),
    sub_lt_self _ (mul_pos hs ht)⟩

/-- Internal (#100; H13 concrete). The ordinary spatial derivative uses measured differences. -/
noncomputable def Field.partial (U : Field X Y V) (i : Fin 2) : Field X Y V := by
  borelize V
  refine Field.limit fun n => ?_
  let e : Torus2 := Pi.single i (diffStep n : AddCircle (2 * Real.pi))
  refine ⟨fun p t x => (diffStep n)⁻¹ • (U.value p t (x + e) - U.value p t x), ?_, ?_⟩
  · exact ((U.measured.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
      (measurable_snd.snd.add measurable_const)))).sub U.measured).const_smul _
  · intro b x x' r h t ht
    exact funext fun z => by simp only [U.causal b x x' r h ht]

/-- Internal (#100; H13 concrete). The spatial difference limit equals the genuine derivative. -/
theorem Field.partial_eq (U : Field X Y V) {p : Input} {t : ℝ} {f : Torus2 → V}
    (hU : U.value p t = f) (i : Fin 2) (x : Torus2)
    (hf : DifferentiableAt ℝ
      (fun s : ℝ => f (x + Pi.single i (s : AddCircle (2 * Real.pi)))) 0) :
    (U.partial i).value p t x = torusPartial i f x := by
  apply Field.limit_eq
  have hstep : Tendsto diffStep atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨diffStep_tendsto, Eventually.of_forall fun n =>
      mem_compl_singleton_iff.mpr (show 0 < diffStep n by unfold diffStep; positivity).ne'⟩
  simpa only [torusPartial, zero_add, Function.comp_def, AddCircle.coe_zero, Pi.single_zero,
    add_zero, hU] using hf.hasDerivAt.tendsto_slope_zero.comp hstep

/-- Internal (#100; H13 concrete). Backward differences respect the prefix and the terminal face. -/
noncomputable def Field.timeDerivative (U : Field X Y V) : Field X Y V := by
  borelize V
  refine Field.limit fun n => ?_
  let s (t : ℝ) := t - diffStep n * t
  refine ⟨fun p t x => slope (fun a => U.value p a x) t (s t), ?_, ?_⟩
  · simp only [slope_def_module]
    have hLag : Measurable[borel ℝ, borel ℝ] s := measurable_id.sub
      (measurable_const.mul measurable_id)
    have hEval : Measurable[_, borel V] (fun q : Input × ℝ × Torus2 =>
        U.value q.1 (s q.2.1) q.2.2) :=
      U.measured.comp (measurable_fst.prodMk
        ((hLag.comp measurable_snd.fst).prodMk measurable_snd.snd))
    exact (((hLag.comp measurable_snd.fst).sub measurable_snd.fst).inv).smul
      (hEval.sub U.measured)
  · intro b x x' r h t ht
    have hs : s t ∈ Ioc 0 (r : ℝ) :=
      ⟨(diffTime_mem ht.1 n).1, (diffTime_mem ht.1 n).2.le.trans ht.2⟩
    exact funext fun z => by
      simp only [slope_def_module, U.causal b x x' r h hs, U.causal b x x' r h ht]

/-- Internal (#100; H13 concrete). Backward differences give the derivative within the slab. -/
theorem Field.timeDerivative_eq (U : Field X Y V) {p : Input} {T : ℝ}
    {f : ℝ → Torus2 → V} (hU : EqOn (U.value p) f (Ioc 0 T)) {t : ℝ}
    (ht : t ∈ Ioc 0 T) (x : Torus2)
    (hf : DifferentiableWithinAt ℝ (fun s => f s x) (Ioc 0 T) t) :
    U.timeDerivative.value p t x = derivWithin (fun s => f s x) (Ioc 0 T) t := by
  apply Field.limit_eq
  let s (n : ℕ) := t - diffStep n * t
  have hs (n : ℕ) : s n ∈ Ioc 0 T := ⟨(diffTime_mem ht.1 n).1,
    (diffTime_mem ht.1 n).2.le.trans ht.2⟩
  have hlim : Tendsto s atTop (𝓝[Ioc 0 T \ {t}] t) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [mul_zero, zero_mul, sub_zero] using
        tendsto_const_nhds.sub (diffStep_tendsto.mul_const t),
        Eventually.of_forall fun n => ⟨hs n, (diffTime_mem ht.1 n).2.ne⟩⟩
  refine ((hasDerivWithinAt_iff_tendsto_slope.mp hf.hasDerivWithinAt).comp hlim).congr ?_
  intro n
  change slope (fun a => f a x) t (s n) = slope (fun a => U.value p a x) t (s n)
  simp only [slope_def_module, hU (hs n), hU ht]

end Derivatives

section Words

variable {𝔤 V : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V] [SecondCountableTopology V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#100; H13 concrete). The observed covariant derivative adds the connection action. -/
noncomputable def Field.covariant (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V)
    (B : Field X Y Conn) (i : Fin 2) (U : Field X Y V) : Field X Y V := by
  borelize Conn
  borelize V
  exact (U.partial i).add (B.zip (fun b v => act (b i) v)
    ((act.toContinuousBilinearMap.continuous.comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.comp continuous_fst)).clm_apply
        continuous_snd).measurable U)

/-- Internal (#100; H13 concrete). Match the observed covariant derivative when the spatial
curve is differentiable and the underlying measurements agree. -/
theorem Field.covariant_eq (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V)
    (B : Field X Y Conn) (U : Field X Y V) {p : Input} {t : ℝ}
    {b : Torus2 → Conn} {u : Torus2 → V} (hB : B.value p t = b) (hu : U.value p t = u)
    (i : Fin 2) (x : Torus2)
    (hd : DifferentiableAt ℝ
      (fun s : ℝ => u (x + Pi.single i (s : AddCircle (2 * Real.pi)))) 0) :
    (Field.covariant act B i U).value p t x = covD act b i u x := by
  change (U.partial i).value p t x + act (B.value p t x i) (U.value p t x) = _
  rw [U.partial_eq hu i x hd, hB, hu]
  rfl

/-- Internal (#100; H13 concrete). Recursive observations of the ordered space-time words. -/
noncomputable def Field.word (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V)
    (B : Field X Y Conn) (U : Field X Y V) :
    List (Option (Fin 2)) → Field X Y V
  | [] => U
  | none :: w => (Field.word act B U w).timeDerivative
  | some i :: w => Field.covariant act B i (Field.word act B U w)

/-- Internal (#100; H13 concrete). On the parabolic order-ten class the recursive observations
give all the frozen derivative words. -/
theorem Field.word_eq (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V)
    (B : Field X Y Conn) (U : Field X Y V) {p : Input} {T : ℝ}
    {b : ℝ → Torus2 → Conn} {u : ℝ → Torus2 → V}
    (hB : EqOn (B.value p) b (Ioc 0 T)) (hu : EqOn (U.value p) u (Ioc 0 T))
    (hReg : IsParabolicC10On act b T u) (w : List (Option (Fin 2)))
    (hw : parabolicOrder w ≤ 10) :
    EqOn ((Field.word act B U w).value p) (spaceTimeDerivativeWord act b T u w) (Ioc 0 T) := by
  induction w with
  | nil => exact hu
  | cons i w ih =>
    intro t ht
    funext x
    cases i with
    | none =>
      have h₈ : parabolicOrder w ≤ 8 := by
        change 2 + parabolicOrder w ≤ 10 at hw
        omega
      exact Field.timeDerivative_eq _ (ih (h₈.trans (by decide))) ht x
        ((hReg w (h₈.trans (by decide))).2.1 h₈ t ht x)
    | some i =>
      have h₉ : parabolicOrder w ≤ 9 := by
        change 1 + parabolicOrder w ≤ 10 at hw
        omega
      exact Field.covariant_eq act B _ (hB ht) (ih (h₉.trans (by decide)) ht) i x
        ((hReg w (h₉.trans (by decide))).2.2 h₉ t ht x i)

end Words

section Bands

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Cover" => (ℝ × (Fin 2 → ℝ))

/-- Internal (#100; H13 concrete). Read a component band on the joint tested path. -/
private noncomputable def readBand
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

/-- Internal (#100; H13 concrete). A heat envelope gives a uniform positive-lag bound. -/
private theorem gapBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

/-- Internal (#100; H13 concrete). Each regulated band is smooth on the positive slab. -/
private theorem ae_smoothBand
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W)
    {T : ℝ} (hT : 0 < T) {L : ℝ → (Torus2 → E) → Torus2 → E} {K : Kernel E}
    (hK : IsFundamentalSolOn L T K)
    (hComp : ∀ {s r t : ℝ}, 0 < s → s < r → r < t → t ≤ T → ∀ y x,
      K s y t x = ∫ z, (K r z t x).comp (K s y r z))
    (hBound : ∀ b ∈ Ioc (0 : ℝ) T, ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b T → δ ≤ t - s → ∀ x y : Torus2, ‖K s y t x‖ ≤ M)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass) :
    ∀ᵐ sample ∂P, ∀ m j : ℕ, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Cover => cutoffLinearBlock K χ ρ (W sample) m j z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := by
  rw [ae_all_iff]
  intro m
  rw [ae_all_iff]
  intro j
  let a (u : ℝ) := rhoEps ρ ((2 : ℝ) ^ m)⁻¹ u * dyadicCutoffN χ ((2 : ℝ) ^ j) u
  have ha : ContDiff ℝ (⊤ : ℕ∞) a :=
    (hρ.1.comp (contDiff_const.mul contDiff_id)).mul
      (hχ.1.comp (contDiff_const.mul contDiff_id))
  have hδ : 0 < (((2 : ℝ) ^ m)⁻¹) ^ 2 := by positivity
  have ha₀ : ∀ u ∈ Icc 0 ((((2 : ℝ) ^ m)⁻¹) ^ 2), a u = 0 := by
    intro u hu
    dsimp only [a]
    rw [rhoEps_eq_zero_of_mem_Icc_lag hρ (by positivity) hu, zero_mul]
  filter_upwards [Proofs.ae_exists_smooth_limit_weightedNoisePathIntegral
    hW hT hK hComp hBound a ha hδ ha₀] with sample h
  obtain ⟨U, hU, hLim⟩ := h
  refine hU.congr fun z hz => ?_
  have he := (continuousMultilinearCurryFin0 ℝ Cover E).continuous.continuousAt.tendsto.comp
    ((hLim z.1 hz.1 0).tendsto_at (x := z) ⟨⟨le_rfl, hz.1.2⟩, hz.2⟩)
  simp only [Function.comp_def, iteratedFDerivWithin_zero_eq_comp,
    LinearIsometryEquiv.apply_symm_apply] at he
  rw [cutoffLinearBlock, pathwiseResponse, ite_eq_left hz.1.1]
  simpa only [a, dyadicKernel, smul_smul] using he.limUnder_eq

/-- Internal (#100; H13 concrete). The prepared connection and Higgs bands have joint
causal observations and agree on the whole positive slab with smooth cutoff fields. -/
theorem exists_measurable_causal_cutoffBands_internal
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
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}, IsCylindricalWiener 𝓕 P W →
        ∀ b, ∀ᵐ sample ∂P, ∀ m j,
          let a := cutoffLinearConn (d b).q χ ρ (W sample) m j
          let h := cutoffLinearHiggs (d b).p χ ρ (W sample) m j
          EqOn ((A m j).value (b, testedWienerPath W sample)) a (Ioc 0 (cap b : ℝ)) ∧
          EqOn ((H m j).value (b, testedWienerPath W sample)) h (Ioc 0 (cap b : ℝ)) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (fun v : Cover => a v.1 (torusProj v.2))
            (Ioc 0 (cap b : ℝ) ×ˢ univ) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (fun v : Cover => h v.1 (torusProj v.2))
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
    exact gapBound (hT₁ b) G.coe_nonneg (fun hs hst ht y x => hG _ _ hs hst ht y x)
  have hBP (b : X) := gapBound (K := (d b).p) (G := 1) (hT₁ b) zero_le_one
    (fun {s t} hs hst ht y x => by
      simpa only [one_mul] using
        Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew (higgsAct S) S.inner_rhoStar_left
          (hData b).2.2 hs hst ht (fun r hr => contDiff_torusLift_slice (f := (d b).B)
            ((hFlow b).1.of_le (by simp)) ⟨hs.trans hr.1, hr.2.le.trans ht⟩) y x)
  obtain ⟨A, hAm, hAc, hAe⟩ := exists_measurable_certificateBand_internal cap (fun b => (d b).q)
    hcap (fun b => (hShort b).1) hqm hQ hCQ hBQ hχ hρ
  obtain ⟨H, hHm, hHc, hHe⟩ := exists_measurable_certificateBand_internal cap (fun b => (d b).p)
    hcap (fun b => (hShort b).1) hpm hP hCP hBP hχ hρ
  refine ⟨fun m j => readBand connectionNoiseEmbedding (A m j) (hAm m j) (hAc m j),
    fun m j => readBand higgsNoiseEmbedding (H m j) (hHm m j) (hHc m j), ?_⟩
  intro Ω mΩ P hP₀ 𝓕 W hW b
  filter_upwards [hAe hW.noiseConn b, hHe hW.noiseHiggs b,
    ae_smoothBand hW.noiseConn (NNReal.coe_pos.mpr (hShort b).1) (hQ b) (hCQ b) (hBQ b) hχ hρ,
    ae_smoothBand hW.noiseHiggs (NNReal.coe_pos.mpr (hShort b).1) (hP b) (hCP b) (hBP b) hχ hρ]
    with sample ha hh has hhs
  have haRead : restartResponseRead (connectionNoiseEmbedding (V := V))
      (testedWienerPath W sample) = testedWienerPath (fun s t => noiseConn (W s t)) sample := by
    funext i
    change inner ℝ (W sample i.1 i.2.1) (WithLp.toLp 2 (i.2.2, (0 : V))) =
      inner ℝ (W sample i.1 i.2.1).fst i.2.2
    simp only [WithLp.prod_inner_apply, inner_zero_right, add_zero, WithLp.fst]
  have hhRead : restartResponseRead (higgsNoiseEmbedding (𝔤 := 𝔤))
      (testedWienerPath W sample) = testedWienerPath (fun s t => noiseHiggs (W s t)) sample := by
    funext i
    change inner ℝ (W sample i.1 i.2.1) (WithLp.toLp 2 ((0 : Conn), i.2.2)) =
      inner ℝ (W sample i.1 i.2.1).snd i.2.2
    simp only [WithLp.prod_inner_apply, inner_zero_right, zero_add, WithLp.snd]
  intro m j
  refine ⟨?_, ?_, has m j, hhs m j⟩
  · intro t ht
    funext y
    simpa only [readBand, haRead, Real.coe_toNNReal t ht.1.le, cutoffLinearConn] using
      ha m j (Real.toNNReal t) (Real.toNNReal_pos.mpr ht.1)
        (Real.toNNReal_le_iff_le_coe.mpr ht.2) y
  · intro t ht
    funext y
    simpa only [readBand, hhRead, Real.coe_toNNReal t ht.1.le, cutoffLinearHiggs] using
      hh m j (Real.toNNReal t) (Real.toNNReal_pos.mpr ht.1)
        (Real.toNNReal_le_iff_le_coe.mpr ht.2) y

end Bands

section Quadratic

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "XP" => (X × Path Noise)

/-- Internal (#100; H13 concrete). The coordinate-line derivative follows from a smooth lift. -/
theorem differentiableAt_torusLine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Torus2 → E} (hf : ContDiff ℝ 1 (f ∘ torusProj)) (i : Fin 2) (y : Torus2) :
    DifferentiableAt ℝ (fun a : ℝ => f (y + Pi.single i (a : AddCircle (2 * Real.pi)))) 0 := by
  obtain ⟨z, rfl⟩ := torusProj_surjective y
  have hl (a : ℝ) : torusProj (z + a • Pi.single i 1) =
      torusProj z + Pi.single i (a : AddCircle (2 * Real.pi)) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [torusProj]
    · simp [torusProj, hj]
  have h := hf.differentiable (by norm_num) (z + (0 : ℝ) • Pi.single i 1)
  have ha : DifferentiableAt ℝ (fun a : ℝ => z + a • Pi.single i (1 : ℝ)) 0 :=
    (differentiableAt_const z).add (differentiableAt_id.smul_const _)
  simpa only [Function.comp_def, hl] using h.comp 0 ha

/-- Internal (#100; H13 concrete). Sum the observed linear bands on the admitted scales. -/
noncomputable def cutoffSum (T : ℝ) (m : ℕ)
    (a : ℕ → Field X Noise Conn) (h : ℕ → Field X Noise V) : Field X Noise Noise := by
  borelize Conn
  borelize V
  borelize Noise
  let l : Conn →L[ℝ] Noise := yInl
  let r : V →L[ℝ] Noise := yInr
  exact Field.sum (cappedScales T (m + 1)) fun j =>
    ((a j).map l l.continuous.measurable).add ((h j).map r r.continuous.measurable)

/-- Internal (#100; H13 concrete). Admissible finite band sums agree on the slab. -/
theorem cutoffSum_eq {m : ℕ} {T U : ℝ} {x : XP}
    {χ ρ : ℝ → ℝ} {q : Kernel Conn} {p : Kernel V} {w : ℝ → TestDual Noise}
    (a : ℕ → Field X Noise Conn) (h : ℕ → Field X Noise V)
    (ha : ∀ j, EqOn ((a j).value x) (cutoffLinearConn q χ ρ w m j) (Ioc 0 U))
    (hh : ∀ j, EqOn ((h j).value x) (cutoffLinearHiggs p χ ρ w m j) (Ioc 0 U)) :
    EqOn ((cutoffSum T m a h).value x)
      (cutoffLinearSum T χ ρ q p w m) (Ioc 0 U) := by
  intro t ht
  funext y
  change (∑ j ∈ cappedScales T (m + 1),
      ((yInl : Conn →L[ℝ] Noise) ((a j).value x t y) +
        (yInr : V →L[ℝ] Noise) ((h j).value x t y))) = _
  unfold cutoffLinearSum linSum
  apply Finset.sum_congr rfl
  intro j _
  change yInl ((a j).value x t y) + yInr ((h j).value x t y) = _
  rw [ha j ht, hh j ht]

/-- Internal (#100; H13 concrete). A finite sum of smooth lifted bands has smooth slices. -/
private theorem cutoffSum_slice {m : ℕ} {T U : ℝ}
    {χ ρ : ℝ → ℝ} {q : Kernel Conn} {p : Kernel V} {w : ℝ → TestDual Noise}
    (ha : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (fun v : ℝ × (Fin 2 → ℝ) =>
        cutoffLinearConn q χ ρ w m j v.1 (torusProj v.2)) (Ioc 0 U ×ˢ univ))
    (hh : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (fun v : ℝ × (Fin 2 → ℝ) =>
        cutoffLinearHiggs p χ ρ w m j v.1 (torusProj v.2)) (Ioc 0 U ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioc 0 U) :
    ContDiff ℝ 1 (cutoffLinearSum T χ ρ q p w m t ∘ torusProj) := by
  change ContDiff ℝ 1 (fun ξ : Fin 2 → ℝ => ∑ j ∈ cappedScales T (m + 1),
    ((yInl : Conn →L[ℝ] Noise) (cutoffLinearConn q χ ρ w m j t (torusProj ξ)) +
      (yInr : V →L[ℝ] Noise) (cutoffLinearHiggs p χ ρ w m j t (torusProj ξ))))
  apply ContDiff.sum
  intro j _
  have hc : ContDiff ℝ 1 (cutoffLinearConn q χ ρ w m j t ∘ torusProj) :=
    (contDiff_torusLift_slice (f := cutoffLinearConn q χ ρ w m j) (ha j) ht).of_le (by simp)
  have hv : ContDiff ℝ 1 (cutoffLinearHiggs p χ ρ w m j t ∘ torusProj) :=
    (contDiff_torusLift_slice (f := cutoffLinearHiggs p χ ρ w m j) (hh j) ht).of_le (by simp)
  exact ((yInl : Conn →L[ℝ] Noise).contDiff.comp hc).add
    ((yInr : V →L[ℝ] Noise).contDiff.comp hv)

/-- Internal (#100; H13 concrete). The connection forcing on the observed linear field and jet. -/
private noncomputable def connForcing (S : YMHSetting n 𝔤 V) (u : Noise)
    (v : Fin 2 → Noise) : Conn :=
  WithLp.toLp 2 fun a : Fin 2 => ∑ i : Fin 2,
    ((2 : ℝ) • S.bracket (u.fst i) ((v i).fst a) - S.bracket (u.fst i) ((v a).fst i))

/-- Internal (#100; H13 concrete). The Higgs current forcing on the linear field and jet. -/
private noncomputable def currentForcing (S : YMHSetting n 𝔤 V) (u : Noise)
    (v : Fin 2 → Noise) : Conn :=
  WithLp.toLp 2 fun a : Fin 2 => bil S (u.snd ⊗ₜ[ℝ] (v a).snd)

/-- Internal (#100; H13 concrete). The mixed forcing on the linear field and jet. -/
private noncomputable def mixedForcing (S : YMHSetting n 𝔤 V) (u : Noise)
    (v : Fin 2 → Noise) : V :=
  (2 : ℝ) • ∑ i : Fin 2, S.ρStar (u.fst i) (v i).snd

/-- Internal (#100; H13 concrete). The observed connection forcing is continuous. -/
private theorem continuous_connForcing (S : YMHSetting n 𝔤 V) :
    Continuous (Function.uncurry (connForcing S)) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.continuous.comp
  apply continuous_pi
  intro a
  apply continuous_finsetSum
  intro i _
  have hc (k : Fin 2) : Continuous (fun u : Noise => u.fst k) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).continuous.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ Conn V).continuous.fst)
  have hf : Continuous (Prod.fst : Noise × (Fin 2 → Noise) → Noise) := continuous_fst
  have hb (k l : Fin 2) := (S.bracket.toContinuousBilinearMap.continuous.comp
    ((hc i).comp hf)).clm_apply ((hc l).comp ((continuous_apply k).comp continuous_snd))
  exact ((hb i a).const_smul (2 : ℝ)).sub (hb a i)

/-- Internal (#100; H13 concrete). The observed Higgs current forcing is continuous. -/
private theorem continuous_currentForcing (S : YMHSetting n 𝔤 V) :
    Continuous (Function.uncurry (currentForcing S)) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.continuous.comp
  apply continuous_pi
  intro i
  have hh : Continuous (fun u : Noise => u.snd) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ Conn V).continuous.snd
  exact (bil S).toContinuousLinearMap.continuous.comp
    (TensorProduct.continuous_tmul.comp
      ((hh.comp continuous_fst).prodMk (hh.comp ((continuous_apply i).comp continuous_snd))))

/-- Internal (#100; H13 concrete). The observed mixed forcing is continuous. -/
private theorem continuous_mixedForcing (S : YMHSetting n 𝔤 V) :
    Continuous (Function.uncurry (mixedForcing S)) := by
  apply Continuous.const_smul _ (2 : ℝ)
  apply continuous_finsetSum
  intro i _
  have hc : Continuous (fun u : Noise => u.fst i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ Conn V).continuous.fst)
  have hh : Continuous (fun u : Noise => u.snd) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ Conn V).continuous.snd
  exact (S.ρStar.toContinuousLinearMap.continuous.comp (hc.comp continuous_fst)).clm_apply
    (hh.comp ((continuous_apply i).comp continuous_snd))

/-- Internal (#100; H13 concrete). Each of the three quadratic enhancement blocks is a
jointly measurable causal observation, with agreement on every positive slab up to the cap. -/
theorem exists_measurable_causal_cutoffQuadratics_internal
    (S : YMHSetting n 𝔤 V) (ϰ : ℝ) (hκ : kappaOf ϰ < 1) {χ ρ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (cap : X → ℝ≥0) (hcap : Measurable[mX, NNReal.measurableSpace] cap)
    (hShort : ∀ b, 0 < cap b ∧ (cap b : ℝ) ≤ 1 / 128)
    (z : X → Split 𝔤 V) (d : X → Prepared S) (hPrep : ∀ b, IsPrepared S ϰ (cap b) (z b) (d b))
    (hBm : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => (d p.1).B p.2.1 p.2.2))
    (hqm : Measurable[_, borel (Conn →L[ℝ] Conn)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).q p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (hpm : Measurable[_, borel (V →L[ℝ] V)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).p p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    ∃ Q J : ℝ → ℕ → ℕ → Field X Noise Conn, ∃ M : ℝ → ℕ → ℕ → Field X Noise V,
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}, IsCylindricalWiener 𝓕 P W →
        ∀ b, ∀ᵐ sample ∂P, ∀ T : ℝ, ∀ m j,
          let x := (b, testedWienerPath W sample)
          let B := (d b).B
          let q := (d b).q
          let p := (d b).p
          let w := W sample
          let I := Ioc 0 (cap b : ℝ)
          EqOn ((Q T m j).value x) (cutoffQuadraticConn S B T χ ρ q p w m j) I ∧
          EqOn ((J T m j).value x) (cutoffQuadraticHiggsCurrent S B T χ ρ q p w m j) I ∧
          EqOn ((M T m j).value x) (cutoffQuadraticMixed S B T χ ρ q p w m j) I := by
  obtain ⟨A, H, hBand⟩ :=
    exists_measurable_causal_cutoffBands_internal S ϰ hκ hχ hρ cap hcap hShort z d hPrep hqm hpm
  borelize Conn
  borelize V
  borelize Noise
  let B : Field X Noise Conn := Field.deterministic (fun b => (d b).B) hBm
  let L (T : ℝ) (m : ℕ) : Field X Noise Noise := cutoffSum T m (A m) (H m)
  let D (T : ℝ) (m : ℕ) := Field.pi fun i => Field.covariant (yAct S) B i (L T m)
  let FC (T : ℝ) (m : ℕ) := (L T m).zipContinuous (connForcing S)
    (continuous_connForcing S) (D T m)
  let FJ (T : ℝ) (m : ℕ) := (L T m).zipContinuous (currentForcing S)
    (continuous_currentForcing S) (D T m)
  let FM (T : ℝ) (m : ℕ) := (L T m).zipContinuous (mixedForcing S)
    (continuous_mixedForcing S) (D T m)
  have hχm : Measurable[borel ℝ, borel ℝ] χ := hχ.1.continuous.measurable
  refine ⟨fun T m j => (FC T m).duhamel (fun b => (d b).q) hqm χ hχm ((2 : ℝ) ^ j),
    fun T m j => (FJ T m).duhamel (fun b => (d b).q) hqm χ hχm ((2 : ℝ) ^ j),
    fun T m j => (FM T m).duhamel (fun b => (d b).p) hpm χ hχm ((2 : ℝ) ^ j), ?_⟩
  intro Ω mΩ P hProb 𝓕 W hW b
  filter_upwards [hBand hW b] with sample h
  intro T m j
  let x : XP := (b, testedWienerPath W sample)
  let u := cutoffLinearSum T χ ρ (d b).q (d b).p (W sample) m
  let v (i : Fin 2) (t : ℝ) := covD (yAct S) ((d b).B t) i (u t)
  have hu : EqOn ((L T m).value x) u (Ioc 0 (cap b : ℝ)) :=
    cutoffSum_eq (A m) (H m) (fun k => (h m k).1) (fun k => (h m k).2.1)
  have hv {t : ℝ} (ht : t ∈ Ioc 0 (cap b : ℝ)) (y : Torus2) :
      (D T m).value x t y = fun i => v i t y := by
    funext i
    have hDiff := cutoffSum_slice (T := T) (fun k => (h m k).2.2.1)
      (fun k => (h m k).2.2.2) ht
    exact Field.covariant_eq (yAct S) B (L T m) rfl (hu ht) i y
      (differentiableAt_torusLine hDiff i y)
  refine ⟨Field.duhamel_eq _ hqm χ hχm _ _ (f := fun t y => connForcing S (u t y)
      (fun i => v i t y)) ?_,
    Field.duhamel_eq _ hqm χ hχm _ _ (f := fun t y => currentForcing S (u t y)
      (fun i => v i t y)) ?_,
    Field.duhamel_eq _ hpm χ hχm _ _ (f := fun t y => mixedForcing S (u t y)
      (fun i => v i t y)) ?_⟩
  · intro t ht
    funext y
    change connForcing S ((L T m).value x t y) ((D T m).value x t y) = _
    rw [hu ht, hv ht y]
  · intro t ht
    funext y
    change currentForcing S ((L T m).value x t y) ((D T m).value x t y) = _
    rw [hu ht, hv ht y]
  · intro t ht
    funext y
    change mixedForcing S ((L T m).value x t y) ((D T m).value x t y) = _
    rw [hu ht, hv ht y]

end Quadratic

section Powers

variable {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Noise₂" => (Noise ⊗[ℝ] Noise)
local notation "Noise₃" => (Noise₂ ⊗[ℝ] Noise)

/-- Internal (#100; H13 concrete). The Wick square is a continuous polynomial of the linear sum. -/
private noncomputable def wickTwo (σ : ℝ) (u : Noise) : Noise₂ :=
  u ⊗ₜ[ℝ] u - σ • noiseCovarianceTensor 𝔤 V

/-- Internal (#100; H13 concrete). The frozen Wick cube including all three contractions. -/
private noncomputable def wickThree (σ : ℝ) (u : Noise) : Noise₃ :=
  let e := stdOrthonormalBasis ℝ Noise
  (u ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] u - σ • ∑ a,
    ((e a ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] u + (e a ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] e a +
      (u ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] e a)

/-- Internal (#100; H13 concrete). Continuity of the square follows from tensor multiplication. -/
private theorem continuous_wickTwo (σ : ℝ) : Continuous (wickTwo (𝔤 := 𝔤) (V := V) σ) :=
  (TensorProduct.continuous_tmul.comp (continuous_id.prodMk continuous_id)).sub continuous_const

/-- Internal (#100; H13 concrete). Continuity of the cube follows from tensor multiplication. -/
private theorem continuous_wickThree (σ : ℝ) : Continuous (wickThree (𝔤 := 𝔤) (V := V) σ) := by
  let e := stdOrthonormalBasis ℝ Noise
  have hTwo : Continuous (fun u : Noise => u ⊗ₜ[ℝ] u) :=
    TensorProduct.continuous_tmul.comp (continuous_id.prodMk continuous_id)
  have hCube : Continuous (fun u : Noise => (u ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] u) :=
    TensorProduct.continuous_tmul.comp (hTwo.prodMk continuous_id)
  let contraction (u : Noise) : Noise₃ :=
    ∑ a, ((e a ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] u + (e a ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] e a +
      (u ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] e a)
  have hSum : Continuous contraction := by
    apply continuous_finsetSum
    intro a _
    have hLeft : Continuous (fun u : Noise => (e a ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] u) :=
      TensorProduct.continuous_tmul.comp (continuous_const.prodMk continuous_id)
    have hMid : Continuous (fun u : Noise => e a ⊗ₜ[ℝ] u) :=
      TensorProduct.continuous_tmul.comp (continuous_const.prodMk continuous_id)
    have hRight : Continuous (fun u : Noise => u ⊗ₜ[ℝ] e a) :=
      TensorProduct.continuous_tmul.comp (continuous_id.prodMk continuous_const)
    exact (hLeft.add (TensorProduct.continuous_tmul.comp (hMid.prodMk continuous_const))).add
      (TensorProduct.continuous_tmul.comp (hRight.prodMk continuous_const))
  let : NormedSpace ℝ Noise₃ :=
    (TensorProduct.instInnerProductSpace (𝕜 := ℝ) (E := Noise₂) (F := Noise)).toNormedSpace
  have hScale : Continuous (fun z : Noise₃ => σ • z) := continuous_const_smul σ
  exact hCube.sub (hScale.comp hSum)

/-- Internal (#100; H13 concrete). On every positive slab, the two measured Wick powers
agree almost surely with the corresponding fields of the frozen enhancement. -/
theorem exists_measurable_causal_cutoffPowers_internal {n : ℕ}
    (S : YMHSetting n 𝔤 V) (ϰ : ℝ) (hκ : kappaOf ϰ < 1) {χ ρ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (cap : X → ℝ≥0) (hcap : Measurable[mX, NNReal.measurableSpace] cap)
    (hShort : ∀ b, 0 < cap b ∧ (cap b : ℝ) ≤ 1 / 128)
    (z : X → Split 𝔤 V) (d : X → Prepared S) (hPrep : ∀ b, IsPrepared S ϰ (cap b) (z b) (d b))
    (hqm : Measurable[_, borel (Conn →L[ℝ] Conn)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).q p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (hpm : Measurable[_, borel (V →L[ℝ] V)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).p p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    ∃ F₂ : ℝ → ℕ → Field X Noise Noise₂, ∃ F₃ : ℝ → ℕ → Field X Noise Noise₃,
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}, IsCylindricalWiener 𝓕 P W →
        ∀ b, ∀ᵐ sample ∂P, ∀ T : ℝ, ∀ m,
          let A := cutoffEnhancedAnsatz S (d b).B T χ ρ (d b).q (d b).p (W sample) m
          let D := makeEnhancedData S (d b).B ϰ T (yKernel (d b).p' (d b).p) χ ρ m A
          let x := (b, testedWienerPath W sample)
          EqOn ((F₂ T m).value x) D.powerTwo (Ioc 0 (cap b : ℝ)) ∧
          EqOn ((F₃ T m).value x) D.powerThree (Ioc 0 (cap b : ℝ)) := by
  obtain ⟨A, H, hBand⟩ :=
    exists_measurable_causal_cutoffBands_internal S ϰ hκ hχ hρ cap hcap hShort z d hPrep hqm hpm
  let L (T : ℝ) (m : ℕ) : Field X Noise Noise := cutoffSum T m (A m) (H m)
  let σ (m : ℕ) := sigmaSq ρ ((2 : ℝ) ^ m)⁻¹
  refine ⟨fun T m => (L T m).mapContinuous (wickTwo (σ m)) (continuous_wickTwo (σ m)),
    fun T m => (L T m).mapContinuous (wickThree (σ m)) (continuous_wickThree (σ m)), ?_⟩
  intro Ω mΩ P hProb 𝓕 W hW b
  filter_upwards [hBand hW b] with sample h
  intro T m
  let x := (b, testedWienerPath W sample)
  let u := cutoffLinearSum T χ ρ (d b).q (d b).p (W sample) m
  have hu : EqOn ((L T m).value x) u (Ioc 0 (cap b : ℝ)) :=
    cutoffSum_eq (A m) (H m) (fun k => (h m k).1) (fun k => (h m k).2.1)
  let A₀ := cutoffEnhancedAnsatz S (d b).B T χ ρ (d b).q (d b).p (W sample) m
  let A₁ : EnhancedAnsatz 𝔤 V := { A₀ with
    linearConn := fun k => if k ≤ m + 1 then A₀.linearConn k else 0
    linearHiggs := fun k => if k ≤ m + 1 then A₀.linearHiggs k else 0 }
  have hsum (t : ℝ) (y : Torus2) :
      (∑ k ∈ cappedScales T (m + 1), A₁.linear k t y) = u t y := by
    unfold u cutoffLinearSum linSum
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ m + 1 := by
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      omega
    simp only [A₁, A₀, EnhancedAnsatz.linear, cutoffEnhancedAnsatz, ite_eq_left hk']
  constructor
  · intro t ht
    funext y
    change wickTwo (σ m) ((L T m).value x t y) =
      wickTwo (σ m) (∑ k ∈ cappedScales T (m + 1), A₁.linear k t y)
    rw [hu ht, hsum]
  · intro t ht
    funext y
    change wickThree (σ m) ((L T m).value x t y) =
      wickThree (σ m) (∑ k ∈ cappedScales T (m + 1), A₁.linear k t y)
    rw [hu ht, hsum]

end Powers

section DerivativeRows

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "FC" => Field X Noise Conn
local notation "FH" => Field X Noise V
local notation "FG" => Field X Noise 𝔤
local notation "XP" => (X × Path Noise)

/-- Internal (#100; H13 concrete). Measured and causal realizations of the six derivative rows. -/
structure DerivativeFields (X 𝔤 V : Type*) [MeasurableSpace X]
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  connBracket : Field X (NoiseSpace 𝔤 V) (OneFormVal 𝔤)
  higgsCurrentBracket : Field X (NoiseSpace 𝔤 V) (OneFormVal 𝔤)
  mixedCurrent : Field X (NoiseSpace 𝔤 V) (OneFormVal 𝔤)
  connHiggs : Field X (NoiseSpace 𝔤 V) V
  higgsCurrentHiggs : Field X (NoiseSpace 𝔤 V) V
  divConnMixed : Field X (NoiseSpace 𝔤 V) V

/-- Internal (#100; H13 concrete). Read a connection component in an observed field. -/
private noncomputable def component (F : FC) (i : Fin 2) : FG :=
  let L : Conn →L[ℝ] 𝔤 := PiLp.proj 2 (fun _ : Fin 2 => 𝔤) i
  F.mapContinuous L L.continuous

/-- Internal (#100; H13 concrete). Form the one-form from its observed components. -/
private noncomputable def oneForm (F : Fin 2 → FG) : FC :=
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm
  (Field.pi F).mapContinuous L L.continuous

/-- Internal (#100; H13 concrete). The bracket of two measured fields. -/
private noncomputable def bracket (S : YMHSetting n 𝔤 V) (F G : FG) : FG :=
  F.zipContinuous (fun a b => S.bracket a b)
    ((S.bracket.toContinuousBilinearMap.continuous.comp continuous_fst).clm_apply continuous_snd) G

/-- Internal (#100; H13 concrete). The representation applied to measured fields. -/
private noncomputable def action (S : YMHSetting n 𝔤 V) (F : FG) (G : FH) : FH :=
  F.zipContinuous (fun a v => S.ρStar a v)
    (S.ρStar.toContinuousLinearMap.continuous.comp continuous_fst |>.clm_apply continuous_snd) G

/-- Internal (#100; H13 concrete). The Higgs pairing applied to measured fields. -/
private noncomputable def pairing (S : YMHSetting n 𝔤 V) (F G : FH) : FG :=
  F.zipContinuous (fun u v => bil S (u ⊗ₜ[ℝ] v))
    ((bil S).toContinuousLinearMap.continuous.comp TensorProduct.continuous_tmul) G

/-- Internal (#100; H13 concrete). The resonant pairs selected by the frozen enhancement. -/
abbrev resonant (ϰ T : ℝ) :=
  {v : ℕ × ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ v.1 ∧ lowDyadicScale T ≤ (2 : ℝ) ^ v.2 ∧
    ¬ (2 : ℝ) ^ v.1 ≤ ((2 : ℝ) ^ v.2) ^ (1 - thetaOf ϰ) ∧
    ¬ (2 : ℝ) ^ v.2 ≤ ((2 : ℝ) ^ v.1) ^ (1 - thetaOf ϰ)}

/-- Internal (#100; H13 concrete). Realize the cutoff derivative rows by their resonant sums. -/
private noncomputable def derivativeRows (S : YMHSetting n 𝔤 V) (ϰ T : ℝ) (ρ : ℝ → ℝ)
    (m : ℕ) (A : ℕ → FC) (H : ℕ → FH) (Q J : ℕ → FC) (M : ℕ → FH)
    (DA : Fin 2 → ℕ → FC) (DH : Fin 2 → ℕ → FH) : DerivativeFields X 𝔤 V := by
  let c := sigmaSq ρ ((2 : ℝ) ^ m)⁻¹ + cRho ρ ((2 : ℝ) ^ m)⁻¹
  let R := resonant ϰ T
  let I := cappedScales T (m + 1)
  let a (i : Fin 2) := Field.sum I (fun k => component (A k) i)
  let h := Field.sum I H
  let lb (C : ℕ → FC) (i : Fin 2) :=
    (Field.sum Finset.univ fun j => Field.tsum fun v : R =>
      (bracket S (component (C v.1.1) j)
        ((component (DA j v.1.2) i).sub (component (DA i v.1.2) j))).add
        (bracket S (component (C v.1.1) i) (component (DA j v.1.2) j))).smul (2 : ℝ)
  let la (C : ℕ → FC) := Field.sum Finset.univ fun i =>
    Field.tsum fun v : R => action S (component (C v.1.1) i) (DH i v.1.2)
  let fGG := (casimirGG S (stdOrthonormalBasis ℝ 𝔤)).toContinuousLinearMap
  let fGV := (casimirGV S (stdOrthonormalBasis ℝ V)).toContinuousLinearMap
  let fVG := (casimirVG S (stdOrthonormalBasis ℝ 𝔤)).toContinuousLinearMap
  exact
    { connBracket := (oneForm (lb Q)).add ((oneForm fun i =>
        (a i).mapContinuous fGG fGG.continuous).smul c)
      higgsCurrentBracket := oneForm (lb J)
      mixedCurrent := oneForm fun i =>
        (Field.tsum fun v : R => pairing S (M v.1.1) (DH i v.1.2)).add
          (((a i).mapContinuous fGV fGV.continuous).smul (c / 2))
      connHiggs := la Q
      higgsCurrentHiggs := (la J).add ((h.mapContinuous fVG fVG.continuous).smul (c / 2))
      divConnMixed := Field.sum Finset.univ fun i =>
        Field.tsum fun v : R => action S (component (DA i v.1.1) i) (M v.1.2) }

/-- Internal (#100; H13 concrete). Read the six observed rows at a state and a tested path. -/
@[expose] def DerivativeFields.atInput (F : DerivativeFields X 𝔤 V) (x : XP) :
    EnhancedDerivative 𝔤 V :=
  ⟨F.connBracket.value x, F.higgsCurrentBracket.value x, F.mixedCurrent.value x,
    F.connHiggs.value x, F.higgsCurrentHiggs.value x, F.divConnMixed.value x⟩

/-- Internal (#100; H13 concrete). Two derivative tuples agree on the same positive time slab. -/
@[expose] def EnhancedDerivative.agreesOn (D E : EnhancedDerivative 𝔤 V) (U : Set ℝ) : Prop :=
  EqOn D.connBracket E.connBracket U ∧ EqOn D.higgsCurrentBracket E.higgsCurrentBracket U ∧
    EqOn D.mixedCurrent E.mixedCurrent U ∧ EqOn D.connHiggs E.connHiggs U ∧
    EqOn D.higgsCurrentHiggs E.higgsCurrentHiggs U ∧ EqOn D.divConnMixed E.divConnMixed U

omit [FiniteDimensional ℝ V] in
/-- Internal (#100; H13 concrete). Finite differences recover the two capped families of
linear covariant derivatives needed in the six resonant rows. -/
private theorem cappedCovariant_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : FC) (F : Field X Noise E) {x : XP} {T : ℝ}
    {b : ℝ → Torus2 → Conn} {f : ℝ → Torus2 → E} (hB : EqOn (B.value x) b (Ioc 0 T))
    (hf : EqOn (F.value x) f (Ioc 0 T))
    (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun v : ℝ × (Fin 2 → ℝ) => f v.1 (torusProj v.2))
      (Ioc 0 T ×ˢ univ)) (i : Fin 2) :
    EqOn ((Field.covariant act B i F).value x) (fun t => covD act (b t) i (f t)) (Ioc 0 T) := by
  intro t ht
  funext y
  exact Field.covariant_eq act B F (hB ht) (hf ht) i y
    (differentiableAt_torusLine ((contDiff_torusLift_slice (f := f) hSmooth ht).of_le (by simp))
      i y)

/-- Internal (#100; H13 concrete). The measured algebraic rows reproduce the frozen
renormalized expressions when their component observations agree on the slab. -/
private theorem derivativeRows_eq (S : YMHSetting n 𝔤 V) (ϰ T : ℝ) (χ ρ : ℝ → ℝ) (m : ℕ)
    (d : Prepared S) (w : ℝ → TestDual Noise) (A : ℕ → FC) (H : ℕ → FH)
    (Q J : ℕ → FC) (M : ℕ → FH) (DA : Fin 2 → ℕ → FC) (DH : Fin 2 → ℕ → FH)
    {x : XP} {U : ℝ}
    (ha : ∀ k, EqOn ((A k).value x)
      ((dataAt S ϰ T χ ρ d w m).ansatz.linearConn k) (Ioc 0 U))
    (hh : ∀ k, EqOn ((H k).value x) ((dataAt S ϰ T χ ρ d w m).ansatz.linearHiggs k)
      (Ioc 0 U))
    (hq : ∀ k, EqOn ((Q k).value x)
      ((dataAt S ϰ T χ ρ d w m).ansatz.quadraticConn k) (Ioc 0 U))
    (hj : ∀ k, EqOn ((J k).value x)
      ((dataAt S ϰ T χ ρ d w m).ansatz.quadraticHiggsCurrent k) (Ioc 0 U))
    (hm : ∀ k, EqOn ((M k).value x)
      ((dataAt S ϰ T χ ρ d w m).ansatz.quadraticMixed k) (Ioc 0 U))
    (hda : ∀ i k, EqOn ((DA i k).value x) (fun t => covD (oneFormAct S.bracket) (d.B t) i
      ((dataAt S ϰ T χ ρ d w m).ansatz.linearConn k t)) (Ioc 0 U))
    (hdh : ∀ i k, EqOn ((DH i k).value x) (fun t => covD (higgsAct S) (d.B t) i
      ((dataAt S ϰ T χ ρ d w m).ansatz.linearHiggs k t)) (Ioc 0 U)) :
    EnhancedDerivative.agreesOn ((derivativeRows S ϰ T ρ m A H Q J M DA DH).atInput x)
      (dataAt S ϰ T χ ρ d w m).derivative (Ioc 0 U) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro t ht
    funext y
    simp only [DerivativeFields.atInput, derivativeRows, oneForm, bracket, component, action,
      pairing, Field.mapContinuous, Field.zipContinuous, Field.map, Field.zip, Field.pi,
      Field.sum, Field.tsum, Field.add, Field.sub, Field.smul, ha _ ht, hh _ ht,
      hq _ ht, hj _ ht, hm _ ht, hda _ _ ht, hdh _ _ ht]
    rfl

/-- Internal (#100; H13 concrete). The six renormalized derivative fields have jointly
measurable and causal observations at each cutoff and horizon. -/
theorem exists_measurable_causal_cutoffDerivative_internal
    (S : YMHSetting n 𝔤 V) (ϰ : ℝ) (hκ : kappaOf ϰ < 1) {χ ρ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (cap : X → ℝ≥0) (hcap : Measurable[mX, NNReal.measurableSpace] cap)
    (hShort : ∀ b, 0 < cap b ∧ (cap b : ℝ) ≤ 1 / 128)
    (z : X → Split 𝔤 V) (d : X → Prepared S) (hPrep : ∀ b, IsPrepared S ϰ (cap b) (z b) (d b))
    (hBm : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => (d p.1).B p.2.1 p.2.2))
    (hqm : Measurable[_, borel (Conn →L[ℝ] Conn)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).q p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (hpm : Measurable[_, borel (V →L[ℝ] V)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).p p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    ∃ F : ℝ → ℕ → DerivativeFields X 𝔤 V,
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}, IsCylindricalWiener 𝓕 P W →
        ∀ b, ∀ᵐ sample ∂P, ∀ T : ℝ, ∀ m,
          EnhancedDerivative.agreesOn ((F T m).atInput (b, testedWienerPath W sample))
            (dataAt S ϰ T χ ρ (d b) (W sample) m).derivative
            (Ioc 0 (cap b : ℝ)) := by
  obtain ⟨A, H, hBand⟩ :=
    exists_measurable_causal_cutoffBands_internal S ϰ hκ hχ hρ cap hcap hShort z d hPrep hqm hpm
  obtain ⟨Q, J, M, hQuad⟩ :=
    exists_measurable_causal_cutoffQuadratics_internal S ϰ hκ hχ hρ cap hcap hShort z d hPrep
      hBm hqm hpm
  let a (m k : ℕ) : FC := if k ≤ m + 1 then A m k else Field.const 0
  let h (m k : ℕ) : FH := if k ≤ m + 1 then H m k else Field.const 0
  let B : FC := Field.deterministic (fun b => (d b).B) hBm
  let da (m : ℕ) (i : Fin 2) (k : ℕ) := Field.covariant (oneFormAct S.bracket) B i (a m k)
  let dh (m : ℕ) (i : Fin 2) (k : ℕ) := Field.covariant (higgsAct S) B i (h m k)
  refine ⟨fun T m => derivativeRows S ϰ T ρ m (a m) (h m) (Q T m) (J T m) (M T m)
    (da m) (dh m), ?_⟩
  intro Ω mΩ P hProb 𝓕 W hW b
  filter_upwards [hBand hW b, hQuad hW b] with sample hb hq
  intro T m
  let x := (b, testedWienerPath W sample)
  let I := Ioc 0 (cap b : ℝ)
  let D := dataAt S ϰ T χ ρ (d b) (W sample) m
  have ha (k : ℕ) : EqOn ((a m k).value x) (D.ansatz.linearConn k) I := by
    by_cases hk : k ≤ m + 1
    · simpa only [a, D, dataAt, makeEnhancedData, cutoffEnhancedAnsatz,
        ite_eq_left hk] using (hb m k).1
    · intro t _ht
      simp only [a, D, dataAt, makeEnhancedData, ite_eq_right hk,
        Field.const, Field.deterministic]
      rfl
  have hh (k : ℕ) : EqOn ((h m k).value x) (D.ansatz.linearHiggs k) I := by
    by_cases hk : k ≤ m + 1
    · simpa only [h, D, dataAt, makeEnhancedData, cutoffEnhancedAnsatz,
        ite_eq_left hk] using (hb m k).2.1
    · intro t _ht
      simp only [h, D, dataAt, makeEnhancedData, ite_eq_right hk,
        Field.const, Field.deterministic]
      rfl
  refine derivativeRows_eq S ϰ T χ ρ m (d b) (W sample) _ _ _ _ _ _ _ ha hh
    (fun k => (hq T m k).1) (fun k => (hq T m k).2.1) (fun k => (hq T m k).2.2) ?_ ?_
  · intro i k
    refine cappedCovariant_eq (oneFormAct S.bracket) B _ (fun _ _ => rfl) (ha k) ?_ i
    by_cases hk : k ≤ m + 1
    · simpa only [D, dataAt, makeEnhancedData, cutoffEnhancedAnsatz,
        ite_eq_left hk] using (hb m k).2.2.1
    · simpa only [D, dataAt, makeEnhancedData, ite_eq_right hk, Pi.zero_apply]
        using contDiffOn_const (c := (0 : Conn))
  · intro i k
    refine cappedCovariant_eq (higgsAct S) B _ (fun _ _ => rfl) (hh k) ?_ i
    by_cases hk : k ≤ m + 1
    · simpa only [D, dataAt, makeEnhancedData, cutoffEnhancedAnsatz,
        ite_eq_left hk] using (hb m k).2.2.2
    · simpa only [D, dataAt, makeEnhancedData, ite_eq_right hk, Pi.zero_apply]
        using contDiffOn_const (c := (0 : V))

end DerivativeRows

end CertificateSize

end YangMillsGlobal

end
