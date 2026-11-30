/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryPacketVocabulary

import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagation
import YangMillsGlobal.Gauge.NegHolderCompleteness
import YangMillsGlobal.Global.MeasurableKernels
import YangMillsGlobal.Global.OrdinaryCertificateMeasurability
import YangMillsGlobal.Global.OrdinaryRestartResponse
import YangMillsGlobal.Global.OrdinaryRoughJump
import YangMillsGlobal.Heat.CurvaturePropagationKernelPairing
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.RoughStartScalarRestart
import YangMillsGlobal.Heat.ScalarClosedSourceKernel
import YangMillsGlobal.InvNorm.GaugeInvNormMeasurability
import YangMillsGlobal.Stochastic.ClosedSourceCurvatureBounds
import YangMillsGlobal.Stochastic.CutoffLinearEquations
import YangMillsGlobal.Stochastic.CylindricalLollipopPairingContinuity
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.RoughBackgroundRestartIdentification
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Measurable forecast transfer on ordinary restart windows -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#100; C7 support). Build the forecast transfer on a common Wiener event. -/
@[expose] def jointForecastWindowRows_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] (ϰ : ℝ) (χ ρ : ℝ → ℝ)
    (T t s : X → ℝ≥0) (d : X → Prepared S) (Bext Bp : X → ℝ → Torus2 → Conn)
    (A : X → Torus2 → Conn) (H : X → Torus2 → V),
    0 < kappaOf ϰ → kappaOf ϰ < 1 / 2 → χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass →
    Measurable T → Measurable t → Measurable s → MeasurablePreparation S d Bext →
    Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => Bp p.1 p.2.1 p.2.2) →
    (∀ y, Measurable[_, borel Conn] (fun x => A x y) ∧
      Measurable[_, borel V] (fun x => H x y)) →
    (∀ x, 0 < T x ∧ (T x : ℝ) ≤ 1 / 128 ∧ 0 < t x ∧ (t x : ℝ) ≤ 1 / 128 ∧
      (s x : ℝ) ≤ (T x : ℝ) / 2 ∧ IsSmoothYMFlowFrom S (A x) (Bp x) ∧
      ContDiff ℝ (⊤ : ℕ∞) (H x ∘ torusProj) ∧
      ∃ z : Split 𝔤 V, IsPrepared S ϰ (T x) z (d x)) →
    ∃ (v : X × TestedWienerPath Noise → TransferRows 𝔤 V)
      (E : Set (X × TestedWienerPath Noise)),
      MeasurableSet E ∧ WienerFull.{uLaw, _, _, _} E ∧
      (∀ K γ₁, 4 < γ₁ → Measurable[_, borel ℝ] (fun p : X × TestedWienerPath Noise =>
        iterationTerms S γ₁ K (t p.1) (Bp p.1) (H p.1) (v p)) ∧
        Measurable[_, borel ℝ] (fun p : X × TestedWienerPath Noise =>
          forecastMajorant S γ₁ K (t p.1) (Bp p.1) (H p.1) (v p))) ∧
      ∀ b (w : ℝ → TestDual Noise), RegularNoisePath w →
        let i := (b, testedWienerPath (fun _ : Unit => w) ())
        i ∈ E → ∀ (U Zc : ℝ → TestDual Conn) (Q Z : ℝ → TestDual V),
        IsLinearLimit ϰ (T b) χ ρ (d b).q (d b).p w U Z →
        IsLinearLimit ϰ ((T b : ℝ) - s b) χ ρ
          (fun r y a x => (d b).q ((s b : ℝ) + r) y ((s b : ℝ) + a) x)
          (fun r y a x => (d b).p ((s b : ℝ) + r) y ((s b : ℝ) + a) x)
          (fun r => w ((s b : ℝ) + r) - w (s b)) Zc Q →
        ∃ Hplus : TestDual V, IsRepresentedBy Hplus (H b) ∧
          IsTransfer S (kappaOf ϰ) (t b) (Bp b) Hplus (Zc ((T b : ℝ) - s b)) (Z (T b)) (v i)

section Limits

variable {X E : Type*} [mX : MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (#100; C7 support). Testing a continuous torus field is measurable. -/
private theorem forecast_test_meas_internal (φ : testFunctions) :
    Measurable[borel C(Torus2, E), borel E]
      (fun g : C(Torus2, E) => torusContinuousTestDual g φ) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  borelize E C(Torus2, E)
  have hEval : Measurable (fun z : C(Torus2, E) × Torus2 => z.1 z.2) :=
    (measurable_uncurry_of_continuous_of_measurable
      (u := fun y (g : C(Torus2, E)) => g y) (fun g => g.continuous)
      (fun y => (continuous_eval_const y).measurable)).comp measurable_swap
  have he (g : C(Torus2, E)) : restartResponseTestDual g = torusContinuousTestDual g :=
    IsRepresentedBy.testDual_eq
      (isRepresentedBy_restartResponseTestDual (integrable_of_continuous_torus g.continuous))
      (isRepresentedBy_torusContinuousTestDual g)
  simpa only [he] using measurable_restartResponseTestDual hEval φ

/-- Internal (#100; C7 support). A measurable test family can be decoded on continuous slices. -/
private theorem forecast_decode_internal (F : ℕ → X → TestDual E)
    (hF : ∀ m φ, Measurable[mX, borel E] (fun b => F m b φ)) :
    ∃ (f : ℕ → X → C(Torus2, E)) (C : Set X),
      (∀ m, Measurable[mX, borel C(Torus2, E)] (f m)) ∧ MeasurableSet[mX] C ∧
      (∀ b ∈ C, ∀ m, IsDistribution (F m b) → torusContinuousTestDual (f m b) = F m b) ∧
      ∀ b, (∀ m, ∃ g : C(Torus2, E), IsRepresentedBy (F m b) g) → b ∈ C := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  borelize E C(Torus2, E)
  let code (g : C(Torus2, E)) (k : Fin 2 → ℤ) :=
    (torusContinuousTestDual g (trigCos k), torusContinuousTestDual g (trigSin k))
  have hcode : Measurable code := measurable_pi_iff.2 fun k =>
    (forecast_test_meas_internal (trigCos k)).prodMk (forecast_test_meas_internal (trigSin k))
  have hDist {f g : TestDual E} (hf : IsDistribution f) (hg : IsDistribution g)
      (h : ∀ k, (f (trigCos k), f (trigSin k)) = (g (trigCos k), g (trigSin k))) : f = g := by
    apply sub_eq_zero.mp
    exact IsDistribution.eq_zero_of_forall_trig_apply_zero (hf.sub hg)
      (fun k => sub_eq_zero.mpr (congrArg Prod.fst (h k)))
      (fun k => sub_eq_zero.mpr (congrArg Prod.snd (h k)))
  have hInj : Function.Injective code := by
    intro f g h
    have he := hDist (isDistribution_torusContinuousTestDual f)
      (isDistribution_torusContinuousTestDual g) (congrFun h)
    exact ContinuousMap.ext (congrFun
      ((isRepresentedBy_torusContinuousTestDual f).eq_of_continuous
        (he.symm ▸ isRepresentedBy_torusContinuousTestDual g) f.continuous g.continuous))
  have hEmb := hcode.measurableEmbedding hInj
  let data (m : ℕ) (b : X) (k : Fin 2 → ℤ) := (F m b (trigCos k), F m b (trigSin k))
  have hData (m : ℕ) : Measurable (data m) :=
    measurable_pi_iff.2 fun k => (hF m (trigCos k)).prodMk (hF m (trigSin k))
  obtain ⟨decode, hdecode, hInv⟩ := hEmb.exists_measurable_extend
    (g := id) measurable_id (fun _ => ⟨0⟩)
  have hEq (m : ℕ) (b : X) (g : C(Torus2, E)) (hg : IsRepresentedBy (F m b) g) :
      data m b = code g := by
    have he := hg.testDual_eq (isRepresentedBy_torusContinuousTestDual g)
    simp only [data, code, he]
  refine ⟨fun m b => decode (data m b), ⋂ m, data m ⁻¹' range code,
    fun m => hdecode.comp (hData m),
    MeasurableSet.iInter fun m => hEmb.measurableSet_range.preimage (hData m), ?_, ?_⟩
  · intro b hb m hd
    obtain ⟨g, hg⟩ := mem_iInter.1 hb m
    have hdecodeEq : decode (data m b) = g := hg ▸ congrFun hInv g
    change torusContinuousTestDual (decode (data m b)) = F m b
    rw [hdecodeEq]
    exact hDist (isDistribution_torusContinuousTestDual g) hd (congrFun hg)
  · intro b hb
    apply mem_iInter.2
    intro m
    obtain ⟨g, hg⟩ := hb m
    exact ⟨g, (hEq m b g hg).symm⟩

/-- Internal (#100; C7 support). A negative-norm limit of a measurable sequence of continuous
fields has measurable continuous approximants with a zero fallback on the Cauchy complement. -/
private theorem forecast_trace_internal {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    (f : ℕ → X → C(Torus2, E)) (hf : ∀ m, Measurable[mX, borel C(Torus2, E)] (f m)) :
    ∃ (g : ℕ → X → C(Torus2, E)) (u : X → TestDual E),
      (∀ m, Measurable[mX, borel C(Torus2, E)] (g m)) ∧
      (∀ b, u b ∈ negHolderSpace (-κ) ∧ Tendsto
        (fun m => negHolderNorm (-κ) (torusContinuousTestDual (g m b) - u b)) atTop (𝓝 0)) ∧
      ∀ b (v : TestDual E), Tendsto
        (fun m => negHolderNorm (-κ) (torusContinuousTestDual (f m b) - v)) atTop (𝓝 0) →
        u b = v := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  borelize E C(Torus2, E)
  let α := -κ
  have hα : α < 0 := neg_lt_zero.mpr hκ
  let F (m : ℕ) (b : X) := torusContinuousTestDual (f m b)
  have hD (m : ℕ) (b : X) : IsDistribution (F m b) := isDistribution_torusContinuousTestDual _
  have hEval (m : ℕ) (φ : testFunctions) : Measurable[mX, borel E] (fun b => F m b φ) :=
    (forecast_test_meas_internal φ).comp (hf m)
  let r (j : ℕ) := 1 / ((j : ℝ) + 1)
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  let C : Set X := {b | ∀ j : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N,
    negHolderNorm α (F m b - F k b) ≤ ENNReal.ofReal (r j)}
  have hC : MeasurableSet[mX] C := by
    simp only [C, ofPred_forall, ofPred_exists]
    refine MeasurableSet.iInter fun j => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
    apply measurableSet_le _ measurable_const
    exact measurable_certificateNegHolderNorm_internal hα (fun b => F m b - F k b)
      (fun b => (hD m b).sub (hD k b))
      (fun l => (hEval m (trigCos l)).sub (hEval k (trigCos l)))
      (fun l => (hEval m (trigSin l)).sub (hEval k (trigSin l)))
  have hExist (b : X) (hb : b ∈ C) := exists_mem_negHolderSpace_limit_of_cauchy hκ hκ₂
    (fun m => F m b) (fun m =>
      (isRepresentedBy_torusContinuousTestDual (f m b)).mem_negHolderSpace hα (f m b))
    (fun ε hε => by
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := hb j
      exact ⟨N, fun m hm k hk => (hN m hm k hk).trans (ENNReal.ofReal_le_ofReal hj.le)⟩)
  let g (m : ℕ) (b : X) := if b ∈ C then f m b else 0
  let u (b : X) := if h : b ∈ C then (hExist b h).choose else 0
  have hLim (b : X) : u b ∈ negHolderSpace α ∧ Tendsto
      (fun m => negHolderNorm α (torusContinuousTestDual (g m b) - u b)) atTop (𝓝 0) := by
    by_cases hb : b ∈ C
    · simpa only [u, g, hb, dite_true, ite_true] using (hExist b hb).choose_spec
    · have hZero : torusContinuousTestDual (0 : C(Torus2, E)) = 0 := by
        ext φ
        rw [isRepresentedBy_torusContinuousTestDual (0 : C(Torus2, E)) φ]
        simp
      have hRep : IsRepresentedBy (0 : TestDual E) (0 : C(Torus2, E)) := hZero ▸
        isRepresentedBy_torusContinuousTestDual _
      simpa only [u, g, hb, dite_false, ite_false, hZero, sub_zero,
        (negHolderNorm_eq_zero_iff hα).2 rfl] using
        And.intro (hRep.mem_negHolderSpace hα (0 : C(Torus2, E)))
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  refine ⟨g, u, fun m => Measurable.ite hC (hf m) measurable_const, hLim, ?_⟩
  intro b v hv
  have hb : b ∈ C := by
    intro j
    have hε : 0 < ENNReal.ofReal (r j / 2) := ENNReal.ofReal_pos.mpr (half_pos (hr j))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hv.eventually (Iio_mem_nhds hε))
    refine ⟨N, fun m hm k hk => ?_⟩
    have hd (l : ℕ) (hl : N ≤ l) : IsDistribution (F l b - v) := by
      by_contra h
      have he : negHolderNorm α (F l b - v) = ⊤ := by simp [negHolderNorm, h]
      exact not_lt_of_ge le_top (he ▸ hN l hl)
    rw [show F m b - F k b = (F m b - v) + -(F k b - v) by abel]
    refine (negHolderNorm_add_le_of_isDistribution hα (hd m hm) (hd k hk).neg).trans ?_
    rw [negHolderNorm_neg]
    calc
      _ ≤ ENNReal.ofReal (r j / 2) + ENNReal.ofReal (r j / 2) :=
        add_le_add (hN m hm).le (hN k hk).le
      _ = ENNReal.ofReal (r j) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have hu := (hLim b).2
  simp only [g, hb, ite_true] at hu
  apply LinearMap.ext
  intro φ
  have hTest {z : TestDual E} (hz : Tendsto
      (fun m => negHolderNorm α (F m b - z)) atTop (𝓝 0)) :
      Tendsto (fun m => F m b φ) atTop (𝓝 (z φ)) := by
    apply tendsto_sub_nhds_zero_iff.mp
    refine squeeze_zero_norm' (a := fun m =>
      negNormOrderConst * (negHolderNorm α (F m b - z)).toReal * cNorm 6 φ) ?_ ?_
    · filter_upwards [hz.eventually (Iio_mem_nhds ENNReal.zero_lt_top)] with m hm
      exact norm_apply_le_negHolderNorm_mul_cNorm hκ hκ₂ hm.ne φ
    · simpa only [Function.comp_def, ENNReal.toReal_zero, zero_mul, mul_zero] using
        (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hz).const_mul
          negNormOrderConst).mul_const (cNorm 6 φ)
  exact tendsto_nhds_unique (hTest hu) (hTest hv)

end Limits

section Windows

variable {X : Type*} [mX : MeasurableSpace X]

local notation "XP" => (X × TestedWienerPath Noise)
local notation "mXP" => (MeasurableSpace.prod mX MeasurableSpace.pi)

/-- Internal (#100; C7 support). The tested path of an increment uses measurable time reads. -/
private noncomputable def forecast_shift_internal (s : X → ℝ≥0) (i : XP) : XP :=
  (i.1, fun j => timeEval j.2.1 j.2.2 (s i.1 + j.1, i.2) -
    timeEval j.2.1 j.2.2 (s i.1, i.2))

/-- Internal (#100; C7 support). The increment operation is joint in the state and path. -/
private theorem forecast_shift_meas_internal {s : X → ℝ≥0} (hs : Measurable[mX, _] s) :
    Measurable[mXP, mXP] (forecast_shift_internal (𝔤 := 𝔤) (V := V) s) :=
  measurable_fst.prodMk (measurable_pi_iff.2 fun j =>
    (measurable_timeEval_comp (hs.add_const j.1) j.2.1 j.2.2).sub
      (measurable_timeEval_comp hs j.2.1 j.2.2))

omit mX in
/-- Internal (#100; C7 support). On regular paths the time reads are exact. -/
private theorem forecast_shift_eq_internal (s : X → ℝ≥0) (b : X)
    {Ω : Type*} (W : Ω → ℝ → TestDual Noise) (sample : Ω)
    (hw : RegularNoisePath (W sample)) :
    forecast_shift_internal s (b, testedWienerPath W sample) =
      (b, testedWienerPath (fun a r => W a ((s b : ℝ) + r) - W a (s b)) sample) := by
  refine Prod.ext rfl (funext fun j => ?_)
  have hc : Continuous (fun r : ℝ≥0 => testedWienerPath W sample (r, j.2.1, j.2.2)) :=
    (hw.2 j.2.1).inner continuous_const
  change timeEval j.2.1 j.2.2 (s b + j.1, testedWienerPath W sample) -
    timeEval j.2.1 j.2.2 (s b, testedWienerPath W sample) = _
  rw [timeEval_eq_of_continuous _ _ _ _ hc, timeEval_eq_of_continuous _ _ _ _ hc]
  simp only [testedWienerPath, NNReal.coe_add, LinearMap.sub_apply, inner_sub_left]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
/-- Internal (#100; C7 support). A time increment preserves regular paths. -/
private theorem forecast_shift_regular_internal (s : ℝ≥0) {w : ℝ → TestDual Noise}
    (hw : RegularNoisePath w) : RegularNoisePath (fun r => w ((s : ℝ) + r) - w s) := by
  refine ⟨fun r => ?_, fun φ => ?_⟩
  · change IsDistribution (w ((s : ℝ) + (r : ℝ)) - w (s : ℝ))
    rw [← NNReal.coe_add]
    exact (hw.1 (s + r)).sub (hw.1 s)
  · have h : Continuous (fun r : ℝ≥0 => w (↑(s + r)) φ) :=
      (hw.2 φ).comp (continuous_const.add continuous_id)
    change Continuous (fun r : ℝ≥0 => w ((s : ℝ) + (r : ℝ)) φ - w (s : ℝ) φ)
    simp only [← NNReal.coe_add]
    exact h.sub continuous_const

/-- Internal (#100; C7 support). One window supplies measurable continuous approximants
and little Hölder terminal traces, identified on the common response event. -/
private theorem forecast_window_internal (S : YMHSetting n 𝔤 V)
    (ϰ : ℝ) (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (cap : X → ℝ≥0) (hm : Measurable[mX, _] cap)
    (B : X → ℝ → Torus2 → Conn) (A₀ : X → TestDual Conn) (q : X → Kernel Conn) (p : X → Kernel V)
    (hqm : Measurable[_, borel _] (fun z : X × ℝ × Torus2 × ℝ × Torus2 =>
      q z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2))
    (hpm : Measurable[_, borel _] (fun z : X × ℝ × Torus2 × ℝ × Torus2 =>
      p z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2))
    (hData : ∀ b, 0 < cap b ∧ (cap b : ℝ) ≤ 1 / 128 ∧
      IsInitialClassFlow S (kappaOf ϰ) (cap b) (A₀ b) (B b) ∧
      IsCovHeatKernelCurv S S.bracket (cap b) (B b) (q b) ∧
      IsCovHeatKernel (higgsAct S) (cap b) (B b) (p b)) :
    ∃ (a : ℕ → XP → C(Torus2, Conn)) (h : ℕ → XP → C(Torus2, V))
      (u : XP → TestDual Conn) (z : XP → TestDual V) (C : Set XP),
      MeasurableSet[mXP] C ∧ WienerFull.{uLaw, _, _, _} C ∧
      (∀ m, Measurable[mXP, borel C(Torus2, Conn)] (a m) ∧
        Measurable[mXP, borel C(Torus2, V)] (h m)) ∧
      (∀ b, (u b ∈ negHolderSpace (-kappaOf ϰ) ∧ Tendsto
        (fun m => negHolderNorm (-kappaOf ϰ) (torusContinuousTestDual (a m b) - u b))
          atTop (𝓝 0)) ∧ (z b ∈ negHolderSpace (-kappaOf ϰ) ∧ Tendsto
        (fun m => negHolderNorm (-kappaOf ϰ) (torusContinuousTestDual (h m b) - z b))
          atTop (𝓝 0))) ∧
      ∀ b (w : ℝ → TestDual Noise), RegularNoisePath w →
        let i := (b, testedWienerPath (fun _ : Unit => w) ())
        i ∈ C → ∀ U Z, IsLinearLimit ϰ (cap b) χ ρ (q b) (p b) w U Z →
          u i = U (cap b) ∧ z i = Z (cap b) := by
  have hκ₁ : kappaOf ϰ < 1 := hκ'.trans (by norm_num)
  have hκ₂ : kappaOf ϰ ≤ 2 := hκ₁.le.trans (by norm_num)
  obtain ⟨A, H, D, hD, hTest, _, hFull, hRep⟩ :=
    measurable_closed_restartResponse_internal_thm S cap B A₀ q p ϰ χ ρ hκ hκ₁ hχ hρ
      hm hqm hpm hData
  let e (i : XP) : ℝ≥0 × XP := (cap i.1, i)
  have he : Measurable e := (hm.comp measurable_fst).prodMk measurable_id
  obtain ⟨f, D₁, hf, hD₁, hfId, hfMem⟩ := forecast_decode_internal
    (fun m (i : XP) => A m (cap i.1) i) (fun m φ => (hTest m φ).1.comp he)
  obtain ⟨g, D₂, hg, hD₂, hgId, hgMem⟩ := forecast_decode_internal
    (fun m (i : XP) => H m (cap i.1) i) (fun m φ => (hTest m φ).2.comp he)
  obtain ⟨a, u, ha, hu, huId⟩ := forecast_trace_internal hκ hκ₂ f hf
  obtain ⟨h, z, hh, hz, hzId⟩ := forecast_trace_internal hκ hκ₂ g hg
  refine ⟨a, h, u, z, D ∩ (D₁ ∩ D₂), hD.inter (hD₁.inter hD₂), ?_,
    fun m => ⟨ha m, hh m⟩, fun b => ⟨hu b, hz b⟩, ?_⟩
  · intro Ω mΩ P hProb 𝓕 W hW b
    obtain ⟨hPos, hShort, hFlow, hq, hp⟩ := hData b
    have hClass := Proofs.ae_cutoffLinearSum_classical_internal S hW hκ hκ₁ hFlow hq hp hχ hρ
      (NNReal.coe_pos.mpr hPos) hShort
    filter_upwards [hFull hW b, hClass] with sample hsample hc
    have hTime : (cap b : ℝ) ∈ Ioc (0 : ℝ) (cap b : ℝ) := ⟨NNReal.coe_pos.mpr hPos, le_rfl⟩
    have hr (m : ℕ) := hRep W sample b hsample (hW.isDistribution_apply sample)
      (hW.continuous sample) m (cap b) hPos le_rfl
    refine ⟨hsample, hfMem (b, testedWienerPath W sample) (fun m => ?_),
      hgMem (b, testedWienerPath W sample) (fun m => ?_)⟩
    · obtain ⟨_, _, _, _, hA, _, _, _⟩ := hc m
      let F (r : ℝ) (y : Torus2) := (cutoffLinearSum (cap b) χ ρ (q b) (p b) (W sample) m r y).fst
      exact ⟨⟨F (cap b), continuous_of_continuous_comp_torusProj
        (contDiff_torusLift_slice (f := F) hA.1 hTime).continuous⟩, (hr m).1⟩
    · obtain ⟨_, _, _, _, _, hH, _, _⟩ := hc m
      let F (r : ℝ) (y : Torus2) := (cutoffLinearSum (cap b) χ ρ (q b) (p b) (W sample) m r y).snd
      exact ⟨⟨F (cap b), continuous_of_continuous_comp_torusProj
        (contDiff_torusLift_slice (f := F) hH.1 hTime).continuous⟩, (hr m).2⟩
  · intro b w hw i hi U Z hL
    obtain ⟨_, _, _, _, F, G, hFG, hU, hZ⟩ := hL
    have hb : (cap b : ℝ) ∈ Ioc (0 : ℝ) (cap b : ℝ) :=
      ⟨NNReal.coe_pos.mpr (hData b).1, le_rfl⟩
    have hiD : (b, testedWienerPath (fun _ : Unit => w) ()) ∈ D := hi.1
    have hDist : ∀ s : ℝ≥0, IsDistribution (w (s : ℝ)) := hw.1
    have hCont : ∀ φ : testFunctions, Continuous (fun s : ℝ≥0 => w (s : ℝ) φ) := hw.2
    let w' (_ : ULift.{uLaw} Unit) := w
    have hiD' : (b, testedWienerPath w' (ULift.up ())) ∈ D := hiD
    have hr (m : ℕ) := hRep w' (ULift.up ()) b hiD' hDist hCont m (cap b) (hData b).1 le_rfl
    have hF (m : ℕ) : torusContinuousTestDual (f m i) = F m (cap b) := by
      obtain ⟨_, _, hF, _, hR⟩ := hFG m
      have heq := (hr m).1.testDual_eq (hR _ hb).1
      have hd : IsDistribution (A m (cap b) i) :=
        heq.symm ▸ (hF.1 _ (Ioc_subset_Icc_self hb)).1
      exact (hfId i hi.2.1 m hd).trans heq
    have hG (m : ℕ) : torusContinuousTestDual (g m i) = G m (cap b) := by
      obtain ⟨_, _, _, hG, hR⟩ := hFG m
      have heq := (hr m).2.testDual_eq (hR _ hb).2
      have hd : IsDistribution (H m (cap b) i) :=
        heq.symm ▸ (hG.1 _ (Ioc_subset_Icc_self hb)).1
      exact (hgId i hi.2.2 m hd).trans heq
    refine ⟨huId i _ ?_, hzId i _ ?_⟩
    · simp only [hF]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU
        (fun _ => bot_le) (fun _ => le_iSup₂_of_le (cap b) (Ioc_subset_Icc_self hb) le_rfl)
    · simp only [hG]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hZ
        (fun _ => bot_le) (fun _ => le_iSup₂_of_le (cap b) (Ioc_subset_Icc_self hb) le_rfl)

end Windows

section Propagation

variable {X E : Type*} [mX : MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (#100; C7 support). Negative Hölder convergence implies convergence
against a fixed smooth kernel. -/
private theorem forecast_pair_tendsto_internal {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    {u : TestDual E} {f : ℕ → TestDual E}
    (hf : Tendsto (fun m => negHolderNorm (-κ) (f m - u)) atTop (𝓝 0))
    (K : Torus2 → E →L[ℝ] E) :
    Tendsto (fun m => pairKernel (f m) K) atTop (𝓝 (pairKernel u K)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hTest (φ : testFunctions) : Tendsto (fun m => f m φ) atTop (𝓝 (u φ)) := by
    apply tendsto_sub_nhds_zero_iff.mp
    refine squeeze_zero_norm' (a := fun m =>
      negNormOrderConst * (negHolderNorm (-κ) (f m - u)).toReal * cNorm 6 φ) ?_ ?_
    · filter_upwards [hf.eventually (Iio_mem_nhds ENNReal.zero_lt_top)] with m hm
      exact norm_apply_le_negHolderNorm_mul_cNorm hκ hκ₂ hm.ne φ
    · simpa only [Function.comp_def, ENNReal.toReal_zero, zero_mul, mul_zero] using
        (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hf).const_mul
          negNormOrderConst).mul_const (cNorm 6 φ)
  simp only [pairKernel_eq_sum_pairKernelEntry _ (fun _ : Unit => K) ()]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    ((hTest (pairKernelEntry (fun _ : Unit => K) i j ())).inner tendsto_const_nhds).smul_const _

omit [FiniteDimensional ℝ E] in
/-- Internal (#100; C7 support). A smooth closed-source extension gives the limit
of the corresponding positive source rows. -/
private theorem forecast_source_limit_internal {r : ℝ} {K : Kernel E} {τ : ℝ} {x : Torus2}
    (hr : 0 < r) {J : ℝ → Torus2 → E →L[ℝ] E}
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => J p.1 (torusProj p.2))
      (Icc 0 r ×ˢ univ)) (hEq : ∀ b ∈ Ioc 0 r, ∀ y, J b y = K b y τ x) (y : Torus2) :
    Tendsto (fun b => K b y τ x) (𝓝[>] (0 : ℝ)) (𝓝 (J 0 y)) := by
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  have hL : ContinuousOn (fun b => J b (torusProj η)) (Icc 0 r) :=
    hJ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hb => ⟨hb, mem_univ _⟩)
  have hn : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 r] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hr]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  refine ((hL 0 ⟨le_rfl, hr.le⟩).mono_left hn).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hr] with b hb
  exact hEq b hb _

/-- Internal (#100; C7 support). Recover the scalar closed-source pairing from the
positive-time integrals and the negative Hölder trace. -/
private theorem forecast_scalar_pair_internal (S : YMHSetting n 𝔤 V)
    {κ T τ r : ℝ} (hκ : 0 < κ) (hκ' : κ < 1) (hr : 0 < r) (hrτ : r < τ)
    (hτ : τ ≤ T) {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : Kernel V} (hp : IsCovHeatKernel (higgsAct S) T B p)
    {u : TestDual V} {v : ℝ → Torus2 → V}
    (hv : IsCovHeatPropagation (higgsAct S) κ T B u v) (x : Torus2)
    {J : ℝ → Torus2 → V →L[ℝ] V}
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => J p.1 (torusProj p.2))
      (Icc 0 r ×ˢ univ)) (hEq : ∀ a ∈ Ioc 0 r, ∀ y, J a y = p a y τ x) :
    v τ x = pairKernel u (J 0) := by
  obtain ⟨W, hW, hW₀, hRep⟩ := hv.2.1
  let e (a : ℝ) := (r / 2) * (1 - a)
  have hec : Continuous e := continuous_const.mul (continuous_const.sub continuous_id)
  have he : MapsTo e (Icc 0 1) (Icc 0 T) := by
    intro a ha
    refine ⟨mul_nonneg (half_pos hr).le (sub_nonneg.mpr ha.2), ?_⟩
    exact (mul_le_of_le_one_right (half_pos hr).le (by linarith [ha.1])).trans
      ((half_lt_self hr).le.trans (hrτ.le.trans hτ))
  have hW' : IsContNegHolderOn (-κ) (Icc 0 1) (W ∘ e) :=
    ⟨fun a ha => hW.1 _ (he ha), fun a ha =>
      (hW.2 _ (he ha)).comp (hec.continuousWithinAt.tendsto_nhdsWithin he)⟩
  let J' : Kernel V := fun _ y b _ => J ((r / 2) * (2 - b)) y
  have hJ' : Proofs.IsPositiveGapSmooth J' (1 + 1) := by
    let L (z : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)) := ((r / 2) * (2 - z.2.2.1), z.2.1)
    have hL : ContDiff ℝ (⊤ : ℕ∞) L := by fun_prop
    refine hJ.comp hL.contDiffOn ?_
    intro z hz
    change (r / 2 * (2 - z.2.2.1), z.2.1) ∈ Icc 0 r ×ˢ univ
    refine ⟨⟨mul_nonneg (half_pos hr).le (by linarith [hz.2.2]), ?_⟩, mem_univ _⟩
    have hb : 0 ≤ z.2.2.1 := (hz.1.trans hz.2.1).le
    nlinarith [mul_nonneg hr.le hb]
  let F (a : ℝ) := pairKernel (W (e a)) (J (e a))
  have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  have hBox := continuous_pairKernel_lollipopOutgoing_of_smooth (T := 1) (H := 1)
    hκ hκ' hhalf (by norm_num) hhalf (by norm_num) hJ' hW'
  have hc : ContinuousOn F (Icc (1 / 2) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f (a : Icc (1 / 2 : ℝ) 1) :
        (Icc (1 / 2 : ℝ) 1 × Icc (1 / 2 : ℝ) (2 * (1 / 2))) × Torus2 :=
      ((a, ⟨1, by norm_num, by norm_num⟩), x)
    have hf : Continuous f := (continuous_id.prodMk continuous_const).prodMk continuous_const
    refine (hBox.comp hf).congr ?_
    intro a
    change pairKernel (W (e a)) (J ((r / 2) * (2 - ((a : ℝ) + 1)))) = F a
    rw [show (2 : ℝ) - ((a : ℝ) + 1) = 1 - a by ring]
  have hI : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc (1 / 2) 1] 1 := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  have hlim : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (pairKernel u (J 0))) := by
    have h := (hc 1 (by norm_num : (1 : ℝ) ∈ Icc (1 / 2) 1)).mono_left hI
    simpa only [F, e, sub_self, mul_zero, hW₀] using h
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with a ha
  have hae : e a ∈ Ioc 0 r :=
    ⟨mul_pos (half_pos hr) (sub_pos.mpr ha.2),
      ((mul_le_of_le_one_right (half_pos hr).le (by linarith [ha.1]))).trans (half_lt_self hr).le⟩
  have hat : e a ∈ Ioc 0 T := Ioc_subset_Ioc_right (hrτ.le.trans hτ) hae
  have hvc : Continuous (v (e a)) :=
    continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hv.1.1 hat).continuous
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) (J (e a) ∘ torusProj) :=
    contDiff_torusLift_slice hJ (Ioc_subset_Icc_self hae)
  change v τ x = pairKernel (W (e a)) (J (e a))
  rw [pairKernel_eq_integral_of_isRepresentedBy (hRep _ hat) hvc hSmooth]
  simpa only [hEq (e a) hae] using
    (integral_isCovHeatKernel_apply_isCovHeatPropagation_eq S hB hv hp hae.1
      (hae.2.trans_lt hrτ) hτ x).symm

/-- Internal (#100; C7 support). A measurable positive-time kernel and its closed-source limit
give jointly measurable propagations of the negative Hölder traces. -/
private theorem forecast_eval_internal {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    (t : X → ℝ)
    (K : X → Kernel E) (hK : Measurable[_, borel _]
      (fun z : X × ℝ × Torus2 × ℝ × Torus2 => K z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2))
    (f : ℕ → X → C(Torus2, E)) (hf : ∀ m, Measurable[mX, borel C(Torus2, E)] (f m))
    (u : X → TestDual E) (v : X → ℝ → Torus2 → E)
    (hu : ∀ b, Tendsto (fun m => negHolderNorm (-κ) (torusContinuousTestDual (f m b) - u b))
      atTop (𝓝 0))
    (hEval : ∀ b τ, τ ∈ Ioc 0 (t b) → ∀ x, ∃ (r : ℝ) (J : ℝ → Torus2 → E →L[ℝ] E),
      0 < r ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => J p.1 (torusProj p.2))
        (Icc 0 r ×ˢ univ) ∧
      (∀ a ∈ Ioc 0 r, ∀ y, J a y = K b a y τ x) ∧ v b τ x = pairKernel (u b) (J 0)) :
    ∃ v' : X → ℝ → Torus2 → E,
      Measurable[_, borel E] (fun p : X × ℝ × Torus2 => v' p.1 p.2.1 p.2.2) ∧
      ∀ b, EqOn (v' b) (v b) (Ioc 0 (t b)) := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  borelize E (E →L[ℝ] E) C(Torus2, E)
  let P := X × ℝ × Torus2
  let cut (m : ℕ) (τ : ℝ) := τ / ((m : ℝ) + 1)
  let L (z : P × Torus2) : E →L[ℝ] E :=
    limUnder atTop fun m => K z.1.1 (cut m z.1.2.1) z.2 z.1.2.1 z.1.2.2
  have hL : Measurable L := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.limUnder (l := atTop)
    intro m
    exact (hK.comp (measurable_fst.fst.prodMk ((measurable_fst.snd.fst.div_const _).prodMk
      (measurable_snd.prodMk (measurable_fst.snd.fst.prodMk
        measurable_fst.snd.snd))))).stronglyMeasurable
  have hLId (b : X) (τ r : ℝ) (hτ : 0 < τ) (hr : 0 < r) (x : Torus2)
      (J : ℝ → Torus2 → E →L[ℝ] E)
      (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => J p.1 (torusProj p.2))
        (Icc 0 r ×ˢ univ)) (hEq : ∀ a ∈ Ioc 0 r, ∀ y, J a y = K b a y τ x) (y : Torus2) :
      L ((b, τ, x), y) = J 0 y := by
    apply Tendsto.limUnder_eq
    refine (forecast_source_limit_internal hr hJ hEq y).comp (tendsto_nhdsWithin_iff.mpr ?_)
    refine ⟨?_, Eventually.of_forall fun m => show 0 < cut m τ by dsimp [cut]; positivity⟩
    simpa only [cut, div_eq_mul_inv, one_div, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul τ
  let G (m : ℕ) (z : P) := ∫ y, L (z, y) (f m z.1 y)
  have hG (m : ℕ) : Measurable (G m) := by
    have hF : Measurable (fun z : P × Torus2 => f m z.1.1 z.2) :=
      ((measurable_uncurry_of_continuous_of_measurable
        (u := fun y (g : C(Torus2, E)) => g y) (fun g => g.continuous)
        (fun y => (continuous_eval_const y).measurable)).comp measurable_swap).comp
        (((hf m).comp measurable_fst.fst).prodMk measurable_snd)
    exact (((continuous_fst.clm_apply continuous_snd).measurable.comp
      (hL.prodMk hF)).stronglyMeasurable.integral_prod_right').measurable
  let F (z : P) : E := limUnder atTop fun m => G m z
  have hF : Measurable F :=
    (StronglyMeasurable.limUnder (l := atTop) fun m => (hG m).stronglyMeasurable).measurable
  refine ⟨fun b τ x => F (b, τ, x), hF, ?_⟩
  intro b τ hτ
  funext x
  obtain ⟨r, J, hr, hJ, hEq, hv⟩ := hEval b τ hτ x
  have hSm : ContDiff ℝ (⊤ : ℕ∞) (J 0 ∘ torusProj) :=
    contDiff_torusLift_slice hJ ⟨le_rfl, hr.le⟩
  refine (Tendsto.limUnder_eq ?_).trans hv.symm
  refine (forecast_pair_tendsto_internal hκ hκ₂ (hu b) (J 0)).congr ?_
  intro m
  rw [pairKernel_eq_integral_of_isRepresentedBy (isRepresentedBy_torusContinuousTestDual _)
    (f m b).continuous hSm]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change J 0 y (f m b y) = L ((b, τ, x), y) (f m b y)
  rw [hLId b τ r hτ.1 hr x J hJ hEq y]

omit [FiniteDimensional ℝ E] in
/-- Internal (#100; C7 support). Propagation depends only on its positive closed slab. -/
private theorem forecast_prop_congr_internal {L : ℝ → (Torus2 → E) → Torus2 → E}
    {κ T : ℝ} {u : TestDual E} {v v' : ℝ → Torus2 → E}
    (hv : IsPropagationFrom L κ T u v) (he : EqOn v' v (Ioc 0 T)) :
    IsPropagationFrom L κ T u v' := by
  obtain ⟨⟨hs, heq⟩, ⟨W, hW, hW₀, hRep⟩, C, hC⟩ := hv
  refine ⟨⟨hs.congr (fun z hz => congrFun (he hz.1) _), fun r hr x => ?_⟩,
    ⟨W, hW, hW₀, fun r hr => he hr ▸ hRep r hr⟩, C, fun r hr x => he hr ▸ hC r hr x⟩
  rw [he (interior_subset hr)]
  apply (heq r hr x).congr_of_eventuallyEq
  filter_upwards [mem_interior_iff_mem_nhds.mp hr] with a ha
  exact congrFun (he ha) x

end Propagation

section Observables

variable {X : Type*} [mX : MeasurableSpace X]

/-- Internal (#100; C7 support). Joint measurability is preserved by spatial partials of
families with smooth torus slices. -/
private theorem forecast_partial_internal (F : X → Torus2 → 𝔤)
    (hm : Measurable[_, borel 𝔤] (fun p : X × Torus2 => F p.1 p.2))
    (hs : ∀ b, ContDiff ℝ (⊤ : ℕ∞) (F b ∘ torusProj)) (j : Fin 2) :
    Measurable[_, borel 𝔤] (fun p : X × Torus2 => torusPartial j (F p.1) p.2) := by
  borelize 𝔤
  refine (measurable_uncurry_of_continuous_of_measurable
    (u := fun y b => torusPartial j (F b) y)
    (fun b => continuous_torusPartial ((hs b).of_le (by simp)) j) ?_).comp measurable_swap
  intro y
  exact measurable_torusPartial
    (fun x => hm.comp (measurable_id.prodMk (measurable_const (a := x))))
    (fun b => (hs b).differentiable (by simp)) j y

/-- Internal (#100; C7 support). The energy terms are measurable for jointly measurable
terminal rows with smooth connection slices. -/
private theorem forecast_observables_internal (S : YMHSetting n 𝔤 V)
    (t : X → ℝ) (B : X → ℝ → Torus2 → Conn) (H : X → Torus2 → V)
    (v : X → TransferRows 𝔤 V)
    (hB : Measurable[_, borel Conn] (fun p : X × Torus2 => B p.1 (t p.1) p.2))
    (hBs : ∀ b, ContDiff ℝ (⊤ : ℕ∞) (B b (t b) ∘ torusProj))
    (hH : Measurable[_, borel V] (fun p : X × Torus2 => H p.1 p.2))
    (ha : Measurable[_, borel Conn] (fun p : X × Torus2 => (v p.1).a (t p.1) p.2))
    (has : ∀ b, ContDiff ℝ (⊤ : ℕ∞) ((v b).a (t b) ∘ torusProj))
    (hp : Measurable[_, borel V] (fun p : X × Torus2 => (v p.1).hplus (t p.1) p.2))
    (hn : Measurable[_, borel V] (fun p : X × Torus2 => (v p.1).hminus (t p.1) p.2))
    (K γ : ℝ) (hγ : 4 < γ) :
    Measurable[mX, borel ℝ] (fun b => iterationTerms S γ K (t b) (B b) (H b) (v b)) ∧
    Measurable[mX, borel ℝ] (fun b => forecastMajorant S γ K (t b) (B b) (H b) (v b)) := by
  borelize 𝔤 Conn V
  let P := X × Torus2
  let B₀ (b : X) := B b (t b)
  let a (b : X) := (v b).a (t b)
  let proj (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hB₀ (j : Fin 2) : Measurable (fun p : P => B₀ p.1 p.2 j) :=
    (proj j).continuous.measurable.comp hB
  have ha₀ (j : Fin 2) : Measurable (fun p : P => a p.1 p.2 j) :=
    (proj j).continuous.measurable.comp ha
  have hbr {f g : P → 𝔤} (hf : Measurable f) (hg : Measurable g) :
      Measurable (fun p => S.bracket (f p) (g p)) :=
    (S.bracket.toContinuousBilinearMap.continuous₂).measurable.comp (hf.prodMk hg)
  have hBp (j k : Fin 2) :
      Measurable (fun p : P => torusPartial j (fun y => B₀ p.1 y k) p.2) :=
    forecast_partial_internal (fun b y => B₀ b y k) (hB₀ k)
      (fun b => (proj k).contDiff.comp (hBs b)) j
  have hap (j k : Fin 2) :
      Measurable (fun p : P => torusPartial j (fun y => a p.1 y k) p.2) :=
    forecast_partial_internal (fun b y => a b y k) (ha₀ k)
      (fun b => (proj k).contDiff.comp (has b)) j
  have hD (j k : Fin 2) :
      Measurable (fun p : P => covD S.bracket (B₀ p.1) j (fun y => a p.1 y k) p.2) :=
    (hap j k).add (hbr (hB₀ j) (ha₀ k))
  have hF : Measurable (fun p : P => curvature S (B₀ p.1) p.2 0 1) :=
    ((hBp 0 1).sub (hBp 1 0)).add (hbr (hB₀ 0) (hB₀ 1))
  have hJ : Measurable (fun p : P => covariantCurl S (B₀ p.1) (a p.1) p.2) :=
    (hD 0 1).sub (hD 1 0)
  have hDiv : Measurable (fun p : P => covCodiff S.bracket (B₀ p.1) (a p.1) p.2) :=
    (Finset.measurable_sum _ (fun j _ => hD j j)).neg
  have hI {f : P → ℝ} (hf : Measurable f) : Measurable (fun x : X => ∫ y, f (x, y)) :=
    hf.stronglyMeasurable.integral_prod_right'.measurable
  have hQ : Measurable (fun b => (eLpNorm (H b) 4 volume).toReal) := by
    apply ENNReal.measurable_toReal.comp
    have hHae (b : X) : AEStronglyMeasurable (H b) volume :=
      (hH.comp (measurable_const.prodMk measurable_id) : Measurable (H b)).aestronglyMeasurable
    simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top (hHae _)]
    exact ENNReal.continuous_rpow_const.measurable.comp
      ((ENNReal.continuous_rpow_const.measurable.comp hH.enorm).lintegral_prod_right' (ν := volume))
  have hHiggs : Measurable (fun b => K * (eLpNorm (H b) 4 volume).toReal ^ (γ - 4) *
      |∫ y, ‖(v b).hplus (t b) y‖ ^ 2 *
        inner ℝ ((v b).hplus (t b) y) ((v b).hminus (t b) y)|) :=
    (measurable_const.mul ((Real.continuous_rpow_const (by linarith)).measurable.comp hQ)).mul
      (continuous_abs.measurable.comp (hI ((hp.norm.pow_const 2).mul (hp.inner hn))))
  have hSq := hI (hJ.norm.pow_const 2)
  have hCross := (measurable_const (a := (2 : ℝ))).mul (hI (hF.inner hJ))
  have hBracket := (measurable_const (a := (2 : ℝ))).mul (hI (hF.inner (hbr (ha₀ 0) (ha₀ 1))))
  exact ⟨((hSq.add hCross).add hBracket).add hHiggs,
    (((measurable_const.mul hSq).add (continuous_abs.measurable.comp hCross)).add
      (hI (hDiv.norm.pow_const 2))).add hHiggs⟩

end Observables

/-- Internal (#100; C7 support). Construct all forecast transfer rows and their observables. -/
theorem jointForecastWindowRows_internal_thm (S : YMHSetting n 𝔤 V) :
    jointForecastWindowRows_internal.{uLaw, _, _, _} S := by
  classical
  intro X mX ϰ χ ρ T t s d Bext Bp A H hκ hκ' hχ hρ hT ht hs hPrep hBp hEval hData
  let κ := kappaOf ϰ
  have hκ₁ : κ < 1 := hκ'.trans (by norm_num)
  have hκ₂ : κ ≤ 2 := hκ₁.le.trans (by norm_num)
  have hWin (b : X) : 0 < T b ∧ (T b : ℝ) ≤ 1 / 128 ∧
      IsInitialClassFlow S κ (T b) (d b).A₀ (d b).B ∧
      IsCovHeatKernelCurv S S.bracket (T b) (d b).B (d b).q ∧
      IsCovHeatKernel (higgsAct S) (T b) (d b).B (d b).p := by
    obtain ⟨z, hz⟩ := (hData b).2.2.2.2.2.2.2
    obtain ⟨_, _, _, _, _, _, _, _, hB, _, _, _, _, _, _, hq, _, hp⟩ := hz
    exact ⟨(hData b).1, (hData b).2.1, hB, hq, hp⟩
  let c (b : X) := T b - s b
  have hcm : Measurable c := hT.sub hs
  have hTpos (b : X) : 0 < (T b : ℝ) := NNReal.coe_pos.mpr (hWin b).1
  have hsT (b : X) : (s b : ℝ) < (T b : ℝ) := by
    linarith [(hData b).2.2.2.2.1, hTpos b]
  have hc (b : X) : (c b : ℝ) = (T b : ℝ) - s b :=
    NNReal.coe_sub (NNReal.coe_le_coe.mp (hsT b).le)
  have hcPos (b : X) : 0 < c b := NNReal.coe_pos.mp ((hc b).symm ▸ sub_pos.mpr (hsT b))
  have hcShort (b : X) : (c b : ℝ) ≤ 1 / 128 := by
    rw [hc b]
    exact (sub_le_self _ (s b).coe_nonneg).trans (hWin b).2.1
  let Bs (b : X) (r : ℝ) := (d b).B ((s b : ℝ) + r)
  let qs (b : X) (r : ℝ) y (a : ℝ) x := (d b).q ((s b : ℝ) + r) y ((s b : ℝ) + a) x
  let ps (b : X) (r : ℝ) y (a : ℝ) x := (d b).p ((s b : ℝ) + r) y ((s b : ℝ) + a) x
  let As (b : X) : TestDual Conn := if s b = 0 then (d b).A₀ else
    restartResponseTestDual ((d b).B (s b))
  have hWinShift (b : X) : 0 < c b ∧ (c b : ℝ) ≤ 1 / 128 ∧
      IsInitialClassFlow S κ (c b) (As b) (Bs b) ∧
      IsCovHeatKernelCurv S S.bracket (c b) (Bs b) (qs b) ∧
      IsCovHeatKernel (higgsAct S) (c b) (Bs b) (ps b) := by
    obtain ⟨_, _, hB, hq, hp⟩ := hWin b
    refine ⟨hcPos b, hcShort b, ?_, ?_, ?_⟩
    · by_cases hz : s b = 0
      · simpa only [As, Bs, c, hz, dite_true, ite_true, tsub_zero, NNReal.coe_zero, zero_add]
          using hB
      have hPos : 0 < (s b : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hz)
      have hClosed : IsYMFlowOn S (Icc 0 (c b : ℝ)) (Bs b) :=
        (hB.1.2.1.comp_const_add (s b)).mono fun r hr => by
          change (s b : ℝ) + r ∈ Ioc 0 (T b : ℝ)
          exact ⟨add_pos_of_pos_of_nonneg hPos hr.1, by linarith [hr.2, hc b]⟩
      have hS := contDiff_torusLift_slice hClosed.1
        (show (0 : ℝ) ∈ Icc 0 (c b : ℝ) from ⟨le_rfl, (c b).coe_nonneg⟩)
      apply Proofs.restart_isInitialClassFlow_of_smooth_slab S hκ
        ⟨NNReal.coe_pos.mpr (hcPos b), (hcShort b).trans (by norm_num)⟩ hClosed
      simpa only [As, Bs, hz, ite_false, add_zero] using isRepresentedBy_restartResponseTestDual
        (integrable_of_continuous_torus (continuous_of_continuous_comp_torusProj hS.continuous))
    · rw [hc b]
      exact IsCovHeatKernelCurv.comp_const_add S S.bracket (s b).coe_nonneg hq
    · rw [hc b]
      exact IsFundamentalSolOn.comp_const_add (s b).coe_nonneg hp
  let mapTime (p : X × ℝ × Torus2 × ℝ × Torus2) : X × ℝ × Torus2 × ℝ × Torus2 :=
    (p.1, (s p.1 : ℝ) + p.2.1, p.2.2.1, (s p.1 : ℝ) + p.2.2.2.1, p.2.2.2.2)
  have hs' : Measurable (fun p : X × ℝ × Torus2 × ℝ × Torus2 => (s p.1 : ℝ)) :=
    hs.coe_nnreal_real.comp measurable_fst
  have hmShift : Measurable mapTime := measurable_fst.prodMk
    ((hs'.add measurable_snd.fst).prodMk (measurable_snd.snd.fst.prodMk
      ((hs'.add measurable_snd.snd.snd.fst).prodMk measurable_snd.snd.snd.snd)))
  have hqm := hPrep.2.2.2.2.2.1 Prepared.q (Or.inl rfl)
  have hpm := hPrep.2.2.2.2.2.2
  obtain ⟨_, fH, _, uH, C, hC, hFull, hfH, huH, hId⟩ :=
    forecast_window_internal S ϰ hκ hκ' hχ hρ T hT _ _ _ _ hqm hpm hWin
  obtain ⟨fA, _, uA, _, D, hD, hFullShift, hfA, huA, hIdShift⟩ :=
    forecast_window_internal S ϰ hκ hκ' hχ hρ c hcm Bs As qs ps
      (hqm.comp hmShift) (hpm.comp hmShift) hWinShift
  let P := X × TestedWienerPath Noise
  let shift : P → P := forecast_shift_internal s
  have hShiftm : Measurable shift := forecast_shift_meas_internal hs
  let E := C ∩ shift ⁻¹' D
  have hE : MeasurableSet E := hC.inter (hD.preimage hShiftm)
  have hEFull : WienerFull.{uLaw, _, _, _} E := by
    intro Ω mΩ μ hProb 𝓕 W hW b
    obtain ⟨𝓕', _, hW'⟩ := roughJump_wiener_shift_internal hW (s b)
    filter_upwards [hFull μ 𝓕 W hW b, hFullShift μ 𝓕' _ hW' b] with sample hC' hD'
    refine ⟨hC', ?_⟩
    change forecast_shift_internal s (b, testedWienerPath W sample) ∈ D
    rwa [forecast_shift_eq_internal s b W sample
      ⟨hW.isDistribution_apply sample, hW.continuous sample⟩]
  let t' (b : X) := (t b : ℝ)
  have ht' : Measurable t' := ht.coe_nnreal_real
  have htPos (b : X) : 0 < t' b := NNReal.coe_pos.mpr (hData b).2.2.1
  have htShort (b : X) : t' b ≤ 1 := (hData b).2.2.2.1.trans (by norm_num)
  have hClosed (b : X) : IsYMFlowOn S (Icc 0 (t' b)) (Bp b) :=
    ((hData b).2.2.2.2.2.1).1.mono Icc_subset_Ici_self
  have hPos (b : X) : IsYMFlowOn S (Ioc 0 (t' b)) (Bp b) :=
    (hClosed b).mono Ioc_subset_Icc_self
  have hSmoothH (b : X) := (hData b).2.2.2.2.2.2.1
  let Hc (b : X) : C(Torus2, V) := ⟨H b,
    continuous_of_continuous_comp_torusProj (hSmoothH b).continuous⟩
  have hHcm : Measurable[mX, borel C(Torus2, V)] Hc := by
    borelize V C(Torus2, V)
    exact ContinuousMap.measurable_iff_eval.mpr fun y => (hEval y).2
  obtain ⟨q, _, p, hK, hKq, hKp⟩ := measurable_preparationKernels_internal S t' Bp ht'
    (fun b => ⟨htPos b, hPos b⟩) hBp
  let A₀ (i : P) := uA (shift i)
  let Z₀ (i : P) := uH i
  let H₀ (i : P) := torusContinuousTestDual (Hc i.1)
  have hA₀ (i : P) := (huA (shift i)).1
  have hZ₀ (i : P) := (huH i).2
  have hH₀ (i : P) : H₀ i ∈ negHolderSpace (-κ) := by
    let : CompleteSpace V := FiniteDimensional.complete ℝ V
    exact (isRepresentedBy_torusContinuousTestDual _).mem_negHolderSpace (neg_lt_zero.mpr hκ) _
  choose av hav using fun (i : P) =>
    (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc S hκ hκ' (htPos i.1)
      (htShort i.1) (hClosed i.1) (hA₀ i).1).1
  have hScalar (a : P → TestDual V) (ha : ∀ i, a i ∈ negHolderSpace (-κ)) :
      ∀ i, ∃ v, IsCovHeatPropagation (higgsAct S) κ (t' i.1) (Bp i.1) (a i) v := by
    intro i
    let B₀ : C(Torus2, Conn) := ⟨Bp i.1 0, continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice (hClosed i.1).1 ⟨le_rfl, (htPos i.1).le⟩).continuous⟩
    have hInit := Proofs.restart_isInitialClassFlow_of_smooth_slab S hκ
      ⟨htPos i.1, htShort i.1⟩ (hClosed i.1) (isRepresentedBy_torusContinuousTestDual B₀)
    obtain ⟨_, _, W, hW, _, hRep⟩ := hInit.1
    exact (existsUnique_isCovHeatPropagation S hκ hκ' (htPos i.1) (hPos i.1)
      ⟨W, hW, hRep⟩ hInit.2.1 hInit.2.2 (ha i)).1
  choose hv hhv using hScalar H₀ hH₀
  choose zv hzv using hScalar Z₀ fun i => (hZ₀ i).1
  obtain ⟨a, ham, haEq⟩ := forecast_eval_internal hκ hκ₂ (fun i : P => t' i.1)
    (fun i => q i.1) ((hKq q (Or.inl rfl)).comp (measurable_fst.fst.prodMk measurable_snd))
    (fun m i => fA m (shift i)) (fun m => (hfA m).1.comp hShiftm)
    A₀ av (fun i => (huA (shift i)).1.2) (by
      intro i τ hτ x
      obtain ⟨J, hJ, hEq, _, _⟩ := exists_curvatureKernel_closed_source_slice_bracket S
        (half_pos hτ.1) (half_lt_self hτ.1) hτ.2 (hClosed i.1) (hK i.1).1 x
      refine ⟨τ / 2, J, half_pos hτ.1, hJ, hEq, ?_⟩
      exact IsCovHeatPropagationCurv.apply_eq_pairKernel_sourceSlice (hClosed i.1) (hK i.1).1
        hκ hκ₂ (hav i) hτ.1 hτ.2 (fun y => forecast_source_limit_internal (half_pos hτ.1) hJ hEq y))
  have hKp' : Measurable[_, borel _] (fun z : P × ℝ × Torus2 × ℝ × Torus2 =>
      p z.1.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) :=
    hKp.comp (measurable_fst.fst.prodMk measurable_snd)
  have hScalarPair (a : P → TestDual V) (v : P → ℝ → Torus2 → V)
      (hv : ∀ i, IsCovHeatPropagation (higgsAct S) κ (t' i.1) (Bp i.1) (a i) (v i)) :
      ∀ i τ, τ ∈ Ioc 0 (t' i.1) → ∀ x, ∃ (r : ℝ) (J : ℝ → Torus2 → V →L[ℝ] V),
        0 < r ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => J z.1 (torusProj z.2))
          (Icc 0 r ×ˢ univ) ∧
        (∀ b ∈ Ioc 0 r, ∀ y, J b y = p i.1 b y τ x) ∧ v i τ x = pairKernel (a i) (J 0) := by
    intro i τ hτ x
    obtain ⟨J, hJ, hEq, _⟩ := exists_covHeatKernel_closed_source_joint (higgsAct S)
      S.inner_rhoStar_left (half_pos hτ.1) (half_lt_self hτ.1) hτ.2
      ((hClosed i.1).1.mono (prod_mono_left (Icc_subset_Icc_right hτ.2))) (hK i.1).2.2
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    let Jx (b : ℝ) (y : Torus2) := J b y (torusProj ξ)
    have hJx : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => Jx z.1 (torusProj z.2))
        (Icc 0 (τ / 2) ×ˢ univ) :=
      hJ.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
        (fun _ hz => ⟨hz.1, mem_univ _⟩)
    exact ⟨τ / 2, Jx, half_pos hτ.1, hJx, fun b hb y => hEq b hb y _,
      forecast_scalar_pair_internal S hκ hκ₁ (half_pos hτ.1) (half_lt_self hτ.1) hτ.2
        (hPos i.1) (hK i.1).2.2 (hv i) _ hJx (fun b hb y => hEq b hb y _)⟩
  have hConst (i : P) : Tendsto (fun _ : ℕ => negHolderNorm (-κ) (H₀ i - H₀ i)) atTop (𝓝 0) := by
    let : CompleteSpace V := FiniteDimensional.complete ℝ V
    have hZero : negHolderNorm (-κ) (0 : TestDual V) = 0 :=
      (negHolderNorm_eq_zero_iff (neg_lt_zero.mpr hκ)).2 rfl
    simp only [sub_self, hZero]
    exact tendsto_const_nhds
  obtain ⟨h, hhm, hhEq⟩ := forecast_eval_internal hκ hκ₂ (fun i : P => t' i.1)
    (fun i => p i.1) hKp' (fun _ i => Hc i.1) (fun _ => hHcm.comp measurable_fst)
    H₀ hv hConst (hScalarPair H₀ hv hhv)
  obtain ⟨z, hzm, hzEq⟩ := forecast_eval_internal hκ hκ₂ (fun i : P => t' i.1)
    (fun i => p i.1) hKp' fH (fun m => (hfH m).2)
    Z₀ zv (fun i => (hZ₀ i).2) (hScalarPair Z₀ zv hzv)
  let v (i : P) : TransferRows 𝔤 V := ⟨a i, h i, z i⟩
  have hvAll (i : P) : IsTransfer S κ (t' i.1) (Bp i.1) (H₀ i) (A₀ i) (Z₀ i) (v i) :=
    ⟨forecast_prop_congr_internal (hav i) (haEq i),
      forecast_prop_congr_internal (hhv i) (hhEq i),
      forecast_prop_congr_internal (hzv i) (hzEq i)⟩
  refine ⟨v, E, hE, hEFull, ?_, ?_⟩
  · intro K γ hγ
    let timeSpace (z : P × Torus2) : P × ℝ × Torus2 := (z.1, t' z.1.1, z.2)
    have htm : Measurable timeSpace := measurable_fst.prodMk
      ((ht'.comp measurable_fst.fst).prodMk measurable_snd)
    have hBm : Measurable[_, borel Conn] (fun z : P × Torus2 => Bp z.1.1 (t' z.1.1) z.2) :=
      hBp.comp (measurable_fst.fst.prodMk
        ((ht'.comp measurable_fst.fst).prodMk measurable_snd))
    have hHm : Measurable[_, borel V] (fun z : P × Torus2 => H z.1.1 z.2) :=
      by
        borelize V
        exact (measurable_uncurry_of_continuous_of_measurable (u := fun y b => H b y)
          (fun b => (Hc b).continuous) (fun y => (hEval y).2)).comp
          (measurable_snd.prodMk measurable_fst.fst)
    have hBsm (i : P) : ContDiff ℝ (⊤ : ℕ∞) (Bp i.1 (t' i.1) ∘ torusProj) :=
      contDiff_torusLift_slice (f := Bp i.1) (hClosed i.1).1 ⟨(htPos i.1).le, le_rfl⟩
    have haSm (i : P) : ContDiff ℝ (⊤ : ℕ∞) (a i (t' i.1) ∘ torusProj) :=
      contDiff_torusLift_slice (f := a i) (hvAll i).1.1.1 ⟨htPos i.1, le_rfl⟩
    exact forecast_observables_internal (X := P) S (fun i => t' i.1) (fun i => Bp i.1)
      (fun i => H i.1) v hBm hBsm hHm (ham.comp htm) haSm (hhm.comp htm) (hzm.comp htm)
      K γ hγ
  · intro b w hw i hi U Zc Q Z hL hS
    have hzId := (hId b w hw hi.1 U Z hL).2
    let W : Unit → ℝ → TestDual Noise := fun _ r => w ((s b : ℝ) + r) - w (s b)
    have hshift : shift i = (b, testedWienerPath W ()) :=
      forecast_shift_eq_internal s b (fun _ : Unit => w) () hw
    have hshiftMem : (b, testedWienerPath W ()) ∈ D := by
      have h : shift i ∈ D := hi.2
      rwa [hshift] at h
    have hS' : IsLinearLimit ϰ (c b) χ ρ (qs b) (ps b) (W ()) Zc Q := by
      simpa only [hc b] using hS
    have haId := (hIdShift b (W ()) (forecast_shift_regular_internal (s b) hw)
      hshiftMem Zc Q hS').1
    have hAId : A₀ i = Zc ((T b : ℝ) - s b) := by
      simpa only [A₀, hshift, hc b] using haId
    have hZId : Z₀ i = Z (T b) := hzId
    refine ⟨H₀ i, isRepresentedBy_torusContinuousTestDual (Hc b), ?_⟩
    rw [← hAId, ← hZId]
    exact hvAll i

end YangMillsGlobal

end
