/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryPreparationSelection
public import YangMillsGlobal.Global.OrdinaryRestartResponse

import YangMillsGlobal.Global.MeasurableRestartState
import YangMillsGlobal.Global.MeasurableSmoothFlow
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Global.OrdinaryCertificateClosure
import YangMillsGlobal.Global.OrdinaryClosedStep
import YangMillsGlobal.Global.OrdinaryRestartCausalKernel
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.InvNorm.GaugeInvNormMeasurability
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Measurable path and endpoint assembly for the ordinary restart -/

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

/-- Internal (#100; C5 interface). The concrete path and least-index endpoint on the tested
path space. -/
@[expose] def ordinaryCloseAndSelect_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ χ ∈ dyadicCutoffClass,
  ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ γ₁ : ℝ in 𝓝[>] 4,
  ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ δ > (0 : ℝ),
  ∀ ρ ∈ mollifierClass, ∀ Krough > (0 : ℝ),
  ∀ (d : RestartState S ϰ a ε δ γ₀ → Prepared S)
    (Bext : RestartState S ϰ a ε δ γ₀ → ℝ → Torus2 → Conn),
    MeasurablePreparation S d Bext →
    (∀ φ, Measurable[_, borel V] (fun b => (d b).Hrough φ)) →
    (∀ b, let T := stateCap S ϰ a ε δ γ₀ b
      IsCapPreparation S C₀ ϰ T b.val.1 (d b) (Bext b) ∧
      PreparedSlabBounds S C₀ ϰ a γ₀ T b.val.1 (d b) ∧
      HasIterationWitness S C₀ ϰ a Krough T b.val.1 (d b)) →
    ∃ (M : RestartMaps S ϰ a ε δ γ₀)
      (E : Set (RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise)),
      M.plan = d ∧ M.continuation = Bext ∧ M.IsCausal ∧ M.IsPathMeasurable ∧
      MeasurableSet E ∧ WienerFull.{uLaw, _, _, _} E ∧
      ∀ b (w : ℝ → TestDual Noise), RegularNoisePath w →
        let i := (b, testedWienerPath (fun _ : Unit => w) ())
        let T := stateCap S ϰ a ε δ γ₀ b
        let τ := M.duration i
        let u := M.path i
        i ∈ E → 0 < τ ∧ τ ≤ T ∧ τ = ordinaryLifetime S ϰ T χ ρ (d b) (Bext b) w ∧
          certifiedAt S ϰ T τ χ ρ (d b) (Bext b) w ∧
          PathwiseLinearFacts S ϰ τ χ ρ (d b) w ∧ IsClosedStep S ϰ τ χ ρ (d b) w u ∧
          (M.next i).val.1 = u.state τ ∧
          IsLeast (endpointIndices S ϰ a ε δ γ₀ γ₁ (u.state τ)) (M.next i).val.2

section Maps

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ γ₁ : ℝ}

local notation "State" => RestartState S ϰ a ε δ γ₀
local notation "Input" => State × TestedWienerPath Noise
local notation "Timed" => ℝ≥0 × Input

/-- Internal (#100; C5 interface). A measurable preparation with a positive cap supplies
evaluation measurability of both scales in the cap. -/
theorem ordinaryRestart_measurableCap_internal
    {d : State → Prepared S} {Bext : State → ℝ → Torus2 → Conn}
    (hd : MeasurablePreparation S d Bext)
    (hp : ∀ b, IsPrepared S ϰ (stateCap S ϰ a ε δ γ₀ b) b.val.1 (d b)) :
    Measurable (stateCap S ϰ a ε δ γ₀) := by
  classical
  by_cases he : Nonempty State
  · let b := Classical.choice he
    have hpos : 0 < (stateCap S ϰ a ε δ γ₀ b : ℝ) := by
      obtain ⟨_, _, _, _, _, _, _, _, hFlow, _⟩ := hp b
      exact hFlow.1.1
    have hε : 0 ≤ ε := by
      by_contra! hneg
      have hle : (stateCap S ϰ a ε δ γ₀ b : ℝ) ≤ (ENNReal.ofReal ε).toReal := by
        rw [stateCap, capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
        apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
        exact ((min_le_left ..).trans (min_le_left ..)).trans
          (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ (rOf ϰ) γ₀ _ _)
      rw [ENNReal.ofReal_eq_zero.mpr hneg.le, ENNReal.toReal_zero] at hle
      exact hpos.not_ge hle
    let z (x : State) := x.val.1
    let K (x : State) := x.val.2
    let : MeasurableSpace Conn := borel Conn
    let : MeasurableSpace V := borel V
    have hcoords : Measurable
        (fun x : State => (K x, (z x).Aplus, (z x).Hplus,
          (fun φ : testFunctions => (z x).Aminus φ),
          (fun φ : testFunctions => (z x).Hminus φ))) :=
      Measurable.of_comap_le le_rfl
    have hA y : Measurable[_, borel Conn] (fun x : State => (z x).Aplus y) :=
      (measurable_pi_apply y).comp hcoords.snd.fst
    have hH y : Measurable[_, borel V] (fun x : State => (z x).Hplus y) :=
      (measurable_pi_apply y).comp hcoords.snd.snd.fst
    have h1 := measurable_timeScale1_internal S ε δ (rOf ϰ) γ₀
      (fun x : State => (z x).Aplus) (fun x : State => (z x).Hplus)
      (fun x => x.property.2.1) (fun x => x.property.2.2.1) hA hH
    have hflow (x : State) : IsSmoothYMFlowFrom S (z x).Aplus (d x).Bplus := by
      obtain ⟨_, _, _, _, hf, _⟩ := hp x
      exact hf
    have h2 := measurable_timeScale2_of_smooth_family_internal S ε hε
      (fun x : State => (z x).Aplus) (fun x : State => (d x).Bplus) hflow
      (hd.2.1 _ (Or.inl rfl))
    exact measurable_capOf_of_timeScales_internal S ε δ (rOf ϰ) γ₀ _ _ K h1 h2 hcoords.fst
  · let : IsEmpty State := not_nonempty_iff.mp he
    intro s _hs
    exact (show stateCap S ϰ a ε δ γ₀ ⁻¹' s = ∅ from Set.ext fun x => isEmptyElim x) ▸
      MeasurableSet.empty

/-- Internal (#100; C5 interface). Subtract the smooth preparation fields from the full
tested solution to obtain the restart split. -/
@[expose] noncomputable def ordinaryRestartPath_internal
    (d : State → Prepared S) (A U : ℝ≥0 → Input → TestDual Conn)
    (H Z : ℝ≥0 → Input → TestDual V) (p : Input) : StepPath S where
  A t := A (Real.toNNReal t) p
  H t := H (Real.toNNReal t) p
  U t := U (Real.toNNReal t) p
  Z t := Z (Real.toNNReal t) p
  state t :=
    let b := (d p.1).B t + (d p.1).C t
    let h := (d p.1).H t
    ⟨b, h, A (Real.toNNReal t) p - restartResponseTestDual b,
      H (Real.toNNReal t) p - restartResponseTestDual h⟩

/-- Internal (#100; C5 interface). Measured prefix fields give a measured prefix path, with
joint evaluations of the smooth part of its restart split. -/
theorem ordinaryRestartPath_measurable_internal
    {d : State → Prepared S} {Bext : State → ℝ → Torus2 → Conn}
    {A U : ℝ≥0 → Input → TestDual Conn} {H Z : ℝ≥0 → Input → TestDual V}
    (hd : MeasurablePreparation S d Bext)
    (hFields : ∀ φ,
      Measurable[_, borel Conn] (fun y : Timed => A y.1 y.2 φ) ∧
      Measurable[_, borel V] (fun y : Timed => H y.1 y.2 φ) ∧
      Measurable[_, borel Conn] (fun y : Timed => U y.1 y.2 φ) ∧
      Measurable[_, borel V] (fun y : Timed => Z y.1 y.2 φ))
    (hPrefix : ∀ b x x' (t : ℝ≥0),
      (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ t → x i = x' i) →
      A t (b, x) = A t (b, x') ∧ H t (b, x) = H t (b, x') ∧
      U t (b, x) = U t (b, x') ∧ Z t (b, x) = Z t (b, x'))
    (D : Input → ℝ≥0) (N : Input → State) :
    let M : RestartMaps S ϰ a ε δ γ₀ :=
      ⟨d, Bext, D, ordinaryRestartPath_internal d A U H Z, N⟩
    M.IsPathMeasurable ∧
      Measurable[_, borel Conn]
        (fun p : Timed × Torus2 => ((M.path p.1.2).state p.1.1).Aplus p.2) ∧
      Measurable[_, borel V]
        (fun p : Timed × Torus2 => ((M.path p.1.2).state p.1.1).Hplus p.2) := by
  let : MeasurableSpace Conn := borel Conn
  let : MeasurableSpace V := borel V
  let : BorelSpace Conn := ⟨rfl⟩
  let : BorelSpace V := ⟨rfl⟩
  let pack (p : Timed × Torus2) : State × ℝ × Torus2 := (p.1.2.1, p.1.1, p.2)
  have hpack : Measurable pack := measurable_fst.snd.fst.prodMk
    ((NNReal.continuous_coe.measurable.comp measurable_fst.fst).prodMk measurable_snd)
  have hB := (hd.2.1 Prepared.B (Or.inr (Or.inl rfl))).comp hpack
  have hC := (hd.2.1 Prepared.C (Or.inr (Or.inr rfl))).comp hpack
  have hBplus : Measurable[_, borel Conn]
      (fun p : Timed × Torus2 => ((d p.1.2.1).B p.1.1 + (d p.1.2.1).C p.1.1) p.2) :=
    hB.add hC
  have hHplus : Measurable[_, borel V]
      (fun p : Timed × Torus2 => (d p.1.2.1).H p.1.1 p.2) := hd.2.2.1.comp hpack
  refine ⟨⟨?_, ?_, ?_⟩, hBplus, hHplus⟩
  · intro φ X hX
    rcases hX with rfl | rfl | rfl
    · simpa only [ordinaryRestartPath_internal, Real.toNNReal_coe] using (hFields φ).1
    · simpa only [ordinaryRestartPath_internal, Real.toNNReal_coe] using (hFields φ).2.2.1
    · simp only [ordinaryRestartPath_internal, Real.toNNReal_coe, LinearMap.sub_apply]
      exact (hFields φ).1.sub (measurable_restartResponseTestDual
        (F := fun y : Timed => (d y.2.1).B y.1 + (d y.2.1).C y.1) hBplus φ)
  · intro φ X hX
    rcases hX with rfl | rfl | rfl
    · simpa only [ordinaryRestartPath_internal, Real.toNNReal_coe] using (hFields φ).2.1
    · simpa only [ordinaryRestartPath_internal, Real.toNNReal_coe] using (hFields φ).2.2.2
    · simp only [ordinaryRestartPath_internal, Real.toNNReal_coe, LinearMap.sub_apply]
      exact (hFields φ).2.1.sub (measurable_restartResponseTestDual
        (F := fun y : Timed => (d y.2.1).H y.1) hHplus φ)
  · intro b x x' t hagree
    obtain ⟨hA, hH, hU, hZ⟩ := hPrefix b x x' t hagree
    simp [ordinaryRestartPath_internal, hA, hH, hU, hZ]

/-- Internal (#100; C5 interface). Package a split with its first successful index. -/
private noncomputable def ordinaryIndexedEndpoint_internal (γ₁ : ℝ) (z : Split 𝔤 V)
    {enabled : Prop} (h : ∃ k, enabled ∧ k ∈ endpointIndices S ϰ a ε δ γ₀ γ₁ z) : State :=
  open Classical in ⟨(z, Nat.find h), (Nat.find_spec h).2.1⟩

/-- Internal (#100; C5 interface). Read the least successful endpoint index and use the incoming
state when the endpoint has no admissible index. -/
private noncomputable def ordinaryNextState_internal (γ₁ : ℝ)
    (b : State) (z : Split 𝔤 V) (enabled : Prop) : State :=
  open Classical in
  if h : ∃ k, enabled ∧ k ∈ endpointIndices S ϰ a ε δ γ₀ γ₁ z then
    ordinaryIndexedEndpoint_internal γ₁ z h
  else b

/-- Internal (#100; C5 interface). On a successful endpoint the selector has the required split
and its index is least. -/
private theorem ordinaryNextState_isLeast_internal {b : State} {z : Split 𝔤 V}
    {enabled : Prop} (henabled : enabled)
    (h : (endpointIndices S ϰ a ε δ γ₀ γ₁ z).Nonempty) :
    (ordinaryNextState_internal γ₁ b z enabled).val.1 = z ∧
      IsLeast (endpointIndices S ϰ a ε δ γ₀ γ₁ z)
        (ordinaryNextState_internal γ₁ b z enabled).val.2 := by
  classical
  have hex : ∃ k, enabled ∧ k ∈ endpointIndices S ϰ a ε δ γ₀ γ₁ z :=
    h.imp fun _ hk => ⟨henabled, hk⟩
  rw [ordinaryNextState_internal, dite_eq_left hex]
  exact ⟨rfl, (Nat.find_spec hex).2, fun k hk => Nat.find_min' hex ⟨henabled, hk⟩⟩

/-- Internal (#100; C5 interface). Measured index tests give a measured next state with
incoming-state fallback. -/
private theorem measurable_ordinaryNextState_internal {X : Type*} [MeasurableSpace X]
    {b : X → State} {z : X → Split 𝔤 V} {enabled : X → Prop} (hb : Measurable b)
    (hS : ∀ y, Measurable[_, borel Conn] (fun x => (z x).Aplus y) ∧
      Measurable[_, borel V] (fun x => (z x).Hplus y))
    (hR : ∀ φ, Measurable[_, borel Conn] (fun x => (z x).Aminus φ) ∧
      Measurable[_, borel V] (fun x => (z x).Hminus φ))
    (htest : ∀ k, MeasurableSet {x | enabled x ∧ k ∈ endpointIndices S ϰ a ε δ γ₀ γ₁ (z x)}) :
    Measurable (fun x => ordinaryNextState_internal γ₁ (b x) (z x) (enabled x)) := by
  classical
  let : MeasurableSpace Conn := borel Conn
  let : MeasurableSpace V := borel V
  let tests (k : ℕ) : Set X := {x | enabled x ∧ k ∈ endpointIndices S ϰ a ε δ γ₀ γ₁ (z x)}
  let valid : Set X := ⋃ k, tests k
  have hv : MeasurableSet valid := MeasurableSet.iUnion htest
  let first (x : X) : ℕ :=
    if h : ∃ k, x ∈ tests k then Nat.find h else 0
  have hfirst : Measurable first := by
    apply measurable_to_countable'
    intro k
    have heq : first ⁻¹' {k} =
        (tests k \ ⋃ (j : ℕ) (_ : j < k), tests j) ∪ if k = 0 then validᶜ else ∅ := by
      ext x
      by_cases hx : ∃ j, x ∈ tests j
      · have hvalid : x ∈ valid := mem_iUnion.mpr hx
        by_cases hk : k = 0 <;>
          simp [first, hx, hk, Nat.find_eq_iff, hvalid, not_exists]
      · have hvalid : x ∉ valid := fun hh => hx (mem_iUnion.mp hh)
        have htestk : x ∉ tests k := fun hh => hx ⟨k, hh⟩
        by_cases hk : k = 0 <;> simp [first, hx, hk, eq_comm, hvalid, htestk]
    rw [heq]
    refine ((htest k).diff ((finite_Iio k).measurableSet_biUnion fun j _ => htest j)).union ?_
    split
    · exact hv.compl
    · exact MeasurableSet.empty
  let coords (s : State) :=
    (s.val.2, s.val.1.Aplus, s.val.1.Hplus, (fun φ : testFunctions => s.val.1.Aminus φ),
      (fun φ : testFunctions => s.val.1.Hminus φ))
  change @Measurable X State _ (MeasurableSpace.comap coords inferInstance) _
  rw [measurable_comap_iff]
  let out (x : X) :=
    (first x, (z x).Aplus, (z x).Hplus, (fun φ : testFunctions => (z x).Aminus φ),
      (fun φ : testFunctions => (z x).Hminus φ))
  have hout : Measurable out := hfirst.prodMk
    ((Measurable.of_eval fun y => (hS y).1).prodMk
      ((Measurable.of_eval fun y => (hS y).2).prodMk
        ((Measurable.of_eval fun φ => (hR φ).1).prodMk
          (Measurable.of_eval fun φ => (hR φ).2))))
  have hcoord : Measurable coords := Measurable.of_comap_le le_rfl
  have heq : coords ∘ (fun x => ordinaryNextState_internal γ₁ (b x) (z x) (enabled x)) =
      valid.piecewise out (coords ∘ b) := by
    funext x
    by_cases hx : x ∈ valid
    · have hs : ∃ j, x ∈ tests j := mem_iUnion.mp hx
      have hz : ∃ k, enabled x ∧ k ∈ endpointIndices S ϰ a ε δ γ₀ γ₁ (z x) := hs
      rw [piecewise_eq_of_mem _ _ _ hx, Function.comp_apply, ordinaryNextState_internal,
        dite_eq_left hz]
      simp only [ordinaryIndexedEndpoint_internal, out, coords, first, dite_eq_left hs]
    · have hs : ¬ ∃ j, x ∈ tests j := fun h => hx (mem_iUnion.mpr h)
      have hz : ¬ ∃ k, enabled x ∧ k ∈ endpointIndices S ϰ a ε δ γ₀ γ₁ (z x) := hs
      rw [piecewise_eq_of_notMem _ _ _ hx]
      simp only [Function.comp_apply, ordinaryNextState_internal, dite_eq_right hz]
  rw [heq]
  exact hout.piecewise hv (hcoord.comp hb)

/-- Internal (#100; C5 interface). A measured causal restart path and measured index tests
determine the endpoint map at a strictly causal duration. -/
theorem ordinaryRestart_endpointMap_internal
    (d : State → Prepared S) (Bext : State → ℝ → Torus2 → Conn)
    (D : Input → ℝ≥0) (u : Input → StepPath S) (enabled : State → ℝ≥0 → Prop)
    (hD : Measurable D)
    (hStrict : ∀ b x x' (r : ℝ≥0),
      (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ r → x i = x' i) →
      D (b, x) < r → D (b, x') < r)
    (hPath : (⟨d, Bext, D, u, Prod.fst⟩ : RestartMaps S ϰ a ε δ γ₀).IsPathMeasurable)
    (hSmooth : ∀ y, Measurable[_, borel Conn] (fun p => ((u p).state (D p)).Aplus y) ∧
      Measurable[_, borel V] (fun p => ((u p).state (D p)).Hplus y))
    (hTests : ∀ k, MeasurableSet
      {p | enabled p.1 (D p) ∧ k ∈ endpointIndices S ϰ a ε δ γ₀ γ₁ ((u p).state (D p))}) :
    ∃ M : RestartMaps S ϰ a ε δ γ₀,
      M.plan = d ∧ M.continuation = Bext ∧ M.duration = D ∧ M.path = u ∧
      M.IsCausal ∧ M.IsPathMeasurable ∧
      ∀ p, enabled p.1 (D p) →
        (endpointIndices S ϰ a ε δ γ₀ γ₁ ((u p).state (D p))).Nonempty →
        (M.next p).val.1 = (u p).state (D p) ∧
        IsLeast (endpointIndices S ϰ a ε δ γ₀ γ₁ ((u p).state (D p))) (M.next p).val.2 := by
  let N (p : Input) := ordinaryNextState_internal γ₁ p.1 ((u p).state (D p)) (enabled p.1 (D p))
  have hR (φ : testFunctions) :
      Measurable[_, borel Conn] (fun p => ((u p).state (D p)).Aminus φ) ∧
      Measurable[_, borel V] (fun p => ((u p).state (D p)).Hminus φ) :=
    ⟨(hPath.1 φ _ (Or.inr (Or.inr rfl))).comp (hD.prodMk measurable_id),
      (hPath.2.1 φ _ (Or.inr (Or.inr rfl))).comp (hD.prodMk measurable_id)⟩
  have hN : Measurable N :=
    measurable_ordinaryNextState_internal measurable_fst hSmooth hR hTests
  refine ⟨⟨d, Bext, D, u, N⟩, rfl, rfl, rfl, rfl, ⟨hD, hN, ?_⟩, hPath, ?_⟩
  · intro b x x' r hagree hlt
    refine ⟨hStrict b x x' r hagree hlt, ?_⟩
    dsimp only [N]
    rw [eq_of_lt_of_strictCausal hStrict hagree hlt]
    have hs := (hPath.2.2 b x x' _ (fun i hi => hagree i (hi.trans hlt.le))).2.2.2.2
    rw [hs]
  · intro p he hp
    exact ordinaryNextState_isLeast_internal he hp

end Maps

section Identification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Internal (#100; C5 interface). Negative Hölder continuity only depends on the values
on the slab. -/
private theorem closePath_continuous_congr_internal {α : ℝ} {I : Set ℝ}
    {f g : ℝ → TestDual E} (he : EqOn f g I) (h : IsContNegHolderOn α I f) :
    IsContNegHolderOn α I g := by
  refine ⟨fun t ht => he ht ▸ h.1 t ht, ?_⟩
  intro t ht
  apply (h.2 t ht).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [he hs, he ht]

/-- Internal (#100; C5 interface). Uniform negative Hölder convergence only tests the limit
on the slab. -/
private theorem closePath_limit_congr_internal {α : ℝ} {I : Set ℝ}
    {F : ℕ → ℝ → TestDual E} {f g : ℝ → TestDual E}
    (he : EqOn f g I) (h : TendstoNegHolderUniformlyOn α I F f atTop) :
    TendstoNegHolderUniformlyOn α I F g atTop := by
  unfold TendstoNegHolderUniformlyOn at *
  refine h.congr fun m => ?_
  congr 1
  funext t
  exact iSup_congr fun ht => by rw [he ht]

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

local notation "State" => RestartState S ϰ a ε δ γ₀
local notation "Input" => State × TestedWienerPath Noise

/-- Internal (#100; C5 interface). Identification of the four tested limits on the closed
slab transfers the closed-step property to the constructed path. -/
theorem ordinaryRestartPath_closed_internal {d : State → Prepared S}
    {A U : ℝ≥0 → Input → TestDual Conn} {H Z : ℝ≥0 → Input → TestDual V}
    {p : Input} {τ : ℝ} {χ ρ : ℝ → ℝ} {w : ℝ → TestDual Noise}
    {v : StepPath S} (hv : IsClosedStep S ϰ τ χ ρ (d p.1) w v) (hτ : 0 ≤ τ)
    (hSmooth : ∀ t ∈ Ioc 0 τ, Integrable ((d p.1).B t + (d p.1).C t) ∧
      Integrable ((d p.1).H t))
    (hEq : ∀ t ∈ Icc 0 τ,
      A (Real.toNNReal t) p = v.A t ∧ H (Real.toNNReal t) p = v.H t ∧
      U (Real.toNNReal t) p = v.U t ∧ Z (Real.toNNReal t) p = v.Z t) :
    IsClosedStep S ϰ τ χ ρ (d p.1) w (ordinaryRestartPath_internal d A U H Z p) := by
  let u := ordinaryRestartPath_internal d A U H Z p
  have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ⟩
  have hA : EqOn v.A u.A (Icc 0 τ) := fun t ht => (hEq t ht).1.symm
  have hH : EqOn v.H u.H (Icc 0 τ) := fun t ht => (hEq t ht).2.1.symm
  have hU : EqOn v.U u.U (Icc 0 τ) := fun t ht => (hEq t ht).2.2.1.symm
  have hZ : EqOn v.Z u.Z (Icc 0 τ) := fun t ht => (hEq t ht).2.2.2.symm
  obtain ⟨hInit, hA0, hH0, hAc, hHc, hLimit, hLinear, _⟩ := hv
  refine ⟨hInit, (hA h0).symm.trans hA0, (hH h0).symm.trans hH0,
    closePath_continuous_congr_internal hA hAc,
    closePath_continuous_congr_internal hH hHc, ?_, ?_, ?_⟩
  · intro B hB q hq K hK
    obtain ⟨hNoise, hSol⟩ := hLimit B hB q hq K hK
    refine ⟨hNoise, fun ξ ζ hξζ => ?_⟩
    obtain ⟨hExists, hConverge⟩ := hSol ξ ζ hξζ
    refine ⟨hExists, fun Am Hm hm F G hRep => ?_⟩
    obtain ⟨hF, hG⟩ := hConverge Am Hm hm F G hRep
    exact ⟨closePath_limit_congr_internal (hA.mono Ioc_subset_Icc_self) hF,
      closePath_limit_congr_internal (hH.mono Ioc_subset_Icc_self) hG⟩
  · obtain ⟨hUc, hU0, hZc, hZ0, F, G, hRep, hF, hG⟩ := hLinear
    exact ⟨closePath_continuous_congr_internal hU hUc, (hU h0).symm.trans hU0,
      closePath_continuous_congr_internal hZ hZc, (hZ h0).symm.trans hZ0,
      F, G, hRep, closePath_limit_congr_internal hU hF, closePath_limit_congr_internal hZ hG⟩
  · intro t ht
    obtain ⟨hb, hh⟩ := hSmooth t ht
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simpa only [ordinaryRestartPath_internal, sub_sub_cancel] using
        isRepresentedBy_restartResponseTestDual hb
    · simpa only [ordinaryRestartPath_internal, sub_sub_cancel] using
        isRepresentedBy_restartResponseTestDual hh

end Identification

/-- Internal (#100; C5 interface). Restrict the weak preparation budgets to an accepted
positive horizon in the range of the closed-step theorem. -/
theorem ordinaryRestart_closedStepAtSmallCap_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      ∀ χ ∈ dyadicCutoffClass, ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128),
      ∀ {a : ℝ} {cap τ : ℝ≥0} {ρ : ℝ → ℝ} {z : Split 𝔤 V} {d : Prepared S}
        {Bext : ℝ → Torus2 → Conn} {w : ℝ → TestDual Noise},
        0 < τ → τ ≤ cap → (cap : ℝ) ≤ T₀ → ρ ∈ mollifierClass →
        IsPrepared S ϰ cap z d → PreparedSlabBounds S C₀ ϰ a γ₀ cap z d →
        PathwiseLinearFacts S ϰ τ χ ρ d w → certifiedAt S ϰ cap τ χ ρ d Bext w →
        ∃ v : StepPath S, IsClosedStep S ϰ τ χ ρ d w v := by
  have hH8 := exists_closedOrdinaryStep_of_certificate_internal_thm S
  unfold exists_closedOrdinaryStep_of_certificate_internal at hH8
  filter_upwards [hH8, eventually_ge_atTop (0 : ℝ)] with C₀ hH8 hC₀
  filter_upwards [hH8, (self_mem_nhdsWithin : ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, 2 < γ₀)] with γ₀ hH8 hγ₀
  filter_upwards [hH8, (self_mem_nhdsWithin : ∀ᶠ ϰ : ℝ in 𝓝[>] 0, 0 < ϰ)] with ϰ hH8 hϰ
  intro χ hχ
  obtain ⟨T₀, hT₀, hClose⟩ := hH8 χ hχ
  refine ⟨T₀, hT₀, ?_⟩
  intro a cap τ ρ z d Bext w hτ hτcap hT hρ hp hSlab hFacts hCert
  have hτreal : 0 < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have hle : (τ : ℝ) ≤ (cap : ℝ) := NNReal.coe_le_coe.mpr hτcap
  have hγpos : 0 ≤ γ₀ := (by norm_num : (0 : ℝ) ≤ 2).trans hγ₀.le
  obtain ⟨hInit, hLoss, hSplit, hHiggs, _⟩ := hSlab
  have hWeight : roughDataWeightOf ϰ ≤ 1 := by
    change 2 * kappaOf ϰ ≤ 1
    linarith only [hp.exponents_internal.2.1]
  have hLossτ : lossFactor S C₀ ϰ τ d.B ≤ ENNReal.ofReal ((τ : ℝ) ^ (-deltaLossOf ϰ)) :=
    ((lossFactor_mono_time S hC₀ hWeight d.B hle).trans hLoss).trans
      (ENNReal.ofReal_le_ofReal (AdmissibleRestart.rpow_neg_le_rpow_neg_of_le hτreal hle
        (pow_nonneg hϰ.le _)))
  refine hClose hτ hτcap hT hρ hp (hInit.mono_horizon hτreal hle) hLossτ hSplit ?_ hFacts hCert
  exact ((max_le_max le_rfl
    (covHolderNorm_le_of_horizon_le (higgsAct S) hle d.B d.Hrough)).trans hHiggs).trans
      (ENNReal.ofReal_le_ofReal (AdmissibleRestart.rpow_neg_le_rpow_neg_of_le hτreal hle
        (inv_nonneg.mpr hγpos)))

section Limits

/-- Internal (#100; C5 interface). The zero distribution has zero negative Hölder norm. -/
private theorem closePath_negHolderNorm_zero_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ} (hα : α < 0) :
    negHolderNorm (E := E) α 0 = 0 := by
  have hb := (isRepresentedBy_torusContinuousTestDual (0 : C(Torus2, E))).negHolderNorm_le hα 0
  exact le_antisymm (by simpa only [map_zero, norm_zero, ENNReal.ofReal_zero] using hb) zero_le

/-- Internal (#100; C5 interface). A sequence of tested, jointly measurable prefix fields. -/
structure OrdinaryTestedCutoffs_internal (S : YMHSetting n 𝔤 V) (ϰ a ε δ γ₀ : ℝ) where
  conn : ℕ → ℝ≥0 → RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise → TestDual Conn
  higgs : ℕ → ℝ≥0 → RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise → TestDual V
  measurable_eval : ∀ m φ,
    Measurable[_, borel Conn]
      (fun y : ℝ≥0 × (RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise) => conn m y.1 y.2 φ) ∧
    Measurable[_, borel V]
      (fun y : ℝ≥0 × (RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise) => higgs m y.1 y.2 φ)
  agrees_on_prefix : ∀ b x x' (t : ℝ≥0),
    (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ t → x i = x' i) →
    ∀ m, conn m t (b, x) = conn m t (b, x') ∧ higgs m t (b, x) = higgs m t (b, x')

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

local notation "State" => RestartState S ϰ a ε δ γ₀
local notation "Input" => State × TestedWienerPath Noise
local notation "Timed" => ℝ≥0 × Input

/-- Internal (#100; C5 interface). Both cutoff families converge to the corresponding
fields of a candidate closed step at a specified time. -/
@[expose] def OrdinaryTestedCutoffs_internal.ConvergesAt
    (F L : OrdinaryTestedCutoffs_internal S ϰ a ε δ γ₀)
    (p : Input) (t : ℝ≥0) (v : StepPath S) : Prop :=
  Tendsto (fun m => negHolderNorm (-kappaOf ϰ) (F.conn m t p - v.A t)) atTop (𝓝 0) ∧
  Tendsto (fun m => negHolderNorm (-kappaOf ϰ) (F.higgs m t p - v.H t)) atTop (𝓝 0) ∧
  Tendsto (fun m => negHolderNorm (-kappaOf ϰ) (L.conn m t p - v.U t)) atTop (𝓝 0) ∧
  Tendsto (fun m => negHolderNorm (-kappaOf ϰ) (L.higgs m t p - v.Z t)) atTop (𝓝 0)

/-- Internal (#100; C5 interface). Actual tested cutoff solutions converge pointwise
to the corresponding fields of any closed step with the same data. -/
theorem ordinaryRestart_solutionCutoffs_tendsto_internal {χ ρ : ℝ → ℝ}
    {d : Prepared S} {w : ℝ → TestDual Noise} {τ : ℝ≥0} {p : Input}
    {v : StepPath S} (hv : IsClosedStep S ϰ τ χ ρ d w v) (hκ : 0 < kappaOf ϰ)
    (hB : IsInitialClassFlow S (kappaOf ϰ) τ d.A₀ d.B)
    (hq : IsCovHeatKernelCurv S S.bracket τ d.B d.q)
    (hp : IsCovHeatKernel (higgsAct S) τ d.B d.p)
    (F : OrdinaryTestedCutoffs_internal S ϰ a ε δ γ₀)
    (h0 : ∀ m, F.conn m 0 p = d.A₀ ∧ F.higgs m 0 p = d.H₀)
    (hCutoffs : ∀ m : ℕ, ∃ ξ ζ A H,
      let εm := (2 : ℝ) ^ (-(m : ℤ))
      IsNoiseApprox ρ εm τ d.q (fun t => noiseConn (w t)) ξ ∧
      IsNoiseApprox ρ εm τ d.p (fun t => noiseHiggs (w t)) ζ ∧
      IsSYMHEpsSol S (kappaOf ϰ) τ d.A₀ d.H₀ d.B (renormA S ρ εm) (renormPhi S ρ εm) ξ ζ A H ∧
      ∀ t : ℝ≥0, 0 < t → t ≤ τ →
        IsRepresentedBy (F.conn m t p) (A t) ∧ IsRepresentedBy (F.higgs m t p) (H t)) :
    ∀ t : ℝ≥0, t ≤ τ →
      Tendsto (fun m => negHolderNorm (-kappaOf ϰ) (F.conn m t p - v.A t)) atTop (𝓝 0) ∧
      Tendsto (fun m => negHolderNorm (-kappaOf ϰ) (F.higgs m t p - v.H t)) atTop (𝓝 0) := by
  classical
  obtain ⟨_, hA0, hH0, _, _, hLimit, _, _⟩ := hv
  choose ξ ζ A H hξ hζ hSol hRep using hCutoffs
  obtain ⟨hLA, hLH⟩ := (hLimit d.B hB d.q hq d.p hp).2 ξ ζ (fun m => ⟨hξ m, hζ m⟩) |>.2
    A H hSol (fun m t => F.conn m (Real.toNNReal t) p)
      (fun m t => F.higgs m (Real.toNNReal t) p) (by
        intro m t ht
        simpa only [Real.coe_toNNReal t ht.1.le] using
          hRep m (Real.toNNReal t) (Real.toNNReal_pos.mpr ht.1)
            (Real.toNNReal_le_iff_le_coe.mpr ht.2))
  intro t ht
  by_cases hzero : t = 0
  · have hα := neg_lt_zero.mpr hκ
    simp only [hzero, NNReal.coe_zero, hA0, hH0, (h0 _).1, (h0 _).2, sub_self,
      closePath_negHolderNorm_zero_internal hα,
      tendsto_const_nhds, and_self]
  · have htime : (t : ℝ) ∈ Ioc 0 (τ : ℝ) :=
      ⟨NNReal.coe_pos.mpr (bot_lt_iff_ne_bot.mpr hzero), NNReal.coe_le_coe.mpr ht⟩
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLA
        (fun _ => zero_le)
        (fun _ => le_iSup₂_of_le t htime (by simp only [Real.toNNReal_coe, le_rfl])),
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLH
        (fun _ => zero_le)
        (fun _ => le_iSup₂_of_le t htime (by simp only [Real.toNNReal_coe, le_rfl]))⟩

/-- Internal (#100; C5 interface). The jointly measurable causal linear cutoff family agrees
with every shorter-slab linear limit on the common response event. -/
theorem ordinaryRestart_linearCutoffs_internal {χ ρ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1)
    (d : State → Prepared S) (Bext : State → ℝ → Torus2 → Conn)
    (hd : MeasurablePreparation S d Bext) (hcap : Measurable (stateCap S ϰ a ε δ γ₀))
    (hshort : ∀ b, (stateCap S ϰ a ε δ γ₀ b : ℝ) ≤ 1 / 128)
    (hp : ∀ b, IsPrepared S ϰ (stateCap S ϰ a ε δ γ₀ b) b.val.1 (d b)) :
    ∃ (L : OrdinaryTestedCutoffs_internal S ϰ a ε δ γ₀) (C : Set Input),
      MeasurableSet C ∧ WienerFull.{uLaw, _, _, _} C ∧
      ∀ b (w : ℝ → TestDual Noise), RegularNoisePath w →
        let p := (b, testedWienerPath (fun _ : Unit => w) ())
        p ∈ C → ∀ (τ : ℝ≥0), 0 < τ → τ ≤ stateCap S ϰ a ε δ γ₀ b →
          ∀ U Z, IsLinearLimit ϰ τ χ ρ (d b).q (d b).p w U Z →
          ∀ t : ℝ≥0, t ≤ τ →
            Tendsto (fun m => negHolderNorm (-kappaOf ϰ) (L.conn m t p - U t)) atTop (𝓝 0) ∧
            Tendsto (fun m => negHolderNorm (-kappaOf ϰ) (L.higgs m t p - Z t)) atTop (𝓝 0) := by
  classical
  let cap := stateCap S ϰ a ε δ γ₀
  have hc b : 0 < cap b ∧ (cap b : ℝ) ≤ 1 / 128 ∧
      IsInitialClassFlow S (kappaOf ϰ) (cap b) (d b).A₀ (d b).B ∧
      IsCovHeatKernelCurv S S.bracket (cap b) (d b).B (d b).q ∧
      IsCovHeatKernel (higgsAct S) (cap b) (d b).B (d b).p := by
    obtain ⟨_, _, _, _, _, _, _, _, hFlow, _, _, _, _, _, _, hq, _, hp'⟩ := hp b
    exact ⟨NNReal.coe_pos.mp hFlow.1.1, hshort b, hFlow, hq, hp'⟩
  obtain ⟨A, H, C, hC, hMeas, hPrefix, hFull, hRep⟩ :=
    measurable_closed_restartResponse_internal_thm S cap (fun b => (d b).B) (fun b => (d b).A₀)
      (fun b => (d b).q) (fun b => (d b).p) ϰ χ ρ hκ hκ' hχ hρ hcap
      (hd.2.2.2.2.2.1 Prepared.q (Or.inl rfl)) hd.2.2.2.2.2.2 hc
  let L : OrdinaryTestedCutoffs_internal S ϰ a ε δ γ₀ :=
    { conn m t p := if t = 0 then 0 else A m t p
      higgs m t p := if t = 0 then 0 else H m t p
      measurable_eval := fun m φ => by
        have h0 : MeasurableSet {p : Timed | p.1 = 0} := measurableSet_eq_fun
          measurable_fst (measurable_const (a := (0 : ℝ≥0)))
        constructor
        · have h : Measurable[_, borel Conn]
              (fun p : Timed => if p.1 = 0 then 0 else A m p.1 p.2 φ) :=
            Measurable.ite h0 measurable_const (hMeas m φ).1
          convert h using 1
          funext p
          split_ifs <;> rfl
        · have h : Measurable[_, borel V]
              (fun p : Timed => if p.1 = 0 then 0 else H m p.1 p.2 φ) :=
            Measurable.ite h0 measurable_const (hMeas m φ).2
          convert h using 1
          funext p
          split_ifs <;> rfl
      agrees_on_prefix := fun b x x' t h m => by
        by_cases ht : t = 0
        · simp [ht]
        · simpa [ht] using hPrefix m b x x' t h }
  refine ⟨L, C, hC, ?_, ?_⟩
  · intro Ω mΩ P hP 𝓕 W hW b
    exact hFull hW b
  intro b w hw p hpC τ hτ hτcap U Z hLin t ht
  obtain ⟨_, _, _, _, F, G, hFG, hF, hG⟩ := hLin
  have ht' : (t : ℝ) ∈ Icc 0 (τ : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  have hA (m : ℕ) : L.conn m t p = F m t := by
    by_cases ht0 : t = 0
    · subst t
      simpa [L] using (hFG m).1.symm
    · have htpos := bot_lt_iff_ne_bot.mpr ht0
      have hr := (hRep (fun _ : Unit => w) () b hpC hw.1 hw.2 m t htpos (ht.trans hτcap)).1
      have he := cutoffLinearSum_restrict_internal S (ρ := ρ) (NNReal.coe_pos.mpr hτ)
        (NNReal.coe_le_coe.mpr hτcap) (hshort b) hχ (d b).q (d b).p w m ht'
      have h := ((hFG m).2.2.2.2 t ⟨NNReal.coe_pos.mpr htpos, ht'.2⟩).1
      rw [he] at h
      simpa [L, ht0, p] using hr.testDual_eq h
  have hH (m : ℕ) : L.higgs m t p = G m t := by
    by_cases ht0 : t = 0
    · subst t
      simpa [L] using (hFG m).2.1.symm
    · have htpos := bot_lt_iff_ne_bot.mpr ht0
      have hr := (hRep (fun _ : Unit => w) () b hpC hw.1 hw.2 m t htpos (ht.trans hτcap)).2
      have he := cutoffLinearSum_restrict_internal S (ρ := ρ) (NNReal.coe_pos.mpr hτ)
        (NNReal.coe_le_coe.mpr hτcap) (hshort b) hχ (d b).q (d b).p w m ht'
      have h := ((hFG m).2.2.2.2 t ⟨NNReal.coe_pos.mpr htpos, ht'.2⟩).2
      rw [he] at h
      simpa [L, ht0, p] using hr.testDual_eq h
  constructor
  · simp only [hA]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hF
      (fun _ => zero_le) (fun _ => le_iSup₂_of_le _ ht' le_rfl)
  · simp only [hH]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG
      (fun _ => zero_le) (fun _ => le_iSup₂_of_le _ ht' le_rfl)

/-- Internal (#100; C5 interface). Rational checkpoints give the duration. Applying the
tested-limit construction to the solution and response sequences gives the four path fields. -/
theorem ordinaryRestart_testedLimits_internal (χ ρ : ℝ → ℝ)
    (d : State → Prepared S) (Bext : State → ℝ → Torus2 → Conn)
    (hd : MeasurablePreparation S d Bext)
    (hcap : Measurable (stateCap S ϰ a ε δ γ₀))
    (G : ℚ → Set Input) (hG : ∀ q, MeasurableSet (G q))
    (hGprefix : ∀ b x x' (r : ℝ≥0),
      (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ r → x i = x' i) →
      ∀ q : ℚ, 0 < q → (q : ℝ) ≤ r → ((b, x) ∈ G q ↔ (b, x') ∈ G q))
    (F L : OrdinaryTestedCutoffs_internal S ϰ a ε δ γ₀) :
    ∃ (D : Input → ℝ≥0) (u : Input → StepPath S),
      Measurable D ∧
      (∀ p, D p = certifiedLifetime (stateCap S ϰ a ε δ γ₀ p.1)
        (fun t => {p' | ∀ q : ℚ, 0 < q → (q : ℝ) < t → p' ∈ G q}) p) ∧
      (∀ b x x' (r : ℝ≥0),
        (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ r → x i = x' i) →
        D (b, x) < r → D (b, x') < r) ∧
      (⟨d, Bext, D, u, Prod.fst⟩ : RestartMaps S ϰ a ε δ γ₀).IsPathMeasurable ∧
      Measurable[_, borel Conn] (fun p : Timed × Torus2 => ((u p.1.2).state p.1.1).Aplus p.2) ∧
      Measurable[_, borel V] (fun p : Timed × Torus2 => ((u p.1.2).state p.1.1).Hplus p.2) ∧
      (∀ (p : Input) (τ : ℝ≥0),
        (((u p).state τ).Aplus = (d p.1).B τ + (d p.1).C τ) ∧
          (((u p).state τ).Hplus = (d p.1).H τ)) ∧
      (∀ b (w : ℝ → TestDual Noise) (x : TestedWienerPath Noise),
        (∀ q : ℚ, 0 < q → (q : ℝ) ≤ stateCap S ϰ a ε δ γ₀ b →
          ((b, x) ∈ G q ↔
            certifiedAt S ϰ (stateCap S ϰ a ε δ γ₀ b) (Real.toNNReal q) χ ρ (d b) (Bext b) w)) →
        (∀ t t' : ℝ≥0, 0 < t' → t' ≤ t → t ≤ stateCap S ϰ a ε δ γ₀ b →
          certifiedAt S ϰ (stateCap S ϰ a ε δ γ₀ b) t χ ρ (d b) (Bext b) w →
          certifiedAt S ϰ (stateCap S ϰ a ε δ γ₀ b) t' χ ρ (d b) (Bext b) w) →
        D (b, x) = ordinaryLifetime S ϰ (stateCap S ϰ a ε δ γ₀ b) χ ρ (d b) (Bext b) w) ∧
      ∀ (p : Input) (τ : ℝ≥0) (w : ℝ → TestDual Noise) (v : StepPath S),
        IsClosedStep S ϰ τ χ ρ (d p.1) w v →
        (∀ t ∈ Ioc (0 : ℝ) (τ : ℝ), Integrable ((d p.1).B t + (d p.1).C t) ∧
          Integrable ((d p.1).H t)) →
        (∀ t : ℝ≥0, t ≤ τ → F.ConvergesAt L p t v) →
        IsClosedStep S ϰ τ χ ρ (d p.1) w (u p) := by
  obtain ⟨D, A, H, hD, hFormula, hStrict, hMeas, hPrefix, hLimit, hLifetime⟩ :=
    measurable_causal_closedStep_internal_thm S ϰ χ ρ (stateCap S ϰ a ε δ γ₀) d Bext G
      hG hGprefix F.conn F.higgs F.measurable_eval F.agrees_on_prefix hcap
  obtain ⟨_, U, Z, _, _, _, hMeasLin, hPrefixLin, hLimitLin, _⟩ :=
    measurable_causal_closedStep_internal_thm S ϰ χ ρ (stateCap S ϰ a ε δ γ₀) d Bext G
      hG hGprefix L.conn L.higgs L.measurable_eval L.agrees_on_prefix hcap
  let u := ordinaryRestartPath_internal d A U H Z
  obtain ⟨hPath, hSconn, hShiggs⟩ :=
    ordinaryRestartPath_measurable_internal hd
      (fun φ => ⟨(hMeas φ).1, (hMeas φ).2, (hMeasLin φ).1, (hMeasLin φ).2⟩)
      (fun b x x' t h => ⟨(hPrefix b x x' t h).1, (hPrefix b x x' t h).2,
        hPrefixLin b x x' t h⟩) D Prod.fst
  refine ⟨D, u, hD, ?_, hStrict, hPath, hSconn, hShiggs,
    fun _ _ => ⟨rfl, rfl⟩, hLifetime, ?_⟩
  · rintro ⟨b, x⟩
    have he (t : ℝ≥0) :
        {x' | ∀ q : ℚ, 0 < q → (q : ℝ) < t → (b, x') ∈ G q} =
          Prod.mk b ⁻¹' {p' | ∀ q : ℚ, 0 < q → (q : ℝ) < t → p' ∈ G q} := rfl
    simpa only [certifiedLifetime, he, mem_preimage] using hFormula b x
  · rintro ⟨b, x⟩ τ w v hv hSmooth hConv
    apply ordinaryRestartPath_closed_internal hv τ.coe_nonneg hSmooth
    intro t ht
    let s : ℝ≥0 := ⟨t, ht.1⟩
    have hs : s ≤ τ := NNReal.coe_le_coe.mp ht.2
    have hts : Real.toNNReal t = s := by
      apply NNReal.coe_injective
      exact Real.coe_toNNReal _ ht.1
    obtain ⟨hA, hH, hU, hZ⟩ := hConv s hs
    obtain ⟨_, _, _, hvA, hvH, _, hvLin, _⟩ := hv
    obtain ⟨hvU, _, hvZ, _⟩ := hvLin
    rw [hts]
    exact ⟨(hLimit b x s _ _ (hvA.1 t ht) (hvH.1 t ht) hA hH).1,
      (hLimit b x s _ _ (hvA.1 t ht) (hvH.1 t ht) hA hH).2,
      hLimitLin b x s _ _ (hvU.1 t ht) (hvZ.1 t ht) hU hZ⟩

end Limits

section EndpointTests

/-- Internal (#100; C5 interface). The smooth part of the split has smooth spatial lifts at
each positive time up to the preparation cap. -/
theorem ordinaryPrepared_smoothSlice_internal {S : YMHSetting n 𝔤 V} {ϰ : ℝ}
    {cap : ℝ≥0} {z : Split 𝔤 V} {d : Prepared S} (hd : IsPrepared S ϰ cap z d)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (cap : ℝ)) :
    ContDiff ℝ ∞ ((d.B t + d.C t) ∘ torusProj) ∧ ContDiff ℝ ∞ (d.H t ∘ torusProj) := by
  obtain ⟨_, _, _, _, _, _, _, _, hB, _, _, _, hCH, _⟩ := hd
  exact ⟨(contDiff_torusLift_slice hB.1.2.1.1 ht).add
    (contDiff_torusLift_slice hCH.2.1.1 ht), contDiff_torusLift_slice hCH.2.2.1.1 ht⟩

/-- Internal (#100; C5 interface). Finite-exponent spatial norms of a measured continuous
family are measurable. -/
private theorem measurable_endpointLpNorm_internal {X F : Type*} [mX : MeasurableSpace X]
    [NormedAddCommGroup F] {p : ℝ≥0∞} (hp : p ≠ ⊤) {f : X → Torus2 → F}
    (hc : ∀ x, Continuous (f x)) (hm : ∀ y, Measurable[mX, borel F] (fun x => f x y)) :
    Measurable (fun x => eLpNorm (f x) p volume) := by
  borelize F
  have hf : Measurable[_, borel F] (Function.uncurry f) :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun y x => f x y) hc hm).comp
      measurable_swap
  have hs (x : X) : AEStronglyMeasurable (f x) volume := (hc x).aestronglyMeasurable
  by_cases hp₀ : p = 0
  · simp only [hp₀, eLpNorm_exponent_zero (hs _)]
    exact measurable_const
  · simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp (hs _)]
    exact ENNReal.continuous_rpow_const.measurable.comp
      ((ENNReal.continuous_rpow_const.measurable.comp hf.enorm).lintegral_prod_right' (ν := volume))

/-- Internal (#100; C5 interface). Energy is measurable for smooth endpoint fields
with measurable point evaluations. -/
theorem measurable_ordinaryEndpointEnergy_internal (S : YMHSetting n 𝔤 V)
    {X : Type*} [mX : MeasurableSpace X] (r γ₁ : ℝ) (z : X → Split 𝔤 V)
    (hAc : ∀ x, ContDiff ℝ ∞ ((z x).Aplus ∘ torusProj))
    (hHc : ∀ x, Continuous (z x).Hplus)
    (hm : ∀ y, Measurable[mX, borel Conn] (fun x => (z x).Aplus y) ∧
      Measurable[mX, borel V] (fun x => (z x).Hplus y)) :
    Measurable (fun x => covEnergy S r γ₁ 3 (z x).Aplus (z x).Hplus) := by
  borelize 𝔤 Conn
  let f (x : X) (y : Torus2) := twoFormNorm (curvature S (z x).Aplus y)
  have hF : Measurable (fun x => eLpNorm (f x) 2 volume) := by
    refine measurable_endpointLpNorm_internal ENNReal.ofNat_ne_top (fun x => ?_) fun y => ?_
    · apply continuous_twoFormNorm.comp
      refine continuous_pi fun i => continuous_pi fun j => ?_
      exact continuous_of_continuous_comp_torusProj
        (contDiff_curvature S (m := 0) ((hAc x).of_le (by simp)) i j).continuous
    · have he (v : Torus2) (j : Fin 2) : Measurable (fun x => (z x).Aplus v j) :=
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.measurable.comp (hm v).1
      have hcurv : Measurable (fun x => curvature S (z x).Aplus y) :=
        Measurable.of_eval fun i => Measurable.of_eval fun j =>
          measurable_curvature_apply S he (fun x => (hAc x).differentiable (by simp)) y i j
      exact continuous_twoFormNorm.measurable.comp hcurv
  have h4 := measurable_endpointLpNorm_internal (p := 4) ENNReal.ofNat_ne_top hHc
    (fun y => (hm y).2)
  have hr := measurable_endpointLpNorm_internal (p := ENNReal.ofReal r) ENNReal.ofReal_ne_top hHc
    (fun y => (hm y).2)
  exact (((hF.pow_const 2).add (ENNReal.continuous_rpow_const.measurable.comp h4)).add
    (ENNReal.continuous_rpow_const.measurable.comp hr)).add measurable_const

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ γ₁ : ℝ}

/-- Internal (#100; C5 interface). The least-index tests are measurable on a smooth family
once its two transported rough norms are measured. -/
theorem measurable_ordinaryEndpointIndices_internal {X : Type*} [mX : MeasurableSpace X]
    (z : X → Split 𝔤 V)
    (hsmooth : ∀ x, ContDiff ℝ ∞ ((z x).Aplus ∘ torusProj) ∧
      ContDiff ℝ ∞ ((z x).Hplus ∘ torusProj))
    (hE : Measurable (fun x => covEnergy S (rOf ϰ) γ₁ 3 (z x).Aplus (z x).Hplus))
    (hA : Measurable (fun x => globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ)
      ε δ (rOf ϰ) γ₀ (z x).Aplus (z x).Aminus))
    (hH : Measurable (fun x => globalCovHolderNorm S (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ)
      ε δ (rOf ϰ) γ₀ (z x).Aplus (z x).Hminus)) (k : ℕ) :
    MeasurableSet[mX] {x | k ∈ endpointIndices S ϰ a ε δ γ₀ γ₁ (z x)} := by
  by_cases hk : 1 ≤ k
  · have hEn : Measurable (fun x =>
        covEnergy S (rOf ϰ) γ₁ 3 (z x).Aplus (z x).Hplus ^ (1 / 10 : ℝ)) :=
      ENNReal.continuous_rpow_const.measurable.comp hE
    have ha := measurableSet_le hA (measurable_const (a := (k : ℝ≥0∞) ^ a))
    have hh := measurableSet_le hH (measurable_const (a := (k : ℝ≥0∞) ^ a))
    have he := measurableSet_le hEn (measurable_const (a := (k : ℝ≥0∞)))
    convert (ha.inter hh).inter he using 1
    ext x
    simp [endpointIndices, IsLAdmissible, hk, (hsmooth x).1, (hsmooth x).2]
  · have heq : {x | k ∈ endpointIndices S ϰ a ε δ γ₀ γ₁ (z x)} = (∅ : Set X) := by
      ext x
      simp [endpointIndices, IsLAdmissible, hk]
    exact heq ▸ MeasurableSet.empty

/-- Internal (#100; C5 interface). Smooth endpoints with two finite rough norms have
an admissible index whenever the restart exponent is positive. -/
theorem ordinaryEndpointIndices_nonempty_internal (hγ₁ : 4 < γ₁) (ha : 0 < a)
    (z : Split 𝔤 V) (hAsc : ContDiff ℝ ∞ (z.Aplus ∘ torusProj))
    (hHsc : ContDiff ℝ ∞ (z.Hplus ∘ torusProj))
    (hA : globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ)
      ε δ (rOf ϰ) γ₀ z.Aplus z.Aminus < ⊤)
    (hH : globalCovHolderNorm S (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ)
      ε δ (rOf ϰ) γ₀ z.Aplus z.Hminus < ⊤) :
    (endpointIndices S ϰ a ε δ γ₀ γ₁ z).Nonempty := by
  let energy := covEnergy S (rOf ϰ) γ₁ 3 z.Aplus z.Hplus
  have hc : Continuous z.Hplus := continuous_of_continuous_comp_torusProj hHsc.continuous
  have hnorm (p : ℝ≥0∞) : eLpNorm z.Hplus p volume ≠ ⊤ :=
    (hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (p := p)).eLpNorm_ne_top
  have hF := eLpNorm_twoFormNorm_curvature_lt_top S (hAsc.of_le (by simp))
  have hEnergy : energy < ⊤ := by
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.pow_lt_top hF, ?_⟩, ?_⟩, ENNReal.ofNat_lt_top⟩
    · exact ENNReal.rpow_lt_top_of_nonneg (by linarith) (hnorm 4)
    · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hnorm (ENNReal.ofReal (rOf ϰ)))
  obtain ⟨K, _, hK⟩ := measurable_leastRestartIndex_internal_thm (X := Unit)
    (E := fun _ => energy)
    (A := fun _ => globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ)
      ε δ (rOf ϰ) γ₀ z.Aplus z.Aminus)
    (H := fun _ => globalCovHolderNorm S (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ)
      ε δ (rOf ϰ) γ₀ z.Aplus z.Hminus)
    ha measurable_const measurable_const measurable_const
  obtain ⟨hk, he, hn⟩ := (hK () hEnergy hA hH).1
  exact ⟨K (), ⟨hk, hAsc, hHsc, (max_le_iff.mp hn).1, (max_le_iff.mp hn).2⟩, he⟩

end EndpointTests

end YangMillsGlobal

end
