/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryCloseAndSelect
public import YangMillsGlobal.Global.OrdinaryCertificateSize
public import YangMillsGlobal.Global.MeasurableDeterministicPair
public import YangMillsGlobal.Stochastic.TestedFieldDistribution

import YangMillsGlobal.Global.OrdinaryCertificateClosure
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Global.OrdinaryLifetimeAtThree
import YangMillsGlobal.Global.OrdinaryLifetimeTail
import YangMillsGlobal.Global.OrdinaryPathwiseFacts
import YangMillsGlobal.Global.OrdinaryRestartCausalKernel
import YangMillsGlobal.Global.RestartMomentTail
import YangMillsGlobal.InvNorm.GaugeInvNormWitnessExistence
import YangMillsGlobal.Stochastic.CylindricalKernelTerminalRegulator
import YangMillsGlobal.Stochastic.NoiseProjectionWick
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Order.IsLocallyClosed
import YangMillsGlobal.Frozen.Initial.ExistsUniqueSmoothYMFlowFrom
import YangMillsGlobal.Frozen.SmoothData.TimeScalePos
import YangMillsGlobal.Frozen.SYMHEps.IsSYMHEpsSolUnique
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundInitialClass
import YangMillsGlobal.YMFlow.RoughBackgroundRestartIdentification

/-! # The common event and rational checkpoints for the ordinary restart -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal

universe uLaw uConn uHiggs uLift

section LiftWiener

variable {Ω Y : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y}

/-- Internal (#100; C5 interface). A universe lift preserves the cylindrical Wiener law. -/
private theorem ordinaryCylindricalWiener_ulift_internal
    [IsProbabilityMeasure P]
    (hW : IsCylindricalWiener 𝓕 P W) :
    let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ULift.{uLift} Ω)) :=
      ⟨fun t => (𝓕 t).comap ULift.down, fun _ _ h => MeasurableSpace.comap_mono (𝓕.mono h),
        fun t => (MeasurableSpace.comap_mono (g := ULift.down) (𝓕.le t)).trans
          measurable_down.comap_le⟩
    IsCylindricalWiener F (P.map ULift.up) (W ∘ ULift.down) := by
  let X := ULift.{uLift} Ω
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace X) :=
    ⟨fun t => (𝓕 t).comap ULift.down, fun _ _ h => MeasurableSpace.comap_mono (𝓕.mono h),
      fun t => (MeasurableSpace.comap_mono (g := ULift.down) (𝓕.le t)).trans
        measurable_down.comap_le⟩
  let W' : X → ℝ → TestDual Y := W ∘ ULift.down
  let mX : MeasurableSpace X := inferInstance
  have hUp : Measurable (ULift.up : Ω → X) := measurable_up
  let P' : Measure X := P.map (ULift.up : Ω → X)
  let : IsProbabilityMeasure P' := (Measure.isProbabilityMeasure_map_iff hUp.aemeasurable).2
    inferInstance
  have hA (t : ℝ≥0) (φ : testFunctions) :
      Measurable[F t, borel Y] (fun x => W' x (t : ℝ) φ) :=
    (hW.adapted t φ).comp (Measurable.of_comap_le le_rfl)
  change IsCylindricalWiener F (P.map ULift.up) W'
  refine ⟨fun x => hW.isDistribution x.down, fun x => hW.zero x.down,
    fun x => hW.continuous x.down, hA, ?_, ?_⟩
  · intro s t hst n φ v
    borelize Y
    have hf (r : ℝ≥0) (j : Fin n) : Measurable (fun x => W' x r (φ j)) :=
      (hA r (φ j)).mono (F.le r) le_rfl
    have hg : Measurable (fun x => ∑ j, inner ℝ (W' x t (φ j) - W' x s (φ j)) (v j)) :=
      Finset.measurable_sum _ (fun j _ =>
        (continuous_id.inner (continuous_const (y := v j))).measurable.comp
          ((hf t j).sub (hf s j)))
    rw [Measure.map_map hg hUp]
    exact hW.gaussian s t hst n φ v
  · intro s t hst
    let inc : MeasurableSpace X :=
      ⨆ φ : testFunctions, (borel Y).comap fun x => W' x t φ - W' x s φ
    have hinc : inc ≤ mX := by
      borelize Y
      refine iSup_le fun φ => ?_
      have hf : Measurable[mX, borel Y] (fun x => W' x t φ - W' x s φ) :=
        ((hA t φ).mono (F.le t) le_rfl).sub ((hA s φ).mono (F.le s) le_rfl)
      exact hf.comap_le
    have hPull : inc.comap (ULift.up : Ω → X) =
        ⨆ φ : testFunctions, (borel Y).comap fun x => W x t φ - W x s φ := by
      simp only [inc, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      rfl
    have hF : Measurable[𝓕 s, F s] (ULift.up : Ω → X) := by
      apply Measurable.of_comap_le
      change ((𝓕 s).comap ULift.down).comap ULift.up ≤ 𝓕 s
      rw [MeasurableSpace.comap_comp, show (ULift.down : X → Ω) ∘ ULift.up = id from rfl,
        MeasurableSpace.comap_id]
    change ProbabilityTheory.Indep inc (F s) P'
    apply (ProbabilityTheory.indep_iff_forall_indepSet _).2
    intro A B hAm hBm
    have hA' := hinc A hAm
    have hB' := F.le s B hBm
    apply (ProbabilityTheory.indepSet_iff_measure_inter_eq_mul hA' hB' _).2
    dsimp only [P']
    rw [Measure.map_apply hUp (hA'.inter hB'), Measure.map_apply hUp hA',
      Measure.map_apply hUp hB']
    have hi : MeasurableSet[inc.comap (ULift.up : Ω → X)] (ULift.up ⁻¹' A) :=
      hAm.preimage (Measurable.of_comap_le le_rfl)
    rw [hPull] at hi
    exact ((hW.indep s t hst).indepSet_of_measurableSet hi (hBm.preimage hF)).measure_inter_eq_mul

end LiftWiener

variable {n : ℕ} {𝔤 : Type uConn} {V : Type uHiggs}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Path" => TestedWienerPath Noise

/-- Internal (#100; C5 interface). Fullness on tested paths transfers from the lifted
sample space to the original law. -/
private theorem ordinaryWienerFull_of_ulift_internal {X : Type*} [MeasurableSpace X]
    {E : Set (X × Path)} (hE : MeasurableSet E)
    (h : WienerFull.{max uLaw uConn uHiggs, uConn, uHiggs, _} E)
    {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [hP : IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W) (b : X) :
    ∀ᵐ x ∂P, (b, testedWienerPath W x) ∈ E := by
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ULift.{max uConn uHiggs} Ω)) :=
    ⟨fun t => (𝓕 t).comap ULift.down, fun _ _ h => MeasurableSpace.comap_mono (𝓕.mono h),
      fun t => (MeasurableSpace.comap_mono (g := ULift.down) (𝓕.le t)).trans
        measurable_down.comap_le⟩
  let P' := P.map (ULift.up : Ω → ULift.{max uConn uHiggs} Ω)
  let W' : ULift.{max uConn uHiggs} Ω → ℝ → TestDual Noise := W ∘ ULift.down
  have hUp : Measurable (ULift.up : Ω → ULift.{max uConn uHiggs} Ω) := measurable_up
  let : IsProbabilityMeasure P' := (Measure.isProbabilityMeasure_map_iff hUp.aemeasurable).2 hP
  have hW' : IsCylindricalWiener F P' W' := ordinaryCylindricalWiener_ulift_internal hW
  let f (x : ULift.{max uConn uHiggs} Ω) := (b, testedWienerPath W' x)
  have hf : Measurable f := measurable_const.prodMk hW'.measurable_testedWienerPath
  exact (ae_map_iff hUp.aemeasurable (hE.preimage hf)).1 (h P' F W' hW' b)

section Checkpoints

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

local notation "State" => RestartState S ϰ a ε δ γ₀
local notation "Input" => State × Path
local notation "Cap" => stateCap S ϰ a ε δ γ₀

/-- Internal (#100; C5 interface). The indexed cap is at most the first time scale's
deterministic ceiling. -/
theorem ordinaryRestart_cap_le_epsilon_internal (hε : 0 ≤ ε) (b : State) :
    (Cap b : ℝ) ≤ ε := by
  change (capOf S ε δ (rOf ϰ) γ₀ b.val.1.Aplus b.val.1.Hplus b.val.2 : ℝ) ≤ ε
  unfold capOf
  rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq (ENNReal.toReal_ofReal hε)
  exact ((min_le_left ..).trans (min_le_left ..)).trans
    (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ (rOf ϰ) γ₀ _ _)

/-- Internal (#100; C5 interface). A bound on epsilon puts every prepared cap in
the required positive short-cap range. -/
theorem ordinaryRestart_preparedCap_range_internal {T₀ : ℝ} (hε : ε ∈ Ioc 0 T₀)
    (b : State) {d : Prepared S} (hp : IsPrepared S ϰ (Cap b) b.val.1 d) :
    (Cap b : ℝ) ∈ Ioc 0 T₀ := by
  obtain ⟨_, _, _, _, _, _, _, _, hFlow, _⟩ := hp
  exact ⟨hFlow.1.1, (ordinaryRestart_cap_le_epsilon_internal hε.1.le b).trans hε.2⟩

/-- Internal (#100; C5 interface). The duration obtained from the rational checkpoints. -/
@[expose] noncomputable def ordinaryRestart_checkpointDuration_internal
    (G : ℚ → Set Input) (p : Input) : ℝ≥0 :=
  certifiedLifetime (Cap p.1) (fun t => {p' | ∀ q : ℚ, 0 < q → (q : ℝ) < t → p' ∈ G q}) p

/-- Internal (#100; C5 interface). Joint checkpoints, the lifetime tail, and left closure
supply the attained positive lifetime on a common measured event. -/
theorem ordinaryRestart_jointCertifiedLifetime_internal (S : YMHSetting n 𝔤 V) :
    ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128),
      ∀ (a ε δ γ₀ : ℝ) (ρ : ℝ → ℝ), ρ ∈ mollifierClass →
        ∀ (d : RestartState S ϰ a ε δ γ₀ → Prepared S)
          (Bext : RestartState S ϰ a ε δ γ₀ → ℝ → Torus2 → Conn),
          MeasurablePreparation S d Bext →
          (∀ b, (stateCap S ϰ a ε δ γ₀ b : ℝ) ∈ Ioc 0 T₀ ∧
            IsCapPreparation S C₀ ϰ (stateCap S ϰ a ε δ γ₀ b) b.val.1 (d b) (Bext b)) →
          ∃ (G : ℚ → Set (RestartState S ϰ a ε δ γ₀ × Path))
            (E : Set (RestartState S ϰ a ε δ γ₀ × Path)),
            (∀ q, MeasurableSet (G q)) ∧
            (∀ b x x' (r : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ r → x i = x' i) →
              ∀ q : ℚ, 0 < q → (q : ℝ) ≤ r → ((b, x) ∈ G q ↔ (b, x') ∈ G q)) ∧
            MeasurableSet E ∧ WienerFull.{uLaw, uConn, uHiggs, _} E ∧
            ∀ b (w : ℝ → TestDual Noise), RegularNoisePath w →
              let i := (b, testedWienerPath (fun _ : Unit => w) ())
              let cap := stateCap S ϰ a ε δ γ₀ b
              let τ := ordinaryRestart_checkpointDuration_internal G i
              i ∈ E → 0 < τ ∧ τ ≤ cap ∧ τ = ordinaryLifetime S ϰ cap χ ρ (d b) (Bext b) w ∧
                certifiedAt S ϰ cap τ χ ρ (d b) (Bext b) w := by
  intro χ hχ
  have hJoint := ordinaryJointCheckpoints_internal_thm.{max uLaw uConn uHiggs, _, _} S χ hχ
  filter_upwards [hJoint, ordinaryLifetimeFixedInputTail_internal_thm S χ hχ] with C₀ hJ hTail
  filter_upwards [hJ, hTail, (self_mem_nhdsWithin : ∀ᶠ ϰ : ℝ in 𝓝[>] 0, 0 < ϰ)]
    with ϰ hJ hTail hϰ
  obtain ⟨Tj, hTj, hJ⟩ := hJ
  obtain ⟨Tt, hTt, c, hc, hTail⟩ := hTail
  refine ⟨min Tj Tt, ⟨lt_min hTj.1 hTt.1, (min_le_left ..).trans hTj.2⟩, ?_⟩
  intro a ε δ γ₀ ρ hρ d Bext hMeas hData
  classical
  let X := RestartState S ϰ a ε δ γ₀
  let T := stateCap S ϰ a ε δ γ₀
  let X' := ULift.{uLaw} X
  let T' : X' → ℝ≥0 := T ∘ ULift.down
  let d' : X' → Prepared S := d ∘ ULift.down
  let B' : X' → ℝ → Torus2 → Conn := Bext ∘ ULift.down
  have hTm := ordinaryRestart_measurableCap_internal hMeas (fun b => (hData b).2.1)
  have hTm' : Measurable T' := hTm.comp measurable_down
  have hPrep' (b : X') : IsCapPreparation S C₀ ϰ (T' b) b.down.val.1 (d' b) (B' b) :=
    (hData b.down).2
  have hMeas' : MeasurablePreparation S d' B' := by
    have h2 : Measurable (fun p : X' × ℝ × Torus2 => (p.1.down, p.2)) :=
      (measurable_down.comp measurable_fst).prodMk measurable_snd
    have h4 : Measurable (fun p : X' × ℝ × Torus2 × ℝ × Torus2 => (p.1.down, p.2)) :=
      (measurable_down.comp measurable_fst).prodMk measurable_snd
    exact ⟨fun φ => ⟨(hMeas.1 φ).1.comp measurable_down, (hMeas.1 φ).2.comp measurable_down⟩,
      fun D hD => (hMeas.2.1 D hD).comp h2, hMeas.2.2.1.comp h2, hMeas.2.2.2.1.comp h2,
      hMeas.2.2.2.2.1.comp h2, fun K hK => (hMeas.2.2.2.2.2.1 K hK).comp h4,
      hMeas.2.2.2.2.2.2.comp h4⟩
  obtain ⟨G', E', hG', hGc', hE', hFull', hAgreement⟩ :=
    hJ ρ hρ T' hTm'
      (fun b => ⟨(hData b.down).1.1, (hData b.down).1.2.trans (min_le_left ..)⟩)
      (fun b => b.down.val.1) d' B' hPrep' hMeas'
  let liftInput (p : X × Path) : X' × Path := (ULift.up p.1, p.2)
  have hLift : Measurable liftInput := (measurable_up.comp measurable_fst).prodMk measurable_snd
  let G (q : ℚ) := liftInput ⁻¹' G' q
  let E0 := liftInput ⁻¹' E'
  have hG q : MeasurableSet (G q) := (hG' q).preimage hLift
  have hGc b x x' r h := hGc' (ULift.up b) x x' r h
  have hE0 : MeasurableSet E0 := hE'.preimage hLift
  obtain ⟨D, _, _, hD, hFormula, _, _, _, _, hRaw⟩ :=
    measurable_causal_closedStep_internal_thm S ϰ χ ρ T d Bext G hG hGc
      (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => ⟨measurable_const, measurable_const⟩)
      (fun _ _ _ _ _ _ => ⟨rfl, rfl⟩) hTm
  have hEq : D = ordinaryRestart_checkpointDuration_internal G := by
    funext p
    rcases p with ⟨b, x⟩
    have he (t : ℝ≥0) :
        {x' | ∀ q : ℚ, 0 < q → (q : ℝ) < t → (b, x') ∈ G q} =
          Prod.mk b ⁻¹' {p' | ∀ q : ℚ, 0 < q → (q : ℝ) < t → p' ∈ G q} := rfl
    simpa only [ordinaryRestart_checkpointDuration_internal, certifiedLifetime, he, mem_preimage]
      using hFormula b x
  have hIdentify {Ω : Type (max uLaw uConn uHiggs)} (U : Ω → ℝ → TestDual Noise) (s : Ω)
      (b : X) (hR : RegularNoisePath (U s)) (hE : (b, testedWienerPath U s) ∈ E0) :
      let τ := ordinaryLifetime S ϰ (T b) χ ρ (d b) (Bext b) (U s)
      D (b, testedWienerPath U s) = τ ∧
        (0 < τ → certifiedAt S ϰ (T b) τ χ ρ (d b) (Bext b) (U s)) := by
    obtain ⟨hGpath, hCapEvent⟩ := hAgreement U s (ULift.up b) hR hE
    have hShort := ((hData b).1.2.trans (min_le_left ..)).trans hTj.2
    obtain ⟨hDown, hClosed⟩ := certifiedAt_mono_and_closed_of_finite_cap_internal S
      hShort hχ (hData b).2.1 (hData b).2.2.2.1 (Or.inr hCapEvent)
    exact ⟨hRaw b (U s) (testedWienerPath U s) hGpath hDown, hClosed⟩
  let E := E0 ∩ {p | 0 < D p}
  have hE : MeasurableSet E := hE0.inter (measurableSet_lt measurable_const hD)
  refine ⟨G, E, hG, hGc, hE, ?_, ?_⟩
  · suffices h : WienerFull.{max uLaw uConn uHiggs, uConn, uHiggs, _} E by
      intro Ω mΩ P hP 𝓕 W hW b
      exact ordinaryWienerFull_of_ulift_internal hE (@h) hW b
    intro Ω mΩ P hP 𝓕 W hW b
    have hPos : ∀ᵐ s ∂P, 0 < ordinaryLifetime S ϰ (T b) χ ρ (d b) (Bext b) (W s) := by
      apply ae_certifiedLifetime_pos_of_exp_tail P (d := c) (D := c⁻¹)
        (lambda₁ := lambda1Of ϰ) hc (pow_pos hϰ _)
        (good := fun t => {s | certifiedAt S ϰ (T b) t χ ρ (d b) (Bext b) (W s)})
      intro K hK
      exact hTail ρ hρ P 𝓕 W hW (T b) b.val.1 (d b) (Bext b)
        ⟨(hData b).1.1, (hData b).1.2.trans (min_le_right ..)⟩
        (hData b).2.1 (hData b).2.2.1 (hData b).2.2.2.1 (hData b).2.2.2.2 K hK
    filter_upwards [hFull' P 𝓕 W hW (ULift.up b), hPos] with s hs hPos
    have he := (hIdentify W s b ⟨hW.isDistribution_apply s, hW.continuous s⟩ hs).1
    refine ⟨hs, ?_⟩
    change 0 < D (b, testedWienerPath W s)
    rwa [he]
  · intro b w hw i cap τ hi
    let U : ULift.{max uLaw uConn uHiggs} Unit → ℝ → TestDual Noise := fun _ => w
    have he := hIdentify U (ULift.up ()) b hw hi.1
    have hMove : D i = τ := congrFun hEq i
    have hPos : 0 < τ := hMove ▸ (show 0 < D i from hi.2)
    have hτ : τ = ordinaryLifetime S ϰ cap χ ρ (d b) (Bext b) w :=
      (congrFun hEq i).symm.trans he.1
    refine ⟨hPos, certifiedLifetime_le_cap, hτ, ?_⟩
    rw [hτ]
    exact he.2 (hτ ▸ hPos)

end Checkpoints

section CutoffForcings

open CertificateSize (Field)

local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
/-- Internal (#100; C5 interface). Read the scalar-lag derivative of a heat kernel against
a projected noise prefix. The measured field agrees with every actual noise approximation. -/
private theorem ordinaryRestart_cutoffForcingComponent_internal
    {X E : Type*} [mX : MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ι : E → Noise) (π : Noise →L[ℝ] E)
    (hπ : ∀ y v, inner ℝ y (ι v) = inner ℝ (π y) v)
    (K : X → Kernel E) (cap : X → ℝ≥0) (hcap : Measurable cap)
    (hKm : Measurable[_, borel _] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      K p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    {L : X → ℝ → (Torus2 → E) → Torus2 → E}
    (hK : ∀ b, IsFundamentalSolOn (L b) (cap b) (K b))
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {e : ℝ} (he : 0 < e) :
    ∃ F : Field X Noise E,
      ∀ b (w : ℝ → TestDual Noise), RegularNoisePath w →
        ∀ {s : ℝ≥0}, s ≤ cap b → ∀ {f : ℝ → Torus2 → E},
          IsNoiseApprox ρ e s (K b) (fun t => π.toLinearMap.comp (w t)) f →
          EqOn (F.value (b, testedWienerPath (fun _ : Unit => w) ())) f (Ioc 0 (s : ℝ)) := by
  let a := deriv (rhoEps ρ e)
  have ha : ContDiff ℝ (⊤ : ℕ∞) a := by
    have h := hρ.1.comp (contDiff_const.mul contDiff_id :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => e ^ (-2 : ℤ) * t))
    exact (h.of_le (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).deriv'
  have ha₀ : ∀ u ∈ Icc 0 (e ^ 2), a u = 0 :=
    fun _ hu => deriv_rhoEps_eq_zero_of_mem_Icc hρ he hu
  let pack (p : (X × Path) × ℝ × Torus2) :=
    ((p.1.1, Real.toNNReal p.2.1, p.2.2), restartResponseRead ι p.1.2)
  have hpack : Measurable pack := by
    have ht : Measurable (fun p : (X × Path) × ℝ × Torus2 => Real.toNNReal p.2.1) :=
      continuous_real_toNNReal.measurable.comp measurable_snd.fst
    exact (measurable_fst.fst.prodMk (ht.prodMk measurable_snd.snd)).prodMk
      ((measurable_restartResponseRead ι).comp measurable_fst.snd)
  let F : Field X Noise E :=
    { value p t y := restartWeightedResponse K cap ρ a (pack (p, t, y))
      measured := (measurable_restartWeightedResponse hcap hKm hK hρ ha (sq_pos_of_pos he)
        ha₀).comp hpack
      causal b x x' r h := by
        intro t ht
        funext y
        apply restartWeightedResponse_congr
        intro i hi
        have hit := NNReal.coe_le_coe.mpr hi
        rw [Real.coe_toNNReal _ ht.1.le] at hit
        exact h (i.1, i.2.1, ι i.2.2) (NNReal.coe_le_coe.mp (hit.trans ht.2)) }
  refine ⟨F, ?_⟩
  intro b w hw s hs f hf t ht
  let v : Unit → ℝ → TestDual E := fun _ u => π.toLinearMap.comp (w u)
  have hread : restartResponseRead ι (testedWienerPath (fun _ : Unit => w) ()) =
      testedWienerPath v () := by
    funext i
    exact hπ (w i.1 i.2.1) i.2.2
  have hD (r : ℝ≥0) : IsDistribution (v () (r : ℝ)) := by
    obtain ⟨k, C, hC⟩ := hw.1 r
    refine ⟨k, ‖π‖ * C, fun φ => ?_⟩
    exact (π.le_opNorm (w r φ)).trans
      ((mul_le_mul_of_nonneg_left (hC φ) (norm_nonneg π)).trans_eq (mul_assoc _ _ _).symm)
  have hC (φ : testFunctions) : Continuous (fun r : ℝ≥0 => v () (r : ℝ) φ) :=
    π.continuous.comp (hw.2 φ)
  funext y
  have hts : Real.toNNReal t ≤ s := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have h0 : a 0 = 0 := ha₀ 0 ⟨le_rfl, sq_nonneg _⟩
  have hfc := hf t ht y
  have h := restartWeightedResponse_eq_of_tendsto K cap hρ h0 (b, t.toNNReal, y)
    (Real.toNNReal_pos.mpr ht.1) (hts.trans hs) v () hD hC
    (by simpa only [Real.coe_toNNReal _ ht.1.le] using hfc)
  simpa only [F, pack, hread] using h

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

local notation "State" => RestartState S ϰ a ε δ γ₀
local notation "Input" => State × Path
local notation "Cap" => stateCap S ϰ a ε δ γ₀

/-- Internal (#100; C5 interface). The exact cutoff forcings have jointly measurable causal
versions, identified on every regular path wherever the noise approximations are defined. -/
theorem ordinaryRestart_cutoffForcings_internal {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (d : State → Prepared S) (Bext : State → ℝ → Torus2 → Conn)
    (hd : MeasurablePreparation S d Bext)
    (hp : ∀ b, IsPrepared S ϰ (Cap b) b.val.1 (d b)) :
    ∃ (F : ℕ → Field State Noise Conn) (H : ℕ → Field State Noise V),
      ∀ b (w : ℝ → TestDual Noise), RegularNoisePath w →
        let p := (b, testedWienerPath (fun _ : Unit => w) ())
        ∀ (m : ℕ) (s : ℝ≥0), s ≤ Cap b →
          ∀ (ξ : ℝ → Torus2 → Conn) (ζ : ℝ → Torus2 → V),
            let e := (2 : ℝ) ^ (-(m : ℤ))
            IsNoiseApprox ρ e s (d b).q (fun t => noiseConn (w t)) ξ →
            IsNoiseApprox ρ e s (d b).p (fun t => noiseHiggs (w t)) ζ →
            EqOn ((F m).value p) ξ (Ioc 0 (s : ℝ)) ∧
              EqOn ((H m).value p) ζ (Ioc 0 (s : ℝ)) := by
  classical
  have hcap := ordinaryRestart_measurableCap_internal hd hp
  have hQ (b : State) :
      IsFundamentalSolOn (fun t => covLapCurv S S.bracket ((d b).B t)) (Cap b) (d b).q := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq, _, _⟩ := hp b
    exact hq
  have hP (b : State) :
      IsFundamentalSolOn (fun t => covLap (higgsAct S) ((d b).B t)) (Cap b) (d b).p := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hP⟩ := hp b
    exact hP
  let πA := (WithLp.fstₗ 2 ℝ Conn V).toContinuousLinearMap
  let πH := (WithLp.sndₗ 2 ℝ Conn V).toContinuousLinearMap
  have hπA (y : Noise) (v : Conn) :
      inner ℝ y (connectionNoiseEmbedding (V := V) v) = inner ℝ (πA y) v := by
    change inner ℝ y (WithLp.toLp 2 (v, (0 : V))) = inner ℝ y.fst v
    simp only [WithLp.prod_inner_apply, inner_zero_right, add_zero, WithLp.fst]
  have hπH (y : Noise) (v : V) :
      inner ℝ y (higgsNoiseEmbedding (𝔤 := 𝔤) v) = inner ℝ (πH y) v := by
    change inner ℝ y (WithLp.toLp 2 ((0 : Conn), v)) = inner ℝ y.snd v
    simp only [WithLp.prod_inner_apply, inner_zero_right, zero_add, WithLp.snd]
  choose F hF using fun m : ℕ =>
    ordinaryRestart_cutoffForcingComponent_internal _ πA hπA (fun b => (d b).q) Cap hcap
      (hd.2.2.2.2.2.1 _ (Or.inl rfl)) hQ hρ (show 0 < (2 : ℝ) ^ (-(m : ℤ)) by positivity)
  choose H hH using fun m : ℕ =>
    ordinaryRestart_cutoffForcingComponent_internal _ πH hπH (fun b => (d b).p) Cap hcap
      hd.2.2.2.2.2.2 hP hρ (show 0 < (2 : ℝ) ^ (-(m : ℤ)) by positivity)
  exact ⟨F, H, fun b w hw m s hs ξ ζ hξ hζ => ⟨hF m b w hw hs hξ, hH m b w hw hs hζ⟩⟩

end CutoffForcings

section CutoffGraph

local notation "U" => Ioc (0 : ℝ) 1
local notation "Slab(" E ")" => C(U × Torus2, E)
local notation "Modes" => Fin 2 → ℤ
local notation "Trace(" E ")" => (Modes → E) × (Modes → E)
local notation "Data" => U × Slab(Conn) × (Slab(Conn) × Slab(V)) × Trace(Conn) × Trace(V)
local notation "Solutions" => Slab(Conn) × Slab(V)
local notation "physical" => deterministicPairPhysicalPath_internal

/-- Internal (#100; C5 interface). A normalized positive slab is locally compact. -/
private local instance ordinaryCutoffUnitTimesLocallyCompact_internal : LocallyCompactSpace U :=
  isLocallyClosed_Ioc.locallyCompactSpace

/-- Internal (#100; C5 interface). A Fourier encoding of the initial trace. -/
@[expose] def OrdinaryCutoffTrace_internal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : TestDual E) (c : Trace(E)) : Prop :=
  ∀ k : Modes, u (trigCos k) = c.1 k ∧ u (trigSin k) = c.2 k

/-- Internal (#100; C5 interface). Distributions with the same tested Fourier
coefficients agree. -/
private theorem ordinaryCutoffTrace_eq_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {u v : TestDual E} {c : Trace(E)}
    (hu : IsDistribution u) (hv : IsDistribution v)
    (huc : OrdinaryCutoffTrace_internal u c) (hvc : OrdinaryCutoffTrace_internal v c) :
    u = v := by
  ext φ
  rw [← (hu.hasSum_apply_testFourierTerm φ).tsum_eq, ← (hv.hasSum_apply_testFourierTerm φ).tsum_eq]
  apply tsum_congr
  intro k
  simp only [testFourierTerm, map_smul, map_add, (huc k).1, (huc k).2, (hvc k).1, (hvc k).2]

/-- Internal (#100; C5 interface). The graph of an actual cutoff solution on a normalized slab. -/
@[expose] def ordinaryCutoffSolutionGraph_internal (S : YMHSetting n 𝔤 V) (κ : ℝ)
    (CA : 𝔤 →ₗ[ℝ] 𝔤) (CH : V →ₗ[ℝ] V) : Set (Data × Solutions) :=
  {q |
    let t := q.1.1
    let B := physical t q.1.2.1
    let ξ := physical t q.1.2.2.1.1
    let ζ := physical t q.1.2.2.1.2
    ∃ (A₀ : TestDual Conn) (H₀ : TestDual V),
      OrdinaryCutoffTrace_internal A₀ q.1.2.2.2.1 ∧
      OrdinaryCutoffTrace_internal H₀ q.1.2.2.2.2 ∧
      IsInitialClassFlow S κ t A₀ B ∧
      IsSYMHEpsSol S κ t A₀ H₀ B CA CH ξ ζ (physical t q.2.1) (physical t q.2.2)}

/-- Internal (#100; C5 interface). Initial traces and uniqueness make the cutoff
graph single-valued. -/
private theorem ordinaryCutoffSolutionGraph_inj_internal (S : YMHSetting n 𝔤 V)
    {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (CA : 𝔤 →ₗ[ℝ] 𝔤) (CH : V →ₗ[ℝ] V) :
    InjOn Prod.fst (ordinaryCutoffSolutionGraph_internal S κ CA CH) := by
  rintro ⟨b, p⟩ hp ⟨b', q⟩ hq (he : b = b')
  subst b'
  obtain ⟨A₀, H₀, hAc, hHc, hB, hp⟩ := hp
  obtain ⟨A₀', H₀', hAc', hHc', hB', hq⟩ := hq
  have htime : (0 : ℝ) ∈ Icc 0 (b.1 : ℝ) := ⟨le_rfl, b.1.property.1.le⟩
  have hAD : IsDistribution A₀ := by
    obtain ⟨W, hW, h0, _⟩ := hp.2.2.2.2.1
    exact h0 ▸ (hW.1 0 htime).1
  have hHD : IsDistribution H₀ := by
    obtain ⟨W, hW, h0, _⟩ := hp.2.2.2.2.2.1
    exact h0 ▸ (hW.1 0 htime).1
  have hAD' : IsDistribution A₀' := by
    obtain ⟨W, hW, h0, _⟩ := hq.2.2.2.2.1
    exact h0 ▸ (hW.1 0 htime).1
  have hHD' : IsDistribution H₀' := by
    obtain ⟨W, hW, h0, _⟩ := hq.2.2.2.2.2.1
    exact h0 ▸ (hW.1 0 htime).1
  have hA := ordinaryCutoffTrace_eq_internal hAD hAD' hAc hAc'
  have hH := ordinaryCutoffTrace_eq_internal hHD hHD' hHc hHc'
  subst A₀'
  subst H₀'
  have he := isSYMHEpsSol_unique S hκ hκ' hB hp hq
  refine Prod.ext rfl (Prod.ext (ContinuousMap.ext ?_) (ContinuousMap.ext ?_))
  all_goals
    rintro ⟨s, x⟩
    let t := (b.1 : ℝ) * (s : ℝ)
    have ht : t ∈ Ioc 0 (b.1 : ℝ) :=
      ⟨mul_pos b.1.property.1 s.property.1,
        mul_le_of_le_one_right b.1.property.1.le s.property.2⟩
    have hts : t / (b.1 : ℝ) = s := mul_div_cancel_left₀ _ b.1.property.1.ne'
  · have h := congrFun (he t ht).1 x
    change physical b.1 p.1 t x = physical b.1 q.1 t x at h
    simpa [deterministicPairPhysicalPath_internal, hts, s.2] using h
  · have h := congrFun (he t ht).2 x
    change physical b.1 p.2 t x = physical b.1 q.2 t x at h
    simpa [deterministicPairPhysicalPath_internal, hts, s.2] using h

/-- Internal (#100; C5 interface). A Borel cutoff graph gives a total measurable selector
with the actual solution at every datum in the graph. -/
theorem ordinaryCutoffSolutionGraph_select_internal (S : YMHSetting n 𝔤 V)
    {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (CA : 𝔤 →ₗ[ℝ] 𝔤) (CH : V →ₗ[ℝ] V)
    (hG : MeasurableSet[borel (Data × Solutions)]
      (ordinaryCutoffSolutionGraph_internal S κ CA CH)) :
    ∃ f : Data → Solutions, Measurable[borel Data, borel Solutions] f ∧
      ∀ b p, (b, p) ∈ ordinaryCutoffSolutionGraph_internal S κ CA CH → f b = p := by
  borelize Conn V
  let : FiniteDimensional ℝ Conn :=
    Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (Fin 2 → 𝔤)).symm
  let : SecondCountableTopology Conn := inferInstance
  let : CompleteSpace Conn := inferInstance
  let : PolishSpace U := (isOpen_Ioi.isGδ.inter isClosed_Iic.isGδ : IsGδ U).polishSpace
  let : PolishSpace Slab(Conn) := inferInstance
  let : PolishSpace Slab(V) := inferInstance
  let : BorelSpace U := inferInstance
  let : BorelSpace Slab(Conn) := inferInstance
  let : BorelSpace Slab(V) := inferInstance
  let : StandardBorelSpace U := inferInstance
  let : StandardBorelSpace Slab(Conn) := inferInstance
  let : StandardBorelSpace Slab(V) := inferInstance
  let : Countable Modes := inferInstance
  let : StandardBorelSpace (Modes → Conn) := inferInstance
  let : StandardBorelSpace (Modes → V) := inferInstance
  let : SecondCountableTopology (Modes → Conn) := inferInstance
  let : SecondCountableTopology (Modes → V) := inferInstance
  let : BorelSpace (Modes → Conn) := @Pi.borelSpace Modes (fun _ => Conn) _ _ _ _ _
  let : BorelSpace (Modes → V) := @Pi.borelSpace Modes (fun _ => V) _ _ _ _ _
  let : SecondCountableTopology Slab(Conn) := inferInstance
  let : SecondCountableTopology Slab(V) := inferInstance
  let : SecondCountableTopology Data := inferInstance
  let : BorelSpace Data := inferInstance
  let : BorelSpace Solutions := inferInstance
  let : StandardBorelSpace (Data × Solutions) := inferInstance
  let : MeasurableSpace.CountablySeparated Data := inferInstance
  let G := ordinaryCutoffSolutionGraph_internal S κ CA CH
  have hG' : MeasurableSet G := by rwa [BorelSpace.measurable_eq (α := Data × Solutions)]
  let p (x : G) := x.val.1
  have hp : Measurable p := measurable_fst.comp measurable_subtype_coe
  have hi : Function.Injective p := by
    intro x y h
    exact Subtype.ext (ordinaryCutoffSolutionGraph_inj_internal S hκ hκ' CA CH x.2 y.2 h)
  let : StandardBorelSpace G := hG'.standardBorel
  have he : MeasurableEmbedding p := hp.measurableEmbedding hi
  obtain ⟨f, hfm, hfe⟩ := he.exists_measurable_extend
    (g := fun x => x.val.2) (measurable_snd.comp measurable_subtype_coe) (fun _ => ⟨0, 0⟩)
  have hfb : Measurable[borel Data, borel Solutions] f := by
    rw [← BorelSpace.measurable_eq (α := Data), ← BorelSpace.measurable_eq (α := Solutions)]
    exact hfm
  exact ⟨f, hfb, fun b y h => congrFun hfe (⟨(b, y), h⟩ : G)⟩

/-- Internal (#100; C5 interface). Decode measurable point evaluations of a normalized
field on a countable dense set. The resulting map only depends on those evaluations. -/
private theorem ordinaryCutoff_decode_internal {X E : Type*} [mX : MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : X → U × Torus2 → E) (hf : ∀ p, Measurable[mX, borel E] (fun x => f x p)) :
    ∃ g : X → Slab(E), Measurable[mX, borel Slab(E)] g ∧
      (∀ x, Continuous (f x) → ∀ p, g x p = f x p) ∧
      ∀ x x', f x = f x' → g x = g x' := by
  classical
  borelize E
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨s, hsc, hs⟩ := TopologicalSpace.exists_countable_dense (U × Torus2)
  let : Countable s := hsc.to_subtype
  let encode (u : Slab(E)) (p : s) := u p
  have hm : Measurable encode := Measurable.of_eval fun p =>
    (continuous_eval_const (p : U × Torus2)).measurable
  have hi : Function.Injective encode := by
    intro u v huv
    apply ContinuousMap.ext
    exact congrFun (hs.denseRange_val.equalizer u.continuous v.continuous huv)
  let read (x : X) (p : s) := f x p
  have hr : Measurable read := Measurable.of_eval fun p => hf p
  obtain ⟨decode, hdm, hdi⟩ := (hm.measurableEmbedding hi).exists_measurable_extend
    (g := id) measurable_id (fun _ => ⟨0⟩)
  refine ⟨decode ∘ read, hdm.comp hr, ?_, ?_⟩
  · intro x hx p
    let u : Slab(E) := ⟨f x, hx⟩
    exact congrArg (fun v : Slab(E) => v p) (congrFun hdi u)
  · intro x x' h
    exact congrArg decode (funext fun p => congrFun h p)

/-- Internal (#100; C5 interface). Rescaling a continuous physical field to the unit
slab preserves continuity. -/
private theorem ordinaryCutoff_continuousNormalize_internal {E : Type*} [TopologicalSpace E]
    (t : U) {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (Ioc 0 (t : ℝ) ×ˢ univ)) :
    Continuous (fun p : U × Torus2 => f ((t : ℝ) * p.1) p.2) := by
  let r (s : U) : Ioc 0 (t : ℝ) :=
    ⟨(t : ℝ) * s, mul_pos t.property.1 s.property.1,
      mul_le_of_le_one_right t.property.1.le s.property.2⟩
  have hr : Continuous r := Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
  exact (continuous_torusLift_slab hf).comp (hr.prodMap continuous_id)

/-- Internal (#100; C5 interface). Normalization and physical readout agree on
positive slab times. -/
private theorem ordinaryCutoff_physical_eq_internal {E : Type*} [Zero E] [TopologicalSpace E]
    (t : U) (u : Slab(E)) (f : ℝ → Torus2 → E)
    (h : ∀ p : U × Torus2, u p = f ((t : ℝ) * p.1) p.2) :
    EqOn (physical t u) f (Ioc 0 (t : ℝ)) := by
  intro s hs
  have hr : s / (t : ℝ) ∈ U :=
    ⟨div_pos hs.1 t.property.1, (div_le_one t.property.1).mpr hs.2⟩
  funext x
  rw [deterministicPairPhysicalPath_internal, dite_eq_left hr, h]
  rw [mul_div_cancel₀ _ t.property.1.ne']

/-- Internal (#100; C5 interface). A replacement representative of the same positive
background slab preserves the initial flow and its bounds. -/
private theorem ordinaryCutoff_flow_congr_internal (S : YMHSetting n 𝔤 V)
    {κ t : ℝ} {A₀ : TestDual Conn} {B B' : ℝ → Torus2 → Conn}
    (h : IsInitialClassFlow S κ t A₀ B) (he : EqOn B' B (Ioc 0 t)) :
    IsInitialClassFlow S κ t A₀ B' := by
  obtain ⟨⟨ht, hB, A, hA, h0, hRep⟩, ⟨C, hC⟩, ⟨J, hJ⟩⟩ := h
  refine ⟨⟨ht, ⟨hB.1.congr (fun q hq => congrFun (he hq.1) _), ?_⟩,
    A, hA, h0, fun s hs => he hs ▸ hRep s hs⟩,
    ⟨C, fun s hs => he hs ▸ hC s hs⟩, ⟨J, fun s hs => he hs ▸ hJ s hs⟩⟩
  intro s hs x
  rw [he (interior_subset hs)]
  apply (hB.2 s hs x).congr_of_eventuallyEq
  filter_upwards [mem_interior_iff_mem_nhds.mp hs] with u hu
  exact congrFun (he hu) x

/-- Internal (#100; C5 interface). The classical cutoff equation and its traces
restrict to a positive prefix and transport across equal slab representatives. -/
private theorem ordinaryCutoff_solution_congr_internal (S : YMHSetting n 𝔤 V)
    {κ T t : ℝ} {A₀ : TestDual Conn} {H₀ : TestDual V}
    {CA : 𝔤 →ₗ[ℝ] 𝔤} {CH : V →ₗ[ℝ] V}
    {B ξ A B' ξ' A' : ℝ → Torus2 → Conn} {ζ H ζ' H' : ℝ → Torus2 → V}
    (ht : 0 < t) (htT : t ≤ T)
    (h : IsSYMHEpsSol S κ T A₀ H₀ B CA CH ξ ζ A H)
    (hb : EqOn B' B (Ioc 0 t)) (hξ : EqOn ξ' ξ (Ioc 0 t)) (hζ : EqOn ζ' ζ (Ioc 0 t))
    (ha : EqOn A' A (Ioc 0 t)) (hh : EqOn H' H (Ioc 0 t)) :
    IsSYMHEpsSol S κ t A₀ H₀ B' CA CH ξ' ζ' A' H' := by
  obtain ⟨_, hsA, hsH, hEq, ⟨vA, hcA, h0A, hRepA⟩, ⟨vH, hcH, h0H, hRepH⟩,
    ⟨K, hK⟩, ⟨J, hJ⟩⟩ := h
  have hI : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right htT
  have hC : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right htT
  refine ⟨ht, (hsA.mono (prod_mono_left hI)).congr (fun p hp => congrFun (ha hp.1) _),
    (hsH.mono (prod_mono_left hI)).congr (fun p hp => congrFun (hh hp.1) _),
    ?_, ⟨vA, ⟨fun r hr => hcA.1 r (hC hr), fun r hr =>
        (hcA.2 r (hC hr)).mono_left (nhdsWithin_mono _ hC)⟩, h0A,
      fun r hr => ha hr ▸ hRepA r (hI hr)⟩,
    ⟨vH, ⟨fun r hr => hcH.1 r (hC hr), fun r hr =>
        (hcH.2 r (hC hr)).mono_left (nhdsWithin_mono _ hC)⟩, h0H,
      fun r hr => hh hr ▸ hRepH r (hI hr)⟩, ⟨K, fun r hr x => ?_⟩, ⟨J, fun r hr x => ?_⟩⟩
  · intro r hr x
    have hr' : r ∈ Ioc 0 t := ⟨hr.1, hr.2.le⟩
    have hEv : ∀ᶠ s in 𝓝 r, s ∈ Ioo 0 t := Ioo_mem_nhds hr.1 hr.2
    rw [ha hr', hb hr', hh hr', hξ hr', hζ hr']
    obtain ⟨hDA, hDH⟩ := hEq r ⟨hr.1, hr.2.trans_le htT⟩ x
    exact ⟨hDA.congr_of_eventuallyEq (hEv.mono fun s hs => congrFun (ha ⟨hs.1, hs.2.le⟩) x),
      hDH.congr_of_eventuallyEq (hEv.mono fun s hs => congrFun (hh ⟨hs.1, hs.2.le⟩) x)⟩
  · simpa only [hh hr] using hK r (hI hr) x
  · simpa only [ha hr, hb hr] using hJ r (hI hr) x

section TestedCutoffs

open CertificateSize (Field)

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

local notation "State" => RestartState S ϰ a ε δ γ₀
local notation "Input" => State × Path
local notation "Timed" => ℝ≥0 × Input
local notation "Cap" => stateCap S ϰ a ε δ γ₀

/-- Internal (#100; C5 interface). Reading the normalized endpoint gives an integrable
spatial representative and is measurable in the selected continuous path. -/
private theorem ordinaryCutoff_readEndpoint_internal {X E : Type*} [mX : MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : X → Slab(E)} (hf : Measurable[mX, borel Slab(E)] f) :
    let r : U := ⟨1, zero_lt_one, le_rfl⟩
    (∀ φ, Measurable[mX, borel E] (fun x => restartResponseTestDual (fun y => f x (r, y)) φ)) ∧
      ∀ x, IsRepresentedBy (restartResponseTestDual (fun y => f x (r, y)))
        (fun y => f x (r, y)) := by
  intro r
  borelize E Slab(E)
  refine ⟨fun φ => measurable_restartResponseTestDual ?_ φ, fun x => ?_⟩
  · exact continuous_eval.measurable.comp ((hf.comp measurable_fst).prodMk
      (measurable_const.prodMk measurable_snd))
  · have hc : Continuous (fun y : Torus2 => f x (r, y)) :=
      (f x).continuous.comp (continuous_const.prodMk continuous_id)
    exact isRepresentedBy_restartResponseTestDual
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- Internal (#100; C5 interface). On invalid positive prefixes the tested field is zero.
At time zero it retains the given initial trace. -/
private theorem ordinaryCutoff_extendEndpoint_internal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Set Timed} (hQ : MeasurableSet Q)
    (f : Q → TestDual E) (z : State → TestDual E)
    (hf : ∀ φ, Measurable[_, borel E] (fun (p : Q) => f p φ))
    (hz : ∀ φ, Measurable[_, borel E] (fun (b : State) => z b φ))
    (hpos : ∀ p ∈ Q, 0 < p.1) :
    ∃ g : Timed → TestDual E,
      (∀ φ, Measurable[_, borel E] (fun p => g p φ)) ∧
      (∀ p : Q, g p = f p) ∧
      (∀ p : Input, g (0, p) = z p.1) ∧
      ∀ p ∉ Q, 0 < p.1 → g p = 0 := by
  classical
  borelize E
  let g (p : Timed) := if hp : p ∈ Q then f ⟨p, hp⟩ else if p.1 = 0 then z p.2.1 else 0
  refine ⟨g, fun φ => ?_, fun p => dite_eq_left p.2, fun p => ?_, fun p hp h => ?_⟩
  · have hm : Measurable[_, borel E] (fun p : Timed => if p.1 = 0 then z p.2.1 φ else 0) :=
      ((hz φ).comp measurable_snd.fst).ite (measurable_fst (measurableSet_singleton 0))
        measurable_const
    have hEq : (fun p : Timed => g p φ) =
        fun p => if hp : p ∈ Q then f ⟨p, hp⟩ φ else if p.1 = 0 then z p.2.1 φ else 0 := by
      funext p
      by_cases hp : p ∈ Q <;> by_cases ht : p.1 = 0 <;> simp [g, hp, ht]
    rw [hEq]
    exact (hf φ).dite (hm.comp measurable_subtype_coe) hQ
  · have hp : ((0 : ℝ≥0), p) ∉ Q := fun h => (lt_irrefl 0) (hpos _ h)
    simp [g, hp]
  · simp [g, hp, h.ne']

/-- Internal (#100; C5 interface). Borel measurability of the classical cutoff graph
gives tested cutoff fields that only use the available noise prefix. -/
theorem ordinaryRestart_actualCutoffs_of_graph_internal
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hκ : 0 < kappaOf ϰ)
    (hκ' : kappaOf ϰ < 1 / 2)
    (d : State → Prepared S) (Bext : State → ℝ → Torus2 → Conn)
    (hd : MeasurablePreparation S d Bext) (hp : ∀ b, IsPrepared S ϰ (Cap b) b.val.1 (d b))
    (hCap : ∀ b : State, (Cap b : ℝ) ≤ 1)
    (hGraph : ∀ m : ℕ, let e := (2 : ℝ) ^ (-(m : ℤ))
      MeasurableSet[borel (Data × Solutions)]
        (ordinaryCutoffSolutionGraph_internal S (kappaOf ϰ) (renormA S ρ e) (renormPhi S ρ e))) :
    ∃ F : OrdinaryTestedCutoffs_internal S ϰ a ε δ γ₀,
      (∀ b x m, F.conn m 0 (b, x) = (d b).A₀ ∧ F.higgs m 0 (b, x) = (d b).H₀) ∧
      ∀ b (w : ℝ → TestDual Noise), RegularNoisePath w →
        let p := (b, testedWienerPath (fun _ : Unit => w) ())
        ∀ (m : ℕ) (s : ℝ≥0), s ≤ Cap b →
          ∀ {ξ : ℝ → Torus2 → Conn} {ζ : ℝ → Torus2 → V}
            {A : ℝ → Torus2 → Conn} {H : ℝ → Torus2 → V},
            let e := (2 : ℝ) ^ (-(m : ℤ))
            IsInitialClassFlow S (kappaOf ϰ) s (d b).A₀ (d b).B →
            IsNoiseApprox ρ e s (d b).q (fun t => noiseConn (w t)) ξ →
            IsNoiseApprox ρ e s (d b).p (fun t => noiseHiggs (w t)) ζ →
            Proofs.CutoffEnhancement.LiftSmooth s ξ →
            Proofs.CutoffEnhancement.LiftSmooth s ζ →
            IsSYMHEpsSol S (kappaOf ϰ) s (d b).A₀ (d b).H₀ (d b).B
              (renormA S ρ e) (renormPhi S ρ e) ξ ζ A H →
            ∀ t : ℝ≥0, 0 < t → t ≤ s →
              IsRepresentedBy (F.conn m t p) (A t) ∧ IsRepresentedBy (F.higgs m t p) (H t) := by
  classical
  borelize Conn V Slab(Conn) Slab(V)
  have hcap := ordinaryRestart_measurableCap_internal hd hp
  obtain ⟨N, Y, hForcing⟩ := ordinaryRestart_cutoffForcings_internal hρ d Bext hd hp
  choose solve hSolve hExact using fun m : ℕ =>
    ordinaryCutoffSolutionGraph_select_internal S hκ hκ' _ _ (hGraph m)
  let Q : Set Timed := {p | (p.1 : ℝ) ∈ U ∧ p.1 ≤ Cap p.2.1}
  have hQ : MeasurableSet Q :=
    (NNReal.continuous_coe.measurable.comp measurable_fst measurableSet_Ioc).inter
      (measurableSet_le measurable_fst (hcap.comp measurable_snd.fst))
  have hQpos (p : Timed) (hp : p ∈ Q) : 0 < p.1 := NNReal.coe_pos.mp hp.1.1
  let state (p : Q) := p.val.2.1
  let time (p : Q) : U := ⟨p.val.1, p.property.1⟩
  have hState : Measurable state := measurable_snd.fst.comp measurable_subtype_coe
  have ht : Measurable time :=
    ((NNReal.continuous_coe.measurable.comp measurable_fst).comp measurable_subtype_coe).subtype_mk
  let r (p : Q) (z : U × Torus2) : ℝ := (time p : ℝ) * (z.1 : ℝ)
  have hr (z : U × Torus2) : Measurable (fun p : Q => r p z) :=
    (measurable_subtype_coe.comp ht).mul_const (z.1 : ℝ)
  let rawB (p : Q) (z : U × Torus2) := (d (state p)).B (r p z) z.2
  let rawN (m : ℕ) (p : Q) (z : U × Torus2) := (N m).value p.val.2 (r p z) z.2
  let rawY (m : ℕ) (p : Q) (z : U × Torus2) := (Y m).value p.val.2 (r p z) z.2
  obtain ⟨B, hB, hBexact, hBprefix⟩ := ordinaryCutoff_decode_internal rawB fun z =>
    (hd.2.1 _ (Or.inr (Or.inl rfl))).comp (hState.prodMk ((hr z).prodMk measurable_const))
  have hRead (z : U × Torus2) : Measurable (fun p : Q => (p.val.2, r p z, z.2)) :=
    (measurable_snd.comp measurable_subtype_coe).prodMk ((hr z).prodMk measurable_const)
  choose n hN hNexact hNprefix using fun m : ℕ =>
    ordinaryCutoff_decode_internal (rawN m) fun z => (N m).measured.comp (hRead z)
  choose y hY hYexact hYprefix using fun m : ℕ =>
    ordinaryCutoff_decode_internal (rawY m) fun z => (Y m).measured.comp (hRead z)
  let traces (p : Q) : Trace(Conn) × Trace(V) :=
    (((fun k => (d (state p)).A₀ (trigCos k)), fun k => (d (state p)).A₀ (trigSin k)),
      ((fun k => (d (state p)).H₀ (trigCos k)), fun k => (d (state p)).H₀ (trigSin k)))
  have hTr : Measurable traces :=
    ((Measurable.of_eval fun k => (hd.1 (trigCos k)).1.comp hState).prodMk
      (Measurable.of_eval fun k => (hd.1 (trigSin k)).1.comp hState)).prodMk
      ((Measurable.of_eval fun k => (hd.1 (trigCos k)).2.comp hState).prodMk
        (Measurable.of_eval fun k => (hd.1 (trigSin k)).2.comp hState))
  let datum (m : ℕ) (p : Q) : Data := (time p, B p, (n m p, y m p), traces p)
  have hDatum (m : ℕ) : Measurable (datum m) :=
    ht.prodMk (hB.prodMk (((hN m).prodMk (hY m)).prodMk hTr))
  have hD (m : ℕ) : Measurable[_, borel Data] (datum m) := by
    have : SecondCountableTopology (Modes → Conn) := inferInstance
    have : SecondCountableTopology (Modes → V) := inferInstance
    have : BorelSpace (Modes → Conn) := @Pi.borelSpace Modes (fun _ => Conn) _ _ _ _ _
    have : BorelSpace (Modes → V) := @Pi.borelSpace Modes (fun _ => V) _ _ _ _ _
    have : SecondCountableTopology Slab(Conn) := inferInstance
    have : SecondCountableTopology Slab(V) := inferInstance
    have : SecondCountableTopology Data := inferInstance
    have : BorelSpace U := inferInstance
    have : BorelSpace Solutions := inferInstance
    have : BorelSpace Data := inferInstance
    rw [← BorelSpace.measurable_eq (α := Data)]
    exact hDatum m
  have hmFst : Measurable[borel Solutions, borel Slab(Conn)] Prod.fst :=
    continuous_fst.borel_measurable
  have hmSnd : Measurable[borel Solutions, borel Slab(V)] Prod.snd :=
    continuous_snd.borel_measurable
  let A (m : ℕ) (p : Q) := (solve m (datum m p)).1
  let H (m : ℕ) (p : Q) := (solve m (datum m p)).2
  have hA (m : ℕ) : Measurable[_, borel Slab(Conn)] (A m) :=
    hmFst.comp ((hSolve m).comp (hD m))
  have hH (m : ℕ) : Measurable[_, borel Slab(V)] (H m) :=
    hmSnd.comp ((hSolve m).comp (hD m))
  let j : U := ⟨1, zero_lt_one, le_rfl⟩
  let f (m : ℕ) (p : Q) := restartResponseTestDual (fun x => A m p (j, x))
  let g (m : ℕ) (p : Q) := restartResponseTestDual (fun x => H m p (j, x))
  choose Af hAf hAfQ hAf₀ hAfOut using fun m : ℕ =>
    ordinaryCutoff_extendEndpoint_internal hQ (f m) (fun b => (d b).A₀)
      (ordinaryCutoff_readEndpoint_internal (hA m)).1 (fun φ => (hd.1 φ).1) hQpos
  choose Hf hHf hHfQ hHf₀ hHfOut using fun m : ℕ =>
    ordinaryCutoff_extendEndpoint_internal hQ (g m) (fun b => (d b).H₀)
      (ordinaryCutoff_readEndpoint_internal (hH m)).1 (fun φ => (hd.1 φ).2) hQpos
  have hPrefix : ∀ b x x' (t : ℝ≥0),
      (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ t → x i = x' i) → ∀ m,
      Af m (t, (b, x)) = Af m (t, (b, x')) ∧ Hf m (t, (b, x)) = Hf m (t, (b, x')) := by
    intro b x x' t he m
    by_cases ht₀ : t = 0
    · subst t
      rw [hAf₀, hAf₀, hHf₀, hHf₀]
      exact ⟨rfl, rfl⟩
    by_cases h : (t, (b, x)) ∈ Q
    · let p : Q := ⟨(t, (b, x)), h⟩
      let p' : Q := ⟨(t, (b, x')), h⟩
      have heN : n m p = n m p' := hNprefix m _ _ (funext fun z => by
        have hr' : r p z ∈ Ioc 0 (t : ℝ) :=
          ⟨mul_pos h.1.1 z.1.2.1, mul_le_of_le_one_right t.coe_nonneg z.1.2.2⟩
        exact congrFun ((N m).causal b x x' t he hr') z.2)
      have heY : y m p = y m p' := hYprefix m _ _ (funext fun z => by
        have hr' : r p z ∈ Ioc 0 (t : ℝ) :=
          ⟨mul_pos h.1.1 z.1.2.1, mul_le_of_le_one_right t.coe_nonneg z.1.2.2⟩
        exact congrFun ((Y m).causal b x x' t he hr') z.2)
      have heD : datum m p = datum m p' := by
        have heB : B p = B p' := hBprefix _ _ rfl
        unfold datum
        rw [heN, heY, heB]
      rw [← show p.val = (t, (b, x)) from rfl, ← show p'.val = (t, (b, x')) from rfl,
        hAfQ, hAfQ, hHfQ, hHfQ]
      exact ⟨congrArg (fun a => restartResponseTestDual (fun z => (solve m a).1 (j, z))) heD,
        congrArg (fun a => restartResponseTestDual (fun z => (solve m a).2 (j, z))) heD⟩
    · have ht' : 0 < t := bot_lt_iff_ne_bot.mpr ht₀
      have h' : (t, (b, x')) ∉ Q := h
      rw [hAfOut _ _ h ht', hAfOut _ _ h' ht', hHfOut _ _ h ht', hHfOut _ _ h' ht']
      exact ⟨rfl, rfl⟩
  let F : OrdinaryTestedCutoffs_internal S ϰ a ε δ γ₀ :=
    ⟨fun m t p => Af m (t, p), fun m t p => Hf m (t, p),
      fun m φ => ⟨hAf m φ, hHf m φ⟩, hPrefix⟩
  refine ⟨F, fun b x m => ⟨hAf₀ m (b, x), hHf₀ m (b, x)⟩, ?_⟩
  intro b w hw p m s hs ξ ζ u v e hb hξ hζ hξs hζs hsol t ht₀ hts
  have htQ : (t, p) ∈ Q := ⟨⟨NNReal.coe_pos.mpr ht₀,
      (NNReal.coe_le_coe.mpr (hts.trans hs)).trans (hCap b)⟩, hts.trans hs⟩
  let q : Q := ⟨(t, p), htQ⟩
  have hb' := hb.mono_horizon (NNReal.coe_pos.mpr ht₀) (NNReal.coe_le_coe.mpr hts)
  have hI : Ioc 0 (t : ℝ) ⊆ Ioc 0 (s : ℝ) := Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hts)
  obtain ⟨heξ, heζ⟩ := hForcing b w hw m s hs ξ ζ hξ hζ
  have hrQ (z : U × Torus2) : r q z ∈ Ioc 0 (t : ℝ) :=
    ⟨mul_pos (NNReal.coe_pos.mpr ht₀) z.1.2.1, mul_le_of_le_one_right t.coe_nonneg z.1.2.2⟩
  have hnξ : Continuous (rawN m q) :=
    (ordinaryCutoff_continuousNormalize_internal (time q)
      ((hξs.mono (prod_mono_left hI)).continuousOn)).congr fun z =>
        (congrFun (heξ (hI (hrQ z))) z.2).symm
  have hnζ : Continuous (rawY m q) :=
    (ordinaryCutoff_continuousNormalize_internal (time q)
      ((hζs.mono (prod_mono_left hI)).continuousOn)).congr fun z =>
        (congrFun (heζ (hI (hrQ z))) z.2).symm
  have heB := ordinaryCutoff_physical_eq_internal (time q) (B q) (d b).B
    (hBexact q (ordinaryCutoff_continuousNormalize_internal (time q) hb'.1.2.1.1.continuousOn))
  have heN := ordinaryCutoff_physical_eq_internal (time q) (n m q) ξ
    (fun z => (hNexact m q hnξ z).trans (congrFun (heξ (hI (hrQ z))) z.2))
  have heY := ordinaryCutoff_physical_eq_internal (time q) (y m q) ζ
    (fun z => (hYexact m q hnζ z).trans (congrFun (heζ (hI (hrQ z))) z.2))
  let un : Slab(Conn) := ⟨fun z => u (r q z) z.2,
    ordinaryCutoff_continuousNormalize_internal (time q)
      (hsol.2.1.mono (prod_mono_left hI)).continuousOn⟩
  let vn : Slab(V) := ⟨fun z => v (r q z) z.2,
    ordinaryCutoff_continuousNormalize_internal (time q)
      (hsol.2.2.1.mono (prod_mono_left hI)).continuousOn⟩
  have heU := ordinaryCutoff_physical_eq_internal (time q) un u (fun _ => rfl)
  have heV := ordinaryCutoff_physical_eq_internal (time q) vn v (fun _ => rfl)
  have hMem : (datum m q, (un, vn)) ∈
      ordinaryCutoffSolutionGraph_internal S (kappaOf ϰ) (renormA S ρ e) (renormPhi S ρ e) :=
    ⟨(d b).A₀, (d b).H₀, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
      ordinaryCutoff_flow_congr_internal S hb' heB,
      ordinaryCutoff_solution_congr_internal S (NNReal.coe_pos.mpr ht₀)
        (NNReal.coe_le_coe.mpr hts) hsol heB heN heY heU heV⟩
  have hPair : solve m (datum m q) = (un, vn) := hExact m _ _ hMem
  have hAt : (fun z => A m q (j, z)) = u t := by
    unfold A
    rw [hPair]
    funext z
    change u ((t : ℝ) * 1) z = u t z
    rw [mul_one]
  have hHt : (fun z => H m q (j, z)) = v t := by
    unfold H
    rw [hPair]
    funext z
    change v ((t : ℝ) * 1) z = v t z
    rw [mul_one]
  change IsRepresentedBy (Af m q.val) (u t) ∧ IsRepresentedBy (Hf m q.val) (v t)
  rw [hAfQ, hHfQ, ← hAt, ← hHt]
  exact ⟨(ordinaryCutoff_readEndpoint_internal (hA m)).2 q,
    (ordinaryCutoff_readEndpoint_internal (hH m)).2 q⟩

end TestedCutoffs

section LinearFactsEvent

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

local notation "State" => RestartState S ϰ a ε δ γ₀
local notation "Input" => State × Path
local notation "Cap" => stateCap S ϰ a ε δ γ₀

/-- Internal (#100; C5 interface). A measurable guard for the fixed-cap linear facts
transfers their almost-sure validity to an event of regular tested paths at all horizons. -/
theorem ordinaryRestart_linearFactsEvent_of_guard_internal
    {C₀ : ℝ} {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (d : State → Prepared S) (Bext : State → ℝ → Torus2 → Conn)
    (hCap : ∀ b : State, (Cap b : ℝ) ∈ Ioc 0 (1 / 128) ∧
      IsCapPreparation S C₀ ϰ (Cap b) b.val.1 (d b) (Bext b))
    (J : Set Input) (hJ : MeasurableSet J)
    (hJiff : ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise},
      IsCylindricalWiener 𝓕 P W → ∀ b sample,
        (b, testedWienerPath W sample) ∈ J ↔
          PathwiseLinearFacts S ϰ (Cap b) χ ρ (d b) (W sample)) :
    ∃ E : Set Input, MeasurableSet E ∧ WienerFull.{uLaw, uConn, uHiggs, _} E ∧
      ∀ b (w : ℝ → TestDual Noise), RegularNoisePath w →
        (b, testedWienerPath (fun _ : Unit => w) ()) ∈ E →
        ∀ s : ℝ≥0, 0 < s → s ≤ Cap b → PathwiseLinearFacts S ϰ s χ ρ (d b) w := by
  classical
  by_cases hLaw : ∃ (Ω : Type uLaw) (mΩ : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := mΩ
    ∃ (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise), IsCylindricalWiener 𝓕 P W
  swap
  · refine ⟨∅, MeasurableSet.empty, ?_, fun _ _ _ h => False.elim h⟩
    intro Ω mΩ P hP 𝓕 W hW b
    exact (hLaw ⟨Ω, mΩ, P, hP, 𝓕, W, hW⟩).elim
  obtain ⟨Ω₀, mΩ₀, P₀, hP₀, 𝓕₀, W₀, hW₀⟩ := hLaw
  obtain ⟨R, hR, hRAll, hRaw⟩ :=
    exists_ordinaryRegularityEvent_internal.{_, uLaw, uLaw} (Y := Noise)
  have hT (b : State) : 0 < Cap b := NNReal.coe_pos.mp (hCap b).1.1
  let E := J ∩ Prod.snd ⁻¹' R
  refine ⟨E, hJ.inter (hR.preimage measurable_snd), ?_, ?_⟩
  · intro Ω mΩ P hP 𝓕 W hW b
    obtain ⟨hPrep, hExt, hFlow, hLoss⟩ := (hCap b).2
    have hAll := pathwiseLinearFacts_allHorizons_internal_thm S P 𝓕 W hW hκ hκ' hχ hρ
      (Cap b) b.val.1 (d b) (Bext b) (hT b) (hCap b).1.2 hPrep hExt hFlow hLoss
    filter_upwards [hAll] with sample hs
    exact ⟨(hJiff P hW b sample).2 (hs (Cap b) (hT b) le_rfl), hRAll hW sample⟩
  · intro b w hw he s hs hsT
    let u : ULift.{uLaw} Unit → ℝ → TestDual Noise := fun _ => w
    obtain ⟨h0, hD⟩ := hRaw u (ULift.up ()) hw.1 hw.2 he.2
    let : MeasurableSpace Ω₀ := mΩ₀
    let : IsProbabilityMeasure P₀ := hP₀
    obtain ⟨F, W, hW, hEq⟩ := exists_ordinaryWienerWithPath_internal hW₀ w hD h0 hw.2
    let : IsProbabilityMeasure (P₀.map (Sum.inl : Ω₀ → Ω₀ ⊕ Unit)) :=
      (Measure.isProbabilityMeasure_map_iff measurable_inl.aemeasurable).2 hP₀
    have hTest : testedWienerPath W (Sum.inr ()) = testedWienerPath (fun _ : Unit => w) () := by
      funext i
      simp only [testedWienerPath, hEq]
    have hFacts := (hJiff _ hW b (Sum.inr ())).1 (hTest.symm ▸ he.1)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq, _, hp⟩ := (hCap b).2.1
    rw [← hEq]
    exact pathwiseLinearFacts_restrict_internal S hW (Sum.inr ()) (NNReal.coe_pos.mpr hs)
      (NNReal.coe_le_coe.mpr hsT) (hCap b).1.2 hχ hρ hq hp hFacts

end LinearFactsEvent

section ClosedPath

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

local notation "State" => RestartState S ϰ a ε δ γ₀
local notation "Input" => State × Path
local notation "Timed" => ℝ≥0 × Input
local notation "Cap" => stateCap S ϰ a ε δ γ₀

/-- Internal (#100; C5 interface). The classical cutoff families and the linear response
give the tested limits on every accepted slab where the closed step exists. -/
theorem ordinaryRestart_closedPath_of_cutoffGraph_internal
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (d : State → Prepared S) (Bext : State → ℝ → Torus2 → Conn)
    (hd : MeasurablePreparation S d Bext) (hp : ∀ b, IsPrepared S ϰ (Cap b) b.val.1 (d b))
    (hCap : ∀ b : State, (Cap b : ℝ) ≤ 1 / 128)
    (G : ℚ → Set Input) (hG : ∀ q, MeasurableSet (G q))
    (hGprefix : ∀ b x x' (r : ℝ≥0),
      (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ r → x i = x' i) →
      ∀ q : ℚ, 0 < q → (q : ℝ) ≤ r → ((b, x) ∈ G q ↔ (b, x') ∈ G q))
    (hGraph : ∀ m : ℕ, let e := (2 : ℝ) ^ (-(m : ℤ))
      MeasurableSet[borel (Data × Solutions)]
        (ordinaryCutoffSolutionGraph_internal S (kappaOf ϰ) (renormA S ρ e) (renormPhi S ρ e))) :
    ∃ (u : Input → StepPath S) (E : Set Input),
      let D := ordinaryRestart_checkpointDuration_internal G
      Measurable D ∧
      (∀ b x x' (r : ℝ≥0),
        (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ r → x i = x' i) →
        D (b, x) < r → D (b, x') < r) ∧
      (⟨d, Bext, D, u, Prod.fst⟩ : RestartMaps S ϰ a ε δ γ₀).IsPathMeasurable ∧
      Measurable[_, borel Conn] (fun p : Timed × Torus2 => ((u p.1.2).state p.1.1).Aplus p.2) ∧
      Measurable[_, borel V] (fun p : Timed × Torus2 => ((u p.1.2).state p.1.1).Hplus p.2) ∧
      (∀ (p : Input) (τ : ℝ≥0),
        (((u p).state τ).Aplus = (d p.1).B τ + (d p.1).C τ) ∧
          (((u p).state τ).Hplus = (d p.1).H τ)) ∧
      MeasurableSet E ∧ WienerFull.{uLaw, uConn, uHiggs, _} E ∧
      ∀ b (w : ℝ → TestDual Noise), RegularNoisePath w →
        let p := (b, testedWienerPath (fun _ : Unit => w) ())
        p ∈ E → ∀ (τ : ℝ≥0), 0 < τ → τ ≤ Cap b →
          PathwiseLinearFacts S ϰ τ χ ρ (d b) w →
          ∀ v : StepPath S, IsClosedStep S ϰ τ χ ρ (d b) w v →
            IsClosedStep S ϰ τ χ ρ (d b) w (u p) := by
  classical
  have hcap := ordinaryRestart_measurableCap_internal hd hp
  obtain ⟨F, hF₀, hF⟩ := ordinaryRestart_actualCutoffs_of_graph_internal hρ hκ hκ' d Bext hd hp
    (fun b => (hCap b).trans (by norm_num)) hGraph
  obtain ⟨L, C, hC, hFull, hL⟩ :=
    ordinaryRestart_linearCutoffs_internal.{uLaw, uConn, uHiggs} hχ hρ hκ
      (hκ'.trans (by norm_num)) d Bext hd hcap hCap hp
  obtain ⟨D, u, hD, hDuration, hStrict, hPath, hA, hH, hSmooth, _, hClosed⟩ :=
    ordinaryRestart_testedLimits_internal χ ρ d Bext hd hcap G hG hGprefix F L
  have hDE : D = ordinaryRestart_checkpointDuration_internal G := funext hDuration
  subst D
  refine ⟨u, C, hD, hStrict, hPath, hA, hH, hSmooth, hC, hFull, ?_⟩
  intro b w hw p hCmem τ hτ hτcap hFacts v hv
  have hτr : 0 < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have hτcapr : (τ : ℝ) ≤ (Cap b : ℝ) := NNReal.coe_le_coe.mpr hτcap
  have hI : Ioc 0 (τ : ℝ) ⊆ Ioc 0 (Cap b : ℝ) := Ioc_subset_Ioc_right hτcapr
  obtain ⟨_, _, _, _, _, _, _, _, hB, _, _, _, _, _, _, hq, _, hP⟩ := hp b
  have hBτ := hB.mono_horizon hτr hτcapr
  have hqτ := IsCovHeatKernelCurv.mono_horizon S S.bracket hτcapr hq
  have hPτ : IsCovHeatKernel (higgsAct S) τ (d b).B (d b).p :=
    IsFundamentalSolOn.mono_horizon hτcapr hP
  have hvLimit := hv.2.2.2.2.2.1 (d b).B hBτ (d b).q hqτ (d b).p hPτ
  have hForcing (m : ℕ) : ∃ (ξ : ℝ → Torus2 → Conn) (ζ : ℝ → Torus2 → V),
      let e := (2 : ℝ) ^ (-(m : ℤ))
      IsNoiseApprox ρ e τ (d b).q (fun t => noiseConn (w t)) ξ ∧
      IsNoiseApprox ρ e τ (d b).p (fun t => noiseHiggs (w t)) ζ ∧
      Proofs.CutoffEnhancement.LiftSmooth τ ξ ∧ Proofs.CutoffEnhancement.LiftSmooth τ ζ := by
    obtain ⟨ξ, ζ, hξ, hζ, hξs, hζs, _⟩ := hFacts m
    exact ⟨ξ, ζ, by simpa only [zpow_neg, zpow_natCast] using hξ,
      by simpa only [zpow_neg, zpow_natCast] using hζ, hξs, hζs⟩
  choose ξ ζ hξ hζ hξs hζs using hForcing
  have hClassical := (hvLimit.2 ξ ζ (fun m => ⟨hξ m, hζ m⟩)).1
  have hCutoffs (m : ℕ) : ∃ ξ ζ A H,
      let e := (2 : ℝ) ^ (-(m : ℤ))
      IsNoiseApprox ρ e τ (d b).q (fun t => noiseConn (w t)) ξ ∧
      IsNoiseApprox ρ e τ (d b).p (fun t => noiseHiggs (w t)) ζ ∧
      IsSYMHEpsSol S (kappaOf ϰ) τ (d b).A₀ (d b).H₀ (d b).B
        (renormA S ρ e) (renormPhi S ρ e) ξ ζ A H ∧
      ∀ t : ℝ≥0, 0 < t → t ≤ τ →
        IsRepresentedBy (F.conn m t p) (A t) ∧ IsRepresentedBy (F.higgs m t p) (H t) := by
    obtain ⟨A, H, hAH⟩ := hClassical m
    exact ⟨ξ m, ζ m, A, H, hξ m, hζ m, hAH,
      hF b w hw m τ hτcap hBτ (hξ m) (hζ m) (hξs m) (hζs m) hAH⟩
  have hSol := ordinaryRestart_solutionCutoffs_tendsto_internal hv hκ hBτ hqτ hPτ F
    (fun m => hF₀ b _ m) hCutoffs
  have hLin := hL b w hw hCmem τ hτ hτcap v.U v.Z hv.2.2.2.2.2.2.1
  apply hClosed p τ w v hv
  · intro t ht
    obtain ⟨ha, hh⟩ := ordinaryPrepared_smoothSlice_internal (hp b) (hI ht)
    have hcA := continuous_of_continuous_comp_torusProj ha.continuous
    have hcH := continuous_of_continuous_comp_torusProj hh.continuous
    exact ⟨hcA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      hcH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩
  · intro t ht
    exact ⟨(hSol t ht).1, (hSol t ht).2, hLin t ht⟩

end ClosedPath

section EndpointSelection

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ γ₁ : ℝ}

local notation "State" => RestartState S ϰ a ε δ γ₀
local notation "Input" => State × Path
local notation "Timed" => ℝ≥0 × Input
local notation "Cap" => stateCap S ϰ a ε δ γ₀

/-- Internal (#100; C5 interface). Gate endpoint selection on positive times through the cap. -/
@[expose] def OrdinaryEndpointEnabled_internal (D : Input → ℝ≥0) : Set Input :=
  {p | 0 < D p ∧ D p ≤ Cap p.1}

/-- Internal (#100; C5 interface). The observed connection norm on an endpoint. -/
@[expose] noncomputable def ordinaryEndpointConnectionNorm_internal
    (S : YMHSetting n 𝔤 V) (ϰ ε δ γ₀ : ℝ) (z : Split 𝔤 V) : ℝ≥0∞ :=
  globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ)
    ε δ (rOf ϰ) γ₀ z.Aplus z.Aminus

/-- Internal (#100; C5 interface). The observed Higgs norm on an endpoint. -/
@[expose] noncomputable def ordinaryEndpointHiggsNorm_internal
    (S : YMHSetting n 𝔤 V) (ϰ ε δ γ₀ : ℝ) (z : Split 𝔤 V) : ℝ≥0∞ :=
  globalCovHolderNorm S (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ)
    ε δ (rOf ϰ) γ₀ z.Aplus z.Hminus

/-- Internal (#100; C5 interface). Removing a represented smooth field preserves
the little negative Hölder trace. -/
private theorem ordinaryEndpoint_sub_smooth_internal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {α : ℝ} {u v : TestDual E} {g : Torus2 → E} (hu : u ∈ negHolderSpace α)
    (hg : ContDiff ℝ ∞ (g ∘ torusProj)) (hv : IsRepresentedBy v g) :
    u - v ∈ negHolderSpace α := by
  obtain ⟨hDu, f, w, hf, hw⟩ := hu
  have hi (f : Torus2 → E) (hf : ContDiff ℝ ∞ (f ∘ torusProj)) : Integrable f :=
    (continuous_of_continuous_comp_torusProj hf.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgi := hi g hg
  refine ⟨hDu.sub (hv.isDistribution hgi), fun m => f m - g, fun m => w m - v,
    fun m => ⟨(hf m).1.sub hg, (hf m).2.sub hv (hi _ (hf m).1) hgi⟩, ?_⟩
  simpa only [sub_sub_sub_cancel_right] using hw

/-- Internal (#100; C5 interface). Smooth-background propagation gives finite
transported norms at the endpoint of a closed step. -/
theorem ordinaryRestart_endpointNorms_finite_internal {χ ρ : ℝ → ℝ} {w : ℝ → TestDual Noise}
    {d : Prepared S} {τ : ℝ≥0} {v : StepPath S} {b : State}
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hδ : 0 < δ)
    (hp : IsPrepared S ϰ (Cap b) b.val.1 d) (hτ : 0 < τ) (hτcap : τ ≤ Cap b)
    (hv : IsClosedStep S ϰ τ χ ρ d w v) :
    let z := v.state τ
    ordinaryEndpointConnectionNorm_internal S ϰ ε δ γ₀ z < ⊤ ∧
      ordinaryEndpointHiggsNorm_internal S ϰ ε δ γ₀ z < ⊤ := by
  let z := v.state τ
  have hslab : (τ : ℝ) ∈ Ioc 0 (Cap b : ℝ) := ⟨NNReal.coe_pos.mpr hτ, NNReal.coe_le_coe.mpr hτcap⟩
  have ht : (τ : ℝ) ∈ Ioc 0 (τ : ℝ) := ⟨hslab.1, le_rfl⟩
  obtain ⟨_, _, _, hA, hH, _, _, hSplit⟩ := hv
  obtain ⟨heA, heH, hRepA, hRepH⟩ := hSplit τ ht
  have hAs : ContDiff ℝ ∞ (z.Aplus ∘ torusProj) :=
    heA.symm ▸ (ordinaryPrepared_smoothSlice_internal hp hslab).1
  have hHs : ContDiff ℝ ∞ (z.Hplus ∘ torusProj) :=
    heH.symm ▸ (ordinaryPrepared_smoothSlice_internal hp hslab).2
  have hAr : z.Aminus ∈ negHolderSpace (-kappaOf ϰ) := by
    simpa only [sub_sub_cancel] using
      ordinaryEndpoint_sub_smooth_internal (hA.1 τ ⟨τ.coe_nonneg, le_rfl⟩) hAs hRepA
  have hHr : z.Hminus ∈ negHolderSpace (-kappaOf ϰ) := by
    simpa only [sub_sub_cancel] using
      ordinaryEndpoint_sub_smooth_internal (hH.1 τ ⟨τ.coe_nonneg, le_rfl⟩) hHs hRepH
  obtain ⟨B, hB⟩ := (existsUnique_isSmoothYMFlowFrom S hAs).1
  let R := (min (timeScale1 S ε δ (rOf ϰ) γ₀ z.Aplus 0) (timeScale2 S ε z.Aplus)).toReal
  have hR : R ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨ENNReal.toReal_pos ((timeScale_pos S (rOf ϰ) γ₀ hε hδ hAs).ne')
      (AdmissibleRestart.min_timeScale_ne_top S ε δ (rOf ϰ) γ₀ z.Aplus 0), ?_⟩
    have h : min (timeScale1 S ε δ (rOf ϰ) γ₀ z.Aplus 0) (timeScale2 S ε z.Aplus) ≤
        ENNReal.ofReal ε :=
      (min_le_left _ _).trans (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ
        (rOf ϰ) γ₀ z.Aplus 0)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans
      ((ENNReal.toReal_ofReal hε.le).le.trans hε₁)
  have hBI : IsYMFlowOn S (Icc 0 R) B :=
    ⟨hB.1.1.mono (prod_mono_left Icc_subset_Ici_self),
      fun t ht => hB.1.2 t (interior_mono Icc_subset_Ici_self ht)⟩
  obtain ⟨K, _, hK⟩ :=
    exists_uniform_covariantHeatJetOrderTwoNormCurv_le_of_isYMFlowOn_Icc
      S hκ hκ' hR.1 hR.2 hBI hAr
  have hCurv : covHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ) R B z.Aminus ≤
      covariantHeatJetOrderTwoNormCurv S (kappaOf ϰ) (-kappaOf ϰ) R B z.Aminus := by
    unfold covHolderNormCurv covariantHeatJetOrderTwoNormCurv
    refine le_iInf fun f => le_iInf fun hf => iInf_le_of_le f (iInf_le_of_le hf ?_)
    exact le_max_left _ _
  obtain ⟨W, _, hW⟩ := exists_contNegHolderOn_of_contDiffOn_torusLift (neg_lt_zero.mpr hκ) hBI.1
  have hInit := Proofs.restart_isInitialClassFlow_of_smooth_slab S hκ hR hBI
    (hW 0 ⟨le_rfl, hR.1.le⟩)
  obtain ⟨_, _, hNorm⟩ := hInit.exists_scalarPropagation_covHolderNorm_lt_top S hκ hκ' hR.2 hHr
  constructor
  · unfold ordinaryEndpointConnectionNorm_internal globalCovHolderNormCurv
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := K))
    exact iInf_le_of_le B (iInf_le_of_le hB (hCurv.trans (hK R ⟨hR.1, le_rfl⟩)))
  · unfold ordinaryEndpointHiggsNorm_internal globalCovHolderNorm
    exact lt_of_le_of_lt (iInf_le_of_le B (iInf_le_of_le hB le_rfl)) hNorm

/-- Internal (#100; C5 interface). Observations on the gated slab give the causal
endpoint and its least index at each endpoint with finite norms. -/
theorem ordinaryRestart_endpointMap_of_roughNorms_internal
    (hγ₁ : 4 < γ₁) (ha : 0 < a)
    (d : State → Prepared S) (Bext : State → ℝ → Torus2 → Conn)
    (hp : ∀ b, IsPrepared S ϰ (Cap b) b.val.1 (d b)) (hcap : Measurable Cap)
    (D : Input → ℝ≥0) (u : Input → StepPath S) (hD : Measurable D)
    (hStrict : ∀ b x x' (r : ℝ≥0),
      (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ r → x i = x' i) →
      D (b, x) < r → D (b, x') < r)
    (hPath : (⟨d, Bext, D, u, Prod.fst⟩ : RestartMaps S ϰ a ε δ γ₀).IsPathMeasurable)
    (hA : Measurable[_, borel Conn] (fun p : Timed × Torus2 => ((u p.1.2).state p.1.1).Aplus p.2))
    (hH : Measurable[_, borel V] (fun p : Timed × Torus2 => ((u p.1.2).state p.1.1).Hplus p.2))
    (hSmooth : ∀ (p : Input) (t : ℝ≥0),
      (((u p).state t).Aplus = (d p.1).B t + (d p.1).C t) ∧
        (((u p).state t).Hplus = (d p.1).H t))
    (hAm : Measurable (fun p : OrdinaryEndpointEnabled_internal D =>
      ordinaryEndpointConnectionNorm_internal S ϰ ε δ γ₀ ((u p).state (D p))))
    (hHm : Measurable (fun p : OrdinaryEndpointEnabled_internal D =>
      ordinaryEndpointHiggsNorm_internal S ϰ ε δ γ₀ ((u p).state (D p)))) :
    ∃ M : RestartMaps S ϰ a ε δ γ₀,
      M.plan = d ∧ M.continuation = Bext ∧ M.duration = D ∧ M.path = u ∧
      M.IsCausal ∧ M.IsPathMeasurable ∧
      ∀ p ∈ OrdinaryEndpointEnabled_internal D,
        let z := (u p).state (D p)
        ordinaryEndpointConnectionNorm_internal S ϰ ε δ γ₀ z < ⊤ →
        ordinaryEndpointHiggsNorm_internal S ϰ ε δ γ₀ z < ⊤ →
        (M.next p).val.1 = z ∧
          IsLeast (endpointIndices S ϰ a ε δ γ₀ γ₁ z) (M.next p).val.2 := by
  let Q := OrdinaryEndpointEnabled_internal D
  let z (p : Input) := (u p).state (D p)
  let enabled (b : State) (r : ℝ≥0) := 0 < r ∧ r ≤ Cap b
  have hQ : MeasurableSet Q :=
    (measurableSet_lt measurable_const hD).inter (measurableSet_le hD (hcap.comp measurable_fst))
  have hSc (p : Q) :
      ContDiff ℝ ∞ ((z p).Aplus ∘ torusProj) ∧ ContDiff ℝ ∞ ((z p).Hplus ∘ torusProj) := by
    have hpos : 0 < D p ∧ D p ≤ Cap p.val.1 := p.property
    have h := ordinaryPrepared_smoothSlice_internal (hp p.val.1)
      ⟨NNReal.coe_pos.mpr hpos.1, NNReal.coe_le_coe.mpr hpos.2⟩
    simpa only [z, (hSmooth p (D p)).1, (hSmooth p (D p)).2] using h
  have hm (x : Torus2) :
      Measurable[_, borel Conn] (fun p : Input => (z p).Aplus x) ∧
      Measurable[_, borel V] (fun p : Input => (z p).Hplus x) :=
    ⟨hA.comp ((hD.prodMk measurable_id).prodMk measurable_const),
      hH.comp ((hD.prodMk measurable_id).prodMk measurable_const)⟩
  have hEn := measurable_ordinaryEndpointEnergy_internal S (rOf ϰ) γ₁ (fun p : Q => z p)
    (fun p => (hSc p).1)
    (fun p => continuous_of_continuous_comp_torusProj (hSc p).2.continuous)
    (fun x => ⟨(hm x).1.comp measurable_subtype_coe, (hm x).2.comp measurable_subtype_coe⟩)
  have hTests (k : ℕ) : MeasurableSet
      {p | enabled p.1 (D p) ∧ k ∈ endpointIndices S ϰ a ε δ γ₀ γ₁ (z p)} := by
    have ht := measurable_ordinaryEndpointIndices_internal (a := a)
      (fun p : Q => z p) hSc hEn hAm hHm k
    convert hQ.subtype_image ht using 1
    ext p
    constructor
    · intro h
      exact ⟨⟨p, h.1⟩, h.2, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.property, hq⟩
  obtain ⟨M, hPlan, hCont, hDur, hU, hC, hM, hNext⟩ :=
    ordinaryRestart_endpointMap_internal d Bext D u enabled hD hStrict hPath hm hTests
  refine ⟨M, hPlan, hCont, hDur, hU, hC, hM, fun p hp ha₁ hh₁ => ?_⟩
  have h := hSc (⟨p, hp⟩ : Q)
  exact hNext p hp (ordinaryEndpointIndices_nonempty_internal hγ₁ ha _ h.1 h.2 ha₁ hh₁)

end EndpointSelection

section CutoffGraphMeasurability

/-- Internal (#100; C5 interface). A represented strong trace with prescribed coefficients. -/
private def OrdinaryCutoffTraceOf_internal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (κ : ℝ) (t : U) (u : Slab(E)) (c : Trace(E)) : Prop :=
  ∃ W : ℝ → TestDual E, IsContNegHolderOn (-κ) (Icc 0 (t : ℝ)) W ∧
    (∀ s ∈ Ioc 0 (t : ℝ), IsRepresentedBy (W s) (physical t u s)) ∧
    OrdinaryCutoffTrace_internal (W 0) c

/-- Internal (#100; C5 interface). The equations and bounds in the normalized cutoff graph. -/
@[expose] def OrdinaryCutoffInterior_internal (S : YMHSetting n 𝔤 V) (κ : ℝ)
    (CA : 𝔤 →ₗ[ℝ] 𝔤) (CH : V →ₗ[ℝ] V) (q : Data × Solutions) : Prop :=
  let t := q.1.1
  let B := physical t q.1.2.1
  let ξ := physical t q.1.2.2.1.1
  let ζ := physical t q.1.2.2.1.2
  let A := physical t q.2.1
  let H := physical t q.2.2
  IsYMFlowOn S (Ioc 0 (t : ℝ)) B ∧
  Proofs.CutoffEnhancement.LiftSmooth t A ∧ Proofs.CutoffEnhancement.LiftSmooth t H ∧
  (∀ s ∈ Ioo 0 (t : ℝ), ∀ x : Torus2,
    HasDerivAt (fun r => A r x) (symhEpsRhsConn S CA (A s) (B s) (H s) (ξ s) x) s ∧
    HasDerivAt (fun r => H r x) (symhEpsRhsHiggs S CH (A s) (B s) (H s) (ζ s) x) s) ∧
  (∃ C : ℝ, ∀ s ∈ Ioc 0 (t : ℝ), ∀ x : Torus2,
    s ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B s) x) ≤ C) ∧
  (∃ C : ℝ, ∀ s ∈ Ioc 0 (t : ℝ), ∀ x : Torus2,
    s ^ ((2 + κ) / 2) * ‖covDivCurvature S (B s) x‖ ≤ C) ∧
  (∃ C : ℝ, ∀ s ∈ Ioc 0 (t : ℝ), ∀ x : Torus2, s ^ (κ / 2) * ‖H s x‖ ≤ C) ∧
  (∃ C : ℝ, ∀ s ∈ Ioc 0 (t : ℝ), ∀ x : Torus2, ‖A s x - B s x‖ ≤ C)

/-- Internal (#100; C5 interface). The cutoff graph is Borel once its equations and
bounds are measured. Its three initial-trace conditions are Borel by tested traces. -/
theorem ordinaryCutoffSolutionGraph_borel_of_interior_internal (S : YMHSetting n 𝔤 V)
    {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    (CA : 𝔤 →ₗ[ℝ] 𝔤) (CH : V →ₗ[ℝ] V)
    (hi : MeasurableSet[borel (Data × Solutions)]
      {z | OrdinaryCutoffInterior_internal S κ CA CH z}) :
    MeasurableSet[borel (Data × Solutions)] (ordinaryCutoffSolutionGraph_internal S κ CA CH) := by
  let Z := Data × Solutions
  let : MeasurableSpace Z := borel Z
  let T (q : Z) := q.1.1
  let B (q : Z) := q.1.2.1
  let A (q : Z) := q.2.1
  let H (q : Z) := q.2.2
  let b (q : Z) := q.1.2.2.2.1
  let h (q : Z) := q.1.2.2.2.2
  have hcT : Continuous T := continuous_fst.fst
  have hcb : Continuous b := continuous_fst.snd.snd.snd.fst
  have hch : Continuous h := continuous_fst.snd.snd.snd.snd
  have hB : MeasurableSet {q : Z | OrdinaryCutoffTraceOf_internal κ (T q) (B q) (b q)} :=
    (hcT.prodMk (continuous_fst.snd.fst.prodMk hcb)).borel_measurable
      (measurableSet_deterministicPairTestedTrace_internal hκ hκ₂)
  have hA : MeasurableSet {q : Z | OrdinaryCutoffTraceOf_internal κ (T q) (A q) (b q)} :=
    (hcT.prodMk (continuous_snd.fst.prodMk hcb)).borel_measurable
      (measurableSet_deterministicPairTestedTrace_internal hκ hκ₂)
  have hH : MeasurableSet {q : Z | OrdinaryCutoffTraceOf_internal κ (T q) (H q) (h q)} :=
    (hcT.prodMk (continuous_snd.snd.prodMk hch)).borel_measurable
      (measurableSet_deterministicPairTestedTrace_internal hκ hκ₂)
  convert hi.inter (hB.inter (hA.inter hH)) using 1
  ext q
  constructor
  · rintro ⟨A₀, H₀, ha₀, hh₀, ⟨⟨_, hB, vB, hBs, hB₀, hBR⟩, hbc, hbd⟩,
      _, hAs, hHs, he, ⟨vA, hAt, hA₀, hAR⟩, ⟨vH, hHt, hH₀, hHR⟩, hh, ha⟩
    exact ⟨⟨hB, hAs, hHs, he, hbc, hbd, hh, ha⟩,
      ⟨vB, hBs, hBR, hB₀ ▸ ha₀⟩, ⟨vA, hAt, hAR, hA₀ ▸ ha₀⟩, ⟨vH, hHt, hHR, hH₀ ▸ hh₀⟩⟩
  · rintro ⟨⟨hB, hAs, hHs, he, hbc, hbd, hh, ha⟩, ⟨vB, hBs, hBR, hB₀⟩,
      ⟨vA, hAt, hAR, hA₀⟩, ⟨vH, hHt, hHR, hH₀⟩⟩
    have ht := (T q).property.1
    have h0 : (0 : ℝ) ∈ Icc 0 (T q : ℝ) := ⟨le_rfl, ht.le⟩
    have hInit := ordinaryCutoffTrace_eq_internal (hAt.1 0 h0).1 (hBs.1 0 h0).1 hA₀ hB₀
    exact ⟨vB 0, vH 0, hB₀, hH₀, ⟨⟨ht, hB, vB, hBs, rfl, hBR⟩, hbc, hbd⟩,
      ht, hAs, hHs, he, ⟨vA, hAt, hInit, hAR⟩, ⟨vH, hHt, rfl, hHR⟩, hh, ha⟩

end CutoffGraphMeasurability

section AcceptedStep

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ γ₁ : ℝ}

local notation "State" => RestartState S ϰ a ε δ γ₀
local notation "Input" => State × Path
local notation "Cap" => stateCap S ϰ a ε δ γ₀

/-- Internal (#100; C5 interface). Assemble an attained lifetime, a tested closed path,
and a least-index endpoint on the intersection of their common events. -/
theorem ordinaryRestart_assembleAcceptedStep_internal {χ ρ : ℝ → ℝ}
    (d : State → Prepared S) (Bext : State → ℝ → Torus2 → Conn)
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hδ : 0 < δ)
    (hPrep : ∀ b, IsPrepared S ϰ (Cap b) b.val.1 (d b))
    (D : Input → ℝ≥0) (u : Input → StepPath S) (M : RestartMaps S ϰ a ε δ γ₀)
    (hPlan : M.plan = d) (hCont : M.continuation = Bext)
    (hD : M.duration = D) (hU : M.path = u) (hC : M.IsCausal) (hP : M.IsPathMeasurable)
    (Ecert Elinear Epath : Set Input)
    (hmCert : MeasurableSet Ecert) (hfCert : WienerFull.{uLaw, _, _, _} Ecert)
    (hmLinear : MeasurableSet Elinear) (hfLinear : WienerFull.{uLaw, _, _, _} Elinear)
    (hmPath : MeasurableSet Epath) (hfPath : WienerFull.{uLaw, _, _, _} Epath)
    (hCert : ∀ b (w : ℝ → TestDual Noise), RegularNoisePath w →
      let i := (b, testedWienerPath (fun _ : Unit => w) ())
      let τ := D i
      i ∈ Ecert → 0 < τ ∧ τ ≤ Cap b ∧
        τ = ordinaryLifetime S ϰ (Cap b) χ ρ (d b) (Bext b) w ∧
        certifiedAt S ϰ (Cap b) τ χ ρ (d b) (Bext b) w)
    (hLinear : ∀ b (w : ℝ → TestDual Noise), RegularNoisePath w →
      (b, testedWienerPath (fun _ : Unit => w) ()) ∈ Elinear →
      ∀ s : ℝ≥0, 0 < s → s ≤ Cap b → PathwiseLinearFacts S ϰ s χ ρ (d b) w)
    (hClosed : ∀ b (w : ℝ → TestDual Noise), RegularNoisePath w →
      let i := (b, testedWienerPath (fun _ : Unit => w) ())
      let τ := D i
      i ∈ Epath → 0 < τ → τ ≤ Cap b → certifiedAt S ϰ (Cap b) τ χ ρ (d b) (Bext b) w →
      PathwiseLinearFacts S ϰ τ χ ρ (d b) w → IsClosedStep S ϰ τ χ ρ (d b) w (u i))
    (hNext : ∀ i ∈ OrdinaryEndpointEnabled_internal D,
      let z := (u i).state (D i)
      ordinaryEndpointConnectionNorm_internal S ϰ ε δ γ₀ z < ⊤ →
      ordinaryEndpointHiggsNorm_internal S ϰ ε δ γ₀ z < ⊤ →
      (M.next i).val.1 = z ∧ IsLeast (endpointIndices S ϰ a ε δ γ₀ γ₁ z) (M.next i).val.2) :
    ∃ E : Set Input,
      M.plan = d ∧ M.continuation = Bext ∧ M.IsCausal ∧ M.IsPathMeasurable ∧
      MeasurableSet E ∧ WienerFull.{uLaw, _, _, _} E ∧
      ∀ b (w : ℝ → TestDual Noise), RegularNoisePath w →
        let i := (b, testedWienerPath (fun _ : Unit => w) ())
        let T := Cap b
        let τ := M.duration i
        let u := M.path i
        i ∈ E → 0 < τ ∧ τ ≤ T ∧ τ = ordinaryLifetime S ϰ T χ ρ (d b) (Bext b) w ∧
          certifiedAt S ϰ T τ χ ρ (d b) (Bext b) w ∧
          PathwiseLinearFacts S ϰ τ χ ρ (d b) w ∧ IsClosedStep S ϰ τ χ ρ (d b) w u ∧
          (M.next i).val.1 = u.state τ ∧
          IsLeast (endpointIndices S ϰ a ε δ γ₀ γ₁ (u.state τ)) (M.next i).val.2 := by
  refine ⟨Ecert ∩ Elinear ∩ Epath, hPlan, hCont, hC, hP,
    (hmCert.inter hmLinear).inter hmPath, ?_, ?_⟩
  · intro Ω mΩ P hP 𝓕 W hW b
    filter_upwards [hfCert P 𝓕 W hW b, hfLinear P 𝓕 W hW b, hfPath P 𝓕 W hW b] with x hc hl hp
    exact ⟨⟨hc, hl⟩, hp⟩
  · intro b w hw i T τ v hi
    dsimp only [τ, v]
    rw [hD, hU]
    obtain ⟨hpos, hcap, heq, hc⟩ := hCert b w hw hi.1.1
    have hl := hLinear b w hw hi.1.2 (D i) hpos hcap
    have hp := hClosed b w hw hi.2 hpos hcap hc hl
    obtain ⟨ha, hh⟩ := ordinaryRestart_endpointNorms_finite_internal hκ hκ' hε hε₁ hδ
      (hPrep b) hpos hcap hp
    exact ⟨hpos, hcap, heq, hc, hl, hp, hNext i ⟨hpos, hcap⟩ ha hh⟩

end AcceptedStep

end CutoffGraph

end YangMillsGlobal

end
