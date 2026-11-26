module

public import YangMillsGlobal.Global.OrdinaryPreparationSelection
public import YangMillsGlobal.Global.OrdinaryCertificateClosure
public import YangMillsGlobal.Global.OrdinaryClosedStep

import YangMillsGlobal.Global.MeasurableRestartState
import YangMillsGlobal.Global.OrdinaryForecastMajorantFive
import YangMillsGlobal.Global.OrdinaryForecastRows
import YangMillsGlobal.Global.OrdinaryIterationTermsTwo
import YangMillsGlobal.Global.OrdinaryLifetimeAt
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.Global.OrdinarySignedForecast
import YangMillsGlobal.Global.RoughRestartMoments
import YangMillsGlobal.Deterministic.LargeHiggsStartup
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.GlobalSmooth
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Ordinary restart packet clauses at a stopped state -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace YangMillsGlobal

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- Internal (#100; packet clauses). The four actual terms restricted to agreement,
conditioned at the forecast base. -/
@[expose] def expectationOneStepAt_internal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} (γ₁ K Cchange : ℝ)
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise)
    (M : RestartMaps S ϰ a ε δ γ₀) : Prop :=
  4 < γ₁ →
  ∀ (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ),
    (∀ᵐ x ∂P, σ x ≠ ⊤) →
    ∀ b : Ω → RestartState S ϰ a ε δ γ₀, Measurable[hσ.measurableSpace] b →
    let T := stateCap S ϰ a ε δ γ₀ ∘ b
    let zstar := fun x => plannedSplit (M.plan (b x)) (T x)
    let Lstar := fun x => forecastIndex S ϰ γ₁ (zstar x).Aplus (zstar x).Hplus
    let tstar := fun x => forecastCap S ϰ ε δ γ₀ γ₁ (zstar x).Aplus (zstar x).Hplus
    let p := adjacentSlabs W σ b M
    let G := agreement (fun x => M.duration (p x).first) T
      (fun x => M.duration (p x).second) tstar (fun x => (p x).second.1.val.2) Lstar
    MeasurableSet G ∧ (∀ᵐ x ∂P, 0 < tstar x) ∧
    ∃ X : Ω → ℝ, AEMeasurable X P ∧
      (∀ᵐ x ∂P,
        let j := p x
        let z := j.second.1.val.1
        let d := M.plan j.second.1
        let τ := M.duration j.first
        let t := M.duration j.second
        let u := M.path j.first
        let Row := IsStepEnergyTransfer S ϰ t d z (u.U τ) (u.Z τ)
        (∃ h Hplus v vlin, Row h Hplus v vlin) ∧
        ∀ h Hplus v vlin, Row h Hplus v vlin →
          X x = iterationTerms S γ₁ K t d.Bplus z.Hplus vlin) ∧
      SignedConditionalBound P hσ.measurableSpace (G.indicator X)
        (fun x => Cchange * (tstar x : ℝ)⁻¹)

/-- Internal (#100; packet clauses). The next-state identification for the ordinary restart. -/
@[expose] def RestartEndpointAt_internal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} (γ₁ : ℝ)
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise)
    (M : RestartMaps S ϰ a ε δ γ₀) : Prop :=
  4 < γ₁ →
  ∀ (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ),
    (∀ᵐ x ∂P, σ x ≠ ⊤) →
    ∀ b : Ω → RestartState S ϰ a ε δ γ₀, Measurable[hσ.measurableSpace] b →
    ∃ hπ : IsStoppingTime 𝓕 (restartEnd M W σ b),
      Measurable[hπ.measurableSpace] (fun x => M.next (restartInput W σ b x)) ∧
      (∀ᵐ x ∂P,
        let i := restartInput W σ b x
        (M.next i).val.1 = (M.path i).state (M.duration i) ∧
          IsLeast (endpointIndices S ϰ a ε δ γ₀ γ₁ (M.next i).val.1) (M.next i).val.2)

variable {S : YMHSetting n 𝔤 V} {C₀ ϰ a ε δ γ₀ γ₁ Krough : ℝ}
  {χ ρ : ℝ → ℝ}

local notation "State" => RestartState S ϰ a ε δ γ₀
local notation "Input" => State × TestedWienerPath Noise

/-- Internal (#100; packet clauses). A common Wiener event holds at a finite stopped input. -/
private theorem ae_packetWienerFull_internal {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) (hfin : ∀ᵐ x ∂P, σ x ≠ ⊤)
    {b : Ω → State} (hb : Measurable[hσ.measurableSpace] b)
    {E : Set Input} (hE : MeasurableSet E) (hFull : WienerFull.{uLaw, _, _, _} E) :
    ∀ᵐ x ∂P, restartInput W σ b x ∈ E := by
  apply hW.ae_ordinaryRestart_mem_of_ae_ae hσ hfin hb hE
  exact Eventually.of_forall fun q =>
    (ae_map_iff hW.measurable_testedWienerPath.aemeasurable
      (hE.preimage measurable_prodMk_left)).2 (hFull P 𝓕 W hW q)

/-- Internal (#100; packet clauses). C5 gives the stopped endpoint and its least index. -/
theorem RestartEndpointAt_of_closeAndSelect_internal
    {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous] (W : Ω → ℝ → TestDual Noise)
    (hW : IsCylindricalWiener 𝓕 P W)
    (d : State → Prepared S) (Bext : State → ℝ → Torus2 → Conn)
    (_hPrep : MeasurablePreparation S d Bext)
    (_hHrough : ∀ φ, Measurable[_, borel V] (fun b => (d b).Hrough φ))
    (_hData : ∀ b, let T := stateCap S ϰ a ε δ γ₀ b
      IsCapPreparation S C₀ ϰ T b.val.1 (d b) (Bext b) ∧
      PreparedSlabBoundsWeak S C₀ ϰ a γ₀ T b.val.1 (d b) ∧
      HasIterationWitness S C₀ ϰ a Krough T b.val.1 (d b))
    (M : RestartMaps S ϰ a ε δ γ₀) (E : Set Input)
    (hClose : M.plan = d ∧ M.continuation = Bext ∧ M.IsCausal ∧ M.IsPathMeasurable ∧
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
          IsLeast (endpointIndices S ϰ a ε δ γ₀ γ₁ (u.state τ)) (M.next i).val.2) :
    RestartEndpointAt_internal γ₁ P 𝓕 W M := by
  intro _hγ₁ σ hσ hfin b hb
  obtain ⟨_, _, hC, _, hE, hFull, hPath⟩ := hClose
  have hStrict := fun q x x' r hp hd => (hC.2.2 q x x' r hp hd).1
  refine ⟨hW.isStoppingTime_ordinaryRestartEndpoint hσ hb hC.1 hStrict,
    hW.measurable_ordinaryRestartEndpointState hσ hb hC.1 hStrict hC.2.1
      (fun q x x' r hp hd => (hC.2.2 q x x' r hp hd).2), ?_⟩
  filter_upwards [ae_packetWienerFull_internal hW hσ hfin hb hE hFull] with x hx
  obtain ⟨_, _, _, _, _, _, heq, hleast⟩ :=
    hPath (b x) (shiftNoise W σ x)
      ⟨hW.isDistribution_shiftNoise σ x, hW.continuous_shiftNoise σ x⟩ hx
  exact ⟨heq, heq.symm ▸ hleast⟩

/-- Internal (#100; packet clauses). Every prepared cap is positive and bounded by ε. -/
private theorem packetCap_range_internal (hε : 0 ≤ ε) (b : State) {d : Prepared S}
    (hd : IsPrepared S ϰ (stateCap S ϰ a ε δ γ₀ b) b.val.1 d) :
    (stateCap S ϰ a ε δ γ₀ b : ℝ) ∈ Ioc 0 ε := by
  obtain ⟨_, _, _, _, _, _, _, _, hFlow, _⟩ := hd
  refine ⟨hFlow.1.1, ?_⟩
  rw [stateCap, capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
  exact AdmissibleRestart.restartHorizon_le_eps S δ (rOf ϰ) γ₀ b.val.2 hε
    b.val.1.Aplus b.val.1.Hplus

/-- Internal (#100; packet clauses). The initial-class curvature bounds give the weighted
norms required for the large Higgs equation. -/
private theorem packetDeterministicBackground_internal {κ T : ℝ} {A₀ : TestDual Conn}
    {B : ℝ → Torus2 → Conn} (hB : IsInitialClassFlow S κ T A₀ B) :
    IsDeterministicBackground S κ T A₀ B := by
  obtain ⟨hFlow, ⟨M, hM⟩, N, hN⟩ := hB
  refine ⟨hFlow, ?_, ?_⟩
  · refine (iSup₂_le fun t ht => iSup_le fun x => ?_).trans_lt
      (ENNReal.ofReal_lt_top (r := M))
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [twoFormNorm_curvature_eq_norm] using hM t ht x
  · apply ENNReal.sum_lt_top.mpr
    intro i _
    refine (iSup₂_le fun t ht => iSup_le fun x => ?_).trans_lt
      (ENNReal.ofReal_lt_top (r := N))
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
      show 1 + κ / 2 = (2 + κ) / 2 by ring]
    apply ENNReal.ofReal_le_ofReal
    have h := hN t ht x
    rw [Proofs.norm_covDivCurvature_eq_norm_covariantGradient_curvature01] at h
    exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le
      (covariantGradient S.bracket (B t) (fun y => curvature S (B t) y 0 1) x) i)
      (Real.rpow_nonneg ht.1.le _)).trans h

/-- Internal (#100; packet clauses). A cap-wide large Higgs solution restricts to the
positive accepted duration. -/
private theorem packetLargeHiggs_restrict_internal {r T t : ℝ}
    {B C : ℝ → Torus2 → Conn} {h₀ : Torus2 → V} {h : ℝ → Torus2 → V}
    (ht : t ≤ T) (hh : IsLargeHiggs S r T B C h₀ h) : IsLargeHiggs S r t B C h₀ h := by
  have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht
  exact ⟨⟨hh.1.1.mono (prod_mono hsub Subset.rfl),
    fun s hs => hh.1.2 s (interior_mono hsub hs)⟩,
    hh.2.1, hh.2.2.mono_left (nhdsWithin_mono 0 hsub)⟩

/-- Internal (#100; packet clauses). A propagation uses only the operator on its slab. -/
private theorem packetPropagation_congr_internal {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {κ t : ℝ} {f : TestDual F}
    {v : ℝ → Torus2 → F} {L L' : ℝ → (Torus2 → F) → Torus2 → F}
    (he : EqOn L L' (Ioc 0 t)) (hv : IsPropagationFrom L κ t f v) :
    IsPropagationFrom L' κ t f v := by
  refine ⟨⟨hv.1.1, fun s hs x => ?_⟩, hv.2⟩
  rw [← he (interior_subset hs)]
  exact hv.1.2 s hs x

/-- Internal (#100; packet clauses). Equal backgrounds on the slab give the same
transfer predicates. -/
private theorem packetTransfer_congr_internal {κ t : ℝ}
    {A B : ℝ → Torus2 → Conn} {U : TestDual Conn} {H Z : TestDual V}
    {v : TransferRows 𝔤 V} (he : EqOn A B (Ioc 0 t))
    (hv : IsTransfer S κ t A H U Z v) : IsTransfer S κ t B H U Z v := by
  have h (s : ℝ) (hs : s ∈ Ioc 0 t) := he hs
  exact ⟨packetPropagation_congr_internal (fun s hs => by rw [h s hs]) hv.1,
    packetPropagation_congr_internal (fun s hs => by rw [h s hs]) hv.2.1,
    packetPropagation_congr_internal (fun s hs => by rw [h s hs]) hv.2.2⟩

/-- Internal (#100; packet clauses). Combine uniform component estimates into the
fixed-history majorant. -/
private theorem packetForecastRowsBound_internal
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise} (hW : IsCylindricalWiener 𝓕 P W)
    {T t : ℝ≥0} (hT : (T : ℝ) ∈ Ioc 0 (1 / 128)) (ht : (t : ℝ) ∈ Ioc 0 (1 / 128))
    {z : Split 𝔤 V} {d : Prepared S} (hPrep : IsPrepared S ϰ T z d)
    {zstar : Split 𝔤 V} {Bstar : ℝ → Torus2 → Conn}
    (hBstar : IsSmoothYMFlowFrom S zstar.Aplus Bstar)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    {K Csq Ccross Chiggs : ℝ} (hK : 0 ≤ K) (v : Ω → TransferRows 𝔤 V)
    (hv : ∀ᵐ x ∂P, ∃ (U : ℝ → TestDual Conn) (Z : ℝ → TestDual V) (Hplus : TestDual V),
      IsLinearLimit ϰ T χ ρ d.q d.p (W x) U Z ∧ IsRepresentedBy Hplus zstar.Hplus ∧
      IsTransfer S (kappaOf ϰ) t Bstar Hplus (U T) (Z T) (v x))
    (hSquare :
      let q x := ∫ y, ‖covariantCurl S (Bstar t) ((v x).a t) y‖ ^ 2
      let div x := ∫ y, ‖covCodiff S.bracket (Bstar t) ((v x).a t) y‖ ^ 2
      Integrable q P ∧ Integrable div P ∧ (∫ x, q x + div x ∂P) ≤ Csq * (t : ℝ)⁻¹)
    (hCross :
      let curvSup (B : ℝ → Torus2 → Conn) r := ⨆ x, ‖curvature S (B r) x 0 1‖
      let growth := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        ((∫ r in (0 : ℝ)..(T : ℝ), curvSup d.B r) + ∫ r in (0 : ℝ)..(t : ℝ), curvSup Bstar r))
      4 * growth * Real.sqrt T * Real.sqrt (∫ x, ‖covDivCurvature S (Bstar t) x‖ ^ 2) ≤
        Ccross * (t : ℝ)⁻¹)
    (hHiggs :
      let h x := K * (eLpNorm zstar.Hplus 4 volume).toReal ^ (γ₁ - 4) *
        |∫ y, ‖(v x).hplus t y‖ ^ 2 * inner ℝ ((v x).hplus t y) ((v x).hminus t y)|
      Integrable h P ∧ (∫ x, h x ∂P) ≤ Chiggs * (t : ℝ)⁻¹) :
    ForecastRowsBound P
      (fun x => iterationTerms S γ₁ K t Bstar zstar.Hplus (v x))
      (fun x => forecastMajorant S γ₁ K t Bstar zstar.Hplus (v x))
      ((2 * Csq + Ccross + Chiggs) * (t : ℝ)⁻¹) := by
  obtain ⟨hκ, hκ', _⟩ := hPrep.exponents_internal
  have hκ₁ : kappaOf ϰ < 1 := hκ'.trans (by norm_num)
  have hd' : IsPrepared S ϰ (Real.toNNReal (T : ℝ)) z d := by
    simpa only [Real.toNNReal_coe] using hPrep
  obtain ⟨hField, hTests⟩ := forecastConnection_window_moments_internal S hW
    hκ hκ₁ hT ht hd' hBstar hχ hρ (fun x => (v x).a)
    (hv.mono fun _ ⟨U, Z, _, hLim, _, hTransfer⟩ => ⟨U, Z, hLim, hTransfer.1⟩)
  have hSmooth := contDiff_torusLift_slice hBstar.1.1
    (show (t : ℝ) ∈ Ici 0 from t.coe_nonneg)
  have hFlow : IsYMFlowOn S (Icc 0 (t : ℝ)) Bstar := hBstar.1.mono Icc_subset_Ici_self
  have hFtime := Proofs.contDiffOn_curvature_torusLift S ht.1 (m := 1)
    (hFlow.1.of_le (by simp)) 0 1
  let A := Bstar t
  let F (x : Torus2) := curvature S A x 0 1
  have hF' : ContDiff ℝ 1 (F ∘ torusProj) :=
    contDiff_torusLift_slice (f := fun s x => curvature S (Bstar s) x 0 1) hFtime
      (show (t : ℝ) ∈ Icc 0 (t : ℝ) from ⟨ht.1.le, le_rfl⟩)
  have hF : Continuous F := continuous_of_continuous_comp_torusProj hF'.continuous
  have hb := forecastBracket_integrable_internal S P hF hField
  have hv₂ : ∀ᵐ x ∂P, ContDiff ℝ 2 ((v x).a t ∘ torusProj) := by
    filter_upwards [hv] with x ⟨_, _, _, _, _, hTransfer⟩
    exact (contDiff_torusLift_slice hTransfer.1.1.1
      (show (t : ℝ) ∈ Ioc 0 (t : ℝ) from ⟨ht.1, le_rfl⟩)).of_le (by simp)
  have hA : ContDiff ℝ 1 (A ∘ torusProj) := hSmooth.of_le (by simp)
  have hDiv : Continuous (covDivCurvature S A) := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.continuous.comp
    refine continuous_pi fun j => ?_
    fin_cases j
    · change Continuous (fun x => covDivCurvature S A x 0)
      simpa only [covDivCurvature_apply_zero] using continuous_covD_bracket S hA hF' 1
    · change Continuous (fun x => covDivCurvature S A x 1)
      simp only [covDivCurvature_apply_one]
      exact (continuous_covD_bracket S hA hF' 0).neg
  obtain ⟨hCrossLp, hCrossBd⟩ :=
    hTests (covDivCurvature S A) (hDiv.memLp_of_hasCompactSupport (.of_compactSpace _))
  obtain ⟨hc, hCrossMean⟩ := forecastCurl_cross_of_test_moment_internal S hA hF'
    (hv₂.mono fun _ h => h.of_le (by simp)) (by positivity) hCrossLp hCrossBd
  exact forecastRowsBound_of_moments_internal S P hK (hSmooth.of_le (by simp)) hv₂
    hSquare.1 hSquare.2.1 hc hb hHiggs.1 hSquare.2.2
    (hCrossMean.trans (le_trans (by ring_nf; exact le_rfl) hCross)) hHiggs.2

/-- Internal (#100; packet clauses). Forecast integrals on a fixed state agree with the
integrals under the tested-path law. -/
private theorem packetForecastRowsBound_map_internal {Ω R : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace R] {P : Measure Ω}
    {N : Ω → R} (hN : Measurable[mΩ, _] N) {Y Q : R → ℝ}
    (hY : Measurable[_, borel ℝ] Y) (hQ : Measurable[_, borel ℝ] Q) {C : ℝ}
    (h : ForecastRowsBound P (Y ∘ N) (Q ∘ N) C) :
    ForecastRowsBound (P.map N) Y Q C := by
  obtain ⟨hYi, hQi, hLe, hInt⟩ := h
  refine ⟨(integrable_map_measure hY.aestronglyMeasurable hN.aemeasurable).2 hYi,
    (integrable_map_measure hQ.aestronglyMeasurable hN.aemeasurable).2 hQi, ?_, ?_⟩
  · exact (ae_map_iff hN.aemeasurable
      ((measurableSet_le hY hQ).inter (measurableSet_le measurable_const hQ))).2 hLe
  · exact (integral_map hN.aemeasurable hQ.aestronglyMeasurable).le.trans hInt

/-- Internal (#100; packet clauses). In the ordinary window the forecast uses both
linear fields at the same endpoint. -/
private theorem packetForecastOrdinary_transfer_internal
    {T t : ℝ≥0} {d : Prepared S} {Bstar : ℝ → Torus2 → Conn} {H : Torus2 → V}
    {v : TransferRows 𝔤 V} {w : ℝ → TestDual Noise} {U : ℝ → TestDual Conn}
    {Z : ℝ → TestDual V} (hw0 : w 0 = 0)
    (hLinear : IsLinearLimit ϰ T χ ρ d.q d.p w U Z)
    (hRow : ∀ (U Zc : ℝ → TestDual Conn) (Q Z : ℝ → TestDual V),
      IsLinearLimit ϰ T χ ρ d.q d.p w U Z →
      IsLinearLimit ϰ ((T : ℝ) - (↑(0 : ℝ≥0) : ℝ)) χ ρ
        (fun r y a x => d.q ((↑(0 : ℝ≥0) : ℝ) + r) y ((↑(0 : ℝ≥0) : ℝ) + a) x)
        (fun r y a x => d.p ((↑(0 : ℝ≥0) : ℝ) + r) y ((↑(0 : ℝ≥0) : ℝ) + a) x)
        (fun r => w ((↑(0 : ℝ≥0) : ℝ) + r) - w (↑(0 : ℝ≥0) : ℝ)) Zc Q →
      ∃ Hplus : TestDual V, IsRepresentedBy Hplus H ∧
        IsTransfer S (kappaOf ϰ) t Bstar Hplus (Zc ((T : ℝ) - (↑(0 : ℝ≥0) : ℝ))) (Z T) v) :
    ∃ Hplus : TestDual V, IsRepresentedBy Hplus H ∧
      IsTransfer S (kappaOf ϰ) t Bstar Hplus (U T) (Z T) v := by
  simpa only [NNReal.coe_zero, sub_zero] using hRow U U Z Z hLinear
    (by simpa only [NNReal.coe_zero, sub_zero, zero_add, hw0] using hLinear)

/-- Internal (#100; packet clauses). The majorant is uniform over laws on each prepared history. -/
private def PacketForecastBound_internal
    (S : YMHSetting n 𝔤 V) (C₀ ϰ a ε δ γ₀ γ₁ Krough K Cchange : ℝ) (χ ρ : ℝ → ℝ) : Prop :=
  ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise), IsCylindricalWiener 𝓕 P W →
    ∀ (b : RestartState S ϰ a ε δ γ₀) (d : Prepared S)
      (Bext Bstar : ℝ → Torus2 → Conn) (v : Ω → TransferRows 𝔤 V),
      let T := stateCap S ϰ a ε δ γ₀ b
      let zstar := plannedSplit d T
      let t := forecastCap S ϰ ε δ γ₀ γ₁ zstar.Aplus zstar.Hplus
      (T : ℝ) ∈ Ioc 0 (1 / 128) → (t : ℝ) ∈ Ioc 0 (1 / 128) →
      IsCapPreparation S C₀ ϰ T b.val.1 d Bext →
      PreparedSlabBoundsWeak S C₀ ϰ a γ₀ T b.val.1 d →
      HasIterationWitness S C₀ ϰ a Krough T b.val.1 d →
      IsSmoothYMFlowFrom S zstar.Aplus Bstar →
      (∀ᵐ x ∂P, ∃ (U : ℝ → TestDual Conn) (Z : ℝ → TestDual V) (Hplus : TestDual V),
        IsLinearLimit ϰ T χ ρ d.q d.p (W x) U Z ∧ IsRepresentedBy Hplus zstar.Hplus ∧
        IsTransfer S (kappaOf ϰ) t Bstar Hplus (U T) (Z T) (v x)) →
      ForecastRowsBound P
        (fun x => iterationTerms S γ₁ K t Bstar zstar.Hplus (v x))
        (fun x => forecastMajorant S γ₁ K t Bstar zstar.Hplus (v x))
        (Cchange * (t : ℝ)⁻¹)

/-- Internal (#100; packet clauses). The fixed-history bound has a coefficient independent
of the cap parameter and mollifier. -/
private theorem packetUniformForecastBound_internal (S : YMHSetting n 𝔤 V) :
    ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
    ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ ε₀ > (0 : ℝ), ∀ Krough > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) ε₀,
    ∃ Cchange : ℝ → ℝ, (∀ K > (0 : ℝ), 0 < Cchange K) ∧
    ∀ δ > (0 : ℝ), ∀ ρ ∈ mollifierClass, ∀ K > (0 : ℝ),
      PacketForecastBound_internal.{uLaw, _, _} S C₀ ϰ a ε δ γ₀ γ₁ Krough K (Cchange K) χ ρ := by
  classical
  intro χ hχ
  filter_upwards [ordinaryForecastSquareControls_internal_thm.{uLaw, _, _} S,
    ordinaryForecastCrossControls_internal_thm S,
    ordinaryForecastHiggsControls_internal_thm.{uLaw, _, _} S] with C₀ hSquare hCross hHiggs
  filter_upwards [hSquare, hCross, hHiggs] with γ₀ hSquare hCross hHiggs
  filter_upwards [hSquare, hCross, hHiggs] with γ₁ hSquare hCross hHiggs
  filter_upwards [hSquare, hCross, hHiggs] with a hSquare hCross hHiggs
  filter_upwards [hSquare, hCross, hHiggs] with ϰ hSquare hCross hHiggs
  obtain ⟨es, hes, hSquare⟩ := hSquare
  obtain ⟨ec, hec, hCross⟩ := hCross
  obtain ⟨eh, heh, hHiggs⟩ := hHiggs
  refine ⟨min es (min ec eh), lt_min hes (lt_min hec heh), ?_⟩
  intro Krough hKrough ε hε
  have hεs := hε.2.trans (min_le_left es (min ec eh))
  have hεc := hε.2.trans ((min_le_right es (min ec eh)).trans (min_le_left ec eh))
  have hεh := hε.2.trans ((min_le_right es (min ec eh)).trans (min_le_right ec eh))
  obtain ⟨Csq, hCsq, hSquare⟩ := hSquare Krough hKrough
  obtain ⟨Ccross, hCcross, hCross⟩ := hCross ε ⟨hε.1, hεc⟩
  let Cchange (K : ℝ) : ℝ := if hK : 0 < K then
    2 * Csq + Ccross + (hHiggs K hK).choose else 1
  refine ⟨Cchange, ?_, ?_⟩
  · intro K hK
    simp only [Cchange, dite_eq_left hK]
    exact add_pos (add_pos (by positivity) hCcross) (hHiggs K hK).choose_spec.1
  intro δ hδ ρ hρ K hK Ω mΩ P _hP 𝓕 W hW b d Bext Bstar v T zstar t
    hT ht hPrep hSlab hWitness hBstar hv
  have hTpos := NNReal.coe_pos.mp hT.1
  have htpos := NNReal.coe_pos.mp ht.1
  have hs := hSquare ε ⟨hε.1, hεs⟩ δ hδ χ hχ ρ hρ P 𝓕 W hW b d Bext Bstar
    (fun x => (v x).a) hTpos htpos hPrep hSlab hWitness hBstar
    (hv.mono fun _ ⟨U, Z, _, hLim, _, hTransfer⟩ => ⟨U, Z, hLim, hTransfer.1⟩)
  have hc := hCross δ hδ b d Bext Bstar hTpos htpos hPrep hSlab hBstar
  have hh := (hHiggs K hK).choose_spec.2 ε ⟨hε.1, hεh⟩ δ hδ χ hχ ρ hρ P 𝓕 W hW b
    d Bext Bstar v hTpos htpos hPrep hSlab hBstar hv
  simpa only [Cchange, dite_eq_left hK] using
    packetForecastRowsBound_internal P hW hT ht hPrep.1
      (zstar := zstar) hBstar hχ hρ hK.le v hv hs hc hh

/-- Internal (#100; packet clauses). Transfer the fixed-history majorant and identify it
with the actual row on the agreement event. -/
private theorem packetExpectationAt_internal
    {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous] (W : Ω → ℝ → TestDual Noise)
    (hW : IsCylindricalWiener 𝓕 P W)
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (hε : ε ∈ Ioc (0 : ℝ) (1 / 128)) (hδ : 0 < δ)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    {K Cchange : ℝ}
    (hMajorant : PacketForecastBound_internal.{uLaw, _, _} S C₀ ϰ a ε δ γ₀ γ₁ Krough K Cchange χ ρ)
    (d : State → Prepared S) (Bext : State → ℝ → Torus2 → Conn)
    (hPrep : MeasurablePreparation S d Bext)
    (hData : ∀ b, let T := stateCap S ϰ a ε δ γ₀ b
      IsCapPreparation S C₀ ϰ T b.val.1 (d b) (Bext b) ∧
      PreparedSlabBoundsWeak S C₀ ϰ a γ₀ T b.val.1 (d b) ∧
      HasIterationWitness S C₀ ϰ a Krough T b.val.1 (d b))
    (hLargeOn : ∀ q : State, ∃ h,
      IsLargeHiggs S (rOf ϰ) (stateCap S ϰ a ε δ γ₀ q) (d q).B (d q).C
        (fun y => S.ρ ((d q).g 0 y) (q.val.1.Hplus y)) h)
    (M : RestartMaps S ϰ a ε δ γ₀) (E : Set Input)
    (hClose : M.plan = d ∧ M.continuation = Bext ∧ M.IsCausal ∧ M.IsPathMeasurable ∧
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
          IsLeast (endpointIndices S ϰ a ε δ γ₀ γ₁ (u.state τ)) (M.next i).val.2)
    : expectationOneStepAt_internal γ₁ K Cchange P 𝓕 W M := by
  intro hγ₁ σ hσ hfin b hb
  obtain ⟨hPlan, hContinuation, hC, hPath, hE, hFull, hClosed⟩ := hClose
  let T := stateCap S ϰ a ε δ γ₀
  let A (q : State) := (plannedSplit (d q) (T q)).Aplus
  let H (q : State) := (plannedSplit (d q) (T q)).Hplus
  let Lstar (q : State) := forecastIndex S ϰ γ₁ (A q) (H q)
  let tstar (q : State) := forecastCap S ϰ ε δ γ₀ γ₁ (A q) (H q)
  have hTm : Measurable T := measurable_stateCap_internal S hε.1.le
  have hShort (q : State) : (T q : ℝ) ∈ Ioc 0 (1 / 128) := by
    obtain ⟨hp, hle⟩ := packetCap_range_internal hε.1.le q (hData q).1.1
    exact ⟨hp, hle.trans hε.2⟩
  have hEval (y : Torus2) : Measurable[_, borel Conn] (fun q => A q y) ∧
      Measurable[_, borel V] (fun q => H q y) := by
    borelize Conn V
    let eval (q : State) := (q, (T q : ℝ), y)
    have he : Measurable eval :=
      measurable_id.prodMk (hTm.coe_nnreal_real.prodMk measurable_const)
    exact ⟨((hPrep.2.1 _ (Or.inr (Or.inl rfl))).comp he).add
      ((hPrep.2.1 _ (Or.inr (Or.inr rfl))).comp he), hPrep.2.2.1.comp he⟩
  have hSmooth (q : State) : ContDiff ℝ (⊤ : ℕ∞) (A q ∘ torusProj) ∧
      ContDiff ℝ (⊤ : ℕ∞) (H q ∘ torusProj) := by
    obtain ⟨_, _, _, _, _, _, _, _, hB, _, _, _, hSol, _⟩ := (hData q).1.1
    have ht : (T q : ℝ) ∈ Ioc 0 (T q : ℝ) := ⟨(hShort q).1, le_rfl⟩
    exact ⟨(contDiff_torusLift_slice hB.1.2.1.1 ht).add
      (contDiff_torusLift_slice hSol.2.1.1 ht), contDiff_torusLift_slice hSol.2.2.1.1 ht⟩
  obtain ⟨Bstar, hLm, htm, hBstarm, _, hBstar⟩ := measurableSmoothForecast_internal_thm S
    ϰ ε δ γ₀ γ₁ 0 0 hε.1 hδ hγ₁ A H hSmooth hEval
  have htShort (q : State) : (tstar q : ℝ) ∈ Ioc 0 (1 / 128) := by
    refine ⟨NNReal.coe_pos.mpr (hBstar q).1, le_trans ?_ hε.2⟩
    change (capOf S ε δ (rOf ϰ) γ₀ (A q) (H q) (Lstar q) : ℝ) ≤ ε
    rw [capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    exact AdmissibleRestart.restartHorizon_le_eps S δ (rOf ϰ) γ₀ _ hε.1.le _ _
  obtain ⟨vstar, Ef, hEf, hFullf, hObs, hRows⟩ :=
    jointForecastWindowRows_internal_thm.{uLaw, _, _, _} S ϰ χ ρ T tstar (fun _ => 0)
      d Bext Bstar A H hκ hκ' hχ hρ hTm htm measurable_const hPrep hBstarm hEval
      (fun q => ⟨NNReal.coe_pos.mp (hShort q).1, (hShort q).2, (hBstar q).1, (htShort q).2,
        by simpa only [NNReal.coe_zero] using
          div_nonneg (T q).coe_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        (hBstar q).2.1, (hSmooth q).2, q.val.1, (hData q).1.1⟩)
  let Y (i : Input) := iterationTerms S γ₁ K (tstar i.1) (Bstar i.1) (H i.1) (vstar i)
  let Q (i : Input) := forecastMajorant S γ₁ K (tstar i.1) (Bstar i.1) (H i.1) (vstar i)
  obtain ⟨hY, hQ⟩ := hObs K γ₁ hγ₁
  let N := testedWienerPath W
  let ν := P.map N
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff
      hW.measurable_testedWienerPath.aemeasurable).2 inferInstance
  have hBound (q : State) : ForecastRowsBound ν (fun y => Y (q, y)) (fun y => Q (q, y))
      (Cchange * (tstar q : ℝ)⁻¹) := by
    have hP := hData q
    obtain ⟨U, Z, hLim⟩ := hP.1.1.exists_ae_rough_restart_linear_limit_internal
      hW (hShort q).2 hχ hρ
    let v (x : Ω) := vstar (q, N x)
    have hv : ∀ᵐ x ∂P, ∃ U Z Hplus, IsLinearLimit ϰ (T q) χ ρ (d q).q (d q).p (W x) U Z ∧
        IsRepresentedBy Hplus (H q) ∧
        IsTransfer S (kappaOf ϰ) (tstar q) (Bstar q) Hplus (U (T q)) (Z (T q)) (v x) := by
      filter_upwards [hLim, hFullf P 𝓕 W hW q] with x hx he
      obtain ⟨Hplus, hH, hV⟩ := packetForecastOrdinary_transfer_internal (hW.zero x) hx
        (hRows q (W x) ⟨hW.isDistribution_apply x, hW.continuous x⟩ he)
      exact ⟨U x, Z x, Hplus, hx, hH, hV⟩
    apply packetForecastRowsBound_map_internal hW.measurable_testedWienerPath
      (hY.comp measurable_prodMk_left) (hQ.comp measurable_prodMk_left)
    exact hMajorant P 𝓕 W hW q (d q) (Bext q) (Bstar q) v (hShort q) (htShort q)
      hP.1 hP.2.1 hP.2.2 (hBstar q).2.1 hv
  let j := adjacentSlabs W σ b M
  let G := agreement (fun x => M.duration (j x).first) (T ∘ b)
    (fun x => M.duration (j x).second) (tstar ∘ b) (fun x => (j x).second.1.val.2) (Lstar ∘ b)
  obtain ⟨_, hj, hτm, htm', _⟩ := measurable_adjacentSlabInputs_internal (M := M) hW hσ hb hC hPath
  have hb' : Measurable[mΩ] b := hb.mono hσ.measurableSpace_le le_rfl
  have hIndex : Measurable (fun q : State => q.val.2) := by
    let : MeasurableSpace Conn := borel Conn
    let : MeasurableSpace V := borel V
    let coords (q : State) := (q.val.2, q.val.1.Aplus, q.val.1.Hplus,
      (fun φ : testFunctions => q.val.1.Aminus φ), (fun φ : testFunctions => q.val.1.Hminus φ))
    exact measurable_fst.comp (show Measurable coords from Measurable.of_comap_le le_rfl)
  have hG : MeasurableSet[mΩ] G :=
    (measurableSet_eq_fun hτm (hTm.comp hb')).inter
      ((measurableSet_eq_fun (hIndex.comp hj.fst) (hLm.comp hb')).inter
        (measurableSet_eq_fun htm' (htm.comp hb')))
  let π := restartEnd M W σ b
  let b' (x : Ω) := M.next (restartInput W σ b x)
  have hStrict := fun q y y' r hp hd => (hC.2.2 q y y' r hp hd).1
  have hπ : IsStoppingTime 𝓕 π := hW.isStoppingTime_ordinaryRestartEndpoint hσ hb hC.1 hStrict
  have hb'π : Measurable[hπ.measurableSpace] b' :=
    hW.measurable_ordinaryRestartEndpointState hσ hb hC.1 hStrict hC.2.1
      (fun q y y' r hp hd => (hC.2.2 q y y' r hp hd).2)
  have hπfin : ∀ᵐ x ∂P, π x ≠ ⊤ :=
    hfin.mono fun _ hx => WithTop.add_ne_top.mpr ⟨hx, WithTop.coe_ne_top⟩
  have hSecond : ∀ᵐ x ∂P, 0 < M.duration (j x).second ∧ M.duration (j x).second ≤ T (b' x) := by
    filter_upwards [ae_packetWienerFull_internal hW hπ hπfin hb'π hE hFull] with x hx
    have hs := hClosed (b' x) (shiftNoise W π x)
      ⟨hW.isDistribution_shiftNoise π x, hW.continuous_shiftNoise π x⟩ hx
    exact ⟨hs.1, hs.2.1⟩
  have hFirst := ae_packetWienerFull_internal hW hσ hfin hb hE hFull
  have hSmoothFlow (q : State) : IsSmoothYMFlowFrom S q.val.1.Aplus (d q).Bplus := by
    obtain ⟨_, _, _, _, hB, _⟩ := (hData q).1.1
    exact hB
  have hPrepM : MeasurablePreparation S M.plan M.continuation := by
    rw [hPlan, hContinuation]
    exact hPrep
  have hActualFlow : ∀ᵐ x ∂P,
      IsYMFlowOn S (Icc 0 (M.duration (j x).second : ℝ)) (M.plan (j x).second.1).Bplus :=
    Eventually.of_forall fun x => hPlan.symm ▸
      (hSmoothFlow (j x).second.1).1.mono Icc_subset_Ici_self
  obtain ⟨X, hX, hXId⟩ := measurableOrdinaryIterationTerms_internal_thm γ₁ K P 𝓕 W σ hσ b M
    hγ₁ hW hκ' hb hC hPath hPrepM hActualFlow (by
      filter_upwards [hFirst, hSecond] with x hx ht
      obtain ⟨hτ, _, _, _, _, hStep, _, _⟩ := hClosed (b x) (shiftNoise W σ x)
        ⟨hW.isDistribution_shiftNoise σ x, hW.continuous_shiftNoise σ x⟩ hx
      have hτI : (M.duration (j x).first : ℝ) ∈
          Icc 0 (M.duration (j x).first : ℝ) := ⟨NNReal.coe_nonneg _, le_rfl⟩
      have hLin := hStep.2.2.2.2.2.2.1
      obtain ⟨h, hh⟩ := hLargeOn (j x).second.1
      exact ⟨hτ, ht.1, hLin.1.1 _ hτI, hLin.2.2.1.1 _ hτI,
        h, hPlan.symm ▸ packetLargeHiggs_restrict_internal (NNReal.coe_le_coe.mpr ht.2) hh⟩)
  have hAgree : ∀ᵐ x ∂P, x ∈ G → X x = Y (restartInput W σ b x) := by
    filter_upwards [hFirst, ae_packetWienerFull_internal hW hσ hfin hb hEf hFullf, hXId]
      with x hxe hxf hXi hx
    obtain ⟨hτ, _, ht⟩ := hx
    obtain ⟨hτpos, _, _, _, _, hStep, hNext, _⟩ := hClosed (b x) (shiftNoise W σ x)
      ⟨hW.isDistribution_shiftNoise σ x, hW.continuous_shiftNoise σ x⟩ hxe
    let u := M.path (j x).first
    have hLin := hStep.2.2.2.2.2.2.1
    change M.duration (j x).first = T (b x) at hτ
    change M.duration (j x).second = tstar (b x) at ht
    change (j x).second.1.val.1 = u.state (M.duration (j x).first) at hNext
    have hLinear : IsLinearLimit ϰ (T (b x)) χ ρ (d (b x)).q (d (b x)).p
        (shiftNoise W σ x) u.U u.Z := hτ ▸ hLin
    obtain ⟨Hplus, hHplus, hV⟩ := packetForecastOrdinary_transfer_internal
      (shiftNoise_zero (W := W) (τ := σ) x) hLinear
      (hRows (b x) (shiftNoise W σ x)
        ⟨hW.isDistribution_shiftNoise σ x, hW.continuous_shiftNoise σ x⟩ hxf)
    have hSplit := hStep.2.2.2.2.2.2.2 _ ⟨NNReal.coe_pos.mpr hτpos, le_rfl⟩
    have hAeq : (j x).second.1.val.1.Aplus = A (b x) := calc
      _ = (u.state (M.duration (j x).first)).Aplus := congrArg Split.Aplus hNext
      _ = (d (b x)).B (M.duration (j x).first) + (d (b x)).C (M.duration (j x).first) :=
        hSplit.1
      _ = A (b x) := by rw [hτ]; rfl
    have hHeq : (j x).second.1.val.1.Hplus = H (b x) := calc
      _ = (u.state (M.duration (j x).first)).Hplus := congrArg Split.Hplus hNext
      _ = (d (b x)).H (M.duration (j x).first) := hSplit.2.1
      _ = H (b x) := by rw [hτ]; rfl
    have hFlowEq : EqOn (Bstar (b x)) (M.plan (j x).second.1).Bplus (Ici 0) := by
      rw [hPlan]
      exact isSmoothYMFlowFrom_unique_on_Ici S _ _ ((hBstar (b x)).2.1)
        (hAeq ▸ hSmoothFlow (j x).second.1)
    let v' := vstar (restartInput W σ b x)
    have hV' : IsTransfer S (kappaOf ϰ) (M.duration (j x).second)
        (M.plan (j x).second.1).Bplus Hplus (u.U (M.duration (j x).first))
        (u.Z (M.duration (j x).first)) v' := by
      rw [hτ, ht]
      exact packetTransfer_congr_internal (hFlowEq.mono fun _ hs => hs.1.le) hV
    obtain ⟨⟨h, H₀, v, _vlin, hRow⟩, hId⟩ := hXi
    have hRep : IsRepresentedBy Hplus (j x).second.1.val.1.Hplus := hHeq.symm ▸ hHplus
    have hEqH : Hplus = H₀ := LinearMap.ext fun φ => (hRep φ).trans (hRow.2.1 φ).symm
    rw [hEqH] at hV'
    have hEq := hId h H₀ v v' ⟨hRow.1, hRow.2.1, hRow.2.2.1, hV'⟩
    have hFlowEnd := hFlowEq (tstar (b x)).coe_nonneg
    change X x = iterationTerms S γ₁ K (M.duration (j x).second)
      (M.plan (j x).second.1).Bplus (j x).second.1.val.1.Hplus v' at hEq
    change X x = iterationTerms S γ₁ K (tstar (b x)) (Bstar (b x)) (H (b x)) v'
    rw [ht, hHeq] at hEq
    simpa only [iterationTerms, hFlowEnd] using hEq
  have hSigned := signedRestartForecast_internal_thm P ν
    ⟨hσ.measurableSpace, hσ.measurableSpace_le⟩ b (testedWienerPath (shiftNoise W σ))
    G X Y Q (fun q => Cchange * (tstar q : ℝ)⁻¹) hb
    (hW.measurable_testedWienerPath_shiftNoise hσ) hG hX hY hQ
    (fun _ hA => hW.map_restrict_testedWienerPath_shiftNoise hσ hfin hA) hBound hAgree
  rw [hPlan] at hXId ⊢
  exact ⟨hG, Eventually.of_forall fun x => (hBstar (b x)).1, X, hX, hXId, hSigned⟩

/-- Internal (#100; packet clauses). C5 yields the signed bound at every finite stopped
state, with a coefficient chosen before the cap parameter and mollifier. -/
theorem expectationOneStepAt_of_closeAndSelect_internal (S : YMHSetting n 𝔤 V) :
    ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
    ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, 4 < γ₁ ∧
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ ε₀ > (0 : ℝ), ∀ Krough > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) ε₀,
    ∀ δ₀ > (0 : ℝ), ∃ Cchange : ℝ → ℝ, (∀ K > (0 : ℝ), 0 < Cchange K) ∧
    ∀ δ ∈ Ioc 0 δ₀, ∀ ρ ∈ mollifierClass,
    ∀ (d : RestartState S ϰ a ε δ γ₀ → Prepared S)
      (Bext : RestartState S ϰ a ε δ γ₀ → ℝ → Torus2 → Conn),
      MeasurablePreparation S d Bext →
      (∀ φ, Measurable[_, borel V] (fun b => (d b).Hrough φ)) →
      (∀ b, let T := stateCap S ϰ a ε δ γ₀ b
        IsCapPreparation S C₀ ϰ T b.val.1 (d b) (Bext b) ∧
        PreparedSlabBoundsWeak S C₀ ϰ a γ₀ T b.val.1 (d b) ∧
        HasIterationWitness S C₀ ϰ a Krough T b.val.1 (d b)) →
    ∀ (M : RestartMaps S ϰ a ε δ γ₀)
      (E : Set (RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise)),
      (M.plan = d ∧ M.continuation = Bext ∧ M.IsCausal ∧ M.IsPathMeasurable ∧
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
            IsLeast (endpointIndices S ϰ a ε δ γ₀ γ₁ (u.state τ)) (M.next i).val.2) →
    ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous] (W : Ω → ℝ → TestDual Noise),
      IsCylindricalWiener 𝓕 P W → (∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) →
      ∀ K > (0 : ℝ), expectationOneStepAt_internal γ₁ K (Cchange K) P 𝓕 W M := by
  intro χ hχ
  have hBound := packetUniformForecastBound_internal.{uLaw, _, _} S χ hχ
  filter_upwards [hBound] with C₀ hBound
  filter_upwards [hBound] with γ₀ hBound
  filter_upwards [hBound, Ioo_mem_nhdsGT (show (4 : ℝ) < 5 by norm_num)] with γ₁ hBound hγ
  refine ⟨hγ.1, ?_⟩
  filter_upwards [hBound] with a hBound
  filter_upwards [hBound, Proofs.exists_largeHiggs_internal S,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ϰ hBound hLarge hϰ
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ' : kappaOf ϰ < 1 / 2 :=
    (pow_le_of_le_one hϰ.1.le (by linarith [hϰ.2]) (by decide : (64 : ℕ) ≠ 0)).trans_lt hϰ.2
  obtain ⟨e, he, hBound⟩ := hBound
  refine ⟨min e (1 / 128), lt_min he (by norm_num), ?_⟩
  intro Krough hKrough ε hε δ₀ _hδ₀
  have hεe : ε ∈ Ioc 0 e := ⟨hε.1, hε.2.trans (min_le_left e (1 / 128))⟩
  have hεs : ε ∈ Ioc 0 (1 / 128) := ⟨hε.1, hε.2.trans (min_le_right e (1 / 128))⟩
  obtain ⟨Cchange, hCchange, hBound⟩ := hBound Krough hKrough ε hεe
  refine ⟨Cchange, hCchange, ?_⟩
  intro δ hδ ρ hρ d Bext hPrep _hHrough hData M E hClose Ω mΩ P _hP 𝓕 _hRC W hW _hComplete K hK
  have hLargeOn (q : RestartState S ϰ a ε δ γ₀) : ∃ h,
      IsLargeHiggs S (rOf ϰ) (stateCap S ϰ a ε δ γ₀ q) (d q).B (d q).C
        (fun y => S.ρ ((d q).g 0 y) (q.val.1.Hplus y)) h := by
    have hCap := packetCap_range_internal hε.1.le q (hData q).1.1
    obtain ⟨_, _, _, _, _, _, _, _, hB, _, _, _, hSol, _⟩ := (hData q).1.1
    obtain ⟨h, hh, _⟩ := hLarge hCap.1 (hCap.2.trans (hεs.2.trans (by norm_num)))
      (packetDeterministicBackground_internal hB) hSol (hData q).2.1.2.2.1
    exact ⟨h, hh⟩
  exact packetExpectationAt_internal P 𝓕 W hW hκ hκ' hεs hδ.1 hχ hρ
    (hBound δ hδ.1 ρ hρ K hK) d Bext hPrep hData hLargeOn M E hClose

end YangMillsGlobal
