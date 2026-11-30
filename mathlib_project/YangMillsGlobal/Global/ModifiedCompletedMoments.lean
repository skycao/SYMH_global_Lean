/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedCompletedBands
public import YangMillsGlobal.Stochastic.CylindricalKernelCovariance
public import YangMillsGlobal.Stochastic.CylindricalScalarTimeIntegral

import Mathlib.MeasureTheory.Measure.Prod
import YangMillsGlobal.Frozen.Section11.TauSmallness
import YangMillsGlobal.Frozen.SmoothData.TimeScalePos
import YangMillsGlobal.Global.Admissibility
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.MeasurableSmoothFlow
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.Global.OrdinaryRoughJumpThree
import YangMillsGlobal.Global.RestartEndpoints
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Noise.PartialHistory
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.CylindricalCutoffResponse
import YangMillsGlobal.Stochastic.CylindricalHiggsLollipopRows
import YangMillsGlobal.Stochastic.CylindricalKernelLollipopRows
import YangMillsGlobal.Stochastic.CylindricalLollipopCurvatureUniform
import YangMillsGlobal.Stochastic.CylindricalTestedKernelRows
import YangMillsGlobal.Stochastic.HiggsJumpKernel
import YangMillsGlobal.Stochastic.JumpKernel
import YangMillsGlobal.Stochastic.RefinedExpectations
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.Stochastic.WindowFieldChaos
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-! # Partial-history moments of the completed modified step (§11.3) -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
  {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Paths" => (TestedWienerPath Conn × TestedWienerPath V)

/-- Internal (#98; TeX L14610–14613). Assemble full tests from the two component paths. -/
@[expose] def completedJoinTests (u : Paths) : TestedWienerPath Noise :=
  fun j => u.1 (j.1, j.2.1, j.2.2.fst) + u.2 (j.1, j.2.1, j.2.2.snd)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem measurable_completedJoinTests : Measurable (completedJoinTests (𝔤 := 𝔤) (V := V)) :=
  Measurable.of_eval fun _ => ((measurable_pi_apply _).comp measurable_fst).add
    ((measurable_pi_apply _).comp measurable_snd)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem completedJoinTests_eq {X : Type*} (w : X → ℝ → TestDual Noise) (x : X) :
    completedJoinTests (testedConnectionPath w x, testedHiggsPath w x) = testedWienerPath w x := by
  funext j
  exact (WithLp.prod_inner_apply _ _).symm

private theorem map_completedComponentPaths (hW : IsCylindricalWiener 𝓕 P W) :
    P.map (fun x => (testedConnectionPath W x, testedHiggsPath W x)) =
      (P.map (testedConnectionPath W)).prod (P.map (testedHiggsPath W)) := by
  let σ (x : Ω) : WithTop ℝ≥0 := 0
  have hσ : IsStoppingTime 𝓕 σ := isStoppingTime_const 𝓕 _
  have ht (x : Ω) : shiftNoise W σ x = W x := by
    funext r
    rw [shiftNoise_apply_of_eq_coe (show σ x = (↑(0 : ℝ≥0) : WithTop ℝ≥0) from rfl),
      NNReal.coe_zero, zero_add, hW.zero x, sub_zero]
  have he : shiftNoise W σ = W := funext ht
  simpa only [Measure.restrict_univ, measure_univ, one_smul, WithTop.coe_zero, add_zero, he]
    using hW.map_restrict_testedComponentPaths_partialHistory hσ
      (Eventually.of_forall fun _ => WithTop.zero_ne_top)
      (d := fun _ => 0) measurable_const MeasurableSet.univ

private theorem completed_mixed_path {wA wH : ℝ → TestDual Noise}
    (hA : RegularNoisePath wA) (hH : RegularNoisePath wH)
    (c : TestedWienerPath Conn) (h : TestedWienerPath V)
    (hc : c = testedConnectionPath (fun _ : Unit => wA) ())
    (hh : h = testedHiggsPath (fun _ : Unit => wH) ()) :
    ∃ w : ℝ → TestDual Noise, RegularNoisePath w ∧
      (∀ s, noiseConn (w s) = noiseConn (wA s)) ∧
      (∀ s, noiseHiggs (w s) = noiseHiggs (wH s)) ∧
      testedWienerPath (fun _ : Unit => w) () = completedJoinTests (c, h) := by
  let πA : Noise →L[ℝ] Noise := yInl.comp (WithLp.fstₗ 2 ℝ Conn V).toContinuousLinearMap
  let πH : Noise →L[ℝ] Noise := yInr.comp (WithLp.sndₗ 2 ℝ Conn V).toContinuousLinearMap
  let w (s : ℝ) := πA.toLinearMap.comp (wA s) + πH.toLinearMap.comp (wH s)
  have hdist (π : Noise →L[ℝ] Noise) {v : TestDual Noise} (hv : IsDistribution v) :
      IsDistribution (π.toLinearMap.comp v) := by
    obtain ⟨k, C, hC⟩ := hv
    refine ⟨k, ‖π‖ * C, fun φ => (π.le_opNorm (v φ)).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC φ) (norm_nonneg _)
  refine ⟨w, ⟨fun s => (hdist πA (hA.1 s)).add (hdist πH (hH.1 s)), fun φ => ?_⟩,
    fun s => ?_, fun s => ?_, ?_⟩
  · exact (πA.continuous.comp (hA.2 φ)).add (πH.continuous.comp (hH.2 φ))
  · apply LinearMap.ext
    intro φ
    change (wA s φ).fst + 0 = _
    exact add_zero _
  · apply LinearMap.ext
    intro φ
    change 0 + (wH s φ).snd = _
    exact zero_add _
  · funext j
    rw [hc, hh]
    change inner ℝ (w j.1 j.2.1) j.2.2 = _
    rw [WithLp.prod_inner_apply]
    change inner ℝ ((wA j.1 j.2.1).fst + 0) j.2.2.fst +
      inner ℝ (0 + (wH j.1 j.2.1).snd) j.2.2.snd = _
    rw [add_zero, zero_add]
    rfl

omit [IsProbabilityMeasure P] in
private theorem measurable_completed_components (hW : IsCylindricalWiener 𝓕 P W) :
    Measurable (fun x => (testedConnectionPath W x, testedHiggsPath W x)) := by
  let π (w : TestedWienerPath Noise) : Paths :=
    (fun i => w (i.1, i.2.1, WithLp.toLp 2 (i.2.2, 0)),
      fun i => w (i.1, i.2.1, WithLp.toLp 2 (0, i.2.2)))
  have hπ : Measurable π := (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
    (Measurable.of_eval fun _ => measurable_pi_apply _)
  convert hπ.comp hW.measurable_testedWienerPath using 1
  funext x
  apply Prod.ext <;> funext i <;>
    simp [π, testedWienerPath, testedConnectionPath, testedHiggsPath,
      WithLp.prod_inner_apply]

private theorem ae_completed_join_event (hW : IsCylindricalWiener 𝓕 P W)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (hfin : ∀ᵐ x ∂P, σ x ≠ ⊤)
    {d : Ω → ℝ≥0} (hd : Measurable[hσ.measurableSpace] d)
    {X : Type*} [MeasurableSpace X] {θ : Ω → X}
    (hθ : Measurable[connectionPartialHistory hσ W d] θ)
    {E : Set (X × TestedWienerPath Noise)} (hE : MeasurableSet E) (hFull : WienerFull.{uLaw} E) :
    ∀ᵐ x ∂P, (θ x, completedJoinTests
      (testedConnectionPath (shiftNoise W (fun y => σ y + (d y : WithTop ℝ≥0))) x,
        testedHiggsPath (shiftNoise W σ) x)) ∈ E := by
  let π (x : Ω) := σ x + (d x : WithTop ℝ≥0)
  have hπ : IsStoppingTime 𝓕 π := stoppingTime_add_stoppedDelay hσ hd
  let J (x : X × Paths) := (x.1, completedJoinTests x.2)
  have hJ : Measurable J :=
    measurable_fst.prodMk (measurable_completedJoinTests.comp measurable_snd)
  have hν := map_completedComponentPaths hW
  let ν := (P.map (testedConnectionPath W)).prod (P.map (testedHiggsPath W))
  let f (x : Ω) := (θ x, completedJoinTests (testedConnectionPath (shiftNoise W π) x,
    testedHiggsPath (shiftNoise W σ) x))
  have hθm : Measurable θ := hθ.mono
    ((hW.connectionPartialHistory_le_delayed hσ hd).trans hπ.measurableSpace_le) le_rfl
  borelize Conn V Noise
  have hc : Measurable (testedConnectionPath (shiftNoise W π)) := by
    apply Measurable.of_eval
    intro i
    exact (((WithLp.continuous_fst 2 Conn V).inner (𝕜 := ℝ) continuous_const).measurable.comp
      (hW.measurable_shiftNoise hπ i.1 i.2.1))
  have hh : Measurable (testedHiggsPath (shiftNoise W σ)) := by
    apply Measurable.of_eval
    intro i
    exact (((WithLp.continuous_snd 2 Conn V).inner (𝕜 := ℝ) continuous_const).measurable.comp
      (hW.measurable_shiftNoise hσ i.1 i.2.1))
  have hf : Measurable f := hJ.comp (hθm.prodMk (hc.prodMk hh))
  have hMap : P.map f = ((P.map θ).prod ν).map J := by
    simpa only [Measure.restrict_univ] using
      hW.map_restrict_historyKernel_partialHistory hσ hfin hd hθ hJ MeasurableSet.univ
  refine (ae_map_iff hf.aemeasurable hE).mp ?_
  rw [ae_iff, hMap]
  change (((P.map θ).prod ν).map J) Eᶜ = 0
  rw [Measure.map_apply hJ hE.compl, Measure.prod_apply (hJ hE.compl)]
  rw [← lintegral_zero (μ := P.map θ)]
  apply lintegral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change ν {u | (x, completedJoinTests u) ∉ E} = 0
  have hPre : MeasurableSet {u : Paths | (x, completedJoinTests u) ∉ E} :=
    hE.compl.preimage (measurable_const.prodMk measurable_completedJoinTests)
  dsimp only [ν]
  rw [← hν, Measure.map_apply (measurable_completed_components hW) hPre]
  exact ae_iff.1 ((hFull P 𝓕 W hW x).mono fun y hy => by
    simpa only [completedJoinTests_eq] using hy)

/-- Internal (#98; TeX L14610–14613, L14713–14722). Conditional integration of a
measurable kernel at the partial history uses the two fresh component laws. -/
theorem condLExp_testedComponentPaths_partialHistory_internal
    (hW : IsCylindricalWiener 𝓕 P W) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) (hfin : ∀ᵐ x ∂P, σ x ≠ ⊤)
    {d : Ω → ℝ≥0} (hd : Measurable[hσ.measurableSpace] d)
    {X : Type*} [MeasurableSpace X] {θ : Ω → X}
    (hθ : Measurable[connectionPartialHistory hσ W d] θ)
    {K : X × TestedWienerPath Conn × TestedWienerPath V → ℝ≥0∞} (hK : Measurable K) :
    let obs (x : Ω) := K (θ x,
      testedConnectionPath (shiftNoise W (fun y => σ y + (d y : WithTop ℝ≥0))) x,
      testedHiggsPath (shiftNoise W σ) x)
    Measurable[mΩ] obs ∧
    condLExp (connectionPartialHistory hσ W d) P obs =ᵐ[P] fun x =>
      ∫⁻ y, K (θ x, y) ∂((P.map (testedConnectionPath W)).prod (P.map (testedHiggsPath W))) := by
  borelize Conn V Noise
  let π (x : Ω) := σ x + (d x : WithTop ℝ≥0)
  have hπ : IsStoppingTime 𝓕 π := stoppingTime_add_stoppedDelay hσ hd
  let H : Set.Iic mΩ := ⟨connectionPartialHistory hσ W d,
    (hW.connectionPartialHistory_le_delayed hσ hd).trans hπ.measurableSpace_le⟩
  have hmConn (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ) :
      Measurable (testedConnectionPath (shiftNoise W τ)) := by
    apply Measurable.of_eval
    intro j
    exact (((WithLp.continuous_fst 2 Conn V).inner (𝕜 := ℝ) continuous_const).measurable.comp
      (hW.measurable_shiftNoise hτ j.1 j.2.1))
  have hmHiggs : Measurable (testedHiggsPath (shiftNoise W σ)) := by
    apply Measurable.of_eval
    intro j
    exact (((WithLp.continuous_snd 2 Conn V).inner (𝕜 := ℝ) continuous_const).measurable.comp
      (hW.measurable_shiftNoise hσ j.1 j.2.1))
  let obs (x : Ω) := K (θ x, testedConnectionPath (shiftNoise W π) x,
    testedHiggsPath (shiftNoise W σ) x)
  let ν := (P.map (testedConnectionPath W)).prod (P.map (testedHiggsPath W))
  let g (b : X) := ∫⁻ y, K (b, y) ∂ν
  have hObs : Measurable[mΩ] obs := hK.comp
    ((hθ.mono H.property le_rfl).prodMk ((hmConn π hπ).prodMk hmHiggs))
  have hg : Measurable g := hK.lintegral_prod_right'
  have hMean : Measurable[H.val] (g ∘ θ) := hg.comp hθ
  refine ⟨hObs, ?_⟩
  change condLExp H.val P obs =ᵐ[P] g ∘ θ
  refine ae_eq_of_ae_eq_trim (hm := H.property) ?_
  let : IsFiniteMeasure (P.trim H.property) := isFiniteMeasure_trim H.property
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (μ := P.trim H.property) (measurable_condLExp H.val P obs) hMean (fun A hA _ => ?_)
  rw [setLIntegral_condLExp_trim H.property P obs hA, setLIntegral_trim H.property hMean hA]
  have hMap := hW.map_restrict_historyKernel_partialHistory hσ hfin hd hθ hK hA
  change (P.restrict A).map obs = (((P.restrict A).map θ).prod ν).map K at hMap
  calc
    ∫⁻ x in A, obs x ∂P = ∫⁻ z, z ∂(P.restrict A).map obs := (lintegral_map measurable_id hObs).symm
    _ = ∫⁻ z, z ∂(((P.restrict A).map θ).prod ν).map K := by rw [hMap]
    _ = ∫⁻ q, K q ∂((P.restrict A).map θ).prod ν := lintegral_map measurable_id hK
    _ = ∫⁻ b, g b ∂(P.restrict A).map θ := lintegral_prod K hK.aemeasurable
    _ = ∫⁻ x in A, (g ∘ θ) x ∂P := lintegral_map hg (hθ.mono H.property le_rfl)

section Completed

variable {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {χ ρ : ℝ → ℝ}
  {b₀ : RestartState S ϰ a ε δ γ₀} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}

private theorem completed_half_le (b : RestartState S ϰ a ε δ γ₀) :
    (plannedHalf D k b : ℝ) ≤ (stateCap S ϰ a ε δ γ₀ b : ℝ) / 2 := by
  classical
  unfold plannedHalf halfDelay
  dsimp only
  split
  · rw [NNReal.coe_div, NNReal.coe_ofNat]
  · exact div_nonneg (NNReal.coe_nonneg _) (by norm_num)

omit [IsProbabilityMeasure P] in
private theorem ae_completed_shifted_limit
    (hR : RunData D k χ ρ P 𝓕 W b₀ R) (m : ℕ) :
    ∀ᵐ x ∂P,
      let i := R.runInput W m x
      let s := plannedHalf D k i.1
      let d := D.base.plan i.1
      ∃ Z', IsLinearLimit ϰ (R.T (m + 1) x - s) χ ρ (modWindowQ d s) (modWindowP d s)
        (shiftNoise W (R.plannedMidpoint D k m) x) (windowConn D k i) Z' := by
  filter_upwards [hR.2.2.2.2 m] with x hx
  let i := R.runInput W m x
  let d := D.base.plan i.1
  let s (x : Ω) := plannedHalf D k (R.state m x)
  let T := R.T (m + 1) x
  let w := shiftNoise W (R.t m) x
  let π := R.plannedMidpoint D k m
  have hWin : ModWindowData S ϰ T (s x) χ ρ d w (D.fullA i) (D.fullH i)
      (windowConn D k i) (D.transfer i) := hx.2.2.2.2.2.1
  have hShift : shiftNoise W π x = modWindowNoise w (s x) := by
    let s' (x : Ω) : WithTop ℝ≥0 := s x
    rw [show π = (fun x => R.t m x + s' x) from rfl, ← shiftNoise_shiftNoise W (R.t m) s']
    exact funext fun r => shiftNoise_apply_of_eq_coe
      (show s' x = (s x : WithTop ℝ≥0) from rfl) r
  change ∃ Z', IsLinearLimit ϰ (T - s x) χ ρ (modWindowQ d (s x)) (modWindowP d (s x))
    (shiftNoise W π x) (windowConn D k i) Z'
  by_cases hs : s x = 0
  · have hA : windowConn D k i = D.fullA i := ite_eq_left hs
    have hπx : shiftNoise W π x = w := by
      rw [hShift, hs, NNReal.coe_zero]
      funext r
      change w (0 + r) - w 0 = w r
      rw [zero_add, show w 0 = 0 from shiftNoise_zero x, sub_zero]
    refine ⟨D.fullH i, ?_⟩
    rw [hπx, hA, hs, NNReal.coe_zero, sub_zero]
    have hq : modWindowQ d 0 = d.q := by
      funext r y a z
      simp only [modWindowQ, zero_add]
    have hp : modWindowP d 0 = d.p := by
      funext r y a z
      simp only [modWindowP, zero_add]
    rw [hq, hp]
    exact hWin.1
  · rw [hShift]
    exact (hWin.2.2 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs))).1

private theorem exists_completed_run_tests
    {C₀ Krough : ℝ} {E : Set (Input S ϰ a ε δ γ₀)}
    (hOrd : OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hε : ε ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)))
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (hW : IsCylindricalWiener 𝓕 P W) (hR : RunData D k χ ρ P 𝓕 W b₀ R)
    (hPartial : PartialData D k P 𝓕 W R) (m : ℕ) :
    ∃ A : Ω × Paths → TestedWienerPath Conn, ∃ H : Ω × Paths → TestedWienerPath V,
      Measurable[(R.H D k W (m + 1)).prod inferInstance] A ∧
      Measurable[(R.H D k W (m + 1)).prod inferInstance] H ∧
      (∀ᵐ x ∂P,
        let i := R.runInput W m x
        let T := R.T (m + 1) x
        let s := plannedHalf D k i.1
        let f := windowConn D k i (T - s)
        let g := D.fullH i T
        let obs := (x, testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
          testedHiggsPath (shiftNoise W (R.t m)) x)
        f ∈ negHolderSpace (-kappaOf ϰ) ∧ g ∈ negHolderSpace (-kappaOf ϰ) ∧
          (∀ φ e, A obs (0, φ, e) = inner ℝ (f φ) e) ∧
          (∀ φ e, H obs (0, φ, e) = inner ℝ (g φ) e)) ∧
      (∀ x, ∀ᵐ y ∂P, ∀ U UH ZA Z,
        let T := R.T (m + 1) x
        let b := R.state m x
        let d := D.base.plan b
        let h : ℝ := plannedHalf D k b
        let obs := (x, testedConnectionPath W y, testedHiggsPath W y)
        IsLinearLimit ϰ (T - h) χ ρ (modWindowQ d h) (modWindowP d h) (W y) U ZA →
        IsLinearLimit ϰ T χ ρ d.q d.p (W y) UH Z →
        (∀ φ e, A obs (0, φ, e) = inner ℝ (U (T - h) φ) e) ∧
        (∀ φ e, H obs (0, φ, e) = inner ℝ (Z T φ) e)) := by
  classical
  obtain ⟨hPrep, _, _, hData, _, _, _, _, _⟩ := hOrd
  obtain ⟨hb, hTm, hsm, _, _, _, _⟩ := hR.2.2.2.1 m
  let b := R.state m
  let d := D.base.plan ∘ b
  let T := R.TNN (m + 1)
  let s := plannedHalf D k ∘ b
  let c (x : Ω) := T x - s x
  have hGeometry (x : Ω) : 0 < T x ∧ (T x : ℝ) ≤ 1 / 128 ∧
      IsInitialClassFlow S (kappaOf ϰ) (T x) (d x).A₀ (d x).B ∧
      IsCovHeatKernelCurv S S.bracket (T x) (d x).B (d x).q ∧
      IsCovHeatKernel (higgsAct S) (T x) (d x).B (d x).p := by
    obtain ⟨_, _, _, _, _, _, _, _, hI, _, _, _, _, _, _, hq, _, hp⟩ := (hData (b x)).1.1
    refine ⟨NNReal.coe_pos.mp hI.1.1, le_trans ?_ (hε.2.trans (by norm_num)), hI, hq, hp⟩
    change (stateCap S ϰ a ε δ γ₀ (b x) : ℝ) ≤ ε
    rw [stateCap, capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    exact AdmissibleRestart.restartHorizon_le_eps S δ (rOf ϰ) γ₀ _ hε.1.le _ _
  have hShort (x : Ω) : (s x : ℝ) < (T x : ℝ) := by
    have ht := NNReal.coe_pos.mpr (hGeometry x).1
    exact (completed_half_le (D := D) (k := k) (b x)).trans_lt (half_lt_self ht)
  have hc (x : Ω) : (c x : ℝ) = (T x : ℝ) - s x :=
    NNReal.coe_sub (NNReal.coe_le_coe.mp (hShort x).le)
  have hcPos (x : Ω) : 0 < c x := NNReal.coe_pos.mp ((hc x).symm ▸ sub_pos.mpr (hShort x))
  have hcLe (x : Ω) : (c x : ℝ) ≤ 1 / 128 :=
    (NNReal.coe_le_coe.mpr tsub_le_self).trans (hGeometry x).2.1
  let B' (x : Ω) (r : ℝ) := (d x).B ((s x : ℝ) + r)
  let q' (x : Ω) := modWindowQ (d x) (s x)
  let p' (x : Ω) := modWindowP (d x) (s x)
  have hInit (x : Ω) : ∃ A₀, IsInitialClassFlow S (kappaOf ϰ) (c x) A₀ (B' x) := by
    obtain ⟨_, _, hI, _, _⟩ := hGeometry x
    by_cases hz : s x = 0
    · exact ⟨(d x).A₀, by simpa only [B', c, hz, tsub_zero, NNReal.coe_zero, zero_add] using hI⟩
    · have hPos := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hz)
      have hB' : IsYMFlowOn S (Icc 0 (c x : ℝ)) (B' x) :=
        (hI.1.2.1.comp_const_add (s x)).mono fun r hr =>
          ⟨add_pos_of_pos_of_nonneg hPos hr.1, by linarith only [hr.2, hc x]⟩
      obtain ⟨A₀, _, hA₀⟩ := hB'.exists_isInitialClassFlow_of_Icc hκ
        (NNReal.coe_pos.mpr (hcPos x)) ((hcLe x).trans (by norm_num))
      exact ⟨A₀, hA₀⟩
  choose A₀' hA₀' using hInit
  have hShiftGeometry (x : Ω) : 0 < c x ∧ (c x : ℝ) ≤ 1 / 128 ∧
      IsInitialClassFlow S (kappaOf ϰ) (c x) (A₀' x) (B' x) ∧
      IsCovHeatKernelCurv S S.bracket (c x) (B' x) (q' x) ∧
      IsCovHeatKernel (higgsAct S) (c x) (B' x) (p' x) := by
    obtain ⟨_, _, _, hq, hp⟩ := hGeometry x
    refine ⟨hcPos x, hcLe x, hA₀' x, ?_, ?_⟩
    · rw [hc x]
      exact IsCovHeatKernelCurv.comp_const_add S S.bracket (s x).coe_nonneg hq
    · rw [hc x]
      exact IsFundamentalSolOn.comp_const_add (s x).coe_nonneg hp
  let M := R.H D k W (m + 1)
  have hGM := (hPartial m).1
  let : MeasurableSpace Ω := M
  have hMapB : Measurable (fun y : Ω × ℝ × Torus2 × ℝ × Torus2 => (b y.1, y.2)) :=
    ((hb.mono hGM le_rfl).comp measurable_fst).prodMk measurable_snd
  have hqm := (hPrep.2.2.2.2.2.1 Prepared.q (Or.inl rfl)).comp hMapB
  have hpm := hPrep.2.2.2.2.2.2.comp hMapB
  let shift (y : Ω × ℝ × Torus2 × ℝ × Torus2) :=
    (y.1, (s y.1 : ℝ) + y.2.1, y.2.2.1, (s y.1 : ℝ) + y.2.2.2.1, y.2.2.2.2)
  have hsM : Measurable s := hsm.mono hGM le_rfl
  have hs' : Measurable (fun y : Ω × ℝ × Torus2 × ℝ × Torus2 => (s y.1 : ℝ)) :=
    hsM.coe_nnreal_real.comp measurable_fst
  have hShiftM : Measurable shift := measurable_fst.prodMk
    ((hs'.add measurable_snd.fst).prodMk (measurable_snd.snd.fst.prodMk
      ((hs'.add measurable_snd.snd.snd.fst).prodMk measurable_snd.snd.snd.snd)))
  have hTM : Measurable T := hTm.mono hGM le_rfl
  obtain ⟨_, H, C, _, hH, hC, hCFull, hHC⟩ := exists_measurable_completedEndpointTests_internal
    S T (fun x => (d x).B) (fun x => (d x).A₀) (fun x => (d x).q) (fun x => (d x).p)
      ϰ χ ρ hκ hκ₁ hχ hρ hTM hqm hpm hGeometry
  obtain ⟨A, _, F, hA, _, hF, hFFull, hAF⟩ := exists_measurable_completedEndpointTests_internal
    S c B' A₀' q' p' ϰ χ ρ hκ hκ₁ hχ hρ (hTM.sub hsM) (hqm.comp hShiftM)
      (hpm.comp hShiftM) hShiftGeometry
  let J (u : Ω × Paths) := (u.1, completedJoinTests u.2)
  have hJ : Measurable J :=
    measurable_fst.prodMk (measurable_completedJoinTests.comp measurable_snd)
  let : MeasurableSpace Ω := mΩ
  refine ⟨A ∘ J, H ∘ J, hA.comp hJ, hH.comp hJ, ?_, ?_⟩
  · have hHit := @ae_completed_join_event 𝔤 V _ _ _ _ _ _ Ω mΩ P _ 𝓕 W
      hW (R.t m) (R.stop m) (clock_ne_top hR m) s hsm Ω M id
      measurable_id (C ∩ F) (hC.inter hF) (by
        intro Ω' mΩ' P' hP' 𝓕' W' hW' x
        exact (@hCFull Ω' mΩ' P' hP' 𝓕' W' hW' x).and
          (@hFFull Ω' mΩ' P' hP' 𝓕' W' hW' x))
    filter_upwards [hHit, ae_completed_shifted_limit hR m, hR.2.2.2.2 m] with x hx hL' hsx
    let wA := shiftNoise W (R.plannedMidpoint D k m) x
    let wH := shiftNoise W (R.t m) x
    have hR' (σ : Ω → WithTop ℝ≥0) : RegularNoisePath (shiftNoise W σ x) :=
      ⟨hW.isDistribution_shiftNoise σ x, hW.continuous_shiftNoise σ x⟩
    obtain ⟨w, hw, hπA, hπH, he⟩ := completed_mixed_path
      (hR' (R.plannedMidpoint D k m)) (hR' (R.t m)) _ _ rfl rfl
    let obs : Paths := (testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
      testedHiggsPath (shiftNoise W (R.t m)) x)
    have hObs : testedWienerPath (fun _ : Unit => w) () = completedJoinTests obs := he
    obtain ⟨Z', hShift⟩ := hL'
    have hWhole : IsLinearLimit ϰ (T x) χ ρ (d x).q (d x).p wH
        (D.fullA (R.runInput W m x)) (D.fullH (R.runInput W m x)) := hsx.2.2.2.2.2.1.1
    let U := windowConn D k (R.runInput W m x)
    have hUL : IsLinearLimit ϰ (c x) χ ρ (q' x) (p' x) wA U Z' := by
      rw [hc x]
      exact hShift
    have hxF : (x, testedWienerPath (fun _ : Unit => w) ()) ∈ F := by
      rw [he]
      exact hx.2
    have hxC : (x, testedWienerPath (fun _ : Unit => w) ()) ∈ C := by
      rw [he]
      exact hx.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · change U ((T x : ℝ) - s x) ∈ negHolderSpace (-kappaOf ϰ)
      rw [← hc x]
      exact hUL.1.1 _ ⟨(c x).coe_nonneg, le_rfl⟩
    · exact hWhole.2.2.1.1 _ ⟨(T x).coe_nonneg, le_rfl⟩
    · intro φ e
      change A (x, completedJoinTests obs) _ = inner ℝ (U ((T x : ℝ) - s x) φ) e
      rw [← hc x, ← hObs]
      exact (hAF x w hxF hw).1 wA U Z' hπA hUL φ e
    · exact fun φ e => by
        change H (x, completedJoinTests obs) _ = _
        rw [← hObs]
        exact (hHC x w hxC hw).2 wH _ _ hπH hWhole φ e
  · intro x
    filter_upwards [@hCFull Ω mΩ P _ 𝓕 W hW x, @hFFull Ω mΩ P _ 𝓕 W hW x] with y hy hy'
    intro U UH ZA Z _ _ _ _ _ hShift hWhole
    have hw : RegularNoisePath (W y) := ⟨fun t => by
      obtain ⟨j, C, hC⟩ := hW.isDistribution y t
      exact ⟨j, C, hC t le_rfl⟩, hW.continuous y⟩
    refine ⟨fun φ e => ?_, fun φ e => ?_⟩
    · change A (x, completedJoinTests _) _ = inner ℝ (U ((T x : ℝ) - s x) φ) e
      change IsLinearLimit ϰ ((T x : ℝ) - s x) χ ρ (q' x) (p' x) (W y) U ZA at hShift
      rw [completedJoinTests_eq W y, ← hc x]
      rw [← hc x] at hShift
      exact (hAF x (W y) hy' hw).1 (W y) U ZA (fun _ => rfl) hShift φ e
    · change H (x, completedJoinTests _) _ = _
      rw [completedJoinTests_eq W y]
      exact (hHC x (W y) hy hw).2 (W y) UH Z (fun _ => rfl) hWhole φ e

omit [IsProbabilityMeasure P] in
/-- Internal (#98; TeX L14713–14722). On completion the actual endpoint norms
use the planned smooth connection, the windowed connection field and the whole Higgs field. -/
theorem completedEndpointNormPowerSum_eq_internal
    (hR : RunData D k χ ρ P 𝓕 W b₀ R) (hPartial : PartialData D k P 𝓕 W R)
    (m : ℕ) (p : ℝ) :
    ∀ᵐ x ∂P, x ∈ R.whole D W (m + 1) →
      let i := R.runInput W m x
      let T := R.T (m + 1) x
      let A := R.plannedPlus D W (m + 1) x
      let κ := kappaOf ϰ
      let r := rOf ϰ
      endpointNormPowerSum D k R W p m x =
        globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ A
          (windowConn D k i (T - plannedHalf D k i.1)) ^ p +
        globalCovHolderNorm S (higgsAct S) κ (-κ) ε δ r γ₀ A (D.fullH i T) ^ p := by
  have hComplete := (hPartial m).2.2.2.2.2.2.2.2.2
  filter_upwards [hR.2.2.2.2 m, hComplete] with x hStep hPlanned hWhole
  let i := R.runInput W m x
  let T := R.TNN (m + 1) x
  have hDuration : D.base.duration i = T := hWhole
  have hT : (T : ℝ) ∈ Icc 0 (R.τ D W (m + 1) x) := by
    change (T : ℝ) ∈ Icc 0 (D.base.duration i : ℝ)
    rw [hDuration]
    exact ⟨NNReal.coe_nonneg T, le_rfl⟩
  have hUT : (D.base.path i).U T = D.fullA i T := hStep.2.2.2.2.2.2.1 hT
  have hZT : (D.base.path i).Z T = D.fullH i T := hStep.2.2.2.2.2.2.2.1 hT
  have hConn : endpointLinear D k i = windowConn D k i ((T : ℝ) - plannedHalf D k i.1) := by
    change _ = windowConn D k i ((stateCap S ϰ a ε δ γ₀ i.1 : ℝ) - plannedHalf D k i.1)
    by_cases h : plannedHalf D k i.1 = 0
    · simp [endpointLinear, windowConn, h, hDuration, ← show T = stateCap S ϰ a ε δ γ₀ i.1 from rfl,
        hUT]
    · rw [endpointLinear, ite_eq_left ⟨h, hDuration⟩]
  dsimp only
  rw [endpointNormPowerSum, (hPlanned hWhole).1]
  change _ ^ p + globalCovHolderNorm S (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) ε δ
    (rOf ϰ) γ₀ _ ((D.base.path i).Z (D.base.duration i)) ^ p = _
  rw [hConn, hDuration, hZT]
  rfl

/-- Internal (#98; TeX L14713–14722). A measurable planned norm kernel with a
fixed-history moment bound gives the completed norm estimate after restricting to completion. -/
theorem completedAt_of_tested_kernel_internal
    (hW : IsCylindricalWiener 𝓕 P W) (hR : RunData D k χ ρ P 𝓕 W b₀ R)
    {C : ℝ} (hC : 0 < C)
    (hKernel : ∀ (m : ℕ) (p : ℝ), 2 ≤ p →
      ∃ K : Ω × TestedWienerPath Conn × TestedWienerPath V → ℝ≥0∞,
        Measurable[(R.H D k W (m + 1)).prod inferInstance] K ∧
        (∀ᵐ x ∂P, x ∈ R.whole D W (m + 1) →
          endpointNormPowerSum D k R W p m x = K (x,
            testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
            testedHiggsPath (shiftNoise W (R.t m)) x)) ∧
        (∀ᵐ x ∂P, ∫⁻ y, K (x, y) ∂((P.map (testedConnectionPath W)).prod
          (P.map (testedHiggsPath W))) ≤ ENNReal.ofReal ((C * Real.sqrt p) ^ p))) :
    CompletedAt D k R P W C := by
  refine ⟨hC, fun m p hp => ?_⟩
  obtain ⟨K, hK, hEq, hBound⟩ := hKernel m p hp
  let H : Set.Iic mΩ := ⟨R.H D k W (m + 1), by
    have hd := (hR.2.2.2.1 m).2.2.1
    exact (hW.connectionPartialHistory_le_delayed (R.stop m) hd).trans
      (stoppingTime_add_stoppedDelay (R.stop m) hd).measurableSpace_le⟩
  let F (x : Ω) := K (x, testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
    testedHiggsPath (shiftNoise W (R.t m)) x)
  have hK' := @condLExp_testedComponentPaths_partialHistory_internal 𝔤 V _ _ _ _ _ _
    Ω mΩ P _ 𝓕 W hW (R.t m) (R.stop m) (clock_ne_top hR m)
    (plannedHalf D k ∘ R.state m) (hR.2.2.2.1 m).2.2.1 Ω H.val id measurable_id K hK
  have hWhole : MeasurableSet[mΩ] (R.whole D W (m + 1)) :=
    measurableSet_eq_fun
      ((hR.2.2.2.1 m).2.2.2.1.mono (R.G.le (m + 1)) le_rfl)
      ((hR.2.2.2.1 m).2.1.mono (R.G.le m) le_rfl)
  have hMasked : (R.whole D W (m + 1)).indicator (endpointNormPowerSum D k R W p m) =ᵐ[P]
      (R.whole D W (m + 1)).indicator F := by
    filter_upwards [hEq] with x hx
    by_cases h : x ∈ R.whole D W (m + 1)
    · simpa only [indicator_of_mem h] using hx h
    · simp only [indicator_of_notMem h]
  have hLe : (R.whole D W (m + 1)).indicator (endpointNormPowerSum D k R W p m) ≤ᵐ[P] F :=
    hMasked.mono fun x hx => hx.le.trans (indicator_le_self' (fun _ _ => zero_le) x)
  refine ⟨((show Measurable F from hK'.1).indicator hWhole).aemeasurable.congr hMasked.symm, ?_⟩
  exact (condLExp_mono hLe).trans ((show condLExp H.val P F =ᵐ[P] _ from hK'.2).le.trans hBound)

end Completed

/-- Internal (#98; TeX L14679–14722). The zero-Higgs outgoing horizon is positive
and bounded by both small parameters. Its order-two Grönwall loss is uniform in the upper cap. -/
theorem eventually_completedOutgoingLoss_internal (S : YMHSetting n 𝔤 V) (C₀ : ℝ)
    (hC₀ : 0 ≤ C₀) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] 0, ∃ ε₁ > (0 : ℝ),
      ∀ {ε δ r γ₀ : ℝ} {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn},
        ε ∈ Ioc 0 ε₁ → 0 < δ → ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) →
        IsSmoothYMFlowFrom S A B →
        let H := (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal
        H ∈ Ioc 0 (min δ ε) ∧
          gronwallPertLoss S C₀ H B 2 ≤ ENNReal.ofReal (H ^ (-deltaLossOf ϰ)) := by
  filter_upwards [(tau_smallness S).2 C₀ hC₀] with ϰ hϰ
  obtain ⟨ε₁, hε₁, hLoss⟩ := hϰ
  refine ⟨ε₁, hε₁, fun {ε δ r γ₀ A B} hε hδ hA hB => ?_⟩
  let h := min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)
  have hFinite : h ≠ ⊤ := AdmissibleRestart.min_timeScale_ne_top S ε δ r γ₀ A 0
  have hPos : 0 < h := timeScale_pos S r γ₀ hε.1 hδ hA
  have hLe {b : ℝ} (hb : 0 ≤ b) (hle : h ≤ ENNReal.ofReal b) : h.toReal ≤ b :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hb)
  exact ⟨⟨ENNReal.toReal_pos hPos.ne' hFinite,
      le_min (hLe hδ.le ((min_le_left _ _).trans
        (AdmissibleRestart.timeScale1_le_ofReal_delta S ε δ r γ₀ A 0)))
        (hLe hε.1.le ((min_le_left _ _).trans
          (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ r γ₀ A 0)))⟩,
    (gronwallPertLoss_mono_k S C₀ h.toReal B (by decide : 2 ≤ 10)).trans
      ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ h.toReal B).trans
        (hLoss hε hδ hB))⟩

/-- Internal (#98; TeX L14679–14722). The prepared incoming slab and the smooth
zero-Higgs outgoing horizon satisfy the order-two H6 loss guards on the same
small-parameter interval. -/
theorem eventually_completedLossGuards_internal (S : YMHSetting n 𝔤 V)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] 0, ∃ ε₁ > (0 : ℝ),
      ∀ {ε δ a γ₀ T : ℝ} {z : Split 𝔤 V} {d : Prepared S}
        {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn},
        ε ∈ Ioc 0 ε₁ → 0 < δ → T ∈ Ioc 0 1 → PreparedSlabBounds S C₀ ϰ a γ₀ T z d →
        ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) → IsSmoothYMFlowFrom S A B →
        let H := (min (timeScale1 S ε δ (rOf ϰ) γ₀ A 0) (timeScale2 S ε A)).toReal
        H ∈ Ioc 0 (min δ ε) ∧
          gronwallPertLoss S C₀ T d.B 2 ≤ ENNReal.ofReal (T ^ (-(kappaOf ϰ / 16))) ∧
          gronwallPertLoss S C₀ H B 2 ≤ ENNReal.ofReal (H ^ (-(kappaOf ϰ / 16))) := by
  filter_upwards [eventually_completedOutgoingLoss_internal S C₀ hC₀,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 16 by norm_num)] with ϰ hOut hϰ
  obtain ⟨ε₁, hε₁, hOut⟩ := hOut
  refine ⟨min ε₁ 1, lt_min hε₁ zero_lt_one, ?_⟩
  intro ε δ a γ₀ T z d A B hε hδ hT hd hA hB H
  have hκ : deltaLossOf ϰ ≤ kappaOf ϰ / 16 := calc
    deltaLossOf ϰ = kappaOf ϰ * ϰ ^ (192 : ℕ) := by
      rw [deltaLossOf, kappaOf, ← pow_add]
    _ ≤ kappaOf ϰ * (1 / 16) := by
      have hPow : ϰ ^ (192 : ℕ) ≤ ϰ := pow_le_of_le_one hϰ.1.le
        (hϰ.2.le.trans (by norm_num)) (by decide)
      exact mul_le_mul_of_nonneg_left (hPow.trans hϰ.2.le) (pow_nonneg hϰ.1.le _)
    _ = _ := by ring
  have hExp {s : ℝ} (hs : s ∈ Ioc 0 1) :
      ENNReal.ofReal (s ^ (-deltaLossOf ϰ)) ≤ ENNReal.ofReal (s ^ (-(kappaOf ϰ / 16))) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 (neg_le_neg hκ))
  obtain ⟨hH, hLoss⟩ := hOut (r := rOf ϰ) (γ₀ := γ₀)
    ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ hδ hA hB
  have hH₁ : H ≤ 1 := hH.2.trans ((min_le_right _ _).trans (hε.2.trans (min_le_right _ _)))
  refine ⟨hH, ?_, hLoss.trans (hExp ⟨hH.1, hH₁⟩)⟩
  exact (gronwallPertLoss_mono_k S C₀ T d.B (by decide : 2 ≤ 10)).trans
    ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T d.B).trans
      (hd.2.1.trans (hExp hT)))

section CompletedKernel

variable {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {χ ρ : ℝ → ℝ}
  {b₀ : RestartState S ϰ a ε δ γ₀} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}

/-- Internal (#98; TeX L14713–14722). The two fresh tested paths give measurable
kernels for the full outgoing norms. They identify the actual completed endpoint
and also identify the norms when the history is fixed and the two paths are resampled. -/
theorem exists_completed_tested_norm_kernels_internal
    {C₀ Krough : ℝ} {E : Set (Input S ϰ a ε δ γ₀)}
    (hOrd : OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1 / 2)
    (hε : ε ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ))) (hδ : 0 < δ)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (hW : IsCylindricalWiener 𝓕 P W) (hR : RunData D k χ ρ P 𝓕 W b₀ R)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N)
    (hPartial : PartialData D k P 𝓕 W R) (m : ℕ) :
    ∃ NA NH : Ω × Paths → ℝ≥0∞,
      Measurable[(R.H D k W (m + 1)).prod inferInstance] NA ∧
      Measurable[(R.H D k W (m + 1)).prod inferInstance] NH ∧
      (∀ p : ℝ, ∀ᵐ x ∂P, x ∈ R.whole D W (m + 1) →
        let obs := (x, testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
          testedHiggsPath (shiftNoise W (R.t m)) x)
        endpointNormPowerSum D k R W p m x = NA obs ^ p + NH obs ^ p) ∧
      (∀ᵐ x ∂P, ∀ᵐ y ∂P, ∀ U UH ZA Z,
        let T := R.T (m + 1) x
        let b := R.state m x
        let d := D.base.plan b
        let h : ℝ := plannedHalf D k b
        let A := R.plannedPlus D W (m + 1) x
        let obs := (x, testedConnectionPath W y, testedHiggsPath W y)
        IsLinearLimit ϰ (T - h) χ ρ (modWindowQ d h) (modWindowP d h) (W y) U ZA →
        IsLinearLimit ϰ T χ ρ d.q d.p (W y) UH Z →
        NA obs = globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ)
          ε δ (rOf ϰ) γ₀ A (U (T - h)) ∧
        NH obs = globalCovHolderNorm S (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ)
          ε δ (rOf ϰ) γ₀ A (Z T)) := by
  classical
  obtain ⟨U, Z, hU, hZ, hActual, hFixed⟩ := exists_completed_run_tests hOrd hκ
    (hκ₁.trans (by norm_num)) hε hχ hρ hW hR hPartial m
  let A := R.plannedPlus D W (m + 1)
  let B := R.forecastFlow (m + 1)
  let G : Set Ω := {x | ContDiff ℝ (⊤ : ℕ∞) (A x ∘ torusProj) ∧ IsSmoothYMFlowFrom S (A x) (B x)}
  have hGood : ∀ᵐ x ∂P, x ∈ G :=
    (hPartial m).2.2.2.2.2.2.2.2.1.mono fun _ hx => ⟨hx.2.1, hx.2.2.2⟩
  have hN : P Gᶜ = 0 := ae_iff.1 hGood
  have hLift : (𝓕 0 : MeasurableSpace Ω) ≤ (R.G m : MeasurableSpace Ω) :=
    (R.stop m).le_measurableSpace_of_const_le (fun _ => zero_le)
  have hG : MeasurableSet[R.H D k W (m + 1)] G :=
    MeasurableSet.of_compl ((hLift.trans (hPartial m).1) _ (hNull _ hN))
  have hFlowMeas := (hPartial m).2.2.2.2.2.2.2.1
  have hPlusMeas := (hPartial m).2.2.2.1
  let : MeasurableSpace Ω := R.H D k W (m + 1)
  let ι (p : G × Paths) : Ω × Paths := (p.1, p.2)
  have hι : MeasurableEmbedding ι :=
    (MeasurableEmbedding.subtype_coe hG).prodMap MeasurableEmbedding.id
  let A' (p : G × Paths) := A p.1
  let B' (p : G × Paths) := B p.1
  have hBs (p : G × Paths) : IsSmoothYMFlowFrom S (A' p) (B' p) := p.1.property.2
  have hProj : Measurable (fun p : G × Paths => (p.1 : Ω)) :=
    measurable_subtype_coe.comp measurable_fst
  have hBm : Measurable[_, borel Conn] (fun z : (G × Paths) × ℝ × Torus2 =>
      B' z.1 z.2.1 z.2.2) :=
    hFlowMeas.comp ((hProj.comp measurable_fst).prodMk measurable_snd)
  have hAm (y : Torus2) : Measurable[_, borel Conn] (fun p : G × Paths => A' p y) :=
    (hPlusMeas y).1.comp hProj
  let t (p : G × Paths) :=
    (min (timeScale1 S ε δ (rOf ϰ) γ₀ (A' p) 0) (timeScale2 S ε (A' p))).toReal
  have htM : Measurable t := ENNReal.measurable_toReal.comp
    ((measurable_timeScale1_internal S ε δ (rOf ϰ) γ₀ A' (fun _ => 0)
      (fun p => p.1.property.1) (fun _ => contDiff_const) hAm (fun _ => measurable_const)).min
      (measurable_timeScale2_of_smooth_family_internal S ε hε.1.le A' B' hBs hBm))
  have ht (p : G × Paths) : t p ∈ Ioc 0 1 := by
    let τ := min (timeScale1 S ε δ (rOf ϰ) γ₀ (A' p) 0) (timeScale2 S ε (A' p))
    have hFin := AdmissibleRestart.min_timeScale_ne_top S ε δ (rOf ϰ) γ₀ (A' p) 0
    refine ⟨ENNReal.toReal_pos (timeScale_pos S (rOf ϰ) γ₀ hε.1 hδ p.1.property.1).ne'
      hFin, ?_⟩
    have hτ : τ ≤ ENNReal.ofReal ε := (min_le_left _ _).trans
      (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ (rOf ϰ) γ₀ (A' p) 0)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hτ).trans
      ((ENNReal.toReal_ofReal hε.1.le).symm ▸ hε.2.trans (by norm_num))
  obtain ⟨NA, NH, hNA, hNH, hNAeq, hNHeq⟩ :=
    exists_measurable_completedOutgoingNorms_of_tests_internal S hκ hκ₁ A' B' hBs hBm
      (U ∘ ι) (Z ∘ ι) (hU.comp hι.measurable) (hZ.comp hι.measurable) htM ht
  obtain ⟨KA, hKA, heA⟩ := hι.exists_measurable_extend hNA (fun _ => ⟨0⟩)
  obtain ⟨KH, hKH, heH⟩ := hι.exists_measurable_extend hNH (fun _ => ⟨0⟩)
  let : MeasurableSpace Ω := mΩ
  refine ⟨KA, KH, hKA, hKH, ?_, ?_⟩
  · intro p
    filter_upwards [hGood, hActual, completedEndpointNormPowerSum_eq_internal hR hPartial m p]
      with x hx hxy he hWhole
    let obs : G × Paths := (⟨x, hx⟩,
      testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
      testedHiggsPath (shiftNoise W (R.t m)) x)
    have hA := (congrFun heA obs).trans (hNAeq obs _ hxy.1 hxy.2.2.1)
    have hH := (congrFun heH obs).trans (hNHeq obs _ hxy.2.1 hxy.2.2.2)
    exact (he hWhole).trans (congrArg₂ (· + ·)
      (congrArg (· ^ p) hA.symm) (congrArg (· ^ p) hH.symm))
  · filter_upwards [hGood] with x hx
    filter_upwards [hFixed x] with y hy
    intro F G' F' Z' _ _ _ _ _ _ hFA hGH
    let obs : G × Paths := (⟨x, hx⟩, testedConnectionPath W y, testedHiggsPath W y)
    have hhalf := (completed_half_le (D := D) (k := k) (R.state m x)).trans
      (half_le_self (R.TNN (m + 1) x).coe_nonneg)
    have hPos := hFA.1.1 _ ⟨sub_nonneg.mpr hhalf, le_rfl⟩
    have hT := hGH.2.2.1.1 _ ⟨(R.TNN (m + 1) x).coe_nonneg, le_rfl⟩
    exact ⟨(congrFun heA obs).trans (hNAeq obs _ hPos (hy _ _ _ _ hFA hGH).1),
      (congrFun heH obs).trans (hNHeq obs _ hT (hy _ _ _ _ hFA hGH).2)⟩

private theorem completed_window_kernel_of_fixed_window_moments
    {C₀ Krough M : ℝ} {E : Set (Input S ϰ a ε δ γ₀)}
    (hOrd : OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1 / 2)
    (hε : ε ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ))) (hδ : 0 < δ)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (hW : IsCylindricalWiener 𝓕 P W) (hR : RunData D k χ ρ P 𝓕 W b₀ R)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N)
    (hPartial : PartialData D k P 𝓕 W R) (hM : 0 < M)
    (hMom : ∀ m : ℕ, ∀ᵐ x ∂P,
      let T := R.T (m + 1) x
      let b := R.state m x
      let d := D.base.plan b
      let h : ℝ := plannedHalf D k b
      let A := R.plannedPlus D W (m + 1) x
      ∃ (U UH : Ω → ℝ → TestDual Conn) (ZA Z : Ω → ℝ → TestDual V),
        (∀ᵐ y ∂P,
          IsLinearLimit ϰ (T - h) χ ρ (modWindowQ d h) (modWindowP d h) (W y) (U y) (ZA y) ∧
          IsLinearLimit ϰ T χ ρ d.q d.p (W y) (UH y) (Z y)) ∧
        ∀ p ≥ (2 : ℝ),
          eLpNorm (fun y => globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ)
            ε δ (rOf ϰ) γ₀ A (U y (T - h))) (ENNReal.ofReal p) P
              ≤ ENNReal.ofReal (M * Real.sqrt p) ∧
          eLpNorm (fun y => globalCovHolderNorm S (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ)
            ε δ (rOf ϰ) γ₀ A (Z y T)) (ENNReal.ofReal p) P
              ≤ ENNReal.ofReal (M * Real.sqrt p)) :
    ∀ (m : ℕ) (p : ℝ), 2 ≤ p →
      ∃ K : Ω × Paths → ℝ≥0∞, Measurable[(R.H D k W (m + 1)).prod inferInstance] K ∧
        (∀ᵐ x ∂P, x ∈ R.whole D W (m + 1) →
          endpointNormPowerSum D k R W p m x = K (x,
            testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
            testedHiggsPath (shiftNoise W (R.t m)) x)) ∧
        (∀ᵐ x ∂P, ∫⁻ y, K (x, y) ∂((P.map (testedConnectionPath W)).prod
          (P.map (testedHiggsPath W))) ≤ ENNReal.ofReal (((2 * M) * Real.sqrt p) ^ p)) := by
  classical
  intro m p hp
  obtain ⟨NA, NH, hNA, hNH, hActual, hFixed⟩ :=
    exists_completed_tested_norm_kernels_internal hOrd hκ hκ₁ hε hδ hχ hρ hW hR hNull hPartial m
  let K (q : Ω × Paths) := NA q ^ p + NH q ^ p
  let π (y : Ω) : Paths := (testedConnectionPath W y, testedHiggsPath W y)
  have hπ : Measurable π := measurable_completed_components hW
  have hK : Measurable[(R.H D k W (m + 1)).prod inferInstance] K :=
    (hNA.pow_const p).add (hNH.pow_const p)
  refine ⟨K, hK, hActual p, ?_⟩
  filter_upwards [hFixed, hMom m] with x hx hMoms
  obtain ⟨U, UH, ZA, Z, hLin, hB⟩ := hMoms
  rw [← map_completedComponentPaths hW]
  change (∫⁻ y, K (x, y) ∂P.map π) ≤ _
  have hKx : Measurable (fun y : Paths => K (x, y)) := hK.comp measurable_prodMk_left
  rw [lintegral_map hKx hπ]
  have hPx {N : Ω × Paths → ℝ≥0∞}
      (hN : Measurable[(R.H D k W (m + 1)).prod inferInstance] N)
      (hB : eLpNorm (fun y => N (x, π y)) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (M * Real.sqrt p)) :
      (∫⁻ y, N (x, π y) ^ p ∂P) ≤ ENNReal.ofReal ((M * Real.sqrt p) ^ p) := by
    have hp₀ : 0 < p := zero_lt_two.trans_le hp
    have hNx : Measurable (fun y : Paths => N (x, y)) := hN.comp measurable_prodMk_left
    have hMeas : Measurable (fun y : Ω => N (x, π y)) := hNx.comp hπ
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.2 hp₀)
      ENNReal.ofReal_ne_top hMeas.aestronglyMeasurable, ENNReal.toReal_ofReal hp₀.le, one_div] at hB
    have h := ENNReal.rpow_le_rpow hB hp₀.le
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp₀.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₀.le] at h
    simpa only [enorm_eq_self] using h
  have hEq :
      ∀ᵐ y ∂P,
        NA (x, π y) = globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ)
          ε δ (rOf ϰ) γ₀ (R.plannedPlus D W (m + 1) x)
          (U y (R.T (m + 1) x - plannedHalf D k (R.state m x))) ∧
        NH (x, π y) = globalCovHolderNorm S (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ)
          ε δ (rOf ϰ) γ₀ (R.plannedPlus D W (m + 1) x) (Z y (R.T (m + 1) x)) := by
    filter_upwards [hx, hLin] with y he hl
    exact he (U y) (UH y) (ZA y) (Z y) hl.1 hl.2
  have hA := hPx hNA ((eLpNorm_congr_ae (hEq.mono fun _ h => h.1)).le.trans (hB p hp).1)
  have hH := hPx hNH ((eLpNorm_congr_ae (hEq.mono fun _ h => h.2)).le.trans (hB p hp).2)
  have hNAx : Measurable (fun y : Paths => NA (x, y)) := hNA.comp measurable_prodMk_left
  have hNA' : Measurable (fun y : Ω => NA (x, π y)) := hNAx.comp hπ
  have h₁ : 2 ≤ (2 : ℝ) ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (one_le_two.trans hp)
  change (∫⁻ y, NA (x, π y) ^ p + NH (x, π y) ^ p ∂P) ≤ _
  rw [lintegral_add_left (hNA'.pow_const p)]
  refine (add_le_add hA hH).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← two_mul, mul_assoc, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
  exact mul_le_mul_of_nonneg_right h₁ (by positivity)

/-- Internal (#98; TeX L14713–14722). A fixed-data Gaussian estimate for the
two cutoffs propagated on the selected outgoing flow supplies the conditional
completed bound, with the same constant throughout any interval of valid estimates. -/
theorem completedAt_of_fixed_window_moments_internal
    {C₀ Krough M : ℝ} {E : Set (Input S ϰ a ε δ γ₀)}
    (hOrd : OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1 / 2)
    (hε : ε ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ))) (hδ : 0 < δ)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (hW : IsCylindricalWiener 𝓕 P W) (hR : RunData D k χ ρ P 𝓕 W b₀ R)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N)
    (hPartial : PartialData D k P 𝓕 W R) (hM : 0 < M)
    (hMom : ∀ m : ℕ, ∀ᵐ x ∂P,
      let T := R.T (m + 1) x
      let b := R.state m x
      let d := D.base.plan b
      let h : ℝ := plannedHalf D k b
      let A := R.plannedPlus D W (m + 1) x
      ∃ (U UH : Ω → ℝ → TestDual Conn) (ZA Z : Ω → ℝ → TestDual V),
        (∀ᵐ y ∂P,
          IsLinearLimit ϰ (T - h) χ ρ (modWindowQ d h) (modWindowP d h) (W y) (U y) (ZA y) ∧
          IsLinearLimit ϰ T χ ρ d.q d.p (W y) (UH y) (Z y)) ∧
        ∀ p ≥ (2 : ℝ),
          eLpNorm (fun y => globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ)
            ε δ (rOf ϰ) γ₀ A (U y (T - h))) (ENNReal.ofReal p) P
              ≤ ENNReal.ofReal (M * Real.sqrt p) ∧
          eLpNorm (fun y => globalCovHolderNorm S (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ)
            ε δ (rOf ϰ) γ₀ A (Z y T)) (ENNReal.ofReal p) P
              ≤ ENNReal.ofReal (M * Real.sqrt p)) :
    CompletedAt D k R P W (2 * M) :=
  completedAt_of_tested_kernel_internal hW hR (mul_pos zero_lt_two hM)
    (completed_window_kernel_of_fixed_window_moments hOrd hκ hκ₁ hε hδ hχ hρ
      hW hR hNull hPartial hM hMom)

end CompletedKernel

/-- Internal (#98; TeX L14679–14722). The two-path kernel has Gaussian moments with
one constant for every δ in the common interval, before the choice of run or history. -/
theorem modifiedCompletedUniformKernel_internal_thm (S : YMHSetting n 𝔤 V) :
    ForModifiedRuns.{uLaw} S ℝ fun _ _ _ C _ _ {_ _ _ _ _ Ω} [_] _ D k R P W =>
      0 < C ∧ ∀ (m : ℕ) (p : ℝ), 2 ≤ p →
        ∃ K : Ω × Paths → ℝ≥0∞, Measurable[(R.H D k W (m + 1)).prod inferInstance] K ∧
          (∀ᵐ x ∂P, x ∈ R.whole D W (m + 1) →
            endpointNormPowerSum D k R W p m x = K (x,
              testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
              testedHiggsPath (shiftNoise W (R.t m)) x)) ∧
          (∀ᵐ x ∂P, ∫⁻ y, K (x, y) ∂((P.map (testedConnectionPath W)).prod
            (P.map (testedHiggsPath W))) ≤ ENNReal.ofReal ((C * Real.sqrt p) ^ p)) := by
  unfold ForModifiedRuns
  intro χ hχ
  filter_upwards [eventually_completedOutgoingMoments_of_weighted_bands_internal S,
    eventually_ge_atTop (108 * ‖S.bracket.toContinuousBilinearMap‖)] with C₀ hAggregate hC
  have hC₀ : 0 ≤ C₀ := (by positivity : (0 : ℝ) ≤
    108 * ‖S.bracket.toContinuousBilinearMap‖).trans hC
  refine Eventually.of_forall fun γ₀ => Eventually.of_forall fun γ₁ =>
    Eventually.of_forall fun a => ?_
  filter_upwards [eventually_completedLossGuards_internal S C₀ hC₀,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ϰ hLoss hϰ
  let κ := kappaOf ϰ
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hκ₁ : κ < 1 / 2 := (pow_le_of_le_one hϰ.1.le
    (hϰ.2.le.trans (by norm_num)) (by decide : (64 : ℕ) ≠ 0)).trans_lt hϰ.2
  obtain ⟨ε₁, hε₁, hLoss⟩ := hLoss
  obtain ⟨A, hA, hBands⟩ := exists_completed_fixed_bands_internal.{uLaw} S hκ hκ₁
  obtain ⟨K, hK, hAggregate⟩ := hAggregate hκ hκ₁
  let ε₀ := min ε₁ (10 ^ (-10 : ℤ))
  refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
  intro c₄ _ cᵣ _ Krough _
  refine ⟨1, zero_lt_one, fun Kmid _ => ⟨ε₀, ⟨lt_min hε₁ (by norm_num), min_le_right _ _⟩, ?_⟩⟩
  intro ε hε
  have hεsource : ε ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)) := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  have hεloss : ε ∈ Ioc 0 ε₁ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  refine ⟨1, zero_lt_one, fun Cchange _ => ?_⟩
  dsimp only
  let M := K * A
  refine ⟨1, zero_lt_one, 2 * M, ?_⟩
  intro ρ hρ δ hδ D E hOrd Ω mΩ P _ 𝓕 _ W hW hNull L₀ _ z hz _ _ R hRun
  refine ⟨mul_pos zero_lt_two (mul_pos hK hA),
    completed_window_kernel_of_fixed_window_moments hOrd hκ hκ₁ hεsource hδ.1 hχ hρ
      hW hRun.1 hNull hRun.2.1 (mul_pos hK hA) ?_⟩
  intro m
  obtain ⟨NA, NH, hNA, hNH, _, hFixed⟩ :=
    exists_completed_tested_norm_kernels_internal hOrd hκ hκ₁ hεsource hδ.1 hχ hρ hW
      hRun.1 hNull hRun.2.1 m
  have hSmooth := (hRun.2.1 m).2.2.2.2.2.2.2.2.1
  filter_upwards [hSmooth, hFixed] with x hSm hId
  let b := R.state m x
  let T := R.TNN (m + 1) x
  let d := D.base.plan b
  let Bext := D.base.continuation b
  let k : Coefficients := ⟨γ₁, c₄, cᵣ, Kmid, Cchange⟩
  let h : ℝ := plannedHalf D k b
  let Aplus := R.plannedPlus D W (m + 1) x
  let B := R.forecastFlow (m + 1) x
  let H := (min (timeScale1 S ε δ (rOf ϰ) γ₀ Aplus 0) (timeScale2 S ε Aplus)).toReal
  have hPrep : IsCapPreparation S C₀ ϰ T b.val.1 d Bext ∧
      PreparedSlabBounds S C₀ ϰ a γ₀ T b.val.1 d :=
    let hp := hOrd.2.2.2.1 b
    ⟨hp.1, hp.2.1⟩
  have hT : (T : ℝ) ∈ Ioc 0 (1 / 128) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨_, _, _, _, _, _, _, _, hI, _⟩ := hPrep.1.1
      exact hI.1.1
    · have hCap : (T : ℝ) ≤ ε := by
        change (stateCap S ϰ a ε δ γ₀ b : ℝ) ≤ ε
        rw [stateCap, capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
        exact AdmissibleRestart.restartHorizon_le_eps S δ (rOf ϰ) γ₀ _ hε.1.le _ _
      exact hCap.trans (hεsource.2.trans (by norm_num))
  have hT₁ : (T : ℝ) ∈ Ioc 0 1 := ⟨hT.1, hT.2.trans (by norm_num)⟩
  have hh : h ∈ Ico 0 (T : ℝ) := ⟨NNReal.coe_nonneg _,
    (completed_half_le (D := D) (k := k) b).trans_lt (half_lt_self hT.1)⟩
  have hB : IsSmoothYMFlowFrom S Aplus B := hSm.2.2.2
  have hFlow : IsYMFlowOn S (Icc 0 H) B := hB.1.mono Icc_subset_Ici_self
  obtain ⟨hHL, hInLoss, hOutLoss⟩ := hLoss hεloss hδ.1 hT₁ hPrep.2 hSm.2.1 hB
  have hH : H ∈ Ioc 0 1 := ⟨hHL.1, (hHL.2.trans (min_le_right _ _)).trans
    (hεsource.2.trans (by norm_num))⟩
  obtain ⟨q, p, U, UH, ZA, Z, f, g, hq, hp, hFields, hBand⟩ :=
    hBands hW hC hT hH hh hPrep.1 hFlow hInLoss hOutLoss hχ hρ
  let N₁ (y : Ω) := globalCovHolderNormCurv S S.bracket κ (-κ) ε δ (rOf ϰ) γ₀ Aplus
    (U y ((T : ℝ) - h))
  let N₂ (y : Ω) := globalCovHolderNorm S (higgsAct S) κ (-κ) ε δ (rOf ϰ) γ₀ Aplus (Z y T)
  let obs (y : Ω) : Paths := (testedConnectionPath W y, testedHiggsPath W y)
  have hObs : Measurable obs := measurable_completed_components hW
  have hId' : ∀ᵐ y ∂P, NA (x, obs y) = N₁ y ∧ NH (x, obs y) = N₂ y := by
    filter_upwards [hId, hFields] with y he hy
    exact he (U y) (UH y) (ZA y) (Z y) hy.1 hy.2.1
  have hNAx : Measurable (fun w : Paths => NA (x, w)) := hNA.comp measurable_prodMk_left
  have hNHx : Measurable (fun w : Paths => NH (x, w)) := hNH.comp measurable_prodMk_left
  have hN₁ : AEMeasurable N₁ P := (hNAx.comp hObs).aemeasurable.congr
    (hId'.mono fun _ he => he.1)
  have hN₂ : AEMeasurable N₂ P := (hNHx.comp hObs).aemeasurable.congr
    (hId'.mono fun _ he => he.2)
  have hProps : ∀ᵐ y ∂P, IsCovHeatPropagationCurv S S.bracket κ H B (U y (T - h)) (f y) ∧
      IsCovHeatPropagation (higgsAct S) κ H B (Z y T) (g y) ∧
      N₁ y ≤ covHolderNormCurv S S.bracket κ (-κ) H B (U y (T - h)) ∧
      N₂ y ≤ covHolderNorm (higgsAct S) κ (-κ) H B (Z y T) :=
    hFields.mono fun y hy => ⟨hy.2.2.1, hy.2.2.2,
      iInf_le_of_le B (iInf_le _ hB), iInf_le_of_le B (iInf_le _ hB)⟩
  have hFinal := hAggregate hH hFlow hq hp hOutLoss (fun y => U y (T - h)) (fun y => Z y T)
    f g N₁ N₂ hN₁ hN₂ hProps A hA (fun j => (hBand j).1) (fun j p hp => (hBand j).2 p hp)
  refine ⟨U, UH, ZA, Z, hFields.mono (fun _ hy => ⟨hy.1, hy.2.1⟩), fun p hp => ?_⟩
  exact ⟨(eLpNorm_mono_enorm hN₁.aestronglyMeasurable
    (fun y => by simpa only [enorm_eq_self] using le_max_left (N₁ y) (N₂ y))).trans (hFinal p hp),
    (eLpNorm_mono_enorm hN₂.aestronglyMeasurable
      (fun y => by simpa only [enorm_eq_self] using le_max_right (N₁ y) (N₂ y))).trans
        (hFinal p hp)⟩

/-- Internal (#98; TeX L14713–14722). Completed endpoint norms have Gaussian
conditional moments at the partial history, uniformly on the common δ interval. -/
theorem modifiedCompletedGoal_internal_thm (S : YMHSetting n 𝔤 V) :
    modifiedCompletedGoal.{uLaw, _, _} S := by
  unfold modifiedCompletedGoal ForModifiedRuns
  intro χ hχ
  have h := modifiedCompletedUniformKernel_internal_thm.{uLaw, _, _} S χ hχ
  filter_upwards [h] with C₀ h
  filter_upwards [h] with γ₀ h
  filter_upwards [h] with γ₁ h
  filter_upwards [h] with a h
  filter_upwards [h] with ϰ h
  obtain ⟨c₄max, cᵣmax, h₄, hᵣ, h⟩ := h
  refine ⟨c₄max, cᵣmax, h₄, hᵣ, fun c₄ hc₄ cᵣ hcᵣ Krough hrough => ?_⟩
  obtain ⟨KmidMin, hKmidMin, h⟩ := h c₄ hc₄ cᵣ hcᵣ Krough hrough
  refine ⟨KmidMin, hKmidMin, fun Kmid hKmid => ?_⟩
  obtain ⟨ε₀, hε₀, h⟩ := h Kmid hKmid
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨CchangeMin, hCchangeMin, h⟩ := h ε hε
  refine ⟨CchangeMin, hCchangeMin, fun Cchange hCchange => ?_⟩
  obtain ⟨δ₀, hδ₀, C, h⟩ := h Cchange hCchange
  refine ⟨δ₀, hδ₀, fun _ => C, ?_⟩
  intro ρ hρ δ hδ D E hOrd Ω mΩ P hP 𝓕 hRight W hW hNull L₀ hL₀ z hz hAz hHz R hRun
  obtain ⟨hC, hKernel⟩ := h ρ hρ δ hδ D E hOrd P 𝓕 W hW hNull L₀ hL₀ z hz hAz hHz R hRun
  exact completedAt_of_tested_kernel_internal hW hRun.1 hC hKernel

end YangMillsGlobal.Modified
