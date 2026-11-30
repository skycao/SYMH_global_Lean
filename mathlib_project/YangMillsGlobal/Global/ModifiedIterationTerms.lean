/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedIteration

import Mathlib.MeasureTheory.Function.FactorsThrough
import YangMillsGlobal.Gauge.NegHolderCompleteness
import YangMillsGlobal.Global.OrdinaryCloseAndSelect
import YangMillsGlobal.Global.OrdinaryIterationTermsTwo
import YangMillsGlobal.Global.OrdinaryRestartResponse
import YangMillsGlobal.Global.RestartEndpoints
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Stochastic.CylindricalLollipopCurvatureUniform
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Measurable energy terms for the modified iteration -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

section StoppedTests

variable {Ω Y : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y}

private theorem measurable_stopped_test_prefix
    (hW : IsCylindricalWiener 𝓕 P W) {σ π : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) (hπ : IsStoppingTime 𝓕 π) (hσπ : σ ≤ π)
    (r : Ω → ℝ≥0) (hπeq : ∀ x, π x = σ x + (r x : WithTop ℝ≥0))
    (hfin : ∀ x, σ x ≠ ⊤) :
    Measurable[hπ.measurableSpace] (fun x (j : ℝ≥0 × testFunctions × Y) =>
      testedWienerPath (shiftNoise W σ) x (min j.1 (r x), j.2)) := by
  borelize Y
  let : MeasurableSpace Ω := hπ.measurableSpace
  apply Measurable.of_eval
  intro j
  let η (x : Ω) := min (σ x + (j.1 : WithTop ℝ≥0)) (π x)
  have hη : @IsStoppingTime Ω ℝ≥0 mΩ _ 𝓕 η := by
    let : MeasurableSpace Ω := mΩ
    exact (stoppingTime_add_delay hσ j.1).min hπ
  let U (t : ℝ≥0) (x : Ω) := W x t j.2.1
  have ha : Measurable (stoppedValue U η) := by
    let : MeasurableSpace Ω := mΩ
    exact (measurable_stoppedValue (hW.tested_progressive j.2.1) hη).mono
      (hη.measurableSpace_mono hπ (fun x => min_le_right _ _)) le_rfl
  have hb : Measurable (stoppedValue U σ) := by
    let : MeasurableSpace Ω := mΩ
    exact (measurable_stoppedValue (hW.tested_progressive j.2.1) hσ).mono
      (hσ.measurableSpace_mono hπ hσπ) le_rfl
  have heq : (fun x => testedWienerPath (shiftNoise W σ) x (min j.1 (r x), j.2)) =
      fun x => inner ℝ (stoppedValue U η x - stoppedValue U σ x) j.2.2 := by
    funext x
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (hfin x)
    have hηx : η x = (↑(s + min j.1 (r x)) : WithTop ℝ≥0) := by
      simp only [η, hπeq, ← hs, ← WithTop.coe_add, ← WithTop.coe_min]
      rcases le_total j.1 (r x) with h | h
      · rw [min_eq_left h, min_eq_left (add_le_add_right h s)]
      · rw [min_eq_right h, min_eq_right (add_le_add_right h s)]
    unfold testedWienerPath stoppedValue U
    rw [shiftNoise_apply_of_eq_coe hs.symm, hηx, ← hs]
    simp only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe,
      LinearMap.sub_apply, NNReal.coe_add]
  rw [heq]
  exact (continuous_id.inner (𝕜 := ℝ) (continuous_const (y := j.2.2))).measurable.comp
    (ha.sub hb)

private theorem measurable_stopped_ite {Y' : Type*} [MeasurableSpace Y']
    {π η : Ω → WithTop ℝ≥0} (hπ : IsStoppingTime 𝓕 π) (hη : IsStoppingTime 𝓕 η)
    {A : Set Ω} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet[hη.measurableSpace] A) (hle : ∀ x ∈ A, π x ≤ η x)
    {f : Ω → Y'} (hf : Measurable[hπ.measurableSpace] f) (z : Y') :
    Measurable[hη.measurableSpace] (fun x => if x ∈ A then f x else z) := by
  intro s hs
  have he : (fun x => if x ∈ A then f x else z) ⁻¹' s =
      ((f ⁻¹' s ∩ {x | π x ≤ η x}) ∩ A) ∪ ((fun _ : Ω => z) ⁻¹' s ∩ Aᶜ) := by
    ext x
    by_cases hx : x ∈ A
    · simp [hx, hle x hx]
    · simp [hx]
  rw [he]
  have hfront : MeasurableSet[(hπ.min hη).measurableSpace] (f ⁻¹' s ∩ {x | π x ≤ η x}) :=
    hπ.measurableSet_inter_le hη _ (hf hs)
  have hle' := (hπ.min hη).measurableSpace_mono hη (fun _ => min_le_right _ _)
  have hconst : MeasurableSet[hη.measurableSpace] ((fun _ : Ω => z) ⁻¹' s) := measurable_const hs
  exact ((hle' _ hfront).inter hA).union (hconst.inter hA.compl)

end StoppedTests

section Observation

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}

/-- The clipped connection history supplies the prefix of the full restarted path.
The two supplied component paths then determine both full tested paths. -/
private theorem measurable_forecast_observation {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ)
    {s : Ω → ℝ≥0} (hs : Measurable[hσ.measurableSpace] s) :
    let π x := σ x + (s x : WithTop ℝ≥0)
    let H := connectionPartialHistory hσ W s
    let obs (x : Ω) := (x, testedConnectionPath (shiftNoise W π) x,
      testedHiggsPath (shiftNoise W σ) x)
    let J := (H.prod inferInstance).comap obs
    H ≤ J ∧ J ≤ mΩ ∧ Measurable[J] (testedWienerPath (shiftNoise W σ)) ∧
      Measurable[J] (testedWienerPath (shiftNoise W π)) := by
  borelize Conn V Noise
  dsimp only
  let π (x : Ω) := σ x + (s x : WithTop ℝ≥0)
  have hπ : IsStoppingTime 𝓕 π := stoppingTime_add_stoppedDelay hσ hs
  let H : Set.Iic mΩ := ⟨connectionPartialHistory hσ W s,
    (hW.connectionPartialHistory_le_delayed hσ hs).trans hπ.measurableSpace_le⟩
  let c := testedConnectionPath (shiftNoise W π)
  let z := testedHiggsPath (shiftNoise W σ)
  let obs (x : Ω) := (x, c x, z x)
  have hcΩ : Measurable[mΩ] c := by
    apply Measurable.of_eval
    intro j
    exact (((WithLp.continuous_fst 2 Conn V).inner (𝕜 := ℝ) continuous_const).measurable.comp
      (hW.measurable_shiftNoise hπ j.1 j.2.1))
  have hzΩ : Measurable[mΩ] z := by
    apply Measurable.of_eval
    intro j
    exact (((WithLp.continuous_snd 2 Conn V).inner (𝕜 := ℝ) continuous_const).measurable.comp
      (hW.measurable_shiftNoise hσ j.1 j.2.1))
  have hJΩ : (H.1.prod inferInstance).comap obs ≤ mΩ :=
    ((measurable_id'' H.property).prodMk (hcΩ.prodMk hzΩ)).comap_le
  let J : Set.Iic mΩ := ⟨(H.1.prod inferInstance).comap obs, hJΩ⟩
  have hObs : Measurable[J.1, H.1.prod inferInstance] obs := Measurable.of_comap_le le_rfl
  have hHJ : H.1 ≤ J.1 := by
    have hh : Measurable[J.1, H.1] (id : Ω → Ω) := (@measurable_fst _ _ H.1 _).comp hObs
    simpa only [MeasurableSpace.comap_id] using hh.comap_le
  have hc : Measurable[J.1] c := (measurable_snd.comp hObs).fst
  have hz : Measurable[J.1] z := (measurable_snd.comp hObs).snd
  have hsJ : Measurable[J.1] s := hs.mono (le_sup_left.trans hHJ) le_rfl
  have hClip (r : ℝ≥0) (φ : testFunctions) :
      Measurable[J.1, borel Conn] (fun x => (shiftNoise W σ x (min r (s x)) φ).fst) := by
    apply measurable_iff_comap_le.mpr
    let M (r : ℝ≥0) (φ : testFunctions) :=
      (borel Conn).comap (fun x => (shiftNoise W σ x (min (r : ℝ) (s x)) φ).fst)
    have hle : M r φ ≤ ⨆ r, ⨆ φ, M r φ :=
      (le_iSup (M r) φ).trans (le_iSup (fun r : ℝ≥0 => ⨆ φ : testFunctions, M r φ) r)
    exact (le_sup_of_le_right hle).trans hHJ
  have hShift (x : Ω) (r : ℝ≥0) :
      shiftNoise W π x r = shiftNoise W σ x ((s x : ℝ) + r) - shiftNoise W σ x (s x) := by
    let s' (x : Ω) : WithTop ℝ≥0 := s x
    rw [show π = (fun x => σ x + s' x) from rfl, ← shiftNoise_shiftNoise W σ s']
    exact shiftNoise_apply_of_eq_coe (show s' x = (s x : WithTop ℝ≥0) from rfl) r
  have hVal (x : Ω) (r : ℝ≥0) (φ : testFunctions) (v : Conn) :
      inner ℝ (shiftNoise W σ x r φ).fst v =
        inner ℝ (shiftNoise W σ x (min r (s x)) φ).fst v + c x (r - s x, φ, v) := by
    by_cases hr : r ≤ s x
    · simp only [min_eq_left (NNReal.coe_le_coe.mpr hr), tsub_eq_zero_of_le hr, c,
        testedConnectionPath, NNReal.coe_zero, shiftNoise_zero, LinearMap.zero_apply,
        WithLp.zero_fst, inner_zero_left, add_zero]
    · have hsr : s x ≤ r := le_of_lt (lt_of_not_ge hr)
      rw [min_eq_right (NNReal.coe_le_coe.mpr hsr)]
      change _ = _ + inner ℝ (shiftNoise W π x (↑(r - s x : ℝ≥0) : ℝ) φ).fst v
      rw [hShift x (r - s x), NNReal.coe_sub hsr, show (s x : ℝ) + ((r : ℝ) - s x) = r by ring]
      simp only [LinearMap.sub_apply, WithLp.sub_fst, inner_sub_left]
      abel
  have hcCont (x : Ω) (φ : testFunctions) (v : Conn) :
      Continuous (fun r : ℝ≥0 => c x (r, φ, v)) :=
    ((WithLp.continuous_fst 2 Conn V).comp (hW.continuous_shiftNoise π x φ)).inner
      continuous_const
  have hBase : Measurable[J.1] (testedWienerPath (shiftNoise W σ)) := by
    let : MeasurableSpace Ω := J.1
    apply Measurable.of_eval
    intro j
    have hc' : Measurable (fun x => c x (j.1 - s x, j.2.1, j.2.2.fst)) := by
      have ht := (measurable_const (a := j.1)).sub hsJ
      have hm' := (measurable_timeEval_comp ht j.2.1 j.2.2.fst).comp (measurable_id.prodMk hc)
      have he (x : Ω) : timeEval j.2.1 j.2.2.fst (j.1 - s x, c x) =
          c x (j.1 - s x, j.2.1, j.2.2.fst) :=
        timeEval_eq_of_continuous _ _ _ _ (hcCont x j.2.1 j.2.2.fst)
      change Measurable (fun x => timeEval j.2.1 j.2.2.fst (j.1 - s x, c x)) at hm'
      simpa only [he] using hm'
    have hf := (continuous_id.inner (𝕜 := ℝ) (continuous_const (y := j.2.2.fst))).measurable.comp
      (hClip j.1 j.2.1)
    have hscalar := (measurable_pi_apply (j.1, j.2.1, j.2.2.snd)).comp hz
    have hm := (hf.add hc').add hscalar
    change Measurable (fun x =>
      (inner ℝ (shiftNoise W σ x (min (j.1 : ℝ) (s x)) j.2.1).fst j.2.2.fst +
        c x (j.1 - s x, j.2.1, j.2.2.fst)) + z x (j.1, j.2.1, j.2.2.snd)) at hm
    have he : (fun x => testedWienerPath (shiftNoise W σ) x j) =
        fun x => (inner ℝ (shiftNoise W σ x (min (j.1 : ℝ) (s x)) j.2.1).fst j.2.2.fst +
          c x (j.1 - s x, j.2.1, j.2.2.fst)) + z x (j.1, j.2.1, j.2.2.snd) := by
      funext x
      change inner ℝ (shiftNoise W σ x j.1 j.2.1) j.2.2 = _
      rw [WithLp.prod_inner_apply]
      exact congrArg (· + z x (j.1, j.2.1, j.2.2.snd)) (hVal x j.1 j.2.1 j.2.2.fst)
    rwa [← he] at hm
  have hShiftObs (j : ℝ≥0 × testFunctions × Noise) (x : Ω) :
      testedWienerPath (shiftNoise W π) x j =
        timeEval j.2.1 j.2.2 (s x + j.1, testedWienerPath (shiftNoise W σ) x) -
          timeEval j.2.1 j.2.2 (s x, testedWienerPath (shiftNoise W σ) x) := by
    have hco : Continuous (fun r : ℝ≥0 =>
        testedWienerPath (shiftNoise W σ) x (r, j.2.1, j.2.2)) :=
      (hW.continuous_shiftNoise σ x j.2.1).inner continuous_const
    rw [timeEval_eq_of_continuous _ _ _ _ hco, timeEval_eq_of_continuous _ _ _ _ hco]
    change inner ℝ (shiftNoise W π x (j.1 : ℝ) j.2.1) j.2.2 = _
    rw [hShift x j.1]
    simp only [testedWienerPath, LinearMap.sub_apply, inner_sub_left, NNReal.coe_add]
  refine ⟨hHJ, hJΩ, hBase, ?_⟩
  let : MeasurableSpace Ω := J.1
  apply Measurable.of_eval
  intro j
  change Measurable (fun x => testedWienerPath (shiftNoise W π) x j)
  rw [funext (hShiftObs j)]
  exact ((measurable_timeEval_comp (hsJ.add_const j.1) j.2.1 j.2.2).comp
    (measurable_id.prodMk hBase)).sub
      ((measurable_timeEval_comp hsJ j.2.1 j.2.2).comp (measurable_id.prodMk hBase))

end Observation

private theorem measurable_of_ae_eq_complete {Ω Y : Type*} {mΩ h : MeasurableSpace Ω}
    {mY : MeasurableSpace Y} {P : @Measure Ω mΩ}
    (hNull : ∀ A : Set Ω, P A = 0 → MeasurableSet[h] A) {f g : Ω → Y}
    (hg : Measurable[h, mY] g) (heq : g =ᵐ[P] f) : Measurable[h, mY] f := by
  let N := {x | g x ≠ f x}
  have hN : P N = 0 := ae_iff.mp heq
  intro s hs
  have he : f ⁻¹' s = (g ⁻¹' s ∩ Nᶜ) ∪ (f ⁻¹' s ∩ N) := by
    ext x
    by_cases hx : g x = f x <;> simp [N, hx]
  rw [he]
  exact ((hg hs).inter (hNull N hN).compl).union
    (hNull _ (measure_mono_null inter_subset_right hN))

private theorem ae_trim_of_complete {Ω : Type*} {mΩ h : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} (hle : h ≤ mΩ)
    (hNull : ∀ A : Set Ω, P A = 0 → MeasurableSet[h] A)
    {p : Ω → Prop} (hp : ∀ᵐ x ∂P, p x) : ∀ᵐ x ∂P.trim hle, p x := by
  apply ae_iff.mpr
  rw [trim_measurableSet_eq hle (hNull _ (ae_iff.mp hp))]
  exact ae_iff.mp hp

private theorem measurable_first_terms {X : Type*} [mX : MeasurableSpace X]
    {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ γ K : ℝ} (hγ : 4 < γ)
    (hκ : kappaOf ϰ < 1 / 2) (μ : Measure X)
    (t : X → ℝ) (ht : Measurable t) (z : X → RestartState S ϰ a ε δ γ₀)
    (d : X → Prepared S) (U : X → TestDual Conn) (Z : X → TestDual V)
    (hB : Measurable[_, borel Conn]
      (fun p : X × ℝ × Torus2 => (d p.1).Bplus p.2.1 p.2.2))
    (hH : Measurable[_, borel V] (fun p : X × Torus2 => (z p.1).val.1.Hplus p.2))
    (hU : ∀ φ, Measurable[mX, borel Conn] (fun x => U x φ))
    (hZ : ∀ φ, Measurable[mX, borel V] (fun x => Z x φ))
    (hGood : ∀ᵐ x ∂μ, 0 < t x ∧ IsYMFlowOn S (Icc 0 (t x)) (d x).Bplus ∧
      U x ∈ negHolderSpace (-kappaOf ϰ) ∧ Z x ∈ negHolderSpace (-kappaOf ϰ) ∧
      ∃ h, IsLargeHiggs S (rOf ϰ) (t x) (d x).B (d x).C
        (fun y => S.ρ ((d x).g 0 y) ((z x).val.1.Hplus y)) h) :
    ∃ F : X → ℝ, Measurable F ∧ ∀ᵐ x ∂μ,
      let Row := IsStepEnergyTransfer S ϰ (t x) (d x) (z x).val.1 (U x) (Z x)
      (∃ h Hplus v vlin, Row h Hplus v vlin) ∧
      ∀ h Hplus v vlin, Row h Hplus v vlin →
        F x = iterationTerms S γ K (t x) (d x).Bplus (z x).val.1.Hplus vlin := by
  obtain ⟨A, Hp, Hm, hA, hHp, hHm, hRows⟩ :=
    measurable_ordinaryIterationTerminalFields_internal S μ hκ t ht z d U Z hB hH hU hZ hGood
  obtain ⟨s, hsP, hs, hOn⟩ := (hGood.and hRows).exists_measurable_mem
  let B' (x : s) := (d x).Bplus (t x)
  have hBs (x : s) : ContDiff ℝ 1 (B' x ∘ torusProj) := by
    obtain ⟨htx, hBx, _⟩ := (hOn x x.property).1
    exact (contDiff_torusLift_slice hBx.1 ⟨htx.le, le_rfl⟩).of_le (by simp)
  have hAs (x : s) : ContDiff ℝ 1 (A x ∘ torusProj) := by
    obtain ⟨h, Hplus, v, vlin, hv⟩ := (hOn x x.property).2.1
    rw [((hOn x x.property).2.2 h Hplus v vlin hv).1]
    exact (contDiff_torusLift_slice hv.2.2.2.1.1.1
      ⟨(hOn x x.property).1.1, le_rfl⟩).of_le (by simp)
  let f (x : s) := iterationTerms S γ K 0 (fun _ => B' x) (z x).val.1.Hplus
    ⟨fun _ => A x, fun _ => Hp x, fun _ => Hm x⟩
  have hIncl : Measurable (fun p : s × Torus2 => ((p.1 : X), p.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hEnd : Measurable[_, borel Conn] (fun p : X × Torus2 => (d p.1).Bplus (t p.1) p.2) :=
    hB.comp (measurable_fst.prodMk ((ht.comp measurable_fst).prodMk measurable_snd))
  have hf : Measurable f :=
    measurable_iterationTerminalTerms_internal S hγ K (hEnd.comp hIncl) (hA.comp hIncl)
      (hH.comp hIncl) (hHp.comp hIncl) (hHm.comp hIncl) hBs hAs
  obtain ⟨F, hF, hFe⟩ := (MeasurableEmbedding.subtype_coe hs).exists_measurable_extend hf
    (fun _ => ⟨0⟩)
  refine ⟨F, hF, ?_⟩
  filter_upwards [hsP] with x hx
  refine ⟨(hOn x hx).2.1, fun h Hplus v vlin hv => ?_⟩
  obtain ⟨ha, hp, hm⟩ := (hOn x hx).2.2 h Hplus v vlin hv
  rw [show F x = f ⟨x, hx⟩ from congrFun hFe ⟨x, hx⟩]
  simp only [f, iterationTerms, ha, hp, hm]
  rfl

section ResponseLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem terminal_test_tendsto {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    {F : ℕ → TestDual E} {U : TestDual E}
    (hF : Tendsto (fun m => negHolderNorm (-κ) (F m - U)) atTop (𝓝 0))
    (φ : testFunctions) : Tendsto (fun m => F m φ) atTop (𝓝 (U φ)) := by
  have hReal : Tendsto (fun m => (negHolderNorm (-κ) (F m - U)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hF
  have he : Tendsto (fun m => (F m - U) φ) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun m => negNormOrderConst *
      (negHolderNorm (-κ) (F m - U)).toReal * cNorm 6 φ)
    · filter_upwards [hF.eventually (Iio_mem_nhds ENNReal.zero_lt_top)] with m hm
      exact norm_apply_le_negHolderNorm_mul_cNorm hκ hκ₂ hm.ne φ
    · simpa only [mul_zero, zero_mul] using
        (hReal.const_mul negNormOrderConst).mul_const (cNorm 6 φ)
  simpa only [LinearMap.sub_apply, sub_add_cancel, zero_add] using
    he.add (tendsto_const_nhds (x := U φ))

private theorem measurable_of_ae_terminal_test_limit
    {Ω : Type*} {mΩ J : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[J] N)
    {F : ℕ → Ω → E} {U : Ω → E}
    (hF : ∀ m, Measurable[J, borel E] (F m))
    (hId : ∀ᵐ x ∂P, Tendsto (fun m => F m x) atTop (𝓝 (U x))) :
    Measurable[J, borel E] U := by
  let : MeasurableSpace Ω := J
  borelize E
  let g (x : Ω) := limUnder atTop (fun m => F m x)
  have hg : Measurable g :=
    (StronglyMeasurable.limUnder (l := atTop) fun m => (hF m).stronglyMeasurable).measurable
  exact measurable_of_ae_eq_complete hNull hg (hId.mono fun _ hx => hx.limUnder_eq)

end ResponseLimit

section WindowTests

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise} {S : YMHSetting n 𝔤 V}
  {ϰ : ℝ} {χ ρ : ℝ → ℝ}

private theorem measurable_window_endpoint_tests
    {X : Type*} [mX : MeasurableSpace X] {J : Set.Iic mΩ}
    {W : Ω → ℝ → TestDual Noise}
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1) (hχ : χ ∈ dyadicCutoffClass)
    (hρ : ρ ∈ mollifierClass) (hW : IsCylindricalWiener 𝓕 P W)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (hfin : ∀ᵐ x ∂P, σ x ≠ ⊤)
    (θ : Ω → X) (hθ : Measurable[hσ.measurableSpace] θ) (hθJ : Measurable[J.1] θ)
    (hobs : Measurable[J.1] (testedWienerPath (shiftNoise W σ)))
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[J.1] N)
    (T : X → ℝ≥0) (B : X → ℝ → Torus2 → Conn) (A₀ : X → TestDual Conn)
    (q : X → Kernel Conn) (p : X → Kernel V) (hT : Measurable T)
    (hq : Measurable[_, borel _] (fun y : X × ℝ × Torus2 × ℝ × Torus2 =>
      q y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2))
    (hp : Measurable[_, borel _] (fun y : X × ℝ × Torus2 × ℝ × Torus2 =>
      p y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2))
    (hD : ∀ b, 0 < T b ∧ (T b : ℝ) ≤ 1 / 128 ∧
      IsInitialClassFlow S (kappaOf ϰ) (T b) (A₀ b) (B b) ∧
      IsCovHeatKernelCurv S S.bracket (T b) (B b) (q b) ∧
      IsCovHeatKernel (higgsAct S) (T b) (B b) (p b))
    (U : Ω → ℝ → TestDual Conn) (Z : Ω → ℝ → TestDual V)
    (hLimit : ∀ᵐ x ∂P, IsLinearLimit ϰ (T (θ x)) χ ρ (q (θ x)) (p (θ x))
      (shiftNoise W σ x) (U x) (Z x)) :
    ∀ φ, Measurable[J.1, borel Conn] (fun x => U x (T (θ x)) φ) ∧
      Measurable[J.1, borel V] (fun x => Z x (T (θ x)) φ) := by
  obtain ⟨A, H, C, hC, hTest, _, hFull, hRep⟩ :=
    measurable_closed_restartResponse_internal_thm S T B A₀ q p ϰ χ ρ hκ hκ' hχ hρ hT hq hp hD
  have hHit : ∀ᵐ x ∂P, (θ x, testedWienerPath (shiftNoise W σ) x) ∈ C := by
    apply hW.ae_ordinaryRestart_mem_of_ae_ae hσ hfin hθ hC
    exact ae_of_all _ fun b =>
      (ae_map_iff hW.measurable_testedWienerPath.aemeasurable
        (hC.preimage measurable_prodMk_left)).2 (hFull hW b)
  let i (x : Ω) := (θ x, testedWienerPath (shiftNoise W σ) x)
  have hi := (hT.comp hθJ).prodMk (hθJ.prodMk hobs)
  intro φ
  have hLim : ∀ᵐ x ∂P,
      Tendsto (fun m => A m (T (θ x)) (i x) φ) atTop (𝓝 (U x (T (θ x)) φ)) ∧
      Tendsto (fun m => H m (T (θ x)) (i x) φ) atTop (𝓝 (Z x (T (θ x)) φ)) := by
    filter_upwards [hHit, hLimit] with x hx hL
    obtain ⟨_, _, _, _, F, G, hFG, hU, hZ⟩ := hL
    let t := T (θ x)
    have ht : (t : ℝ) ∈ Ioc 0 (t : ℝ) := ⟨NNReal.coe_pos.mpr (hD (θ x)).1, le_rfl⟩
    have hId (m : ℕ) :
        A m t (i x) = F m t ∧ H m t (i x) = G m t := by
      obtain ⟨hA, hH⟩ := hRep (shiftNoise W σ) x (θ x) hx
        (hW.isDistribution_shiftNoise σ x) (hW.continuous_shiftNoise σ x) m t (hD (θ x)).1 le_rfl
      exact ⟨hA.testDual_eq ((hFG m).2.2.2.2 _ ht).1,
        hH.testDual_eq ((hFG m).2.2.2.2 _ ht).2⟩
    have hκ₂ : kappaOf ϰ ≤ 2 := by linarith
    have hF : Tendsto (fun m => negHolderNorm (-kappaOf ϰ) (F m t - U x t)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU
        (fun _ => bot_le) (fun _ => le_iSup₂_of_le (t : ℝ) (Ioc_subset_Icc_self ht) le_rfl)
    have hG : Tendsto (fun m => negHolderNorm (-kappaOf ϰ) (G m t - Z x t)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hZ
        (fun _ => bot_le) (fun _ => le_iSup₂_of_le (t : ℝ) (Ioc_subset_Icc_self ht) le_rfl)
    exact ⟨(terminal_test_tendsto hκ hκ₂ hF φ).congr (fun m => congrArg (· φ) (hId m).1.symm),
      (terminal_test_tendsto hκ hκ₂ hG φ).congr (fun m => congrArg (· φ) (hId m).2.symm)⟩
  exact ⟨measurable_of_ae_terminal_test_limit hNull (fun m => (hTest m φ).1.comp hi)
    (hLim.mono fun _ hx => hx.1),
    measurable_of_ae_terminal_test_limit hNull (fun m => (hTest m φ).2.comp hi)
      (hLim.mono fun _ hx => hx.2)⟩

end WindowTests

section Terms

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
  {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {χ ρ : ℝ → ℝ}
  {b₀ : RestartState S ϰ a ε δ γ₀} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}

private theorem plannedHalf_le (b : RestartState S ϰ a ε δ γ₀) :
    (plannedHalf D k b : ℝ) ≤ (stateCap S ϰ a ε δ γ₀ b : ℝ) / 2 := by
  classical
  unfold plannedHalf halfDelay
  dsimp only
  split
  · rw [NNReal.coe_div, NNReal.coe_ofNat]
  · exact div_nonneg (NNReal.coe_nonneg _) (by norm_num)

private theorem measurable_transfer_test (φ : testFunctions) :
    Measurable[borel C(Torus2, Conn), borel Conn]
      (fun v : C(Torus2, Conn) => torusContinuousTestDual v φ) := by
  let : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  borelize Conn C(Torus2, Conn)
  have hm : Measurable (fun p : C(Torus2, Conn) × Torus2 => p.1 p.2) :=
    (measurable_uncurry_of_continuous_of_measurable
      (u := fun y (v : C(Torus2, Conn)) => v y) (fun v => v.continuous)
      (fun y => (continuous_eval_const y).measurable)).comp measurable_swap
  have he (v : C(Torus2, Conn)) : restartResponseTestDual v = torusContinuousTestDual v :=
    (isRepresentedBy_restartResponseTestDual
      (integrable_of_continuous_torus v.continuous)).testDual_eq
        (isRepresentedBy_torusContinuousTestDual v)
  simpa only [he] using measurable_restartResponseTestDual hm φ

private theorem measurable_actual_endpoint_tests {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W) (hR : RunData D k χ ρ P 𝓕 W b₀ R)
    (hP : PartialData D k P 𝓕 W R) (hPath : D.base.IsPathMeasurable) (m : ℕ) :
    (∀ φ, ∃ U : Ω → Conn,
      Measurable[R.G (m+1), borel Conn] U ∧
      U =ᵐ[P] fun x => endpointLinear D k (R.runInput W m x) φ) ∧
    (∀ φ, Measurable[R.G (m+1), borel V]
      (fun x => (D.base.path (R.runInput W m x)).Z (R.τ D W (m+1) x) φ)) := by
  classical
  borelize Conn V
  let G : Set.Iic mΩ := ⟨R.G (m+1), R.G.le _⟩
  let τ := R.τNN D W (m+1)
  let T := R.TNN (m+1)
  let b := R.state m
  let j := R.runInput W m
  let d := plannedHalf D k ∘ R.state m
  let v := D.transfer ∘ R.runInput W m
  let U (x : Ω) := (D.base.path (j x)).U (τ x)
  let Z (x : Ω) := (D.base.path (j x)).Z (τ x)
  have hstate := (hR.2.2.2.1 m).1
  have hτ : Measurable[G.1] τ := (hR.2.2.2.1 m).2.2.2.1
  have hT := (hR.2.2.2.1 m).2.1
  have hd := (hR.2.2.2.1 m).2.2.1
  have hG : R.G m ≤ G.1 := R.G.mono (Nat.le_succ m)
  have hclip := measurable_stopped_test_prefix hW (R.stop m) (R.stop (m+1))
    (R.mono (Nat.le_succ m)) τ (hR.2.2.1 m)
    (fun x => show R.t m x ≠ ⊤ by rw [clock_sum hR m x]; exact WithTop.coe_ne_top)
  let π := R.plannedMidpoint D k m
  have hπ : IsStoppingTime 𝓕 π := stoppingTime_add_stoppedDelay (R.stop m) hd
  have hHv := ((hP m).2.2.1).mono
    (hW.connectionPartialHistory_le_delayed (R.stop m) hd) le_rfl
  have hsteps := hR.2.2.2.2 m
  let i (x : Ω) := (b x, fun l : ℝ≥0 × testFunctions × Noise =>
    (j x).2 (min l.1 (τ x), l.2))
  have hi : Measurable[G.1] i := (hstate.mono hG le_rfl).prodMk hclip
  have hEq (x : Ω) :
      (D.base.path (i x)).U (τ x) = U x ∧ (D.base.path (i x)).Z (τ x) = Z x := by
    have hp := hPath.2.2 (b x) (i x).2 (j x).2 (τ x)
      (fun l hl => by simp only [i, min_eq_left hl])
    exact ⟨hp.2.2.1, hp.2.2.2.1⟩
  have hU (φ : testFunctions) : Measurable[G.1] (fun x => U x φ) := by
    have hh := (hPath.1 φ StepPath.U (Or.inr (Or.inl rfl))).comp (hτ.prodMk hi)
    change Measurable[G.1, borel Conn] (fun x => (D.base.path (i x)).U (τ x) φ) at hh
    simpa only [fun x => (hEq x).1] using hh
  refine ⟨?_, fun φ => ?_⟩
  swap
  · have hh := (hPath.2.1 φ StepPath.Z (Or.inr (Or.inl rfl))).comp (hτ.prodMk hi)
    change Measurable[G.1, borel V] (fun x => (D.base.path (i x)).Z (τ x) φ) at hh
    change Measurable[G.1, borel V] (fun x => Z x φ)
    simpa only [fun x => (hEq x).2] using hh
  let A : Set Ω := {x | d x ≠ 0 ∧ τ x = T x}
  have hA : MeasurableSet[G.1] A :=
    ((measurableSet_eq_fun (hd.mono hG le_rfl) measurable_const).compl).inter
      (measurableSet_eq_fun hτ (hT.mono hG le_rfl))
  have hLe (x : Ω) (hx : x ∈ A) : π x ≤ R.t (m+1) x := by
    rw [hR.2.2.1 m x]
    have hdx : d x ≤ τ x := by
      rw [hx.2]
      have hd : (d x : ℝ) ≤ (T x : ℝ) / 2 := plannedHalf_le (b x)
      exact NNReal.coe_le_coe.mp (hd.trans (by linarith only [(T x).coe_nonneg]))
    exact add_le_add_right (WithTop.coe_le_coe.mpr hdx) _
  intro φ
  have hf := (measurable_transfer_test φ).comp hHv
  let g (x : Ω) := if x ∈ A then torusContinuousTestDual (v x) φ else 0
  have hg : Measurable[G.1] g := measurable_stopped_ite hπ (R.stop (m+1)) hA hLe hf 0
  refine ⟨_, (hU φ).sub hg, ?_⟩
  filter_upwards [hsteps] with x hx
  obtain ⟨_, _, _, _, _, _, hEqU, _, _, _, _, hTransfer⟩ := hx
  change U x φ - g x = endpointLinear D k (j x) φ
  by_cases ha : x ∈ A
  · have hh : 0 < (d x : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha.1)
    have ht : (τ x : ℝ) ∈ Icc (0 : ℝ) (τ x : ℝ) := ⟨(τ x).coe_nonneg, le_rfl⟩
    have heq : D.fullA (j x) (T x) =
        torusContinuousTestDual (v x) + windowConn D k (j x) ((T x : ℝ) - d x) :=
      hTransfer hh ha.2
    have hrel : U x = _ := (hEqU ht).trans (ha.2.symm ▸ heq)
    rw [show endpointLinear D k (j x) =
      windowConn D k (j x) ((T x : ℝ) - d x) from ite_eq_left ha,
      show g x = torusContinuousTestDual (v x) φ from ite_eq_left ha]
    rw [hrel, LinearMap.add_apply, add_sub_cancel_left]
    rw [ha.2]
  · rw [show endpointLinear D k (j x) = U x from ite_eq_right ha, show g x = 0 from ite_eq_right ha,
      sub_zero]

private theorem restrict_large_higgs
    {t T : ℝ} {B C : ℝ → Torus2 → Conn} {H : Torus2 → V} {h : ℝ → Torus2 → V}
    (hLarge : IsLargeHiggs S (rOf ϰ) T B C H h) (ht : t ≤ T) :
    IsLargeHiggs S (rOf ϰ) t B C H h := by
  have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht
  exact ⟨⟨hLarge.1.1.mono (prod_mono_left hsub),
    fun r hr => hLarge.1.2 r (interior_mono hsub hr)⟩,
    hLarge.2.1, hLarge.2.2.mono_left (nhdsWithin_mono _ hsub)⟩

private theorem endpoint_mem_negHolder {W : Ω → ℝ → TestDual Noise}
    (hR : RunData D k χ ρ P 𝓕 W b₀ R) (m : ℕ) :
    ∀ᵐ x ∂P, endpointLinear D k (R.runInput W m x) ∈ negHolderSpace (-kappaOf ϰ) ∧
      (D.base.path (R.runInput W m x)).Z (R.τ D W (m+1) x) ∈ negHolderSpace (-kappaOf ϰ) := by
  filter_upwards [hR.2.2.2.2 m] with x hx
  obtain ⟨hpos, hle, _, _, _, hWin, hA, hZ, _⟩ := hx
  let i := R.runInput W m x
  let τ := R.τNN D W (m+1) x
  let T := R.TNN (m+1) x
  let s := plannedHalf D k i.1
  have ht : (τ : ℝ) ∈ Icc 0 (T : ℝ) := ⟨τ.coe_nonneg, NNReal.coe_le_coe.mpr hle⟩
  have hτ : (τ : ℝ) ∈ Icc 0 (τ : ℝ) := ⟨τ.coe_nonneg, le_rfl⟩
  refine ⟨?_, (hZ hτ).symm ▸ hWin.1.2.2.1.1 _ ht⟩
  by_cases h : s ≠ 0 ∧ τ = T
  · rw [show endpointLinear D k i = windowConn D k i ((T : ℝ) - s) from ite_eq_left h]
    have hs : 0 < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h.1)
    obtain ⟨Z, hL⟩ := (hWin.2.2 hs).1
    have hT : 0 < (T : ℝ) := NNReal.coe_pos.mpr (hpos.trans_le hle)
    have hl : (s : ℝ) ≤ (T : ℝ) / 2 := plannedHalf_le i.1
    exact hL.1.1 _ ⟨by linarith only [hl, hT], le_rfl⟩
  · rw [show endpointLinear D k i = (D.base.path i).U τ from ite_eq_right h]
    exact (hA hτ).symm ▸ hWin.1.1.1 _ ht

private theorem select_actual_first {W : Ω → ℝ → TestDual Noise}
    (hParams : Proofs.IterationParameterBounds γ₀ k.γ₁ a ϰ)
    (hPrep : MeasurablePreparation S D.base.plan D.base.continuation)
    {C₀ Krough : ℝ}
    (hData : ∀ b, let T := stateCap S ϰ a ε δ γ₀ b
      let d := D.base.plan b
      IsCapPreparation S C₀ ϰ T b.val.1 d (D.base.continuation b) ∧
      PreparedSlabBounds S C₀ ϰ a γ₀ T b.val.1 d ∧ HasIterationWitness S C₀ ϰ a Krough T b.val.1 d ∧
      IsLargeHiggs S (rOf ϰ) T d.B d.C (fun y => S.ρ (d.g 0 y) (b.val.1.Hplus y)) (D.large b) ∧
      IsInitialClassFlow S (kappaOf ϰ) T d.A₀ d.B)
    (hW : IsCylindricalWiener 𝓕 P W) (hR : RunData D k χ ρ P 𝓕 W b₀ R)
    (hP : PartialData D k P 𝓕 W R) (hPath : D.base.IsPathMeasurable)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) (m : ℕ) :
    ∃ F : Ω → ℝ, Measurable[R.G (m+2), borel ℝ] F ∧ ∀ᵐ x ∂P,
      let i := R.runInput W m x
      let b := R.state (m+1) x
      let d := D.base.plan b
      let t := R.τ D W (m+2) x
      let Row := IsStepEnergyTransfer S ϰ t d b.val.1 (endpointLinear D k i)
        ((D.base.path i).Z (R.τ D W (m+1) x))
      (∃ h Hplus v vlin, Row h Hplus v vlin) ∧ ∀ h Hplus v vlin, Row h Hplus v vlin →
        F x = iterationTerms S k.γ₁ k.Kmid t d.Bplus b.val.1.Hplus vlin := by
  let G : Set.Iic mΩ := ⟨R.G (m+2), R.G.le _⟩
  let b := R.state (m+1)
  let d := D.base.plan ∘ b
  let t := R.τ D W (m+2)
  let U (x : Ω) := endpointLinear D k (R.runInput W m x)
  let Z (x : Ω) := (D.base.path (R.runInput W m x)).Z (R.τ D W (m+1) x)
  have hNullG (N : Set Ω) (hN : P N = 0) : MeasurableSet[G.1] N :=
    (R.stop (m+2)).le_measurableSpace_of_const_le (fun _ => zero_le) N (hNull N hN)
  have hG := R.G.mono (show m + 1 ≤ m + 2 from Nat.le_succ _)
  have hb : Measurable[G.1] b := ((hR.2.2.2.1 (m+1)).1).mono hG le_rfl
  have ht : Measurable[G.1, borel ℝ] t := (hR.2.2.2.1 (m+1)).2.2.2.1.coe_nnreal_real
  obtain ⟨hU, hZ⟩ := measurable_actual_endpoint_tests hW hR hP hPath m
  have hGood : ∀ᵐ x ∂P, 0 < t x ∧ IsYMFlowOn S (Icc 0 (t x)) (d x).Bplus ∧
      U x ∈ negHolderSpace (-kappaOf ϰ) ∧ Z x ∈ negHolderSpace (-kappaOf ϰ) ∧
      ∃ h, IsLargeHiggs S (rOf ϰ) (t x) (d x).B (d x).C
        (fun y => S.ρ ((d x).g 0 y) ((b x).val.1.Hplus y)) h := by
    filter_upwards [hR.2.2.2.2 (m+1), endpoint_mem_negHolder hR m] with x hx hMem
    obtain ⟨hPos, hCap, _⟩ := hx
    obtain ⟨_, _, _, _, hFlow, _⟩ := (hData (b x)).1.1
    exact ⟨NNReal.coe_pos.mpr hPos, hFlow.1.mono Icc_subset_Ici_self, hMem.1, hMem.2,
      D.large (b x), restrict_large_higgs (hData (b x)).2.2.2.1 (NNReal.coe_le_coe.mpr hCap)⟩
  let μ := P.trim G.property
  have htGood := ae_trim_of_complete G.property hNullG hGood
  let : MeasurableSpace Ω := G.1
  have hBm := (hPrep.2.1 Prepared.Bplus (Or.inl rfl)).comp
    ((hb.comp measurable_fst).prodMk measurable_snd)
  have hHm := (measurable_iterationPreparation_internal hPrep hb ht).2.1
  obtain ⟨F, hF, hId⟩ := measurable_first_terms (K := k.Kmid) hParams.gammaOne_gt
    hParams.kappa_lt_half μ t ht b d U Z hBm hHm
    (fun φ => by
      obtain ⟨_, hUm, hEq⟩ := hU φ
      exact measurable_of_ae_eq_complete hNullG (hUm.mono hG le_rfl) hEq)
    (fun φ => (hZ φ).mono hG le_rfl) htGood
  exact ⟨F, hF, ae_of_ae_trim G.property hId⟩

private theorem measurable_second_terms {W : Ω → ℝ → TestDual Noise}
    (hParams : Proofs.IterationParameterBounds γ₀ k.γ₁ a ϰ)
    (hPrep : MeasurablePreparation S D.base.plan D.base.continuation)
    {C₀ : ℝ}
    (hData : ∀ b, IsCapPreparation S C₀ ϰ (stateCap S ϰ a ε δ γ₀ b) b.val.1
      (D.base.plan b) (D.base.continuation b))
    (hR : RunData D k χ ρ P 𝓕 W b₀ R) (hP : PartialData D k P 𝓕 W R)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) (m : ℕ) :
    Measurable[R.H D k W (m+1), borel ℝ] (R.second D k W (m+1)) := by
  classical
  borelize Conn V
  let j := m+1
  let H : Set.Iic mΩ := ⟨R.H D k W j, (hP m).2.1⟩
  let active := R.active D k j
  let second := R.second D k W j
  let T := R.T j
  let b := R.state m
  let d := D.base.plan ∘ b
  let A (x : Ω) := (d x).B (T x) + (d x).C (T x)
  let v := D.transfer ∘ R.runInput W m
  let secondValue (x : Ω) :=
    2 * (∫ y, inner ℝ (curvature S (A x) y 0 1) (S.bracket (v x y 0) (v x y 1))) +
    2 * (∫ y, inner ℝ (curvature S (A x) y 0 1) (covariantCurl S (A x) (v x) y)) +
    (∫ y, ‖covariantCurl S (A x) (v x) y‖ ^ 2)
  have hSecond (x : Ω) : second x = if x ∈ active then secondValue x else 0 := rfl
  have hNullH (N : Set Ω) (hN : P N = 0) : MeasurableSet[H.1] N :=
    (hP m).1 _ ((R.stop m).le_measurableSpace_of_const_le (fun _ => zero_le) N (hNull N hN))
  have hActive : MeasurableSet[H.1] active :=
    (hP m).1 _ (measurableSet_eq_fun (hR.2.2.2.1 m).2.2.1
      (@measurable_const ℝ≥0 Ω _ (R.G m) 0)).compl
  have hSmooth : ∀ᵐ x ∂P, ContDiff ℝ 1 (A x ∘ torusProj) ∧
      ContDiff ℝ 1 (v x ∘ torusProj) := by
    filter_upwards [hR.2.2.2.2 m] with x hx
    obtain ⟨hPos, hCap, _, _, _, hWin, _⟩ := hx
    obtain ⟨_, _, _, _, _, _, _, _, hFlow, _, _, _, hSol, _⟩ := (hData (b x)).1
    have hT : 0 < T x := NNReal.coe_pos.mpr (hPos.trans_le hCap)
    have hAt : T x ∈ Ioc 0 (T x) := ⟨hT, le_rfl⟩
    refine ⟨((contDiff_torusLift_slice hFlow.1.2.1.1 hAt).add
      (contDiff_torusLift_slice hSol.2.1.1 hAt)).of_le (by simp), ?_⟩
    let s := plannedHalf D k (b x)
    by_cases hs : s = 0
    · have hv : v x = 0 := hWin.2.1 (by exact_mod_cast hs)
      rw [hv]
      exact contDiff_const
    · have hs' : 0 < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
      have hle : (s : ℝ) ≤ T x / 2 := plannedHalf_le (b x)
      obtain ⟨_, f, hf, hv⟩ := hWin.2.2 hs'
      change f (T x - s) = ⇑(v x) at hv
      rw [← hv]
      have hAt' : T x - s ∈ Ioc 0 (T x - s) :=
        ⟨by linarith only [hle, hT], le_rfl⟩
      exact (contDiff_torusLift_slice hf.1.1 hAt').of_le (by simp)
  have hb : Measurable[H.1] b := (hR.2.2.2.1 m).1.mono (hP m).1 le_rfl
  have hT : Measurable[H.1, borel ℝ] T :=
    (hR.2.2.2.1 m).2.1.coe_nnreal_real.mono (hP m).1 le_rfl
  have hv := (hP m).2.2.1
  let : MeasurableSpace Ω := H.1
  obtain ⟨s, hsP, hs, hsmooth⟩ :=
    (ae_trim_of_complete H.property hNullH hSmooth).exists_measurable_mem
  have hm : Measurable (fun p : Ω × Torus2 => (b p.1, T p.1, p.2)) :=
    (hb.comp measurable_fst).prodMk ((hT.comp measurable_fst).prodMk measurable_snd)
  have hAm : Measurable (Function.uncurry A) :=
    ((hPrep.2.1 Prepared.B (Or.inr (Or.inl rfl))).comp hm).add
      ((hPrep.2.1 Prepared.C (Or.inr (Or.inr rfl))).comp hm)
  have hvm : Measurable (Function.uncurry (fun x => (v x : Torus2 → Conn))) := by
    refine (measurable_uncurry_of_continuous_of_measurable
      (u := fun y x => v x y) (fun x => (v x).continuous) ?_).comp measurable_swap
    intro y
    borelize C(Torus2, Conn)
    exact (continuous_eval_const y).measurable.comp hv
  let F (x : s) := iterationTerms S k.γ₁ 0 0 (fun _ => A x) 0
    ⟨fun _ => v x, 0, 0⟩
  have hIncl : Measurable (fun p : s × Torus2 => ((p.1 : Ω), p.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hF : Measurable F := measurable_iterationTerminalTerms_internal S hParams.gammaOne_gt 0
    (hAm.comp hIncl) (hvm.comp hIncl) measurable_const measurable_const measurable_const
    (fun x => (hsmooth x x.property).1) (fun x => (hsmooth x x.property).2)
  obtain ⟨G, hG, hGeq⟩ := (MeasurableEmbedding.subtype_coe hs).exists_measurable_extend hF
    (fun _ => ⟨0⟩)
  refine measurable_of_ae_eq_complete hNullH (hG.indicator hActive) ?_
  change (active.indicator G) =ᵐ[P] second
  filter_upwards [ae_of_ae_trim H.property hsP] with x hx
  by_cases ha : x ∈ active
  · rw [Set.indicator_of_mem ha, show G x = F ⟨x, hx⟩ from congrFun hGeq ⟨x, hx⟩]
    rw [hSecond x, ite_eq_left ha]
    simp only [F, secondValue, iterationTerms, zero_mul, add_zero]
    ring
  · rw [Set.indicator_of_notMem ha, hSecond x, ite_eq_right ha]

private theorem forecast_zero_propagation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {κ t : ℝ} (hκ : 0 < κ) {L : ℝ → (Torus2 → E) → Torus2 → E}
    (hL : ∀ r x, L r 0 x = 0) : IsPropagationFrom L κ t 0 0 := by
  have hz : (0 : TestDual E) ∈ negHolderSpace (-κ) := by
    simpa only [map_zero] using
      torusContinuousTestDual_mem_negHolderSpace (neg_lt_zero.mpr hκ) (0 : C(Torus2, E))
  have hn : negHolderNorm (-κ) (0 : TestDual E) = 0 :=
    (negHolderNorm_eq_zero_iff (neg_lt_zero.mpr hκ)).2 rfl
  refine ⟨⟨contDiffOn_const, fun r _ x => ?_⟩, ?_, ⟨0, by simp⟩⟩
  · change HasDerivAt (fun _ => (0 : E)) (L r 0 x) r
    rw [hL r x]
    exact hasDerivAt_const r (0 : E)
  · refine ⟨0, ⟨fun _ _ => hz, fun _ _ => ?_⟩, rfl, fun _ _ => ?_⟩
    · simpa only [Pi.zero_apply, sub_zero, hn] using
        (tendsto_const_nhds (x := (0 : ℝ≥0∞)))
    · simpa only [map_zero, Pi.zero_apply, ContinuousMap.coe_zero] using
        (isRepresentedBy_torusContinuousTestDual (0 : C(Torus2, E)))

private theorem forecast_admissible_split {A : Torus2 → Conn} {H : Torus2 → V}
    {B : ℝ → Torus2 → Conn}
    (hκ : 0 < kappaOf ϰ) (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hH : ContDiff ℝ (⊤ : ℕ∞) (H ∘ torusProj)) (hB : IsSmoothYMFlowFrom S A B) :
    IsLAdmissible S ϰ a ε δ γ₀ (forecastIndex S ϰ k.γ₁ A H) ⟨A, H, 0, 0⟩ := by
  let T := (min (timeScale1 S ε δ (rOf ϰ) γ₀ A 0) (timeScale2 S ε A)).toReal
  have hz : (WithLp.toLp 2 (fun _ : Fin 2 => (0 : 𝔤)) : Conn) = 0 := rfl
  refine ⟨le_max_left _ _, hA, hH, ?_, ?_⟩
  · unfold globalCovHolderNormCurv
    refine iInf_le_of_le B (iInf_le_of_le hB ?_)
    unfold covHolderNormCurv
    have hp : IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) T B 0 0 := by
      apply forecast_zero_propagation hκ
      intro r x
      simp [covLapCurv, covLapOneForm, covLap, covD, torusPartial, curvAct, hz]
    refine iInf_le_of_le 0 (iInf_le_of_le hp ?_)
    simp [covHolderNormOf, covDOneForm, covD, torusPartial, hz]
  · unfold globalCovHolderNorm
    refine iInf_le_of_le B (iInf_le_of_le hB ?_)
    unfold covHolderNorm
    have hp : IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) T B 0 0 := by
      apply forecast_zero_propagation hκ
      intro r x
      simp [covLap, covD, torusPartial]
    refine iInf_le_of_le 0 (iInf_le_of_le hp ?_)
    simp [covHolderNormOf, covD, torusPartial]

private theorem ae_shifted_forecast_limit {W : Ω → ℝ → TestDual Noise}
    (hR : RunData D k χ ρ P 𝓕 W b₀ R) (m : ℕ) :
    ∀ᵐ x ∂P,
      let i := R.runInput W m x
      let s := plannedHalf D k i.1
      let d := D.base.plan i.1
      let T := R.T (m+1) x
      ∃ Z', IsLinearLimit ϰ (T - s) χ ρ (modWindowQ d s) (modWindowP d s)
        (shiftNoise W (R.plannedMidpoint D k m) x) (windowConn D k i) Z' := by
  filter_upwards [hR.2.2.2.2 m] with x hx
  let i := R.runInput W m x
  let d := D.base.plan i.1
  let s (x : Ω) := plannedHalf D k (R.state m x)
  let T := R.T (m+1) x
  let w := shiftNoise W (R.t m) x
  let π := R.plannedMidpoint D k m
  have hWin : ModWindowData S ϰ T (s x) χ ρ d w (D.fullA i) (D.fullH i)
      (windowConn D k i) (D.transfer i) := hx.2.2.2.2.2.1
  have hShift : shiftNoise W π x = modWindowNoise w (s x) := by
    let s' (x : Ω) : WithTop ℝ≥0 := s x
    rw [show π = (fun x => R.t m x + s' x) from rfl, ← shiftNoise_shiftNoise W (R.t m) s']
    exact funext fun r =>
      shiftNoise_apply_of_eq_coe (show s' x = (s x : WithTop ℝ≥0) from rfl) r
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
    have hq : modWindowQ d (0 : ℝ) = d.q := by
      funext r y a z
      simp only [modWindowQ, zero_add]
    have hp : modWindowP d (0 : ℝ) = d.p := by
      funext r y a z
      simp only [modWindowP, zero_add]
    rw [hq, hp]
    exact hWin.1
  · rw [hShift]
    exact (hWin.2.2 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs))).1

/-- Lift each response event at its own stopping time. Its parameters are known at the
start of the slab, even though the forecast carrier uses the later partial history. -/
private theorem measurable_forecast_endpoint_distributions {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕} {W : Ω → ℝ → TestDual Noise}
    {C₀ Krough : ℝ} {E : Set (Input S ϰ a ε δ γ₀)}
    (hParams : Proofs.IterationParameterBounds γ₀ k.γ₁ a ϰ)
    (hε : ε ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)))
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (hOrd : OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E)
    (hW : IsCylindricalWiener 𝓕 P W) (hR : RunData D k χ ρ P 𝓕 W b₀ R)
    (m : ℕ) (J : Set.Iic mΩ) (hGJ : R.G m ≤ J.1)
    (hO : Measurable[J.1] (testedWienerPath (shiftNoise W (R.t m))))
    (hO' : Measurable[J.1] (testedWienerPath (shiftNoise W (R.plannedMidpoint D k m))))
    (hNullJ : ∀ N : Set Ω, P N = 0 → MeasurableSet[J.1] N) :
    let i := R.runInput W m
    let U (x : Ω) := windowConn D k (i x) (R.T (m+1) x - plannedHalf D k (i x).1)
    let Z (x : Ω) := D.fullH (i x) (R.T (m+1) x)
    (∀ φ, Measurable[J.1, borel Conn] (fun x => U x φ) ∧
      Measurable[J.1, borel V] (fun x => Z x φ)) ∧
    (∀ᵐ x ∂P, U x ∈ negHolderSpace (-kappaOf ϰ) ∧ Z x ∈ negHolderSpace (-kappaOf ϰ)) := by
  classical
  obtain ⟨hPrep, _, _, hData, _, _, _, _, _⟩ := hOrd
  obtain ⟨_, hTm, hsm, _, _, _, _⟩ := hR.2.2.2.1 m
  let b := R.state m
  let d := D.base.plan ∘ b
  let i := R.runInput W m
  let T := R.TNN (m+1)
  let s := plannedHalf D k ∘ b
  let c (x : Ω) := T x - s x
  let π := R.plannedMidpoint D k m
  have hπ : IsStoppingTime 𝓕 π := stoppingTime_add_stoppedDelay (R.stop m) hsm
  have hGb : Measurable[R.G m] b := (hR.2.2.2.1 m).1
  have hθG : Measurable[R.G m, R.G m] (id : Ω → Ω) := measurable_id
  have hθJ : Measurable[J.1, R.G m] (id : Ω → Ω) := hθG.mono hGJ le_rfl
  have hσπ : R.t m ≤ π := fun x => le_add_of_nonneg_right (by positivity)
  have hθπ : Measurable[hπ.measurableSpace, R.G m] (id : Ω → Ω) :=
    hθG.mono ((R.stop m).measurableSpace_mono hπ hσπ) le_rfl
  have hFin := clock_ne_top hR m
  have hπFin : ∀ᵐ x ∂P, π x ≠ ⊤ := hFin.mono fun x hx =>
    WithTop.add_ne_top.mpr ⟨hx, WithTop.coe_ne_top⟩
  have hκ := hParams.kappa_pos
  have hκ₁ : kappaOf ϰ < 1 := hParams.kappa_lt_half.trans (by norm_num)
  have hε₀ : ε ≤ 1 / 128 := hε.2.trans (by norm_num)
  have hFullGeometry (x : Ω) :
      0 < T x ∧ (T x : ℝ) ≤ 1 / 128 ∧
      IsInitialClassFlow S (kappaOf ϰ) (T x) (d x).A₀ (d x).B ∧
      IsCovHeatKernelCurv S S.bracket (T x) (d x).B (d x).q ∧
      IsCovHeatKernel (higgsAct S) (T x) (d x).B (d x).p := by
    obtain ⟨_, _, _, _, _, _, _, _, hI, _, _, _, _, _, _, hq, _, hp⟩ := (hData (b x)).1.1
    refine ⟨NNReal.coe_pos.mp hI.1.1, le_trans ?_ hε₀, hI, hq, hp⟩
    change (stateCap S ϰ a ε δ γ₀ (b x) : ℝ) ≤ ε
    rw [stateCap, capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    exact AdmissibleRestart.restartHorizon_le_eps S δ (rOf ϰ) γ₀ _ hε.1.le _ _
  have hShort (x : Ω) : (s x : ℝ) < (T x : ℝ) := by
    have hhalf : (s x : ℝ) ≤ (T x : ℝ) / 2 := plannedHalf_le (b x)
    have hpos : 0 < (T x : ℝ) := NNReal.coe_pos.mpr (hFullGeometry x).1
    linarith only [hhalf, hpos]
  have hc (x : Ω) : (c x : ℝ) = (T x : ℝ) - s x :=
    NNReal.coe_sub (NNReal.coe_le_coe.mp (hShort x).le)
  have hcPos (x : Ω) : 0 < c x := NNReal.coe_pos.mp ((hc x).symm ▸ sub_pos.mpr (hShort x))
  have hcLe (x : Ω) : (c x : ℝ) ≤ 1 / 128 :=
    (NNReal.coe_le_coe.mpr tsub_le_self).trans (hFullGeometry x).2.1
  let B' (x : Ω) (r : ℝ) := (d x).B ((s x : ℝ) + r)
  let q' (x : Ω) := modWindowQ (d x) (s x)
  let p' (x : Ω) := modWindowP (d x) (s x)
  have hShiftInit (x : Ω) : ∃ A₀, IsInitialClassFlow S (kappaOf ϰ) (c x) A₀ (B' x) := by
    obtain ⟨_, _, hI, _, _⟩ := hFullGeometry x
    by_cases hzero : s x = 0
    · exact ⟨(d x).A₀, by simpa only [B', c, hzero, tsub_zero, NNReal.coe_zero, zero_add] using hI⟩
    · have hpos : 0 < (s x : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hzero)
      have hB' : IsYMFlowOn S (Icc 0 (c x : ℝ)) (B' x) :=
        (hI.1.2.1.comp_const_add (s x)).mono fun r hr =>
          ⟨add_pos_of_pos_of_nonneg hpos hr.1, by linarith only [hr.2, hc x]⟩
      obtain ⟨A₀, _, hA₀⟩ := hB'.exists_isInitialClassFlow_of_Icc hκ
        (NNReal.coe_pos.mpr (hcPos x)) ((hcLe x).trans (by norm_num))
      exact ⟨A₀, hA₀⟩
  choose A₀' hA₀' using hShiftInit
  have hShiftGeometry (x : Ω) :
      0 < c x ∧ (c x : ℝ) ≤ 1 / 128 ∧
      IsInitialClassFlow S (kappaOf ϰ) (c x) (A₀' x) (B' x) ∧
      IsCovHeatKernelCurv S S.bracket (c x) (B' x) (q' x) ∧
      IsCovHeatKernel (higgsAct S) (c x) (B' x) (p' x) := by
    obtain ⟨_, _, _, hq, hp⟩ := hFullGeometry x
    refine ⟨hcPos x, hcLe x, hA₀' x, ?_, ?_⟩
    · rw [hc x]
      exact IsCovHeatKernelCurv.comp_const_add S S.bracket (s x).coe_nonneg hq
    · rw [hc x]
      exact IsFundamentalSolOn.comp_const_add (s x).coe_nonneg hp
  have hMapB : Measurable[(R.G m).prod inferInstance]
      (fun y : Ω × ℝ × Torus2 × ℝ × Torus2 => (b y.1, y.2)) :=
    (hGb.comp measurable_fst).prodMk measurable_snd
  have hqm := (hPrep.2.2.2.2.2.1 Prepared.q (Or.inl rfl)).comp hMapB
  have hpm := hPrep.2.2.2.2.2.2.comp hMapB
  let shift (y : Ω × ℝ × Torus2 × ℝ × Torus2) :=
    (y.1, (s y.1 : ℝ) + y.2.1, y.2.2.1, (s y.1 : ℝ) + y.2.2.2.1, y.2.2.2.2)
  have hsm' : Measurable[(R.G m).prod inferInstance, borel ℝ]
      (fun y : Ω × ℝ × Torus2 × ℝ × Torus2 => (s y.1 : ℝ)) :=
    hsm.coe_nnreal_real.comp measurable_fst
  have hShiftM : Measurable[(R.G m).prod inferInstance, (R.G m).prod inferInstance] shift :=
    measurable_fst.prodMk ((hsm'.add measurable_snd.fst).prodMk (measurable_snd.snd.fst.prodMk
      ((hsm'.add measurable_snd.snd.snd.fst).prodMk measurable_snd.snd.snd.snd)))
  let U (x : Ω) := D.fullA (i x)
  let Z (x : Ω) := D.fullH (i x)
  let U' (x : Ω) := windowConn D k (i x)
  have hL : ∀ᵐ x ∂P, IsLinearLimit ϰ (T x) χ ρ (d x).q (d x).p
      (shiftNoise W (R.t m) x) (U x) (Z x) :=
    (hR.2.2.2.2 m).mono fun _ hx => hx.2.2.2.2.2.1.1
  have hL' : ∀ᵐ x ∂P, ∃ Z', IsLinearLimit ϰ (c x) χ ρ (q' x) (p' x)
      (shiftNoise W π x) (U' x) Z' := by
    filter_upwards [ae_shifted_forecast_limit hR m] with x hx
    rw [hc x]
    exact hx
  let Z' (x : Ω) := if hx : ∃ Z', IsLinearLimit ϰ (c x) χ ρ (q' x) (p' x) (shiftNoise W π x)
    (U' x) Z' then Classical.choose hx else 0
  have hL'' : ∀ᵐ x ∂P, IsLinearLimit ϰ (c x) χ ρ (q' x) (p' x) (shiftNoise W π x) (U' x) (Z' x) :=
    hL'.mono fun x hx => by
      rw [show Z' x = Classical.choose hx from dite_eq_left hx]
      exact Classical.choose_spec hx
  have hZ := measurable_window_endpoint_tests (X := Ω) (mX := R.G m) (J := J)
    hκ hκ₁ hχ hρ hW (R.stop m) hFin id hθG hθJ hO hNullJ
    T (fun x => (d x).B) (fun x => (d x).A₀) (fun x => (d x).q) (fun x => (d x).p)
    hTm hqm hpm hFullGeometry U Z hL
  have hU := measurable_window_endpoint_tests (X := Ω) (mX := R.G m) (J := J)
    hκ hκ₁ hχ hρ hW hπ hπFin id hθπ hθJ hO' hNullJ c B' A₀' q' p'
    (hTm.sub hsm) (hqm.comp hShiftM) (hpm.comp hShiftM) hShiftGeometry U' Z' hL''
  let U₀ (x : Ω) := U' x (c x)
  let Z₀ (x : Ω) := Z x (T x)
  have hMem : ∀ᵐ x ∂P, U₀ x ∈ negHolderSpace (-kappaOf ϰ) ∧ Z₀ x ∈ negHolderSpace (-kappaOf ϰ) := by
    filter_upwards [hL, hL''] with x hx hx'
    exact ⟨hx'.1.1 _ ⟨(c x).coe_nonneg, le_rfl⟩, hx.2.2.1.1 _ ⟨(T x).coe_nonneg, le_rfl⟩⟩
  change (∀ φ, Measurable[J.1, borel Conn] (fun x => U' x ((T x : ℝ) - s x) φ) ∧
    Measurable[J.1, borel V] (fun x => Z₀ x φ)) ∧
    (∀ᵐ x ∂P, U' x ((T x : ℝ) - s x) ∈ negHolderSpace (-kappaOf ϰ) ∧
      Z₀ x ∈ negHolderSpace (-kappaOf ϰ))
  simp only [← hc]
  exact ⟨fun φ => ⟨(hU φ).1, (hZ φ).2⟩, hMem⟩

private theorem select_forecast_rows {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕} {W : Ω → ℝ → TestDual Noise}
    {C₀ Krough : ℝ} {E : Set (Input S ϰ a ε δ γ₀)}
    (hParams : Proofs.IterationParameterBounds γ₀ k.γ₁ a ϰ)
    (hε : ε ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)))
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (hOrd : OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E)
    (hW : IsCylindricalWiener 𝓕 P W) (hR : RunData D k χ ρ P 𝓕 W b₀ R)
    (hP : PartialData D k P 𝓕 W R)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) (m : ℕ) :
    ∃ v : Ω → TransferRows 𝔤 V,
      (∀ᵐ x ∂P,
        let i := R.runInput W m x
        let h : ℝ := plannedHalf D k i.1
        ∃ Hplus, IsRepresentedBy Hplus (R.plannedHiggs D (m+1) x) ∧
          IsTransfer S (kappaOf ϰ) (R.T₂ D k W (m+1) x) (R.forecastFlow (m+1) x) Hplus
            (windowConn D k i (R.T (m+1) x - h)) (D.fullH i (R.T (m+1) x)) (v x)) ∧
      (∃ K : Ω × TestedWienerPath Conn × TestedWienerPath V → ℝ,
        Measurable[(R.H D k W (m+1)).prod inferInstance, borel ℝ] K ∧
        (fun x => iterationTerms S k.γ₁ k.Kmid (R.T₂ D k W (m+1) x)
          (R.forecastFlow (m+1) x) (R.plannedHiggs D (m+1) x) (v x)) =ᵐ[P] fun x => K (x,
            testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
            testedHiggsPath (shiftNoise W (R.t m)) x)) := by
  classical
  borelize Conn V
  have hPrep := hOrd.1
  have hData := hOrd.2.2.2.1
  have hGb := (hR.2.2.2.1 m).1
  have hsm := (hR.2.2.2.1 m).2.2.1
  obtain ⟨hGH, _, _, hEval, _, ht₂m, _, hBm, hSmooth, _⟩ := hP m
  let b := R.state m
  let i := R.runInput W m
  let τ := R.T₂ D k W (m+1)
  let π := R.plannedMidpoint D k m
  let H : Set.Iic mΩ := ⟨R.H D k W (m+1), (hP m).2.1⟩
  let obs (x : Ω) := (x, testedConnectionPath (shiftNoise W π) x,
    testedHiggsPath (shiftNoise W (R.t m)) x)
  obtain ⟨hHJ, hJΩ, hO, hO'⟩ := measurable_forecast_observation hW (R.stop m) hsm
  let J : Set.Iic mΩ := ⟨(H.1.prod inferInstance).comap obs, hJΩ⟩
  have hNullJ (N : Set Ω) (hN : P N = 0) : MeasurableSet[J.1] N :=
    (hGH.trans hHJ) N ((R.stop m).le_measurableSpace_of_const_le (fun _ => zero_le) N (hNull N hN))
  let A := R.plannedPlus D W (m+1)
  let Φ := R.plannedHiggs D (m+1)
  let B := R.forecastFlow (m+1)
  let U₀ (x : Ω) := windowConn D k (i x) (R.T (m+1) x - plannedHalf D k (i x).1)
  let Z₀ (x : Ω) := D.fullH (i x) (R.T (m+1) x)
  obtain ⟨hTests, hMem⟩ := measurable_forecast_endpoint_distributions hParams hε hχ hρ hOrd hW
    hR m J (hGH.trans hHJ) hO hO' hNullJ
  have hComplete := ae_trim_of_complete J.property hNullJ (hSmooth.and hMem)
  have hτ : Measurable[J.1, borel ℝ] τ := ht₂m.coe_nnreal_real.mono hHJ le_rfl
  have hBmeas : Measurable[J.1.prod inferInstance, borel Conn]
      (fun p : Ω × ℝ × Torus2 => B p.1 p.2.1 p.2.2) :=
    hBm.comp ((measurable_fst.mono le_rfl hHJ).prodMk measurable_snd)
  let μ := P.trim J.property
  let : MeasurableSpace Ω := J.1
  obtain ⟨G, hGμ, hG, hGood⟩ := hComplete.exists_measurable_mem
  -- The auxiliary state uses the forecast cap. Its rough fields play no role in the linear rows.
  let L (x : Ω) := forecastIndex S ϰ k.γ₁ (A x) (Φ x)
  let z (x : Ω) : RestartState S ϰ a ε δ γ₀ := if h : x ∈ G then
    ⟨(⟨A x, Φ x, 0, 0⟩, L x), forecast_admissible_split hParams.kappa_pos
      (hGood x h).1.2.1 (hGood x h).1.2.2.1 (hGood x h).1.2.2.2⟩ else b x
  have hz (x : Ω) (hx : x ∈ G) :
      (z x).val.1.Hplus = Φ x ∧ (stateCap S ϰ a ε δ γ₀ (z x) : ℝ) = τ x := by
    rw [show z x = _ from dite_eq_left hx]
    exact ⟨rfl, rfl⟩
  let D' (x : Ω) := { D.base.plan (z x) with Bplus := B x }
  have hHmeas : Measurable[_, borel V] (fun p : Ω × Torus2 => (z p.1).val.1.Hplus p.2) := by
    have hb' : Measurable b := hGb.mono (hGH.trans hHJ) le_rfl
    have hbH := (measurable_iterationPreparation_internal hPrep hb' hτ).2.1
    refine (measurable_uncurry_of_continuous_of_measurable
      (u := fun y x => (z x).val.1.Hplus y)
      (fun x => continuous_of_continuous_comp_torusProj (z x).property.2.2.1.continuous) ?_).comp
        measurable_swap
    intro y
    have hBy := hbH.comp (measurable_id.prodMk (measurable_const (a := y)))
    have hMeas : Measurable (fun x => if x ∈ G then Φ x y else (b x).val.1.Hplus y) :=
      Measurable.ite hG ((hEval y).2.mono hHJ le_rfl) hBy
    have he : (fun x => (z x).val.1.Hplus y) =
        fun x => if x ∈ G then Φ x y else (b x).val.1.Hplus y := by
      funext x
      by_cases hx : x ∈ G
      · rw [ite_eq_left hx, (hz x hx).1]
      · rw [ite_eq_right hx, show z x = b x from dite_eq_right hx]
    exact he.symm ▸ hMeas
  have hGood' : ∀ᵐ x ∂μ, 0 < τ x ∧ IsYMFlowOn S (Icc 0 (τ x)) (D' x).Bplus ∧
      U₀ x ∈ negHolderSpace (-kappaOf ϰ) ∧ Z₀ x ∈ negHolderSpace (-kappaOf ϰ) ∧
      ∃ h, IsLargeHiggs S (rOf ϰ) (τ x) (D' x).B (D' x).C
        (fun y => S.ρ ((D' x).g 0 y) ((z x).val.1.Hplus y)) h := by
    filter_upwards [hGμ] with x hx
    obtain ⟨⟨ht, _, _, hFlow⟩, hMem⟩ := hGood x hx
    refine ⟨NNReal.coe_pos.mpr ht, hFlow.1.mono Icc_subset_Ici_self, hMem.1, hMem.2,
      D.large (z x), ?_⟩
    exact (hz x hx).2 ▸ (hData (z x)).2.2.2.1
  obtain ⟨F, hF, hId⟩ := measurable_first_terms (K := k.Kmid) hParams.gammaOne_gt
    hParams.kappa_lt_half μ τ hτ z D' U₀ Z₀ hBmeas hHmeas
    (fun φ => (hTests φ).1) (fun φ => (hTests φ).2) hGood'
  let Row (x : Ω) := IsStepEnergyTransfer S ϰ (τ x) (D' x) (z x).val.1 (U₀ x) (Z₀ x)
  let v (x : Ω) := if h : ∃ vlin h Hplus v, Row x h Hplus v vlin then
    Classical.choose h else ⟨0, 0, 0⟩
  have hTransfer : ∀ᵐ x ∂P, (∃ Hplus, IsRepresentedBy Hplus (Φ x) ∧
      IsTransfer S (kappaOf ϰ) (τ x) (B x) Hplus (U₀ x) (Z₀ x) (v x)) ∧
      F x = iterationTerms S k.γ₁ k.Kmid (τ x) (B x) (Φ x) (v x) := by
    filter_upwards [ae_of_ae_trim J.property hGμ, ae_of_ae_trim J.property hId] with x hx hrow
    obtain ⟨hex, hEq⟩ := hrow
    have hex' : ∃ vlin h Hplus v, Row x h Hplus v vlin := by
      obtain ⟨h, Hplus, v, vlin, hv⟩ := hex
      exact ⟨vlin, h, Hplus, v, hv⟩
    have hv : ∃ h Hplus vact, Row x h Hplus vact (v x) := by
      rw [show v x = _ from dite_eq_left hex']
      exact Classical.choose_spec hex'
    obtain ⟨h, Hplus, vact, hv⟩ := hv
    exact ⟨⟨Hplus, (hz x hx).1 ▸ hv.2.1, hv.2.2.2⟩, (hz x hx).1 ▸ hEq h Hplus vact (v x) hv⟩
  have hKernel : ∃ K : Ω × TestedWienerPath Conn × TestedWienerPath V → ℝ,
      Measurable[H.1.prod inferInstance, borel ℝ] K ∧ F = K ∘ obs := by
    let : MeasurableSpace Ω := H.1
    exact hF.exists_eq_measurable_comp
  obtain ⟨K, hK, hKF⟩ := hKernel
  refine ⟨v, ?_, K, hK, ?_⟩
  · filter_upwards [hTransfer] with x hx
    exact hx.1
  · filter_upwards [hTransfer] with x hx
    exact hx.2.symm.trans (congrFun hKF x)

end Terms

/-- Internal (#98; L14521–14552, L15079–15128). Select the stopped and forecast terms
on the actual modified chain. -/
theorem modifiedTermsFrom_internal_thm (S : YMHSetting n 𝔤 V) :
    ModifiedTermsFrom.{uLaw, _, _} S := by
  classical
  intro ϰ a ε δ γ₀ C₀ Krough χ ρ D k E hParams hε _hδ hχ hρ hOrd
    Ω mΩ P hProb 𝓕 _hRight W hW hNull b₀ R hR hP
  have hPrep := hOrd.1
  have hData := hOrd.2.2.2.1
  have hPath := hOrd.2.2.2.2.2.1
  choose first hFirst hActual using fun m =>
    select_actual_first hParams hPrep hData hW hR hP hPath hNull m
  choose v hTransfer hKernel using fun m =>
    select_forecast_rows hParams hε hχ hρ hOrd hW hR hP hNull m
  let firstTerms : ℕ → Ω → ℝ
    | 0 | 1 => fun _ => 0
    | m+2 => first m
  let forecastRows : ℕ → Ω → TransferRows 𝔤 V
    | 0 | 1 => fun _ => ⟨0, 0, 0⟩
    | m+2 => v m
  have hEnergy (m : ℕ) : Measurable[R.G m, borel ℝ≥0∞] (R.XENN k m) := by
    borelize Conn V
    let coords (z : RestartState S ϰ a ε δ γ₀) :=
      (z.val.2, z.val.1.Aplus, z.val.1.Hplus,
        (fun φ : testFunctions => z.val.1.Aminus φ), (fun φ : testFunctions => z.val.1.Hminus φ))
    have hCoords := (comap_measurable coords).comp (hR.2.2.2.1 m).1
    exact measurable_ordinaryEndpointEnergy_internal S (mX := R.G m) (rOf ϰ) k.γ₁
      (fun x => (R.state m x).val.1) (fun x => (R.state m x).property.2.1)
      (fun x => continuous_of_continuous_comp_torusProj (R.state m x).property.2.2.1.continuous)
      (fun y => ⟨(measurable_pi_apply y).comp hCoords.snd.fst,
        (measurable_pi_apply y).comp hCoords.snd.snd.fst⟩)
  refine ⟨firstTerms, forecastRows, ?_⟩
  refine ⟨fun m => ⟨?_, hEnergy m⟩, ?_, ?_⟩
  · cases m with
    | zero => exact measurable_const
    | succ m =>
      cases m with
      | zero => exact measurable_const
      | succ m => exact hFirst m
  · exact fun m => measurable_second_terms hParams hPrep (fun b => (hData b).1) hR hP hNull m
  · exact fun m => ⟨hActual m, hTransfer m, hKernel m⟩

end YangMillsGlobal.Modified
