/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedIteration

import YangMillsGlobal.Global.MeasurableRestartState
import YangMillsGlobal.Global.OrdinaryCloseAndSelect
import YangMillsGlobal.Global.OrdinaryForecast
import YangMillsGlobal.Global.OrdinaryLifetimeAt
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Stopped chain and partial-history forecast for the modified iteration -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal

namespace YangMillsGlobal.Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- A measurable function can be changed on a null set when all its subsets are measurable
in the history under consideration. -/
private theorem measurable_of_eqOn_compl_null {Ω Y : Type*} {mΩ h : MeasurableSpace Ω}
    [MeasurableSpace Y] {P : @Measure Ω mΩ} {N : Set Ω} {f g : Ω → Y}
    (hNull : ∀ A : Set Ω, P A = 0 → MeasurableSet[h] A) (hN : P N = 0)
    (hg : Measurable[h] g) (heq : EqOn f g Nᶜ) : Measurable[h] f := by
  intro A hA
  have hPreimage : f ⁻¹' A = (g ⁻¹' A ∩ Nᶜ) ∪ (f ⁻¹' A ∩ N) := by
    ext x
    by_cases hx : x ∈ N
    · simp [hx]
    · have hfx := heq (show x ∈ Nᶜ from hx)
      simp [hx, hfx]
  rw [hPreimage]
  exact ((hg hA).inter (hNull N hN).compl).union
    (hNull _ (measure_mono_null inter_subset_right hN))

section Chain

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
  {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {χ ρ : ℝ → ℝ}
  {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}

private theorem runData_of_chain {W : Ω → ℝ → TestDual Noise} {b₀ : RestartState S ϰ a ε δ γ₀}
    (hε : 0 ≤ ε) (hComplete : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N)
    (hHalf : Measurable (plannedHalf D k))
    (hDec : Measurable[_, borel ℝ] (fun p : RestartState S ϰ a ε δ γ₀ × ℝ≥0 =>
      decrease D k p.1 (min p.2 (stateCap S ϰ a ε δ γ₀ p.1) : ℝ≥0)))
    (hZero : R.t 0 = fun _ => 0) (hInit : R.state 0 = fun _ => b₀)
    (hStep : ∀ m x, R.t (m + 1) x = R.t m x + (R.τNN D W (m + 1) x : WithTop ℝ≥0))
    (hFinite : ∀ m x, R.t m x ≠ ⊤)
    (hState : ∀ m, Measurable[R.G m] (R.state m))
    (hStepAE : ∀ m, ∀ᵐ x ∂P, RunStepData D k χ ρ W R m x) : RunData D k χ ρ P 𝓕 W b₀ R := by
  classical
  unfold RunData
  refine ⟨hZero, hInit, hStep, ?_, hStepAE⟩
  intro m
  have hT : Measurable[R.G m] (R.TNN (m + 1)) :=
    (measurable_stateCap_internal S hε).comp (hState m)
  have hHalfMeas : Measurable[R.G m] (plannedHalf D k ∘ R.state m) := hHalf.comp (hState m)
  have hPrev : R.G m ≤ R.G (m + 1) := R.G.mono (Nat.le_succ m)
  have hDuration : Measurable[R.G (m + 1)] (R.τNN D W (m + 1)) := by
    let before (x : Ω) : ℝ≥0∞ := R.t m x
    let after (x : Ω) : ℝ≥0∞ := R.t (m + 1) x
    have hBefore : Measurable[R.G (m + 1)] before := (R.stop m).measurable.mono hPrev le_rfl
    have hAfter : Measurable[R.G (m + 1)] after := (R.stop (m + 1)).measurable
    have heq : R.τNN D W (m + 1) = fun x => (after x - before x).toNNReal := by
      funext x
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (hFinite m x)
      dsimp only [after, before]
      rw [hStep, ← hs]
      let τ := R.τNN D W (m + 1) x
      change τ = ((s : ℝ≥0∞) + (τ : ℝ≥0∞) - (s : ℝ≥0∞)).toNNReal
      rw [← ENNReal.coe_add, ← ENNReal.coe_sub, ENNReal.toNNReal_coe, add_tsub_cancel_left]
    rw [heq]
    exact ENNReal.measurable_toNNReal.comp (hAfter.sub hBefore)
  have hPlanStop : IsStoppingTime 𝓕 (R.plannedMidpoint D k m) :=
    stoppingTime_add_stoppedDelay (R.stop m) hHalfMeas
  have hMidStop : IsStoppingTime 𝓕 (R.midpoint D k W m) := by
    have heq : R.midpoint D k W m = fun x => min (R.plannedMidpoint D k m x) (R.t (m + 1) x) := by
      funext x
      let h := plannedHalf D k (R.state m x)
      let τ := R.τNN D W (m + 1) x
      change R.t m x + (↑(min h τ) : WithTop ℝ≥0) = min (R.t m x + ↑h) (R.t (m + 1) x)
      rw [hStep, WithTop.coe_min, add_min]
    rw [heq]
    exact hPlanStop.min (R.stop (m + 1))
  have hDecPlanned : Measurable[R.G m, borel ℝ] (R.decPlanned D k (m + 1)) := by
    have hm := hDec.comp ((hState m).prodMk hT)
    change Measurable[R.G m, borel ℝ] (fun x => decrease D k (R.state m x)
      (min (R.TNN (m + 1) x) (R.TNN (m + 1) x) : ℝ≥0)) at hm
    simpa only [ModifiedRun.decPlanned, ModifiedRun.T, min_self] using hm
  have hDecActual : Measurable[R.G (m + 1), borel ℝ] (R.decActual D k W (m + 1)) := by
    have hLift : Measurable[R.G (m + 1)] (R.state m) := (hState m).mono hPrev le_rfl
    have hClipped := hDec.comp (hLift.prodMk hDuration)
    -- The actual decrease agrees with the measurable clipped decrease off a null set.
    let N := {x | ¬ R.τNN D W (m + 1) x ≤ R.TNN (m + 1) x}
    have hN : P N = 0 := ae_iff.mp ((hStepAE m).mono fun _ hx => hx.2.1)
    have hNull (A : Set Ω) (hA : P A = 0) : MeasurableSet[R.G (m + 1)] A :=
      (R.stop (m + 1)).le_measurableSpace_of_const_le (fun _ => zero_le) A (hComplete A hA)
    refine measurable_of_eqOn_compl_null (h := R.G (m + 1)) hNull hN hClipped ?_
    intro x hx
    have hle : R.τNN D W (m + 1) x ≤ R.TNN (m + 1) x := not_not.mp hx
    change decrease D k (R.state m x) (R.τNN D W (m + 1) x) =
      decrease D k (R.state m x) (min (R.τNN D W (m + 1) x) (R.TNN (m + 1) x) : ℝ≥0)
    rw [min_eq_left hle]
  exact ⟨hState m, hT, hHalfMeas, hDuration, hMidStop, hDecPlanned, hDecActual⟩

private theorem measurable_transfer_at_partialHistory (W : Ω → ℝ → TestDual Noise) (m : ℕ)
    (hState : Measurable[R.G m] (R.state m))
    (K : RestartState S ϰ a ε δ γ₀ × TestedWienerPath Conn → C(Torus2, Conn))
    (hK : Measurable[_, borel C(Torus2, Conn)] K)
    (hTransfer : ∀ i : Input S ϰ a ε δ γ₀, D.transfer i = K (i.1, fun j =>
      i.2 (min j.1 (plannedHalf D k i.1), j.2.1, WithLp.toLp 2 (j.2.2, 0)))) :
    Measurable[R.H D k W (m + 1), borel C(Torus2, Conn)] (D.transfer ∘ R.runInput W m) := by
  borelize Conn
  let obs (x : Ω) (r : ℝ≥0) (φ : testFunctions) : Conn :=
    (shiftNoise W (R.t m) x (min r (plannedHalf D k (R.state m x))) φ).fst
  let clipped (x : Ω) (j : ℝ≥0 × testFunctions × Conn) : ℝ :=
    inner ℝ (obs x j.1 j.2.1) j.2.2
  have hTest (j : ℝ≥0 × testFunctions × Conn) :
      Measurable[R.H D k W (m + 1)] (fun x => clipped x j) := by
    have hObs : Measurable[R.H D k W (m + 1), borel Conn] (fun x => obs x j.1 j.2.1) := by
      apply measurable_iff_comap_le.mpr
      change (borel Conn).comap _ ≤ R.G m ⊔
        ⨆ (r : ℝ≥0) (φ : testFunctions), (borel Conn).comap (fun x => obs x r φ)
      refine le_trans ?_ le_sup_right
      exact le_iSup_of_le j.1 (le_iSup (fun φ => (borel Conn).comap (fun x => obs x j.1 φ)) j.2.1)
    exact (continuous_id.inner continuous_const).measurable.comp hObs
  have hClipped : Measurable[R.H D k W (m + 1)] clipped := by
    let : MeasurableSpace Ω := R.H D k W (m + 1)
    exact Measurable.of_eval hTest
  have hFact : (D.transfer ∘ R.runInput W m) = fun x => K (R.state m x, clipped x) := by
    funext x
    rw [Function.comp_apply, hTransfer]
    congr 1
    refine Prod.ext ?_ ?_
    · rfl
    · funext j
      change inner ℝ
        (shiftNoise W (R.t m) x (min j.1 (plannedHalf D k (R.state m x))) j.2.1)
        (WithLp.toLp 2 (j.2.2, 0)) = _
      simp [clipped, obs, WithLp.prod_inner_apply]
  rw [hFact]
  have hLift : Measurable[R.H D k W (m + 1)] (R.state m) := hState.mono le_sup_left le_rfl
  exact hK.comp (hLift.prodMk hClipped)

private theorem plannedSmooth_of_runStep {W : Ω → ℝ → TestDual Noise} {C₀ : ℝ} (m : ℕ) (x : Ω)
    (hPrepare : IsCapPreparation S C₀ ϰ (R.TNN (m + 1) x) (R.state m x).val.1
      (D.base.plan (R.state m x)) (D.base.continuation (R.state m x)))
    (hStep : RunStepData D k χ ρ W R m x) :
    ContDiff ℝ (⊤ : ℕ∞) (R.plannedPlus D W (m + 1) x ∘ torusProj) ∧
    ContDiff ℝ (⊤ : ℕ∞) (R.plannedHiggs D (m + 1) x ∘ torusProj) := by
  classical
  let T := R.TNN (m + 1) x
  let h := plannedHalf D k (R.state m x)
  let v := D.transfer (R.runInput W m x)
  have hPos : 0 < (T : ℝ) := NNReal.coe_pos.mpr (hStep.1.trans_le hStep.2.1)
  obtain ⟨hBC, hH⟩ := ordinaryPrepared_smoothSlice_internal hPrepare.1 ⟨hPos, le_rfl⟩
  have hWindow : WindowData D k χ ρ (R.runInput W m x) (shiftNoise W (R.t m) x) :=
    hStep.2.2.2.2.2.1
  have hv : ContDiff ℝ (⊤ : ℕ∞) (⇑v ∘ torusProj) := by
    by_cases hh : h = 0
    · have hvZero : v = 0 := hWindow.2.1 (by exact_mod_cast hh)
      rw [hvZero]
      exact contDiff_const
    · have hhPos : 0 < (h : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hh)
      have hhLt : (h : ℝ) < (T : ℝ) := by
        change (halfDelay ε δ k.Cchange (decrease D k (R.state m x) T) T : ℝ) < T
        unfold halfDelay
        split
        · rw [NNReal.coe_div]
          exact half_lt_self hPos
        · exact hPos
      obtain ⟨f, hf, hEnd⟩ := (hWindow.2.2 hhPos).2
      have hSmooth := contDiff_torusLift_slice hf.1.1
        (show (T : ℝ) - h ∈ Ioc 0 ((T : ℝ) - h) from ⟨sub_pos.mpr hhLt, le_rfl⟩)
      change f ((T : ℝ) - h) = ⇑v at hEnd
      rw [hEnd] at hSmooth
      exact hSmooth
  exact ⟨hBC.add hv, hH⟩

private theorem planned_eq_on_completion {W : Ω → ℝ → TestDual Noise} (m : ℕ) (x : Ω)
    (hStep : RunStepData D k χ ρ W R m x) (hFull : x ∈ R.whole D W (m + 1)) :
    (R.state (m + 1) x).val.1.Aplus = R.plannedPlus D W (m + 1) x ∧
    (R.state (m + 1) x).val.1.Hplus = R.plannedHiggs D (m + 1) x := by
  classical
  obtain ⟨hPos, _, _, _, hClosed, hWin, _, _, hNext, hSplit, _, _⟩ := hStep
  let i := R.runInput W m x
  let T := R.TNN (m + 1) x
  let d := D.base.plan i.1
  let v := D.transfer i
  let u := D.base.path i
  have hFull' : D.base.duration i = T := hFull
  have hPosT : 0 < (T : ℝ) := NNReal.coe_pos.mpr (hFull' ▸ hPos)
  have hClosedT : IsClosedStep S ϰ T χ ρ d (shiftNoise W (R.t m) x) u := by
    rw [← hFull']
    exact hClosed
  obtain ⟨hA, hH, _, _⟩ := hClosedT.2.2.2.2.2.2.2 T ⟨hPosT, le_rfl⟩
  change (R.state (m + 1) x).val.1.Aplus = d.B T + d.C T + ⇑v ∧
    (R.state (m + 1) x).val.1.Hplus = d.H T
  have hEndpoint : (R.state (m + 1) x).val.1 = modifiedSplitAt D k i T := by
    rw [hNext, ← hFull']
    exact hSplit
  rw [hEndpoint]
  by_cases hZero : plannedHalf D k i.1 = 0
  · have hvZero : v = 0 := hWin.2.1 (by exact_mod_cast hZero)
    have hInactive : ¬ (plannedHalf D k i.1 ≠ 0 ∧ T = stateCap S ϰ a ε δ γ₀ i.1 ∧
        D.base.duration i = stateCap S ϰ a ε δ γ₀ i.1) := fun h => h.1 hZero
    rw [modifiedSplitAt, ite_eq_right hInactive, hvZero, ContinuousMap.coe_zero, add_zero]
    exact ⟨hA, hH⟩
  · have hActive : plannedHalf D k i.1 ≠ 0 ∧ T = stateCap S ϰ a ε δ γ₀ i.1 ∧
        D.base.duration i = stateCap S ϰ a ε δ γ₀ i.1 := ⟨hZero, rfl, hFull'⟩
    rw [modifiedSplitAt, ite_eq_left hActive]
    exact ⟨congrArg (· + ⇑v) hA, hH⟩

end Chain

private theorem exists_measurable_forecast (S : YMHSetting n 𝔤 V)
    {Ω : Type*} {mΩ h : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    {ϰ ε δ γ₀ γ₁ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hγ₁ : 4 < γ₁)
    (A : Ω → Torus2 → Conn) (H : Ω → Torus2 → V)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[h] N)
    (hEval : ∀ y, Measurable[h, borel Conn] (fun x => A x y) ∧
      Measurable[h, borel V] (fun x => H x y))
    (hSmooth : ∀ᵐ x ∂P, ContDiff ℝ (⊤ : ℕ∞) (A x ∘ torusProj) ∧
      ContDiff ℝ (⊤ : ℕ∞) (H x ∘ torusProj)) :
    ∃ B : Ω → ℝ → Torus2 → Conn,
      Measurable[h] (fun x => forecastIndex S ϰ γ₁ (A x) (H x)) ∧
      Measurable[h] (fun x => forecastCap S ϰ ε δ γ₀ γ₁ (A x) (H x)) ∧
      Measurable[h, borel ℝ≥0∞] (fun x => covEnergy S (rOf ϰ) γ₁ 3 (A x) (H x)) ∧
      Measurable[h.prod inferInstance, borel Conn] (fun z : Ω × ℝ × Torus2 => B z.1 z.2.1 z.2.2) ∧
      ∀ᵐ x ∂P, 0 < forecastCap S ϰ ε δ γ₀ γ₁ (A x) (H x) ∧
        ContDiff ℝ (⊤ : ℕ∞) (A x ∘ torusProj) ∧ ContDiff ℝ (⊤ : ℕ∞) (H x ∘ torusProj) ∧
        IsSmoothYMFlowFrom S (A x) (B x) := by
  classical
  borelize Conn V
  let N := {x | ¬ (ContDiff ℝ (⊤ : ℕ∞) (A x ∘ torusProj) ∧
    ContDiff ℝ (⊤ : ℕ∞) (H x ∘ torusProj))}
  have hN : P N = 0 := ae_iff.mp hSmooth
  let A' (x : Ω) : Torus2 → Conn := if x ∈ N then 0 else A x
  let H' (x : Ω) : Torus2 → V := if x ∈ N then 0 else H x
  have hAgreement (x : Ω) (hx : x ∉ N) : A' x = A x ∧ H' x = H x :=
    ⟨ite_eq_right hx, ite_eq_right hx⟩
  have hSmooth' (x : Ω) : ContDiff ℝ (⊤ : ℕ∞) (A' x ∘ torusProj) ∧
      ContDiff ℝ (⊤ : ℕ∞) (H' x ∘ torusProj) := by
    by_cases hx : x ∈ N
    · have hA : A' x = 0 := ite_eq_left hx
      have hH : H' x = 0 := ite_eq_left hx
      rw [hA, hH]
      exact ⟨contDiff_const, contDiff_const⟩
    · obtain ⟨hA, hH⟩ := hAgreement x hx
      rw [hA, hH]
      exact not_not.mp hx
  have hEval' (y : Torus2) : Measurable[h, borel Conn] (fun x => A' x y) ∧
      Measurable[h, borel V] (fun x => H' x y) :=
    ⟨measurable_of_eqOn_compl_null hNull hN (hEval y).1 fun x hx => congrFun (hAgreement x hx).1 y,
      measurable_of_eqOn_compl_null hNull hN (hEval y).2 fun x hx => congrFun (hAgreement x hx).2 y⟩
  have hForecast : measurableSmoothForecast_internal S := measurableSmoothForecast_internal_thm S
  obtain ⟨B, hLevel, hCap, hFlowMeas, _, hFlow⟩ :=
    @hForecast Ω h ϰ ε δ γ₀ γ₁ 0 0 hε hδ hγ₁ A' H' hSmooth' hEval'
  have hEnergy := measurable_ordinaryEndpointEnergy_internal S (X := Ω) (mX := h)
    (rOf ϰ) γ₁ (fun x => ⟨A' x, H' x, 0, 0⟩) (fun x => (hSmooth' x).1)
    (fun x => continuous_of_continuous_comp_torusProj (hSmooth' x).2.continuous) hEval'
  refine ⟨B, measurable_of_eqOn_compl_null hNull hN hLevel ?_,
    measurable_of_eqOn_compl_null hNull hN hCap ?_,
    measurable_of_eqOn_compl_null hNull hN hEnergy ?_, hFlowMeas, ?_⟩
  · intro x hx
    obtain ⟨hA, hH⟩ := hAgreement x hx
    change forecastIndex S ϰ γ₁ (A x) (H x) = forecastIndex S ϰ γ₁ (A' x) (H' x)
    rw [hA, hH]
  · intro x hx
    obtain ⟨hA, hH⟩ := hAgreement x hx
    change forecastCap S ϰ ε δ γ₀ γ₁ (A x) (H x) = forecastCap S ϰ ε δ γ₀ γ₁ (A' x) (H' x)
    rw [hA, hH]
  · intro x hx
    obtain ⟨hA, hH⟩ := hAgreement x hx
    change covEnergy S (rOf ϰ) γ₁ 3 (A x) (H x) = covEnergy S (rOf ϰ) γ₁ 3 (A' x) (H' x)
    rw [hA, hH]
  · filter_upwards [hSmooth] with x hx
    obtain ⟨hA, hH⟩ := hAgreement x (fun hn => hn hx)
    obtain ⟨hCapPos, hIsFlow, _⟩ := hFlow x
    change 0 < forecastCap S ϰ ε δ γ₀ γ₁ (A' x) (H' x) at hCapPos
    rw [hA, hH] at hCapPos
    rw [hA] at hIsFlow
    exact ⟨hCapPos, hx.1, hx.2, hIsFlow⟩

/-- Internal (#98; L14169–14258, L14601–14641). Construct the stopped modified chain
and the smooth forecast based on its partial history. -/
theorem modifiedChainFrom_internal_thm (S : YMHSetting n 𝔤 V) :
    ModifiedChainFrom.{uLaw, _, _} S := by
  classical
  intro ϰ a ε δ γ₀ C₀ Krough χ ρ D k E Emod hParams hε hδ hOrd hMod hMap hCausal
    Ω mΩ P hProb 𝓕 hRight W hW hComplete b₀
  borelize Conn V
  let State := RestartState S ϰ a ε δ γ₀
  let advance (p : Ω → WithTop ℝ≥0 × State) (x : Ω) : WithTop ℝ≥0 × State :=
    let i := restartInput W (fun y => (p y).1) (fun y => (p y).2) x
    ((p x).1 + (D.base.duration i : WithTop ℝ≥0), D.next i)
  let chain (m : ℕ) : Ω → WithTop ℝ≥0 × State :=
    Nat.rec (fun _ => (0, b₀)) (fun _ p => advance p) m
  let t (m : ℕ) (x : Ω) := (chain m x).1
  let b (m : ℕ) (x : Ω) := (chain m x).2
  let i (m : ℕ) := restartInput W (t m) (b m)
  have hStep (m : ℕ) (x : Ω) :
      t (m + 1) x = t m x + (D.base.duration (i m x) : WithTop ℝ≥0) := rfl
  have hNext (m : ℕ) (x : Ω) : b (m + 1) x = D.next (i m x) := rfl
  obtain ⟨hDuration, hNextMeas, hCausal⟩ := hCausal
  have hStopped := hW.exists_measurable_ordinaryRestartChain (T := t) (state := b)
    (D := D.base.duration) (next := D.next) hDuration
    (fun q w w' r hagree hr => (hCausal q w w' r hagree hr).1) hNextMeas
    (fun q w w' r hagree hr => (hCausal q w w' r hagree hr).2)
    (fun _ => rfl) measurable_const hStep hNext
  have hStop (m : ℕ) : IsStoppingTime 𝓕 (t m) := (hStopped m).choose
  have hState (m : ℕ) : Measurable[(hStop m).measurableSpace] (b m) := (hStopped m).choose_spec
  have hMono : Monotone t := monotone_nat_of_le_succ fun m =>
    fun x => (hStep m x).symm ▸ stoppingTime_le_add_delay (t m) (D.base.duration ∘ i m) x
  have hFinite (m : ℕ) (x : Ω) : t m x ≠ ⊤ := by
    induction m with
    | zero => exact WithTop.coe_ne_top
    | succ m ih =>
      rw [hStep]
      exact WithTop.add_ne_top.mpr ⟨ih, WithTop.coe_ne_top⟩
  let R₀ : ModifiedRun S ϰ a ε δ γ₀ 𝓕 :=
    ⟨t, b, hStop, hMono, fun _ _ _ _ => 0, fun _ _ => 0,
      fun _ _ => ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩⟩
  obtain ⟨hHalfMeas, hDecMeas, K, hK, hTransfer⟩ := hMap
  have hT (m : ℕ) : Measurable[R₀.G m] (R₀.TNN (m + 1)) :=
    (measurable_stateCap_internal S hε.1.le).comp (hState m)
  have hHalf (m : ℕ) : Measurable[R₀.G m] (plannedHalf D k ∘ b m) :=
    hHalfMeas.comp (hState m)
  have hStepAE (m : ℕ) : ∀ᵐ x ∂P, RunStepData D k χ ρ W R₀ m x :=
    ae_runStepData hW hOrd hMod m (ae_of_all _ (hFinite m)) (hState m) (ae_of_all _ (hNext m))
  have hRun : RunData D k χ ρ P 𝓕 W b₀ R₀ :=
    runData_of_chain hε.1.le hComplete hHalfMeas hDecMeas rfl rfl hStep hFinite hState hStepAE
  have hHistory (m : ℕ) : R₀.G m ≤ R₀.H D k W (m + 1) := le_sup_left
  have hAmbient (m : ℕ) : R₀.H D k W (m + 1) ≤ mΩ :=
    (hW.connectionPartialHistory_le_delayed (hStop m) (hHalf m)).trans
      (stoppingTime_add_stoppedDelay (hStop m) (hHalf m)).measurableSpace_le
  have hNull (m : ℕ) (N : Set Ω) (hN : P N = 0) : MeasurableSet[R₀.H D k W (m + 1)] N :=
    ((hStop m).le_measurableSpace_of_const_le (fun _ => zero_le) |>.trans (hHistory m)) N
      (hComplete N hN)
  have hTransferMeas (m : ℕ) :
      Measurable[R₀.H D k W (m + 1), borel C(Torus2, Conn)] (D.transfer ∘ R₀.runInput W m) := by
    exact measurable_transfer_at_partialHistory W m (hState m) K hK hTransfer
  have hPlannedMeas (m : ℕ) (y : Torus2) :
      Measurable[R₀.H D k W (m + 1), borel Conn] (fun x => R₀.plannedPlus D W (m + 1) x y) ∧
      Measurable[R₀.H D k W (m + 1), borel V] (fun x => R₀.plannedHiggs D (m + 1) x y) := by
    have hEval : Measurable[R₀.H D k W (m + 1)] (fun x => (b m x, R₀.T (m + 1) x, y)) :=
      ((hState m).mono (hHistory m) le_rfl).prodMk
        (((hT m).mono (hHistory m) le_rfl).coe_nnreal_real.prodMk measurable_const)
    have hPrep := hOrd.1
    have hB := (hPrep.2.1 _ (Or.inr (Or.inl rfl))).comp hEval
    have hC := (hPrep.2.1 _ (Or.inr (Or.inr rfl))).comp hEval
    have hV := (continuous_eval_const (F := C(Torus2, Conn)) y).borel_measurable.comp
      (hTransferMeas m)
    exact ⟨(hB.add hC).add hV, hPrep.2.2.1.comp hEval⟩
  have hPlannedSmooth (m : ℕ) : ∀ᵐ x ∂P,
      ContDiff ℝ (⊤ : ℕ∞) (R₀.plannedPlus D W (m + 1) x ∘ torusProj) ∧
      ContDiff ℝ (⊤ : ℕ∞) (R₀.plannedHiggs D (m + 1) x ∘ torusProj) :=
    (hStepAE m).mono fun x hx => plannedSmooth_of_runStep m x (hOrd.2.2.2.1 (b m x)).1 hx
  have hForecast (m : ℕ) :
      ∃ B : Ω → ℝ → Torus2 → Conn,
        Measurable[R₀.H D k W (m + 1)] (R₀.forecastLevel D k W (m + 1)) ∧
        Measurable[R₀.H D k W (m + 1)] (R₀.T₂NN D k W (m + 1)) ∧
        Measurable[R₀.H D k W (m + 1), borel ℝ≥0∞] (R₀.XstarENN D k W (m + 1)) ∧
        Measurable[(R₀.H D k W (m + 1)).prod inferInstance, borel Conn]
          (fun z : Ω × ℝ × Torus2 => B z.1 z.2.1 z.2.2) ∧
        ∀ᵐ x ∂P, 0 < R₀.T₂NN D k W (m + 1) x ∧
          ContDiff ℝ (⊤ : ℕ∞) (R₀.plannedPlus D W (m + 1) x ∘ torusProj) ∧
          ContDiff ℝ (⊤ : ℕ∞) (R₀.plannedHiggs D (m + 1) x ∘ torusProj) ∧
          IsSmoothYMFlowFrom S (R₀.plannedPlus D W (m + 1) x) (B x) :=
    exists_measurable_forecast S hε.1 hδ hParams.gammaOne_gt (R₀.plannedPlus D W (m + 1))
      (R₀.plannedHiggs D (m + 1)) (hNull m) (hPlannedMeas m) (hPlannedSmooth m)
  let R : ModifiedRun S ϰ a ε δ γ₀ 𝓕 :=
    { R₀ with forecastFlow := fun j => match j with
      | 0 => fun _ _ _ => 0
      | m+1 => (hForecast m).choose }
  refine ⟨R, hRun, ?_⟩
  intro m
  obtain ⟨hLevel, hCap, hEnergy, hFlowMeas, hFlow⟩ := (hForecast m).choose_spec
  refine ⟨hHistory m, hAmbient m, hTransferMeas m, hPlannedMeas m, hLevel, hCap, hEnergy,
    hFlowMeas, hFlow, ?_⟩
  exact (hStepAE m).mono fun x hx => planned_eq_on_completion m x hx

end YangMillsGlobal.Modified

end
