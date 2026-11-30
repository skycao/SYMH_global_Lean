/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedContracts

import YangMillsGlobal.Global.ModifiedIterationMaps
import YangMillsGlobal.Global.ModifiedMainIteration
import YangMillsGlobal.Global.ModifiedRareErrors
import YangMillsGlobal.Global.ModifiedRareErrorsTwo
import YangMillsGlobal.Global.OrdinaryCloseAndSelect
import YangMillsGlobal.Global.OrdinaryCloseAndSelectTwo
import YangMillsGlobal.Global.OrdinaryForecastMajorantFour
import YangMillsGlobal.Global.OrdinaryLifetimeAtThree
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.Global.RestartEndpoints
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Noise.StoppedWiener
import YangMillsGlobal.Prelim.PerturbedSupermartingale
import YangMillsGlobal.Prelim.StoppingTimeMoments
import YangMillsGlobal.Probability.CondLExp
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.Stochastic.LinearObjectNegHolderSummation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.MonotoneConvergence

/-! # Uniform moments and nonaccumulation of the modified iteration -/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Noise" => NoiseSpace 𝔤 V
local notation "Conn" => OneFormVal 𝔤

section Probability

variable {Ω : Type uLaw}

private theorem uniform_crossing_measurable {M : MeasurableSpace Ω} {τ : ℕ → Ω → ℝ}
    (hτ : ∀ m, Measurable[M] (τ (m + 1))) (t : ℝ) :
    Measurable[M] (crossingIndex τ t) := by
  classical
  let A (m : ℕ) := {x : Ω | 1 ≤ m ∧ t ≤ ∑ k ∈ Finset.range m, τ (k + 1) x}
  have hA (m : ℕ) : MeasurableSet[M] (A m) :=
    (measurableSet_le (measurable_const (a := (1 : ℕ))) (measurable_const (a := m))).inter
      (measurableSet_le measurable_const
      (Finset.measurable_sum _ fun k _ => hτ k))
  have hNone : MeasurableSet[M] {x : Ω | ¬ ∃ m, x ∈ A m} := by
    convert (MeasurableSet.iUnion hA).compl using 1
    ext x
    exact mem_iUnion.not.symm
  apply @measurable_to_countable' ℕ Ω _ _ M
  intro m
  have hpre : crossingIndex τ t ⁻¹' {m} =
      (A m ∩ ⋂ j : {j : ℕ // j < m}, (A j)ᶜ) ∪
        ({x : Ω | m = 0} ∩ {x : Ω | ¬ ∃ j, x ∈ A j}) := by
    ext x
    change crossingIndex τ t x = m ↔ _
    have hindex : crossingIndex τ t x = sInf {j | x ∈ A j} := rfl
    rw [hindex]
    by_cases hx : (∃ j, x ∈ A j)
    · have hne : {j | x ∈ A j}.Nonempty := hx
      simp only [mem_union, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq,
        hx, not_true_eq_false, and_false, or_false]
      refine ⟨fun h => ⟨h ▸ Nat.sInf_mem hne, fun j hj =>
        (not_lt_of_ge (show m ≤ (j : ℕ) from h.symm.trans_le (Nat.sInf_le hj))) j.2⟩, fun h => ?_⟩
      exact le_antisymm (Nat.sInf_le h.1)
        (le_of_not_gt fun hj => h.2 ⟨_, hj⟩ (Nat.sInf_mem hne))
    · have he : {j | x ∈ A j} = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => hx ⟨j, hj⟩
      rw [he, Nat.sInf_empty]
      simp [show ∀ j, x ∉ A j from fun j hj => hx ⟨j, hj⟩, eq_comm]
  rw [hpre]
  exact ((hA m).inter (MeasurableSet.iInter fun j : {j : ℕ // j < m} => (hA j.val).compl)).union
    ((measurableSet_eq_fun (measurable_const (a := m)) (measurable_const (a := 0))).inter hNone)

private theorem uniform_measurable_at_index {H : MeasurableSpace Ω} {M : Ω → ℕ}
    (hM : Measurable[H] M) {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ j, Measurable[H] (X j)) :
    Measurable[H] (fun x => X (M x) x) := by
  intro s hs
  rw [show (fun x => X (M x) x) ⁻¹' s = ⋃ j, M ⁻¹' {j} ∩ X j ⁻¹' s by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, hj, h⟩ => hj.symm ▸ h⟩]
  exact MeasurableSet.iUnion fun j => (hM (measurableSet_singleton j)).inter (hX j hs)

private theorem uniform_condLExp_independent [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {M G : MeasurableSpace Ω} (hM : M ≤ mΩ) (hG : G ≤ mΩ) (hi : Indep M G P)
    {f : Ω → ℝ≥0∞} (hf : Measurable[M] f) :
    (fun _ => ∫⁻ x, f x ∂P) =ᵐ[P] condLExp G P f := by
  let : IsFiniteMeasure (P.trim hG) := isFiniteMeasure_trim hG
  apply ae_eq_condLExp hG P f measurable_const
  intro s hs
  have hs' := hG s hs
  have he := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    hM hG hi hf (measurable_const.indicator hs : Measurable[G] (s.indicator fun _ => (1 : ℝ≥0∞)))
  simpa only [← indicator_mul_right, mul_one, lintegral_indicator hs', lintegral_const,
    Measure.restrict_apply_univ, one_mul, mul_comm] using he.symm

end Probability

section Run

variable {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {ϰ a ε δ γ₀ : ℝ} {S : YMHSetting n 𝔤 V} {𝓕 : Filtration ℝ≥0 mΩ}
  {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
  {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
  {χ ρ : ℝ → ℝ} {b₀ : RestartState S ϰ a ε δ γ₀}

private theorem uniform_G_zero (hRun : RunData D k χ ρ P 𝓕 W b₀ R) : R.G 0 = 𝓕 0 := by
  change (R.stop 0).measurableSpace = 𝓕 0
  have hσ := isStoppingTime_const 𝓕 0
  rw [← IsStoppingTime.measurableSpace_const 𝓕 0]
  exact le_antisymm ((R.stop 0).measurableSpace_mono hσ (le_of_eq hRun.1))
    (hσ.measurableSpace_mono (R.stop 0) (le_of_eq hRun.1.symm))

private theorem uniform_X_lower (hγ : 0 ≤ k.γ₁) (m : ℕ) :
    ∀ᵐ x ∂P, 10 ≤ R.X k m x := by
  filter_upwards [actualEnergy_lt_top R P k hγ m] with x hx
  change (10 : ℝ≥0∞).toReal ≤ (R.XENN k m x).toReal
  exact ENNReal.toReal_mono hx.ne (show 10 ≤ R.XENN k m x from le_add_self)

private theorem uniform_X_moment_eq (hγ : 0 ≤ k.γ₁) (r : ℝ) (hr : 0 ≤ r) :
    ∀ᵐ x ∂P, ∀ m, ENNReal.ofReal (R.X k m x ^ r) = R.XENN k m x ^ r := by
  rw [ae_all_iff]
  intro m
  filter_upwards [actualEnergy_lt_top R P k hγ m] with x hx
  rw [ModifiedRun.X, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr,
    ENNReal.ofReal_toReal hx.ne]

private theorem uniform_clock_diverges (hRun : RunData D k χ ρ P 𝓕 W b₀ R)
    (hc : ∀ t > (0 : ℝ), ∀ᵐ x ∂P, ∃ m : ℕ, 1 ≤ m ∧ t ≤ R.tReal m x) :
    ∀ᵐ x ∂P, Tendsto (fun m => R.t m x) atTop (𝓝 ⊤) := by
  have he : ∀ᵐ x ∂P, ∀ l : ℕ, ∃ m : ℕ, 1 ≤ m ∧ (l : ℝ) + 1 ≤ R.tReal m x :=
    ae_all_iff.2 fun l => hc ((l : ℝ) + 1) (by positivity)
  filter_upwards [he] with x hx
  have hh : (⨆ m, R.t m x) = ⊤ := by
    by_contra h
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp h
    obtain ⟨l, hl⟩ := exists_nat_gt (b : ℝ)
    obtain ⟨m, _, hm⟩ := hx l
    have hle : R.t m x ≤ (b : WithTop ℝ≥0) :=
      (le_iSup (fun m => R.t m x) m).trans_eq hb.symm
    have hb' : R.tReal m x ≤ (b : ℝ) := by
      rw [ModifiedRun.tReal, clock_sum hRun, WithTop.untopD_coe]
      rw [clock_sum hRun] at hle
      exact NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp hle)
    linarith
  rw [← hh]
  exact tendsto_atTop_iSup (fun _ _ hij => R.mono hij x)

private theorem uniform_T_le_one (m : ℕ) (x : Ω) : R.T (m + 1) x ≤ 1 := by
  have hL : 1 ≤ R.L m x := by
    change (1 : ℝ) ≤ ((R.state m x).val.2 : ℝ)
    exact_mod_cast (R.state m x).property.1
  exact (forecast_stateCap_le_inv_index_internal S (R.state m x)).trans (inv_le_one_of_one_le₀ hL)

private theorem uniform_τ_bounds (hRun : RunData D k χ ρ P 𝓕 W b₀ R) :
    ∀ᵐ x ∂P, ∀ m, 0 < R.τ D W (m + 1) x ∧ R.τ D W (m + 1) x ≤ 1 := by
  rw [ae_all_iff]
  intro m
  filter_upwards [hRun.2.2.2.2 m] with x hx
  exact ⟨NNReal.coe_pos.mpr hx.1, (NNReal.coe_le_coe.mpr hx.2.1).trans (uniform_T_le_one m x)⟩

private theorem uniform_linear_limit_at
    {ϰ T s : ℝ} {χ ρ : ℝ → ℝ} {q : ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn}
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {w : ℝ → TestDual (NoiseSpace 𝔤 V)}
    {U U' : ℝ → TestDual Conn} {Z Z' : ℝ → TestDual V}
    (hκ : 0 < kappaOf ϰ) (hκ₂ : kappaOf ϰ ≤ 2)
    (h : IsLinearLimit ϰ T χ ρ q p w U Z)
    (h' : IsLinearLimit ϰ T χ ρ q p w U' Z') (hs : s ∈ Ioc 0 T) : U s = U' s := by
  let : CompleteSpace Conn := FiniteDimensional.complete ℝ Conn
  obtain ⟨_, _, _, _, A, _, hRep, hA, _⟩ := h
  obtain ⟨_, _, _, _, A', _, hRep', hA', _⟩ := h'
  apply LinearMap.ext
  intro φ
  have hs' := Ioc_subset_Icc_self hs
  refine tendsto_nhds_unique (tendsto_apply_of_negHolderUniformLimit hκ hκ₂ hs' hA φ)
    ((tendsto_apply_of_negHolderUniformLimit hκ hκ₂ hs' hA' φ).congr fun m => ?_)
  exact congrArg (fun a => a φ)
    ((hRep' m).2.2.2.2 s hs |>.1.testDual_eq ((hRep m).2.2.2.2 s hs).1)

private theorem uniform_selector_agreement [IsProbabilityMeasure P] {D' : ModifiedData S ϰ a ε δ γ₀}
    {E' : Set (Input S ϰ a ε δ γ₀)} (hbase : D'.base = D.base) (hlarge : D'.large = D.large)
    (hW : IsCylindricalWiener 𝓕 P W) (hMod : ModifiedMapData.{uLaw, _, _} D' k χ ρ E')
    (hParams : Proofs.IterationParameterBounds γ₀ k.γ₁ a ϰ)
    (hRun : RunData D k χ ρ P 𝓕 W b₀ R) (m : ℕ) :
    R.state (m + 1) =ᵐ[P] D'.next ∘ R.runInput W m := by
  classical
  have hHit : ∀ᵐ x ∂P, R.runInput W m x ∈ E' := by
    apply hW.ae_ordinaryRestart_mem_of_ae_ae (R.stop m) (clock_ne_top hRun m)
      (hRun.2.2.2.1 m).1 hMod.1
    exact Eventually.of_forall fun b =>
      (ae_map_iff hW.measurable_testedWienerPath.aemeasurable
        (hMod.1.preimage measurable_prodMk_left)).2 (hMod.2.1 P 𝓕 W hW b)
  have hHalf : plannedHalf D' k = plannedHalf D k := by
    funext b
    simp only [plannedHalf, decrease, hbase, hlarge]
  filter_upwards [hHit, hRun.2.2.2.2 m] with x hx hStep
  let w := shiftNoise W (R.t m) x
  let i := R.runInput W m x
  have hw : RegularNoisePath w := ⟨hW.isDistribution_shiftNoise (R.t m) x,
    hW.continuous_shiftNoise (R.t m) x⟩
  obtain ⟨hWin', _, _, hSplit', hLeast', hRel'⟩ := hMod.2.2 (R.state m x) w hw hx
  obtain ⟨hτ, hτT, _, _, _, hWin, _, _, hNext, hSplit, hLeast, hRel⟩ := hStep
  let T := stateCap S ϰ a ε δ γ₀ i.1
  let h := plannedHalf D k i.1
  change WindowData D' k χ ρ i w at hWin'
  change (0 < plannedHalf D' k i.1 → D'.base.duration i = T →
    D'.fullA i T = torusContinuousTestDual (D'.transfer i) +
      windowConn D' k i ((T : ℝ) - plannedHalf D' k i.1)) at hRel'
  have hτpos : 0 < D.base.duration i := hτ
  have hT : 0 < (T : ℝ) := NNReal.coe_pos.mpr (hτpos.trans_le hτT)
  have hConn : (D.next i).val.1 = (D'.next i).val.1 := by
    have heτ : D'.base.duration i = D.base.duration i := by rw [hbase]
    change (D.next i).val.1 = modifiedSplitAt D k i (D.base.duration i) at hSplit
    change (D'.next i).val.1 = modifiedSplitAt D' k i (D'.base.duration i) at hSplit'
    rw [hSplit, hSplit', heτ]
    dsimp only [modifiedSplitAt]
    rw [hHalf, hbase]
    by_cases hActive : h ≠ 0 ∧ D.base.duration i = T
    · have hh₀ : 0 < h := bot_lt_iff_ne_bot.mpr hActive.1
      have hh : 0 < (h : ℝ) := NNReal.coe_pos.mpr hh₀
      have hhT : (h : ℝ) < T := by
        have he : h = T / 2 := by
          simp only [h, plannedHalf, halfDelay, T]
          split_ifs with hc
          · rfl
          · exact (hActive.1 (by simp only [h, plannedHalf, halfDelay, ite_eq_right hc])).elim
        rw [he, NNReal.coe_div, NNReal.coe_ofNat]
        exact half_lt_self hT
      have hWin'₀ : ModWindowData S ϰ T h χ ρ (D.base.plan i.1) w
          (D'.fullA i) (D'.fullH i) (windowConn D' k i) (D'.transfer i) := by
        unfold WindowData at hWin'
        simpa only [hHalf, hbase] using hWin'
      have hWin₀ : ModWindowData S ϰ T h χ ρ (D.base.plan i.1) w
          (D.fullA i) (D.fullH i) (windowConn D k i) (D.transfer i) := hWin
      have hκ₂ := hParams.kappa_lt_half.le.trans (by norm_num : (1 / 2 : ℝ) ≤ 2)
      have hFullEq := uniform_linear_limit_at hParams.kappa_pos hκ₂ hWin₀.1 hWin'₀.1
        (show (T : ℝ) ∈ Ioc 0 (T : ℝ) from ⟨hT, le_rfl⟩)
      obtain ⟨_, hu⟩ := (hWin₀.2.2 hh).1
      obtain ⟨_, hu'⟩ := (hWin'₀.2.2 hh).1
      have hHalfEq := uniform_linear_limit_at hParams.kappa_pos hκ₂ hu hu'
        (show (T : ℝ) - h ∈ Ioc 0 ((T : ℝ) - h) from ⟨sub_pos.mpr hhT, le_rfl⟩)
      have hRelD := hRel hh₀ hActive.2
      have hRelD' := hRel' (show 0 < plannedHalf D' k i.1 by rw [hHalf]; exact hh₀)
        (heτ.trans hActive.2)
      change D.fullA i T =
        torusContinuousTestDual (D.transfer i) + windowConn D k i ((T : ℝ) - h) at hRelD
      rw [hHalf] at hRelD'
      have hv : torusContinuousTestDual (D.transfer i) = torusContinuousTestDual (D'.transfer i) :=
        add_right_cancel (hRelD.symm.trans (hFullEq.trans (hRelD'.trans (by rw [hHalfEq]))))
      have hV : D.transfer i = D'.transfer i := by
        let : CompleteSpace Conn := FiniteDimensional.complete ℝ Conn
        apply ContinuousMap.coe_injective
        exact (isRepresentedBy_torusContinuousTestDual (D.transfer i)).eq_of_continuous
          (hv.symm ▸ isRepresentedBy_torusContinuousTestDual (D'.transfer i))
          (D.transfer i).continuous (D'.transfer i).continuous
      rw [hV]
    · have hOff : ¬ (plannedHalf D k i.1 ≠ 0 ∧ D.base.duration i =
          stateCap S ϰ a ε δ γ₀ i.1 ∧ D.base.duration i = stateCap S ϰ a ε δ γ₀ i.1) :=
        fun h => hActive ⟨h.1, h.2.1⟩
      simp only [ite_eq_right hOff]
  have hIndex : (D.next i).val.2 = (D'.next i).val.2 := by
    change IsLeast (endpointIndices S ϰ a ε δ γ₀ k.γ₁ (D.next i).val.1) _ at hLeast
    rw [hConn] at hLeast
    exact hLeast.unique hLeast'
  exact hNext.trans (Subtype.ext (Prod.ext hConn hIndex))

private theorem uniform_crossing_const_version [IsProbabilityMeasure P]
    {D' : ModifiedData S ϰ a ε δ γ₀} {E' : Set (Input S ϰ a ε δ γ₀)}
    (hbase : D'.base = D.base) (hlarge : D'.large = D.large)
    (hW : IsCylindricalWiener 𝓕 P W) (hMod : ModifiedMapData.{uLaw, _, _} D' k χ ρ E')
    (hMap : ({ D'.base with next := D'.next }).IsCausal)
    (hParams : Proofs.IterationParameterBounds γ₀ k.γ₁ a ϰ)
    (hRun : RunData D k χ ρ P 𝓕 W b₀ R) (r t : ℝ) :
    (fun _ => ∫⁻ y, R.XENN k (R.crossing D W t y + 1) y ^ r ∂P) =ᵐ[P]
      condLExp (𝓕 0) P (fun x => R.XENN k (R.crossing D W t x + 1) x ^ r) := by
  classical
  let path := testedWienerPath W
  let obs : Set.Iic mΩ := ⟨(inferInstance : MeasurableSpace (TestedWienerPath
    (NoiseSpace 𝔤 V))).comap path, hW.measurable_testedWienerPath.comap_le⟩
  have hPath : Measurable[obs.1] path := Measurable.of_comap_le le_rfl
  have hZero : testedWienerPath (shiftNoise W (fun _ => ((0 : ℝ≥0) : WithTop ℝ≥0))) = path := by
    funext x i
    dsimp only [testedWienerPath, path]
    rw [shiftNoise_apply_of_eq_coe (τ := fun _ => ((0 : ℝ≥0) : WithTop ℝ≥0))
      (ω := x) rfl]
    simp [hW.zero x]
  have hInd : Indep obs.1 (𝓕 0) P := by
    have h := hW.indep_testedWienerPath_shiftNoise (isStoppingTime_const 𝓕 0)
      (ae_of_all P fun _ => WithTop.coe_ne_top)
    simpa only [hZero, IsStoppingTime.measurableSpace_const, obs] using h
  -- Evaluate the original tested path at each recursively selected restart time.
  let stepInput (s : ℝ≥0) (b : RestartState S ϰ a ε δ γ₀) (x : Ω) :
      Input S ϰ a ε δ γ₀ :=
    (b, fun j => timeEval j.2.1 j.2.2 (s + j.1, path x) -
      timeEval j.2.1 j.2.2 (s, path x))
  have hInput {s : Ω → ℝ≥0} {b : Ω → RestartState S ϰ a ε δ γ₀}
      (hs : Measurable[obs.1] s) (hb : Measurable[obs.1] b) :
      Measurable[obs.1] (fun x => stepInput (s x) (b x) x) := by
    have hEval (j : ℝ≥0 × testFunctions × Noise) {d : Ω → ℝ≥0}
        (hd : Measurable[obs.1] d) :
        Measurable[obs.1] (fun x => timeEval j.2.1 j.2.2 (d x, path x)) :=
      (measurable_timeEval _ _).comp (hd.prodMk hPath)
    have hp : Measurable[obs.1] (fun x (j : ℝ≥0 × testFunctions × Noise) =>
        timeEval j.2.1 j.2.2 (s x + j.1, path x) -
        timeEval j.2.1 j.2.2 (s x, path x)) := by
      let : MeasurableSpace Ω := obs.1
      exact Measurable.of_eval fun j => (hEval j (hs.add_const j.1)).sub (hEval j hs)
    exact hb.prodMk hp
  let advance (f : Ω → ℝ≥0 × RestartState S ϰ a ε δ γ₀) (x : Ω) :=
      let p := f x
      let i := stepInput p.1 p.2 x
      (p.1 + D'.base.duration i, D'.next i)
  let chain : ℕ → Ω → ℝ≥0 × RestartState S ϰ a ε δ γ₀ :=
    Nat.rec (fun _ => (0, b₀)) (fun _ f => advance f)
  let i (m : ℕ) (x : Ω) := stepInput (chain m x).1 (chain m x).2 x
  have hChain (m : ℕ) : Measurable[obs.1] (chain m) := by
    induction m with
    | zero => exact measurable_const
    | succ m hm =>
      have hi := hInput hm.fst hm.snd
      exact (hm.fst.add (hMap.1.comp hi)).prodMk (hMap.2.1.comp hi)
  have hChainEq : ∀ m, ∀ᵐ x ∂P, (chain m x).1 = (R.t m x).untopD 0 ∧
      (chain m x).2 = R.state m x := by
    intro m
    induction m with
    | zero => exact ae_of_all P fun x => by simp [chain, hRun.1, hRun.2.1]
    | succ m hm =>
      filter_upwards [hm, clock_ne_top hRun m,
        uniform_selector_agreement hbase hlarge hW hMod hParams hRun m] with x hx hfin hnext
      have hs : R.t m x = ((chain m x).1 : WithTop ℝ≥0) := by
        obtain ⟨s, he⟩ := WithTop.ne_top_iff_exists.mp hfin
        rw [← he, WithTop.untopD_coe] at hx
        rw [hx.1, he]
      have heq : i m x = R.runInput W m x := by
        unfold i stepInput ModifiedRun.runInput restartInput
        refine Prod.ext hx.2 (funext fun j => ?_)
        dsimp only
        have hc : Continuous fun s : ℝ≥0 => path x (s, j.2.1, j.2.2) :=
          (hW.continuous x j.2.1).inner continuous_const
        rw [timeEval_eq_of_continuous _ _ _ _ hc, timeEval_eq_of_continuous _ _ _ _ hc]
        simp only [path, testedWienerPath, shiftNoise_apply_of_eq_coe hs, NNReal.coe_add,
          LinearMap.sub_apply, inner_sub_left]
      constructor
      · rw [hRun.2.2.1, hs, ← WithTop.coe_add, WithTop.untopD_coe]
        change (chain m x).1 + D'.base.duration (i m x) =
          (chain m x).1 + D.base.duration (R.runInput W m x)
        rw [hbase, heq]
      · exact (congrArg D'.next heq).trans hnext.symm
  let τ : ℕ → Ω → ℝ
    | 0 => fun _ => 0
    | m + 1 => fun x => D'.base.duration (i m x)
  have hτ (m : ℕ) : Measurable[obs.1] (τ (m + 1)) :=
    (hMap.1.comp (hInput (hChain m).fst (hChain m).snd)).coe_nnreal_real
  have hClockEq : ∀ᵐ x ∂P, ∀ m, τ (m + 1) x = R.τ D W (m + 1) x := by
    rw [ae_all_iff]
    intro m
    filter_upwards [hChainEq m, hChainEq (m + 1), clock_ne_top hRun m] with x hx hx' hfin
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hfin
    have ht := hRun.2.2.1 m x
    rw [← hs, ← WithTop.coe_add] at ht
    rw [ht, WithTop.untopD_coe] at hx'
    rw [← hs, WithTop.untopD_coe] at hx
    have he : (chain m x).1 + D'.base.duration (i m x) = s + R.τNN D W (m + 1) x := hx'.1
    rw [hx.1] at he
    exact congrArg NNReal.toReal (add_left_cancel he)
  let energy (m : ℕ) (x : Ω) := covEnergy S (rOf ϰ) k.γ₁ 3
    (chain m x).2.val.1.Aplus (chain m x).2.val.1.Hplus
  have hEnergy (m : ℕ) : Measurable[obs.1] (energy m) := by
    borelize Conn V
    have hState : Measurable (fun b : RestartState S ϰ a ε δ γ₀ =>
        (b.val.2, b.val.1.Aplus, b.val.1.Hplus, (fun φ => b.val.1.Aminus φ),
          (fun φ => b.val.1.Hminus φ))) := Measurable.of_comap_le le_rfl
    have hm := hState.comp (hChain m).snd
    let : MeasurableSpace Ω := obs.1
    exact measurable_ordinaryEndpointEnergy_internal S (rOf ϰ) k.γ₁
      (fun x => (chain m x).2.val.1) (fun x => (chain m x).2.property.2.1)
      (fun x => continuous_of_continuous_comp_torusProj (chain m x).2.property.2.2.1.continuous)
      (fun y => ⟨(measurable_pi_apply y).comp hm.snd.fst,
        (measurable_pi_apply y).comp hm.snd.snd.fst⟩)
  let f x := energy (crossingIndex τ t x + 1) x ^ r
  have hf : Measurable[obs.1] f :=
    (uniform_measurable_at_index ((uniform_crossing_measurable hτ t).add_const 1)
      hEnergy).pow_const r
  have he : f =ᵐ[P] (fun x => R.XENN k (R.crossing D W t x + 1) x ^ r) := by
    have hS := ae_all_iff.2 (fun m => hChainEq m)
    filter_upwards [hClockEq, hS] with x hx hS
    have hindex : crossingIndex τ t x = R.crossing D W t x := by
      unfold crossingIndex ModifiedRun.crossing
      simp only [hx, crossingIndex]
    simp only [f, hindex, energy, (hS _).2, ModifiedRun.XENN]
  rw [lintegral_congr_ae he.symm]
  exact (uniform_condLExp_independent obs.property (𝓕.le 0) hInd hf).trans (condLExp_congr_ae he)

private theorem uniform_drift_constant {ϰ γ₀ γ₁ δ ε : ℝ} (S : YMHSetting n 𝔤 V)
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hParams : Proofs.IterationParameterBounds γ₀ γ₁ a ϰ) :
    ∃ J > (0 : ℝ), ∀ b : RestartState S ϰ a ε δ γ₀,
      let T := (stateCap S ϰ a ε δ γ₀ b : ℝ)
      let X := (covEnergy S (rOf ϰ) γ₁ 3 b.val.1.Aplus b.val.1.Hplus).toReal
      0 < T → Real.sqrt X / Real.log X ≤ J * T⁻¹ := by
  let q := rOf ϰ
  let v := ((volume : Measure Torus2) univ ^
    (1 / (4 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal q).toReal)).toReal
  let C := v ^ (γ₁ / 2) + 1 + Real.sqrt 10
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  refine ⟨1 + C / Real.log 10, by positivity, ?_⟩
  intro b T X hT
  let A := b.val.1.Aplus
  let H := b.val.1.Hplus
  let F₀ := eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume
  let U₀ := eLpNorm H 4 volume
  let Z₀ := eLpNorm H (ENNReal.ofReal q) volume
  let F := F₀.toReal
  let U := U₀.toReal
  let Z := Z₀.toReal
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hU : 0 ≤ U := ENNReal.toReal_nonneg
  have hZ : 0 ≤ Z := ENNReal.toReal_nonneg
  have hγ₁ : 0 ≤ γ₁ := by linarith [hParams.gammaOne_gt]
  have hγ₀ : 0 < γ₀ := by linarith [hParams.gammaZero_gt]
  have hγhalf : γ₁ / 2 ≤ γ₀ := by
    have hr := one_div_nonneg.mpr (by linarith [hParams.r_ge_four] : 0 ≤ rOf ϰ)
    linarith [hParams.regular_smallness_gain, hParams.a_pos, hParams.gammaZero_gt]
  have hH : Continuous H := continuous_of_continuous_comp_torusProj b.property.2.2.1.continuous
  have hHfin (p : ℝ≥0∞) : eLpNorm H p volume ≠ ⊤ :=
    (hH.memLp_of_hasCompactSupport (.of_compactSpace _)).eLpNorm_ne_top
  have hFfin : F₀ ≠ ⊤ :=
    (eLpNorm_twoFormNorm_curvature_lt_top S (b.property.2.1.of_le (by simp))).ne
  have hFFin : F₀ ^ (2 : ℕ) ≠ ⊤ := ENNReal.pow_ne_top hFfin
  have hUFin : U₀ ^ γ₁ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hγ₁ (hHfin _)
  have hZFin : Z₀ ^ (3 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hHfin _)
  have hX : X = F ^ 2 + U ^ γ₁ + Z ^ (3 : ℝ) + 10 := by
    change (F₀ ^ (2 : ℕ) + U₀ ^ γ₁ + Z₀ ^ (3 : ℝ) + 10).toReal = _
    have hf := ENNReal.add_ne_top.mpr ⟨hFFin, hUFin⟩
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hf, hZFin⟩) (by simp),
      ENNReal.toReal_add hf hZFin, ENNReal.toReal_add hFFin hUFin, ENNReal.toReal_pow,
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat]
  have hX₁₀ : 10 ≤ X := by
    rw [hX]
    exact le_add_of_nonneg_left (by positivity)
  have hlog : Real.log 10 ≤ Real.log X := Real.log_le_log (by norm_num) hX₁₀
  have hlogX := hlog10.trans_le hlog
  have hT₁ : T ≤ (timeScale1 S ε δ q γ₀ A H).toReal :=
    forecast_cap_timeScale1_internal S A H b.val.2
  have hTle : T ≤ 1 := by
    have hL : (1 : ℝ) ≤ (b.val.2 : ℝ) := by exact_mod_cast b.property.1
    exact (forecast_stateCap_le_inv_index_internal S b).trans (inv_le_one_of_one_le₀ hL)
  have hTF : T * F ≤ Real.log X := by
    by_cases hf : F₀ = 0
    · simp [F, hf, hlogX.le]
    · have hfpos : 0 < F := ENNReal.toReal_pos hf hFfin
      have hFin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ q γ₀ A H)
      have hc : ENNReal.ofReal T ≤ ENNReal.ofReal (ε * F⁻¹ * Real.log (max F 2)) := by
        refine (ENNReal.ofReal_le_ofReal hT₁).trans ?_
        rw [ENNReal.ofReal_toReal hFin]
        unfold timeScale1
        exact (min_le_left _ _).trans_eq (ite_eq_right hf)
      have hmax : 1 ≤ max F 2 := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _)
      have hlogF := Real.log_nonneg hmax
      have hfX : F ≤ X := by
        rw [hX]
        nlinarith only [sq_nonneg (F - 1 / 2), Real.rpow_nonneg hU γ₁,
          Real.rpow_nonneg hZ (3 : ℝ)]
      calc
        _ ≤ (ε * F⁻¹ * Real.log (max F 2)) * F :=
          mul_le_mul_of_nonneg_right
            ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hε.1.le
              (inv_nonneg.mpr hF)) hlogF)).mp hc) hF
        _ = ε * Real.log (max F 2) := by field_simp
        _ ≤ Real.log (max F 2) := mul_le_of_le_one_left hlogF hε.2
        _ ≤ _ := Real.log_le_log (zero_lt_one.trans_le hmax) (max_le hfX (by linarith))
  have hZbound : Z ≤ T ^ (-γ₀⁻¹) :=
    ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hT.le _)
      (AdmissibleRestart.eLpNorm_le_of_le_timeScale1 S hγ₀ hT hT₁)
  have hUv : U ≤ v * Z := by
    have hq : (4 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal hParams.r_ge_four
    have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume) hq hH.aestronglyMeasurable
    have hvol := ENNReal.rpow_ne_top_of_nonneg
      (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
        (by simpa [ENNReal.toReal_ofReal (by linarith [hParams.r_ge_four] : 0 ≤ q)] using
          hParams.r_ge_four))) (measure_ne_top (volume : Measure Torus2) univ)
    have hVol : ((volume : Measure Torus2) univ ^
        (1 / (4 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal q).toReal)) ≠ ⊤ := by
      have hq₀ : 0 ≤ q := by linarith [hParams.r_ge_four]
      simpa only [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hq₀] using hvol
    have hFin : (Z₀ * (volume : Measure Torus2) univ ^
        (1 / (4 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal q).toReal)) ≠ ⊤ :=
      ENNReal.mul_ne_top (hHfin _) hVol
    exact (ENNReal.toReal_mono hFin hh).trans_eq
      (by rw [ENNReal.toReal_mul, mul_comm])
  have hzPow (e : ℝ) (he : 0 ≤ e) (he' : e ≤ γ₀) : T * Z ^ e ≤ 1 := by
    have hPow := Real.rpow_le_rpow hZ hZbound he
    rw [← Real.rpow_mul hT.le] at hPow
    have hExp : -1 ≤ -γ₀⁻¹ * e := by
      rw [neg_mul, ← div_eq_inv_mul, neg_le_neg_iff]
      exact (div_le_one hγ₀).2 he'
    have heq : T * T ^ (-1 : ℝ) = 1 := by rw [Real.rpow_neg_one, mul_inv_cancel₀ hT.ne']
    exact (mul_le_mul_of_nonneg_left (hPow.trans
      (Real.rpow_le_rpow_of_exponent_ge hT hTle hExp)) hT.le).trans_eq heq
  have hTU : T * U ^ (γ₁ / 2) ≤ v ^ (γ₁ / 2) := by
    have hh := Real.rpow_le_rpow hU hUv (by positivity : 0 ≤ γ₁ / 2)
    rw [Real.mul_rpow ENNReal.toReal_nonneg hZ] at hh
    refine (mul_le_mul_of_nonneg_left hh hT.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (hzPow _ (by positivity) hγhalf)
  have hTZ := hzPow (3 / 2) (by norm_num) (by linarith [hParams.gammaZero_gt])
  have hSqrt : Real.sqrt X ≤ F + U ^ (γ₁ / 2) + Z ^ (3 / 2 : ℝ) + Real.sqrt 10 := by
    have hU₂ : (U ^ (γ₁ / 2)) ^ 2 = U ^ γ₁ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hU]; congr 1; push_cast; ring
    have hZ₂ : (Z ^ (3 / 2 : ℝ)) ^ 2 = Z ^ (3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hZ]; norm_num
    calc
      _ ≤ Real.sqrt ((F + U ^ (γ₁ / 2) + Z ^ (3 / 2 : ℝ) + Real.sqrt 10) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have h10 : (10 : ℝ) = (Real.sqrt 10) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
        conv_lhs => rw [hX, ← hU₂, ← hZ₂, h10]
        have h₁ := Real.rpow_nonneg hU (γ₁ / 2)
        have h₂ := Real.rpow_nonneg hZ (3 / 2)
        have h₃ := Real.sqrt_nonneg 10
        nlinarith only [mul_nonneg hF h₁, mul_nonneg hF h₂, mul_nonneg hF h₃,
          mul_nonneg h₁ h₂, mul_nonneg h₁ h₃, mul_nonneg h₂ h₃]
      _ = _ := Real.sqrt_sq (by positivity)
  have hTotal := mul_le_mul_of_nonneg_left hSqrt hT.le
  simp only [mul_add] at hTotal
  have hBound : T * Real.sqrt X ≤ Real.log X + C := by
    dsimp only [C]
    linarith only [hTotal, hTF, hTU, hTZ, mul_le_of_le_one_left (Real.sqrt_nonneg 10) hTle]
  rw [div_le_iff₀ hlogX, mul_comm (1 + C / Real.log 10), mul_assoc]
  apply (le_inv_mul_iff₀ hT).2
  refine hBound.trans ?_
  rw [add_mul, one_mul]
  exact add_le_add_right (by
    calc
      C = (C / Real.log 10) * Real.log 10 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (div_nonneg hC hlog10.le)) _

private theorem uniform_cap_power_bound {X L T q A J : ℝ}
    (hX : 0 ≤ X) (hL : 0 ≤ L) (hT : 0 ≤ T) (hq : 0 ≤ q)
    (hA : 0 ≤ A) (hJ : 0 ≤ J) (hInv : T⁻¹ ≤ A * (1 + X + L)) :
    T ^ (-q) + J ≤ ((3 * A) ^ q + J) * (1 + X ^ q + L ^ q) := by
  let U := max 1 (max X L)
  have hU : 1 ≤ U := le_max_left _ _
  have hXU : X ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hLU : L ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hXp := Real.rpow_nonneg hX q
  have hLp := Real.rpow_nonneg hL q
  have hp : U ^ q ≤ 1 + X ^ q + L ^ q := by
    rcases le_total X L with h | h
    · dsimp only [U]
      rw [max_eq_right h]
      rcases le_total (1 : ℝ) L with hl | hl
      · rw [max_eq_right hl]; linarith
      · rw [max_eq_left hl, Real.one_rpow]; linarith
    · dsimp only [U]
      rw [max_eq_left h]
      rcases le_total (1 : ℝ) X with hx | hx
      · rw [max_eq_right hx]; linarith
      · rw [max_eq_left hx, Real.one_rpow]; linarith
  rw [Real.rpow_neg hT, ← Real.inv_rpow hT]
  calc
    _ ≤ ((3 * A) * U) ^ q + J := by
      apply add_le_add_left
      apply Real.rpow_le_rpow (inv_nonneg.mpr hT) _ hq
      calc
        T⁻¹ ≤ A * (1 + X + L) := hInv
        _ ≤ A * (3 * U) := mul_le_mul_of_nonneg_left (by linarith) hA
        _ = _ := by ring
    _ ≤ _ := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 3 * A) hU₀, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg (by positivity) _))
        (le_mul_of_one_le_right hJ (by linarith))

private theorem uniform_inverse_tower [IsProbabilityMeasure P]
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R) (hγ : 0 ≤ k.γ₁)
    {A J M q : ℝ} (hA : 0 ≤ A) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hq : 1 ≤ q)
    (hInv : ∀ j x, (R.T (j + 1) x)⁻¹ ≤ A * (1 + R.X k j x + R.L j x))
    (hMom : ∀ j, condLExp (R.G j) P (fun x => ENNReal.ofReal (R.τ D W (j + 1) x ^ (-q)))
      ≤ᵐ[P] fun x => ENNReal.ofReal (R.T (j + 1) x ^ (-q) + J))
    (hLevel : ∀ j, condMoment P (R.G j) q (R.L (j + 1)) ≤ᵐ[P] fun x =>
      ENNReal.ofReal M * condMoment P (R.G j) (q / 10) (R.X k (j + 1)) x + ENNReal.ofReal M)
    (m : ℕ) :
    let B := ((3 * A) ^ q + J) * (1 + M)
    condLExp (R.G m) P (fun x => ENNReal.ofReal (R.τ D W (m + 2) x ^ (-q))) ≤ᵐ[P]
      fun x => condLExp (R.G m) P (fun ω => ENNReal.ofReal (R.X k (m + 1) ω ^ (2 * q))) x +
        ENNReal.ofReal (B + B ^ 2) := by
  dsimp only
  let j := m + 1
  let X := R.X k j
  let L := R.L j
  let H := (3 * A) ^ q + J
  let B := H * (1 + M)
  have hq₀ := zero_le_one.trans hq
  have hH : 0 ≤ H := add_nonneg (Real.rpow_nonneg (by positivity) _) hJ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hXm : Measurable[mΩ] X := (hRun.2.2.1 j).2.ennreal_toReal.mono (R.G.le j) le_rfl
  have hLevelMeas : Measurable (fun b : RestartState S ϰ a ε δ γ₀ => b.val.2) := by
    let : MeasurableSpace (OneFormVal 𝔤) := borel _
    let : MeasurableSpace V := borel _
    let coords (b : RestartState S ϰ a ε δ γ₀) :=
      (b.val.2, b.val.1.Aplus, b.val.1.Hplus,
        (fun φ : testFunctions => b.val.1.Aminus φ), (fun φ : testFunctions => b.val.1.Hminus φ))
    exact measurable_fst.comp (show Measurable coords from Measurable.of_comap_le le_rfl)
  have hLm : Measurable[mΩ] L :=
    (measurable_of_countable (f := fun i : ℕ => (i : ℝ))).comp
      ((hLevelMeas.comp (hRun.1.2.2.2.1 j).1).mono (R.G.le j) le_rfl)
  have hL₀ (x : Ω) : 0 ≤ L x := by
    change 0 ≤ ((R.state j x).val.2 : ℝ)
    exact Nat.cast_nonneg _
  have hX₀ (x : Ω) : 0 ≤ X x := ENNReal.toReal_nonneg
  let Xq x := ENNReal.ofReal (X x ^ q)
  let Lq x := ENNReal.ofReal (L x ^ q)
  have hXq : AEMeasurable Xq P := (hXm.pow_const q).ennreal_ofReal.aemeasurable
  have hLq : AEMeasurable Lq P := (hLm.pow_const q).ennreal_ofReal.aemeasurable
  have hLevel' : condLExp (R.G m) P Lq ≤ᵐ[P]
      fun x => ENNReal.ofReal M * condLExp (R.G m) P Xq x + ENNReal.ofReal M := by
    have hPow : (fun x => ENNReal.ofReal (X x) ^ (q / 10)) ≤ᵐ[P] Xq := by
      filter_upwards [uniform_X_lower (P := P) (R := R) hγ j] with x hx
      rw [ENNReal.ofReal_rpow_of_nonneg (hX₀ x) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X x)
        (by linarith))
    have he : (fun x => ENNReal.ofReal (L x) ^ q) = Lq :=
      funext fun x => ENNReal.ofReal_rpow_of_nonneg (hL₀ x) hq₀
    have h := hLevel m
    unfold condMoment at h
    rw [he] at h
    exact h.trans ((condLExp_mono (mΩ := R.G m) hPow).mono fun _ hx =>
      add_le_add_left (mul_le_mul_right hx _) _)
  have hDom : condLExp (R.G j) P
      (fun x => ENNReal.ofReal (R.τ D W (m + 2) x ^ (-q))) ≤ᵐ[P]
      fun x => ENNReal.ofReal H * (1 + Xq x + Lq x) := by
    refine (hMom j).trans (ae_of_all P fun x => ?_)
    have hb := uniform_cap_power_bound (hX₀ x) (hL₀ x) (NNReal.coe_nonneg (R.TNN (j+1) x))
      hq₀ hA hJ (hInv j x)
    refine (ENNReal.ofReal_le_ofReal hb).trans_eq ?_
    rw [ENNReal.ofReal_mul hH, ENNReal.ofReal_add
        (add_nonneg zero_le_one (Real.rpow_nonneg (hX₀ x) _)) (Real.rpow_nonneg (hL₀ x) _),
      ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (hX₀ x) _), ENNReal.ofReal_one]
  have hSum : condLExp (R.G m) P (fun x => 1 + Xq x + Lq x) =ᵐ[P]
      fun x => 1 + condLExp (R.G m) P Xq x + condLExp (R.G m) P Lq x := by
    refine (condLExp_add_right (fun x => 1 + Xq x) hLq).trans ?_
    have hh := condLExp_add_left (mΩ := R.G m) Xq
      (aemeasurable_const : AEMeasurable (fun _ : Ω => (1 : ℝ≥0∞)) P)
    rw [condLExp_const (R.G.le m) P 1] at hh
    exact hh.mono fun x hx => congrArg (· + condLExp (R.G m) P Lq x) hx
  have hMul : condLExp (R.G m) P (fun x => ENNReal.ofReal H * (1 + Xq x + Lq x)) =ᵐ[P]
      fun x => ENNReal.ofReal H * (1 + condLExp (R.G m) P Xq x + condLExp (R.G m) P Lq x) := by
    refine (condLExp_smul (mΩ := R.G m) _ ((aemeasurable_const.add hXq).add hLq)
      (ENNReal.ofReal H)).trans ?_
    exact hSum.mono fun x hx => congrArg (ENNReal.ofReal H * ·) hx
  have hBound : condLExp (R.G m) P (fun x => ENNReal.ofReal H * (1 + Xq x + Lq x)) ≤ᵐ[P]
      fun x => condLExp (R.G m) P (fun x => ENNReal.ofReal B * (1 + Xq x)) x := by
    have hh : condLExp (R.G m) P (fun x => ENNReal.ofReal B * (1 + Xq x)) =ᵐ[P]
        fun x => ENNReal.ofReal B * (1 + condLExp (R.G m) P Xq x) := by
      refine (condLExp_smul (mΩ := R.G m) _ (aemeasurable_const.add hXq) _).trans ?_
      have hc := condLExp_add_left (mΩ := R.G m) Xq
        (aemeasurable_const : AEMeasurable (fun _ : Ω => (1 : ℝ≥0∞)) P)
      rw [condLExp_const (R.G.le m) P 1] at hc
      exact hc.mono fun x hx => congrArg (ENNReal.ofReal B * ·) hx
    filter_upwards [hMul, hLevel', hh] with x hm hl hh
    rw [hm, hh]
    refine (mul_le_mul_right (add_le_add_right hl _) _).trans_eq ?_
    rw [show ENNReal.ofReal B = ENNReal.ofReal H * (1 + ENNReal.ofReal M) by
      rw [show B = H * (1 + M) from rfl, ENNReal.ofReal_mul hH,
        ENNReal.ofReal_add zero_le_one hM, ENNReal.ofReal_one]]
    simp only [mul_assoc, add_mul, mul_add, mul_one]
    simp only [add_assoc, add_left_comm, add_comm]
  have hYoung : (fun x => ENNReal.ofReal B * (1 + Xq x)) ≤ᵐ[P]
      fun x => ENNReal.ofReal (X x ^ (2 * q)) + ENNReal.ofReal (B + B ^ 2) := by
    refine ae_of_all P fun x => ?_
    dsimp only [Xq]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (hX₀ x) _),
      ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_add (Real.rpow_nonneg (hX₀ x) _) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [show 2 * q = q * (2 : ℕ) by push_cast; ring, Real.rpow_mul (hX₀ x), Real.rpow_natCast]
    nlinarith only [sq_nonneg (X x ^ q - B / 2)]
  have hAmeas : AEMeasurable (fun x => ENNReal.ofReal (X x ^ (2 * q))) P :=
    (hXm.pow_const _).ennreal_ofReal.aemeasurable
  refine (condLExp_condLExp_of_le (R.G.mono (Nat.le_succ m)) (R.G.le j) _).symm.le.trans ?_
  refine (condLExp_mono hDom).trans (hBound.trans ((condLExp_mono hYoung).trans ?_))
  refine (condLExp_add_left (mΩ := R.G m) _ hAmeas).le.trans ?_
  rw [condLExp_const (R.G.le m) P]
  exact Filter.EventuallyLE.rfl

private theorem uniform_moment_reduction {ϰ a ε δ γ₀ : ℝ} {k : Coefficients}
    {J K₀ : ℝ} {Cmain : ℝ → ℝ} (Xinv : ℝ → ℝ) (hJ : 0 < J)
    (hChange : 0 < k.Cchange) (hγ : 0 ≤ k.γ₁) (r : ℝ) (hr : 1 ≤ r) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
      {D : ModifiedData S ϰ a ε δ γ₀} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
      {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)} {χ ρ : ℝ → ℝ}
      {b₀ : RestartState S ϰ a ε δ γ₀} {L₀ : ℝ}, 1 ≤ L₀ →
      IsModifiedRun D k χ ρ P 𝓕 W b₀ R → MainAt k R P L₀ K₀ Cmain →
      (∀ m, ∀ᵐ x ∂P, Real.sqrt (R.X k m x) / Real.log (R.X k m x) ≤
        J * (R.T (m + 1) x)⁻¹) →
      (∀ (q : ℝ), 1 ≤ q → ∀ m,
        condLExp (R.G m) P (fun x => ENNReal.ofReal (R.τ D W (m + 2) x ^ (-q))) ≤ᵐ[P]
          fun x => condLExp (R.G m) P (fun ω => ENNReal.ofReal (R.X k (m + 1) ω ^ (2 * q))) x +
            ENNReal.ofReal (Xinv q)) →
      (∀ t > 0, (fun _ => ∫⁻ y, R.XENN k (R.crossing D W t y + 1) y ^ r ∂P) =ᵐ[P]
        condLExp (𝓕 0) P (fun x => R.XENN k (R.crossing D W t x + 1) x ^ r)) →
      (∀ t > (0 : ℝ), ∀ᵐ x ∂P, ∃ m : ℕ, 1 ≤ m ∧ t ≤ R.tReal m x) ∧
      ∃ (Zn : ℕ → Ω → ℝ≥0∞) (Zt : ℝ → Ω → ℝ≥0∞),
        (∀ m, AEMeasurable (R.XENN k m) P ∧ Measurable[𝓕 0] (Zn m) ∧
          Zn m =ᵐ[P] condLExp (𝓕 0) P (fun x => R.XENN k m x ^ r)) ∧
        (∀ t > 0, AEMeasurable (fun x => R.XENN k (R.crossing D W t x + 1) x) P ∧
          Measurable[𝓕 0] (Zt t) ∧
          Zt t =ᵐ[P] condLExp (𝓕 0) P (fun x => R.XENN k (R.crossing D W t x + 1) x ^ r)) ∧
        ∀ᵐ x ∂P,
          let B := ENNReal.ofReal C * (R.XENN k 0 x ^ (4 * r) + ENNReal.ofReal L₀ ^ (4 * r))
          (⨆ m, Zn m x) ≤ B ∧ limsup (fun m => Zn m x) atTop ≤ ENNReal.ofReal C ∧
          (⨆ t > 0, Zt t x) ≤ B ∧ limsup (fun t => Zt t x) atTop ≤ ENNReal.ofReal C := by
  let q₁ := max (r / 2) 1
  let q₂ := 2 * q₁
  let p := max (r + 1 / 2) q₂ + 1
  let c := min 1 (3 * k.Cchange / J)
  let K := max 1 (max K₀ (max (Cmain p) (Xinv q₁)))
  let M := max 1 (Cmain p)
  have hq₁ : 1 ≤ q₁ := le_max_right _ _
  have hq₀ := zero_lt_one.trans_le hq₁
  have hp : r + 1 / 2 < p := by dsimp [p]; linarith [le_max_left (r + 1 / 2) q₂]
  have hp₀ : 0 < p := by linarith
  have hq₂ : q₂ ≤ p := by dsimp [p]; linarith [le_max_right (r + 1 / 2) q₂]
  have hc : 0 < c := lt_min zero_lt_one (by positivity)
  have hK : 1 ≤ K := le_max_left _ _
  have hM : 1 ≤ M := le_max_left _ _
  have hr₀ := zero_le_one.trans hr
  obtain ⟨Cd, hd⟩ := x_supermartingale_bound.{uLaw} (2 / 3) c p r K hr hp (by norm_num)
    (by norm_num) hc hK
  obtain ⟨Ct, η, hη, ht⟩ := stopping_time_moment_bound.{uLaw} (2 / 3) c p r K q₁ q₂ hr hp
    (by norm_num) (by norm_num) hc hK hq₀ (by dsimp [q₂]; positivity) hq₂
  let C := (max 1 (max Cd Ct)) * (2 + (2 * M) ^ r)
  have hC : 0 < C := mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (by positivity)
  have hC₀ : max Cd Ct ≤ C :=
    (le_max_right 1 (max Cd Ct)).trans
      (le_mul_of_one_le_right (by positivity)
        (by linarith [Real.rpow_nonneg (show 0 ≤ 2 * M by linarith) r]))
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P hProb 𝓕 D R W χ ρ b₀ L₀ hL₀ hRun hMain hDrift hInv hCrossConst
  obtain ⟨_, hCp, Ybase, hYbase, hKrec, hKfluct, hKinit⟩ := hMain
  let X := R.X k
  let Xinit := (covEnergy S (rOf ϰ) k.γ₁ 3 b₀.val.1.Aplus b₀.val.1.Hplus).toReal
  let Yinit := M * (Xinit ^ (4 : ℝ) + L₀ ^ (4 : ℝ))
  let D₀ x := Real.sqrt (X 0 x) / Real.log (X 0 x)
  let Dr : ℕ → Ω → ℝ
    | 0 => D₀
    | m + 1 => fun x => 3 * k.Cchange * (R.T (m + 2) x)⁻¹
  let Y : ℕ → Ω → ℝ
    | 0 => fun _ => Yinit
    | 1 => fun x => X 1 x - X 0 x + D₀ x
    | m + 2 => Ybase (m + 2)
  have hXinit (x : Ω) : X 0 x = Xinit := by
    simp only [X, Xinit, ModifiedRun.X, ModifiedRun.XENN, hRun.1.2.1]
  have hXinit₀ : 0 ≤ Xinit := ENNReal.toReal_nonneg
  have hYinit : 0 ≤ Yinit := by dsimp [Yinit]; positivity
  have hX (m : ℕ) : Measurable[R.G m] (X m) := (hRun.2.2.1 m).2.ennreal_toReal
  have hD₀ : Measurable[R.G 0] D₀ := ((Real.continuous_sqrt.measurable.comp (hX 0)).div
    ((hX 0).log))
  have hD (m : ℕ) : Measurable[R.G m] (Dr m) := by
    cases m with
    | zero => exact hD₀
    | succ m =>
      exact measurable_const.mul ((hRun.1.2.2.2.1 (m + 1)).2.1.coe_nnreal_real.inv)
  have hY (m : ℕ) : Measurable[R.G m] (Y m) := by
    cases m with
    | zero => exact measurable_const
    | succ m =>
      cases m with
      | zero =>
        have h := R.G.mono (Nat.zero_le 1)
        exact ((hX 1).sub ((hX 0).mono h le_rfl)).add (hD₀.mono h le_rfl)
      | succ m => exact hYbase (m + 1) (by omega)
  have hX10 : ∀ᵐ x ∂P, ∀ m, 10 ≤ X m x :=
    ae_all_iff.2 (uniform_X_lower (R := R) hγ)
  have hrec : ∀ᵐ x ∂P, ∀ m, X (m + 1) x ≤ X m x - Dr m x + Y (m + 1) x + K := by
    rw [ae_all_iff]
    intro m
    cases m with
    | zero => exact ae_of_all P fun x => by dsimp [Dr, Y]; linarith
    | succ m =>
      exact (hKrec m).mono fun x hx =>
        hx.trans (add_le_add_right ((le_max_left K₀ _).trans (le_max_right 1 _)) _)
  have hdec : ∀ᵐ x ∂P, ∀ m, c * Real.sqrt (X m x) / Real.log (X m x) ≤ Dr m x := by
    rw [ae_all_iff]
    intro m
    filter_upwards [hX10, hDrift m] with x hx hh
    have hlog : 0 ≤ Real.log (X m x) := Real.log_nonneg (by linarith [hx m])
    rw [mul_div_assoc]
    cases m with
    | zero =>
      exact mul_le_of_le_one_left (div_nonneg (Real.sqrt_nonneg _) hlog) (min_le_left _ _)
    | succ m =>
      calc
        _ ≤ c * (J * (R.T (m + 2) x)⁻¹) := mul_le_mul_of_nonneg_left hh hc.le
        _ = (c * J) * (R.T (m + 2) x)⁻¹ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((le_div_iff₀ hJ).1 (min_le_right _ _)) (inv_nonneg.mpr (NNReal.coe_nonneg _))
  have hfluct (m : ℕ) : condLExp (R.G m) P
      (fun x => ENNReal.ofReal (Y (m + 2) x - (2 / 3 : ℝ) * Dr (m + 1) x) ^ p)
      ≤ᵐ[P] fun _ => ENNReal.ofReal K := by
    have he : ∀ x, (2 / 3 : ℝ) * Dr (m + 1) x = 2 * k.Cchange * (R.T (m + 2) x)⁻¹ := by
      intro x; simp only [Dr]; ring
    simp only [Y, he]
    exact (hKfluct m p (by linarith)).mono fun _ hx =>
      hx.trans (ENNReal.ofReal_le_ofReal (le_max_right 1 _ |>.trans'
        ((le_max_left (Cmain p) _).trans (le_max_right K₀ _))))
  have hInit : condLExp (R.G 0) P (fun x => ENNReal.ofReal (Y 1 x - (2 / 3 : ℝ) * Dr 0 x) ^ p)
      ≤ᵐ[P] fun _ => ENNReal.ofReal Yinit ^ p := by
    have hG := uniform_G_zero hRun.1
    have hh := hKinit p (by linarith : 1 ≤ p)
    rw [← hG] at hh
    have hdom : (fun x => ENNReal.ofReal (Y 1 x - (2 / 3 : ℝ) * Dr 0 x) ^ p) ≤ᵐ[P]
        (fun x => R.XENN k 1 x ^ p) := by
      filter_upwards [hX10, uniform_X_moment_eq (R := R) hγ p hp₀.le] with x hx he
      rw [← he 1, ← ENNReal.ofReal_rpow_of_nonneg
        (show 0 ≤ R.X k 1 x from ENNReal.toReal_nonneg) hp₀.le]
      apply ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hp₀.le
      have hlog : 1 ≤ Real.log (X 0 x) := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1)
          (Real.exp_one_lt_three.le.trans (by linarith [hx 0]))
      have hs : Real.sqrt (X 0 x) ≤ X 0 x := Real.sqrt_le_self_iff.2 (Or.inr (by linarith [hx 0]))
      have hd₀ : D₀ x ≤ X 0 x := (div_le_self (Real.sqrt_nonneg _) hlog).trans hs
      have hd₀₀ : 0 ≤ D₀ x := div_nonneg (Real.sqrt_nonneg _) (by linarith)
      dsimp only [Y, Dr]
      linarith
    refine (condLExp_mono hdom).trans ?_
    filter_upwards [hh, uniform_X_moment_eq (R := R) hγ (4 * p) (by positivity)] with x hx he
    refine hx.trans ?_
    have hM₀ : 0 ≤ M := by linarith
    have hMp : Cmain p ≤ M ^ p := (le_max_right 1 _).trans
      ((Real.rpow_one M).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hM (by linarith)))
    have h4 (u : ℝ) (hu : 0 ≤ u) :
        ENNReal.ofReal (u ^ (4 * p)) = ENNReal.ofReal (u ^ (4 : ℝ)) ^ p := by
      rw [Real.rpow_mul hu, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hu _) hp₀.le]
    rw [← he 0, show R.X k 0 x = Xinit from hXinit x, h4 Xinit hXinit₀,
      ENNReal.rpow_mul]
    have hBound := ENNReal.add_rpow_le_rpow_add (ENNReal.ofReal (Xinit ^ (4 : ℝ)))
      (ENNReal.ofReal (L₀ ^ (4 : ℝ))) (show 1 ≤ p by linarith)
    dsimp only [Yinit]
    rw [ENNReal.ofReal_mul hM₀, ENNReal.mul_rpow_of_nonneg _ _ hp₀.le,
      ENNReal.ofReal_add (Real.rpow_nonneg hXinit₀ _) (Real.rpow_nonneg (by linarith : 0 ≤ L₀) _),
      ENNReal.ofReal_rpow_of_nonneg hM₀ hp₀.le, ← ENNReal.ofReal_rpow_of_nonneg
        (by linarith : 0 ≤ L₀) (by norm_num : (0 : ℝ) ≤ 4)]
    simpa only [ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ L₀ by linarith)
      (show (0 : ℝ) ≤ 4 by norm_num)] using mul_le_mul' (ENNReal.ofReal_le_ofReal hMp) hBound
  have hY₀ : ∀ᵐ x ∂P, 0 ≤ Y 0 x := ae_of_all P fun _ => hYinit
  have hτ (m : ℕ) : Measurable[R.G (m + 1)] (R.τ D W (m + 1)) :=
    (hRun.1.2.2.2.1 m).2.2.2.1.coe_nnreal_real
  have hτinv (m : ℕ) := (hInv q₁ hq₁ m).mono fun _ hx => hx.trans
    (add_le_add_right (ENNReal.ofReal_le_ofReal
      ((le_max_right (Cmain p) _).trans ((le_max_right K₀ _).trans (le_max_right 1 _)))) _)
  obtain ⟨hDisc, hDiscLim⟩ := hd P R.G X Y Dr hX hY hD hX10 hY₀ hrec hdec hfluct hInit
  have hStop := ht P R.G X Y Dr (R.τ D W) hX hY hD hX10 hY₀ hrec hdec hfluct hInit
    hτ (uniform_τ_bounds hRun.1) hτinv
  have hCross (t : ℝ) (ht : 0 < t) : ∀ᵐ x ∂P, ∃ m : ℕ, 1 ≤ m ∧ t ≤ R.tReal m x :=
    (hStop t ht).1.mono fun x ⟨m, hm, hx⟩ => ⟨m, hm, (realClock_sum hRun.1 m x).symm ▸ hx⟩
  let Zn m := condLExp (𝓕 0) P (fun x => R.XENN k m x ^ r)
  -- The crossing moment has a constant version at every real horizon.
  let Zt (t : ℝ) (_ : Ω) := ∫⁻ y, R.XENN k (R.crossing D W t y + 1) y ^ r ∂P
  have hXm (m : ℕ) : Measurable (R.XENN k m) :=
    (hRun.2.2.1 m).2.mono (R.G.le m) le_rfl
  have hτm (m : ℕ) : Measurable (R.τ D W (m + 1)) := (hτ m).mono (R.G.le _) le_rfl
  have hZm (t : ℝ) : Measurable (fun x => R.XENN k (R.crossing D W t x + 1) x) :=
    uniform_measurable_at_index ((uniform_crossing_measurable hτm t).add_const 1) hXm
  have hG := uniform_G_zero hRun.1
  have hE := uniform_X_moment_eq (P := P) (R := R) hγ r hr₀
  have hZe : ∀ᵐ x ∂P, ∀ m, Zn m x =
      condLExp (R.G 0) P (fun y => ENNReal.ofReal (X m y ^ r)) x := by
    rw [ae_all_iff]
    intro m
    dsimp only [Zn]
    rw [hG]
    exact condLExp_congr_ae (hE.mono fun _ h => (h m).symm)
  have hZte (t : ℝ) (ht : 0 < t) : Zt t =ᵐ[P]
      condLExp (R.G 0) P (fun y => ENNReal.ofReal (X (R.crossing D W t y + 1) y ^ r)) := by
    rw [hG]
    exact (hCrossConst t ht).trans (condLExp_congr_ae (hE.mono fun _ h => (h _).symm))
  have hUni (t : ℝ) (ht : 0 < t) (x : Ω) :
      Zt t x ≤ ENNReal.ofReal (Ct * (Xinit ^ r + Yinit ^ r + 1)) := by
    have hh := (hStop t ht).2.1
    obtain ⟨y, h₁, h₂⟩ := (hh.and (hZte t ht)).exists
    change Zt t y = condLExp (R.G 0) P
      (fun z => ENNReal.ofReal (X (crossingIndex (R.τ D W) t z + 1) z ^ r)) y at h₂
    rw [← h₂, hXinit y] at h₁
    exact h₁
  have hPoly (t : ℝ) (ht : 0 < t) (x : Ω) :
      Zt t x ≤ ENNReal.ofReal (Ct + Ct * (Xinit + 2 * Yinit) ^ p * (1 + t) ^ (-η)) := by
    have hh := (hStop t ht).2.2
    obtain ⟨y, h₁, h₂⟩ := (hh.and (hZte t ht)).exists
    change Zt t y = condLExp (R.G 0) P
      (fun z => ENNReal.ofReal (X (crossingIndex (R.τ D W) t z + 1) z ^ r)) y at h₂
    rw [← h₂, hXinit y] at h₁
    exact h₁
  have hNorm {C' : ℝ} (hC' : C' ≤ max 1 (max Cd Ct)) (x : Ω) (hx : 10 ≤ X 0 x)
      (hfin : R.XENN k 0 x < ⊤) :
      ENNReal.ofReal (C' * (Xinit ^ r + Yinit ^ r + 1)) ≤
        ENNReal.ofReal C * (R.XENN k 0 x ^ (4 * r) + ENNReal.ofReal L₀ ^ (4 * r)) := by
    let U := Xinit ^ (4 : ℝ)
    let V := L₀ ^ (4 : ℝ)
    have hU : 0 ≤ U := Real.rpow_nonneg hXinit₀ _
    have hV : 0 ≤ V := Real.rpow_nonneg (by linarith) _
    have hX₀ : 1 ≤ Xinit := by rw [← hXinit x]; linarith
    have hUr : Xinit ^ r ≤ U ^ r := by
      rw [show U ^ r = Xinit ^ (4 * r) from (Real.rpow_mul hXinit₀ _ _).symm]
      exact Real.rpow_le_rpow_of_exponent_le hX₀ (by linarith)
    have hOne : 1 ≤ U ^ r := Real.one_le_rpow (Real.one_le_rpow hX₀ (by norm_num)) hr₀
    have hYpow : Yinit ^ r ≤ (2 * M) ^ r * (U ^ r + V ^ r) := by
      have hS : U + V ≤ 2 * max U V := by linarith [le_max_left U V, le_max_right U V]
      have hP := Real.rpow_le_rpow (mul_nonneg (by linarith) (add_nonneg hU hV))
        (mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ M)) hr₀
      rw [show M * (2 * max U V) = (2 * M) * max U V by ring,
        Real.mul_rpow (by positivity : 0 ≤ 2 * M) (hU.trans (le_max_left _ _))] at hP
      refine hP.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _))
      rcases le_total U V with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg hU _)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hV _)
    have hN : Xinit ^ r + Yinit ^ r + 1 ≤ (2 + (2 * M) ^ r) * (U ^ r + V ^ r) := by
      nlinarith only [hUr, hOne, hYpow, Real.rpow_nonneg hV r]
    have hSum₀ : 0 ≤ Xinit ^ r + Yinit ^ r + 1 := by positivity
    have hFig : ENNReal.ofReal (U ^ r) = R.XENN k 0 x ^ (4 * r) := by
      rw [← Real.rpow_mul hXinit₀, ← hXinit x]
      change ENNReal.ofReal ((R.XENN k 0 x).toReal ^ (4 * r)) = _
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
        ENNReal.ofReal_toReal hfin.ne]
    have hF : ENNReal.ofReal (V ^ r) = ENNReal.ofReal L₀ ^ (4 * r) := by
      rw [← Real.rpow_mul (show 0 ≤ L₀ by linarith),
        ENNReal.ofReal_rpow_of_nonneg (by linarith) (by positivity)]
    rw [← hFig, ← hF, ← ENNReal.ofReal_add (Real.rpow_nonneg hU _) (Real.rpow_nonneg hV _),
      ← ENNReal.ofReal_mul hC.le]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_right hC' hSum₀).trans
      ((mul_le_mul_of_nonneg_left hN (zero_le_one.trans (le_max_left _ _))).trans_eq (by
        dsimp only [C]; ring))
  refine ⟨hCross, Zn, Zt,
    fun m => ⟨(hXm m).aemeasurable, measurable_condLExp _ _ _, EventuallyEq.rfl⟩,
    fun t ht => ⟨(hZm t).aemeasurable, measurable_const, hCrossConst t ht⟩, ?_⟩
  filter_upwards [hDisc, hDiscLim, hZe, hX10, actualEnergy_lt_top R P k hγ 0]
    with x hd hl he hx hfin
  simp only [← he, hXinit x, Y] at hd hl
  refine ⟨hd.trans (hNorm ((le_max_left _ _).trans (le_max_right _ _)) x (hx 0) hfin),
    hl.trans (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans hC₀)), ?_, ?_⟩
  · exact iSup_le fun t => iSup_le fun ht =>
      (hUni t ht x).trans (hNorm ((le_max_right _ _).trans (le_max_right _ _)) x (hx 0) hfin)
  · have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal
        (Ct + Ct * (Xinit + 2 * Yinit) ^ p * (1 + t) ^ (-η))) atTop (𝓝 (ENNReal.ofReal Ct)) := by
      have hpow := (tendsto_rpow_neg_atTop hη).comp
        (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
      apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      simpa only [Function.comp_apply, id_eq, mul_zero, add_zero] using
        (tendsto_const_nhds.add (hpow.const_mul (Ct * (Xinit + 2 * Yinit) ^ p)))
    have hle := limsup_le_limsup ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => hPoly t ht x)
    exact hle.trans (hlim.limsup_eq ▸ ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans hC₀))

end Run

/-- Internal (#98; TeX L14299–14310, L15298–15344). The main iteration and the
rare-error level moments imply the discrete and physical-time uniform moment bounds. -/
theorem uniformIterationGoal_of_mainIteration (S : YMHSetting n 𝔤 V)
    (hK : mainIterationGoal.{uLaw, _, _} S) : uniformIterationGoal.{uLaw, _, _} S := by
  classical
  unfold mainIterationGoal at hK
  have hF := rareErrorsGoal_internal_thm.{uLaw, _, _} S
  unfold rareErrorsGoal at hF
  have hRows := rareErrors_forModifiedRuns_prod hK hF
  have hMaps := modifiedMapsFrom_internal_thm.{uLaw, _, _} S
  unfold ModifiedMapsFrom at hMaps
  unfold uniformIterationGoal
  intro χ hχ
  specialize hRows χ hχ
  specialize hMaps χ hχ
  have hTail := universalLifetimeAtSmallCap_internal_thm.{uLaw, _, _} S χ hχ
  filter_upwards [hRows, hMaps, hTail] with C₀ hRows hMaps hTail
  filter_upwards [hRows, hMaps, inverseCap_internal S,
    Proofs.eventually_iterationParameterBounds_internal] with γ₀ hRows hMaps hInv hParams
  filter_upwards [hRows, hMaps, hInv, hParams] with γ₁ hRows hMaps hInv hParams
  filter_upwards [hRows, hMaps, hInv, hParams] with a hRows hMaps hInv hParams
  filter_upwards [hRows, hMaps, hInv, hParams, hTail] with ϰ hRows hMaps hInv hParams hTail
  obtain ⟨c₄max, cᵣmax, hc₄max, hcᵣmax, hRows⟩ := hRows
  obtain ⟨T₀, hT₀, c, hc, hTail⟩ := hTail
  refine ⟨c₄max, cᵣmax, hc₄max, hcᵣmax, ?_⟩
  intro c₄ hc₄ cᵣ hcᵣ Krough hKrough
  obtain ⟨KmidMin, hKmidMin, hRows⟩ := hRows c₄ hc₄ cᵣ hcᵣ Krough hKrough
  obtain ⟨εmap, hεmap, hMaps⟩ := hMaps Krough hKrough
  refine ⟨KmidMin, hKmidMin, fun Kmid hKmid => ?_⟩
  obtain ⟨εrow, hεrow, hRows⟩ := hRows Kmid hKmid
  refine ⟨min εrow (min εmap T₀), ⟨lt_min hεrow.1 (lt_min hεmap.1 hT₀.1),
    (min_le_left _ _).trans hεrow.2⟩, ?_⟩
  intro ε hε
  have hεr := Ioc_subset_Ioc_right (min_le_left εrow (min εmap T₀)) hε
  have hεm : ε ∈ Ioc 0 εmap := ⟨hε.1, hε.2.trans (min_le_right _ _ |>.trans (min_le_left _ _))⟩
  have hεt : ε ∈ Ioc 0 T₀ := ⟨hε.1, hε.2.trans (min_le_right _ _ |>.trans (min_le_right _ _))⟩
  have hεsmall : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, hεt.2.trans (hT₀.2.trans (by norm_num))⟩
  obtain ⟨Cmin, hCmin, hRows⟩ := hRows ε hεr
  obtain ⟨d₁, hd₁, hInv⟩ := hInv ε ⟨hε.1, hεr.2.trans hεrow.2⟩
  refine ⟨Cmin, hCmin, fun Cchange hChange => ?_⟩
  let k : Coefficients := ⟨γ₁, c₄, cᵣ, Kmid, Cchange⟩
  have hChange₀ : 0 < k.Cchange := hCmin.trans_le hChange
  have hγ : 0 ≤ k.γ₁ := by change 0 ≤ γ₁; linarith [hParams.gammaOne_gt]
  obtain ⟨d₂, hd₂, ⟨⟨K₀, Cmain⟩, Crare⟩, hRows⟩ := hRows Cchange hChange
  let d := min d₁ d₂
  have hℓ : 0 < lambda1Of ϰ := pow_pos hParams.base_pos _
  have hLocal (δ : ℝ) (hδ : δ ∈ Ioc 0 d) : ∃ Cp : ℝ → ℝ,
      ∀ ρ ∈ mollifierClass,
      ∀ (D : ModifiedData S ϰ a ε δ γ₀) (E : Set (Input S ϰ a ε δ γ₀)),
      OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E →
      ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous] (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)),
        IsCylindricalWiener 𝓕 P W → (∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) →
        ∀ (L₀ : ℝ), 1 ≤ L₀ → ∀ (z : Split 𝔤 V) (hz : IsLAdmissible S ϰ a ε δ γ₀ ⌈L₀⌉₊ z),
        z.Aminus ∈ negHolderSpace (-kappaOf ϰ) → z.Hminus ∈ negHolderSpace (-kappaOf ϰ) →
        ∀ R : ModifiedRun S ϰ a ε δ γ₀ 𝓕,
          IsModifiedRun D k χ ρ P 𝓕 W ⟨(z, ⌈L₀⌉₊), hz⟩ R → UniformAt D k R P W L₀ Cp := by
    have hJ1 (q : ℝ) (hq : 1 ≤ q) :=
      rareErrors_inverse_of_lifetime.{uLaw, _, _} (S := S) (a := a) (ε := ε) (δ := δ)
        (γ₀ := γ₀) (χ := χ) c q hc (zero_lt_one.trans_le hq) hℓ
    let J1 (q : ℝ) := if hq : 1 ≤ q then Classical.choose (hJ1 q hq) else 0
    have hJ1non (q : ℝ) (hq : 1 ≤ q) : 0 ≤ J1 q := by
      simpa only [J1, dite_eq_left hq] using (Classical.choose_spec (hJ1 q hq)).1
    obtain ⟨J, hJ, hDrift⟩ := uniform_drift_constant (δ := δ) S hεsmall hParams
    let A := 1 + 2 / ε + δ⁻¹ + ε⁻¹
    have hA : 0 ≤ A := by dsimp [A]; positivity [hε.1, hδ.1]
    let M (q : ℝ) := max 1 (Crare δ 1 q)
    let Xinv (q : ℝ) :=
      let B := ((3 * A) ^ q + J1 q) * (1 + M q)
      B + B ^ 2
    have hMoment (r : ℝ) (hr : 1 ≤ r) :=
      uniform_moment_reduction (S := S) (ϰ := ϰ) (a := a) (ε := ε) (δ := δ) (γ₀ := γ₀)
        (K₀ := K₀ δ) (Cmain := Cmain δ) Xinv hJ hChange₀ hγ r hr
    let Cp (r : ℝ) := if hr : 1 ≤ r then Classical.choose (hMoment r hr) else 1
    refine ⟨Cp, ?_⟩
    intro ρ hρ D E hOrd Ω mΩ P hProb 𝓕 hRight W hW hNull L₀ hL₀ z hz hAz hHz R hRun
    obtain ⟨hMain, hRare⟩ := hRows ρ hρ δ (Ioc_subset_Ioc_right (min_le_right _ _) hδ)
      D E hOrd P 𝓕 W hW hNull L₀ hL₀ z hz hAz hHz R hRun
    -- Reuse the same ordinary base, large-Higgs field and trigger coefficients.
    obtain ⟨D', E', hbase, hlarge, hMod, _, hMap⟩ := hMaps ε hεm δ hδ.1 ρ hρ
      D.base D.large E hOrd k rfl hChange₀
    have hinv : ∀ q : ℝ, 1 ≤ q → ∀ m,
        condLExp (R.G m) P (fun x => ENNReal.ofReal (R.τ D W (m + 2) x ^ (-q))) ≤ᵐ[P]
          fun x => condLExp (R.G m) P (fun y => ENNReal.ofReal (R.X k (m + 1) y ^ (2 * q))) x +
            ENNReal.ofReal (Xinv q) := by
      intro q hq m
      refine uniform_inverse_tower hRun hγ hA (hJ1non q hq)
        (zero_le_one.trans (le_max_left 1 _)) hq ?_ ?_ ?_ m
      · intro j x
        have hb := hInv δ (Ioc_subset_Ioc_right (min_le_left _ _) hδ) (R.state j x)
        change (R.T (j + 1) x)⁻¹ ≤ 2 / ε * R.X k j x + δ⁻¹ + ε⁻¹ + R.L j x at hb
        have hl : 0 ≤ R.L j x := by
          change 0 ≤ ((R.state j x).val.2 : ℝ)
          exact Nat.cast_nonneg _
        have hx : 0 ≤ R.X k j x := ENNReal.toReal_nonneg
        have hε' : 0 ≤ 2 / ε := by positivity [hε.1]
        have hd' : 0 ≤ δ⁻¹ + ε⁻¹ := by positivity [hε.1, hδ.1]
        dsimp only [A]
        nlinarith only [hb, mul_nonneg hl hε', mul_nonneg hx hd', mul_nonneg hl hd', hx, hε']
      · intro j
        have hMeas := (hRun.1.2.2.2.1 j).1
        have hPreparing : @MeasurablePreparation _ _ _ _ _ _ _ _ _ Ω (R.stop j).measurableSpace
            S (D.base.plan ∘ R.state j) (D.base.continuation ∘ R.state j) := by
          obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hOrd.1
          exact ⟨fun φ => ⟨(h₁ φ).1.comp hMeas, (h₁ φ).2.comp hMeas⟩,
            fun F h => (h₂ F h).comp (hMeas.prodMap measurable_id),
            h₃.comp (hMeas.prodMap measurable_id), h₄.comp (hMeas.prodMap measurable_id),
            h₅.comp (hMeas.prodMap measurable_id),
            fun K h => (h₆ K h).comp (hMeas.prodMap measurable_id),
            h₇.comp (hMeas.prodMap measurable_id)⟩
        have hPrepared (x : Ω) := (hOrd.2.2.2.1 (R.state j x)).1
        have hLife := hTail ρ hρ a ε δ γ₀ hε.1 hδ.1 P 𝓕 W hW hNull (R.t j) (R.stop j)
          (clock_ne_top hRun.1 j) (R.state j) hMeas
          (fun x => ordinaryRestart_preparedCap_range_internal hεt (R.state j x) (hPrepared x).1)
          (D.base.plan ∘ R.state j) (D.base.continuation ∘ R.state j) hPrepared hPreparing
        simpa only [J1, dite_eq_left hq] using
          ((Classical.choose_spec (hJ1 q hq)).2 hRun.1 j (uniform_T_le_one j) hLife).1
      · intro j
        filter_upwards [(hRare 1 q zero_lt_one (zero_lt_one.trans_le hq)).2 j] with x hx
        refine hx.2.2.2.1.trans ?_
        have h := ENNReal.ofReal_le_ofReal (le_max_right 1 (Crare δ 1 q))
        exact add_le_add (mul_le_mul_left h _) h
    have hdr (m : ℕ) : ∀ᵐ x ∂P, Real.sqrt (R.X k m x) / Real.log (R.X k m x) ≤
        J * (R.T (m + 1) x)⁻¹ := by
      filter_upwards [hRun.1.2.2.2.2 m] with x hx
      exact hDrift (R.state m x) (NNReal.coe_pos.mpr (hx.1.trans_le hx.2.1))
    have hGet (r : ℝ) (hr : 1 ≤ r) :=
      (Classical.choose_spec (hMoment r hr)).2 P hL₀ hRun hMain hdr hinv
        (fun t _ => uniform_crossing_const_version hbase hlarge hW hMod hMap hParams hRun.1 r t)
    refine ⟨uniform_clock_diverges hRun.1 (hGet 1 le_rfl).1, (hGet 1 le_rfl).1, ?_⟩
    intro r hr
    simpa only [Cp, dite_eq_left hr] using
      And.intro (Classical.choose_spec (hMoment r hr)).1 (hGet r hr).2
  refine ⟨d, lt_min hd₁ hd₂,
    fun δ => if hδ : δ ∈ Ioc 0 d then Classical.choose (hLocal δ hδ) else fun _ => 1, ?_⟩
  intro ρ hρ δ hδ
  simpa only [dite_eq_left hδ] using Classical.choose_spec (hLocal δ hδ) ρ hρ

/-- Internal (#98; L). The main recursion yields uniform moments at discrete steps
and physical-time crossings. -/
theorem uniformIterationGoal_internal_thm (S : YMHSetting n 𝔤 V) :
    uniformIterationGoal.{uLaw, _, _} S :=
  uniformIterationGoal_of_mainIteration S (mainIterationGoal_internal_thm S)

end YangMillsGlobal.Modified
