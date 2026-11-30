/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.InvNorm.GaugeInvNorm
public import YangMillsGlobal.Global.ModifiedContracts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Global.OrdinaryForecastMajorantFour
import YangMillsGlobal.Global.StoppedPasting
import YangMillsGlobal.InvNorm.GaugeInvNormMeasurability
import YangMillsGlobal.Probability.CondLExp

/-! # Conditional bounds for early restart endpoints

This file proves the inverse-time tail bound (L15561–15582 of `Yang-Mills_Global.tex`)
using Cauchy–Schwarz, Jensen's inequality and conditional linearity. The inputs are
positive step lengths and conditional moments of their inverses.
It then combines the inverse-time tail bound with the modified iteration rows to
control the gauge-invariant norm at deterministic times in the initial window.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal MeasureTheory Topology

private theorem deterministicTimeMoment_windows_internal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ → Ω → ℝ≥0∞} {Q : ℝ → ℝ≥0∞} {δ : ℝ}
    {Bzero Binitial Bcross limit : ℝ≥0∞}
    (hδ : 0 < δ)
    (hBzero : Bzero ≠ ⊤)
    (hZero : (∫⁻ ω, N 0 ω ∂P) ≤ Bzero)
    (hBinitial : Binitial ≠ ⊤)
    (hInitial : ∀ t, t ∈ Ioc (0 : ℝ) (5 * δ) →
      (∫⁻ ω, N t ω ∂P) ≤ Binitial)
    (hBcross : Bcross ≠ ⊤)
    (hCrossUniform : ∀ s > 0, Q s ≤ Bcross)
    (hCrossLimsup : limsup Q atTop ≤ limit)
    (hLater : ∀ t, 3 * δ < t →
      (∫⁻ ω, N t ω ∂P) ≤ Q (t - 3 * δ)) :
    (⨆ t ∈ Ici (0 : ℝ), ∫⁻ ω, N t ω ∂P) < ⊤ ∧
      limsup (fun t : ℝ => ∫⁻ ω, N t ω ∂P) atTop ≤ limit := by
  let moment (t : ℝ) : ℝ≥0∞ := ∫⁻ ω, N t ω ∂P
  let bound : ℝ≥0∞ := (Bzero + Binitial) + Bcross
  have hB01 : Bzero + Binitial ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hBzero, hBinitial⟩
  have hBoundFinite : bound ≠ ⊤ := by
    exact ENNReal.add_ne_top.2 ⟨hB01, hBcross⟩
  have hZeroBound : Bzero ≤ bound := by
    dsimp [bound]
    exact le_self_add.trans le_self_add
  have hInitialBound : Binitial ≤ bound := by
    dsimp [bound]
    exact le_add_self.trans le_self_add
  have hCrossBound : Bcross ≤ bound := by
    dsimp [bound]
    exact le_add_self
  have hMomentBound : ∀ t, 0 ≤ t → moment t ≤ bound := by
    intro t ht
    by_cases hEq : t = 0
    · subst t
      exact hZero.trans hZeroBound
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hEq)
      by_cases hLate : 5 * δ ≤ t
      · have htShift : 0 < t - 3 * δ := by linarith
        have htLater : 3 * δ < t := by linarith
        exact (hLater t htLater).trans
          ((hCrossUniform (t - 3 * δ) htShift).trans hCrossBound)
      · have htShort : t < 5 * δ := lt_of_not_ge hLate
        exact (hInitial t ⟨htpos, htShort.le⟩).trans hInitialBound
  have hSup : (⨆ t ∈ Ici (0 : ℝ), moment t) ≤ bound := by
    refine iSup_le fun t => iSup_le fun ht => ?_
    exact hMomentBound t ht
  have hSupTop : (⨆ t ∈ Ici (0 : ℝ), moment t) < ⊤ :=
    lt_of_le_of_lt hSup (lt_top_iff_ne_top.mpr hBoundFinite)
  have hTail : ∀ᶠ t : ℝ in atTop, moment t ≤ Q (t - 3 * δ) := by
    filter_upwards [eventually_ge_atTop (5 * δ)] with t ht
    apply hLater
    linarith
  have hShift : Tendsto (fun t : ℝ => t - 3 * δ) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b + 3 * δ)] with t ht
    linarith
  have hLimsup : limsup moment atTop ≤ limit := by
    calc
      limsup moment atTop ≤ limsup (fun t : ℝ => Q (t - 3 * δ)) atTop :=
        limsup_le_limsup hTail
      _ ≤ limsup Q atTop := hShift.limsup_comp_le_limsup (u := Q)
      _ ≤ limit := hCrossLimsup
  exact ⟨hSupTop, hLimsup⟩

namespace YangMillsGlobal

section CrossingMoments

open ProbabilityTheory
open scoped NNReal Topology

/-- A conditional estimate at each discrete history also bounds the integrated
value selected by a crossing. Each crossing cell belongs to its own history. -/
private theorem lintegral_crossingSelection_le_of_condLExp {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : Filtration ℕ mΩ) {M : Ω → ℕ} {A : ℕ → Set Ω}
    (hA : ∀ j, MeasurableSet[G j] (A j))
    (hPart : ∀ᵐ x ∂P, ∀ j, x ∈ A j ↔ j = M x)
    {F X : ℕ → Ω → ℝ≥0∞} (hF : ∀ j, AEMeasurable (F j) P)
    (hX : ∀ j, AEMeasurable (X j) P) (C : ℝ≥0∞)
    (hCond : ∀ j, condLExp (G j) P (F j) ≤ᵐ[P]
      fun x => C * condLExp (G j) P (X j) x + C) :
    (∫⁻ x, F (M x) x ∂P) ≤ C * (∫⁻ x, X (M x) x ∂P) + C := by
  classical
  have hMeas (j : ℕ) : MeasurableSet (A j) := G.le j _ (hA j)
  have hSplit (U : ℕ → Ω → ℝ≥0∞) (hU : ∀ j, AEMeasurable (U j) P) :
      (∫⁻ x, U (M x) x ∂P) = ∑' j, ∫⁻ x in A j, U j x ∂P := by
    calc
      _ = ∫⁻ x, ∑' j, (A j).indicator (U j) x ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hPart] with x hx
        symm
        rw [tsum_eq_single (M x)]
        · exact indicator_of_mem ((hx _).2 rfl) _
        · intro j hj
          exact indicator_of_notMem (fun h => hj ((hx j).1 h)) _
      _ = _ := by
        rw [lintegral_tsum (fun j => (hU j).indicator (hMeas j))]
        congr 1
        funext j
        exact lintegral_indicator (hMeas j) (U j)
  have hMass : (∑' j, P (A j)) = 1 := by
    simpa only [lintegral_const, Measure.restrict_apply_univ, measure_univ, mul_one, one_mul]
      using (hSplit (fun _ _ => 1) (fun _ => aemeasurable_const)).symm
  have hCell (j : ℕ) :
      (∫⁻ x in A j, F j x ∂P) ≤ C * (∫⁻ x in A j, X j x ∂P) + C * P (A j) := by
    let : IsFiniteMeasure (P.trim (G.le j)) := isFiniteMeasure_trim (G.le j)
    have hY : AEMeasurable (fun x => C * condLExp (G j) P (X j) x) (P.restrict (A j)) :=
      (measurable_const.mul (measurable_condLExp' (G j) P (X j))).aemeasurable
    calc
      _ = ∫⁻ x in A j, condLExp (G j) P (F j) x ∂P :=
        (setLIntegral_condLExp (G.le j) P (F j) (hA j)).symm
      _ ≤ ∫⁻ x in A j, C * condLExp (G j) P (X j) x + C ∂P :=
        lintegral_mono_ae (ae_restrict_of_ae (hCond j))
      _ = _ := by
        rw [lintegral_add_left' hY, lintegral_const_mul'' C
          (measurable_condLExp' (G j) P (X j)).aemeasurable,
          setLIntegral_condLExp (G.le j) P (X j) (hA j), lintegral_const,
          Measure.restrict_apply_univ]
  rw [hSplit F hF, hSplit X hX]
  calc
    _ ≤ ∑' j, (C * (∫⁻ x in A j, X j x ∂P) + C * P (A j)) :=
      tsum_le_tsum hCell
    _ = _ := by rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hMass, mul_one]

/-- A common integrable envelope and pointwise real-time limsup on the conditional
versions control the corresponding lower integrals. -/
private theorem lintegral_realTimeMoments_of_condLExp {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {X Z : ℝ → Ω → ℝ≥0∞} {bound limit : ℝ≥0∞} (hbound : bound ≠ ⊤)
    (hZ : ∀ t > 0, Measurable[G] (Z t) ∧ Z t =ᵐ[P] condLExp G P (X t))
    (hEnvelope : ∀ᵐ x ∂P, (⨆ t > 0, Z t x) ≤ bound ∧
      limsup (fun t => Z t x) atTop ≤ limit) :
    (∀ t > 0, (∫⁻ x, X t x ∂P) ≤ bound) ∧
      limsup (fun t => ∫⁻ x, X t x ∂P) atTop ≤ limit := by
  let : IsFiniteMeasure (P.trim hG) := isFiniteMeasure_trim hG
  have hInt (t : ℝ) (ht : 0 < t) :
      (∫⁻ x, Z t x ∂P) = ∫⁻ x, X t x ∂P :=
    (lintegral_congr_ae (hZ t ht).2).trans (lintegral_condLExp hG P _)
  have hDom (t : ℝ) (ht : 0 < t) : Z t ≤ᵐ[P] fun _ => bound :=
    hEnvelope.mono fun x hx =>
      (le_iSup_of_le t (le_iSup (fun _ : 0 < t => Z t x) ht)).trans hx.1
  constructor
  · intro t ht
    rw [← hInt t ht]
    exact (lintegral_mono_ae (hDom t ht)).trans_eq (by simp)
  · let moment (t : ℝ) := ∫⁻ x, X t x ∂P
    obtain ⟨s, hsLim, hsTop⟩ := exists_seq_tendsto_limsup (u := moment) (f := atTop)
    let r (j : ℕ) := max 1 (s j)
    have hPositive (j : ℕ) : 0 < r j := zero_lt_one.trans_le (le_max_left _ _)
    have hrEq : s =ᶠ[atTop] r :=
      (hsTop.eventually (eventually_ge_atTop (1 : ℝ))).mono fun j hj => (max_eq_right hj).symm
    have hrTop : Tendsto r atTop atTop := hsTop.congr' hrEq
    have hrLim : Tendsto (moment ∘ r) atTop (𝓝 (limsup moment atTop)) :=
      hsLim.congr' (hrEq.mono fun j hj => congrArg moment hj)
    have hLimit : ∀ᵐ x ∂P, limsup (fun j => Z (r j) x) atTop ≤ limit :=
      hEnvelope.mono fun x hx => (hrTop.limsup_comp_le_limsup (u := fun t => Z t x)).trans hx.2
    change limsup moment atTop ≤ limit
    rw [← hrLim.limsup_eq]
    have heq : moment ∘ r = fun j => ∫⁻ x, Z (r j) x ∂P :=
      funext fun j => (hInt (r j) (hPositive j)).symm
    rw [heq]
    exact (@limsup_lintegral_le Ω mΩ P (fun j => Z (r j)) (fun _ => bound)
      (fun j => (hZ (r j) (hPositive j)).1.mono hG le_rfl)
      (fun j => hDom (r j) (hPositive j)) (by simpa using hbound)).trans
      ((lintegral_mono_ae hLimit).trans_eq (by simp))

namespace Modified

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {ϰ a ε δ γ₀ : ℝ} {S : YMHSetting n 𝔤 V} {𝓕 : Filtration ℝ≥0 mΩ}
  {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
  {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
  {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
  {χ ρ : ℝ → ℝ} {b₀ : RestartState S ϰ a ε δ γ₀}

private theorem crossing_measurable_level (m : ℕ)
    (h : Measurable[R.G m] (R.state m)) : Measurable[R.G m, borel ℝ] (R.L m) := by
  let : MeasurableSpace (OneFormVal 𝔤) := borel _
  let : MeasurableSpace V := borel _
  let coords (b : RestartState S ϰ a ε δ γ₀) :=
    (b.val.2, b.val.1.Aplus, b.val.1.Hplus,
      (fun φ : testFunctions => b.val.1.Aminus φ), (fun φ : testFunctions => b.val.1.Hminus φ))
  have hh : Measurable coords := Measurable.of_comap_le le_rfl
  exact (measurable_of_countable (fun t : ℕ => (t : ℝ))).comp (measurable_fst.comp (hh.comp h))

/-- The level at the successor of a positive crossing is bounded in expectation by
the matching energy moment. The conditioning history precedes the successor
on every crossing cell, as in TeX L15620–15624. -/
theorem lintegral_crossingSuccessor_level_rpow_le_energy_internal [IsProbabilityMeasure P]
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R) {p : ℝ} (hp : 0 < p)
    (hγ : 0 ≤ k.γ₁) {Crare : ℝ → ℝ → ℝ} {L₀ : ℝ} {Cu : ℝ → ℝ}
    (hRare : RareErrorsAt D k R P W Crare) (hUniform : UniformAt D k R P W L₀ Cu)
    {s : ℝ≥0} (hs : 0 < s) :
    let M := R.crossing D W s
    let C := ENNReal.ofReal (Crare 1 p)
    (∫⁻ x, ENNReal.ofReal (R.L (M x + 1) x) ^ p ∂P) ≤
      C * (∫⁻ x, R.XENN k (M x + 1) x ^ (p / 10) ∂P) + C := by
  classical
  intro M C
  let Hit (j : ℕ) : Set Ω := {x | (s : WithTop ℝ≥0) ≤ R.t j x}
  let A (j : ℕ) : Set Ω := Hit j ∩ ⋂ i : {i : ℕ // i < j}, (Hit i)ᶜ
  have hHit (j : ℕ) : MeasurableSet[R.G j] (Hit j) := (R.stop j).measurableSet_ge' s
  have hA (j : ℕ) : MeasurableSet[R.G j] (A j) :=
    (hHit j).inter (MeasurableSet.iInter fun i =>
      ((R.G.mono i.2.le) _ (hHit i)).compl)
  have hPart : ∀ᵐ x ∂P, ∀ j, x ∈ A j ↔ j = M x := by
    have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
    filter_upwards [hUniform.2.1 (s : ℝ) hsR] with x hx
    obtain ⟨j, _, hj⟩ := hx
    have hnonempty : {i | (s : WithTop ℝ≥0) ≤ R.t i x}.Nonempty := by
      use j
      rw [mem_ofPred_eq, clock_sum hRun.1]
      apply WithTop.coe_le_coe.mpr
      apply NNReal.coe_le_coe.mp
      rw [NNReal.coe_sum]
      rw [realClock_sum hRun.1] at hj
      simpa only [ModifiedRun.τ] using hj
    have hM : M x = sInf {i | (s : WithTop ℝ≥0) ≤ R.t i x} :=
      crossing_eq_clock hRun.1 hs x
    intro i
    rw [hM]
    simp only [A, Hit, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_compl_iff]
    constructor
    · intro hi
      exact le_antisymm (le_of_not_gt fun hlt =>
        hi.2 ⟨_, hlt⟩ (Nat.sInf_mem hnonempty)) (Nat.sInf_le hi.1)
    · rintro rfl
      exact ⟨Nat.sInf_mem hnonempty, fun j hj => (not_lt_of_ge (Nat.sInf_le hj)) j.2⟩
  let F (j : ℕ) (x : Ω) := ENNReal.ofReal (R.L (j + 1) x) ^ p
  let X (j : ℕ) (x : Ω) := R.XENN k (j + 1) x ^ (p / 10)
  have hF (j : ℕ) : AEMeasurable (F j) P := by
    have h := crossing_measurable_level (j + 1) ((hRun.1.2.2.2.1 (j + 1)).1)
    exact ((ENNReal.continuous_rpow_const (y := p)).measurable.comp
      (h.mono (R.G.le (j + 1)) le_rfl).ennreal_ofReal).aemeasurable
  have hX (j : ℕ) : AEMeasurable (X j) P :=
    ((ENNReal.continuous_rpow_const (y := p / 10)).measurable.comp
      ((hRun.2.2.1 (j + 1)).2.mono (R.G.le (j + 1)) le_rfl)).aemeasurable
  obtain ⟨_, hRareP⟩ := hRare 1 p zero_lt_one hp
  have hCond (j : ℕ) : condLExp (R.G j) P (F j) ≤ᵐ[P]
      fun x => C * condLExp (R.G j) P (X j) x + C := by
    have hEnergy : (fun x => ENNReal.ofReal (R.X k (j + 1) x) ^ (p / 10)) =ᵐ[P] X j := by
      filter_upwards [actualEnergy_lt_top R P k hγ (j + 1)] with x hx
      simp only [X, ModifiedRun.X, ENNReal.ofReal_toReal hx.ne]
    filter_upwards [hRareP j, condLExp_congr_ae (mΩ := R.G j) hEnergy] with x hx hEq
    have h := hx.2.2.2.1
    change condLExp (R.G j) P (F j) x ≤ C *
      condLExp (R.G j) P (fun x => ENNReal.ofReal (R.X k (j + 1) x) ^ (p / 10)) x + C at h
    rwa [hEq] at h
  exact lintegral_crossingSelection_le_of_condLExp R.G hA hPart hF hX C hCond

/-- The real-horizon energy moment at the crossing successor has a finite
uniform bound and the same asymptotic constant as the conditional version. -/
theorem lintegral_crossingSuccessor_energy_moments_internal [IsProbabilityMeasure P]
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R) (hγ : 0 ≤ k.γ₁)
    {p : ℝ} (hp : 1 ≤ p) {L₀ : ℝ} {Cu : ℝ → ℝ}
    (hUniform : UniformAt D k R P W L₀ Cu) :
    let moment (s : ℝ) := ∫⁻ x, R.XENN k (R.crossing D W s x + 1) x ^ p ∂P
    (∃ bound : ℝ≥0∞, bound ≠ ⊤ ∧ ∀ s > 0, moment s ≤ bound) ∧
      limsup moment atTop ≤ ENNReal.ofReal (Cu p) := by
  intro moment
  obtain ⟨_, Zn, Zt, _, hZt, hEnvelope⟩ := hUniform.2.2 p hp
  let E₀ := covEnergy S (rOf ϰ) k.γ₁ 3 b₀.val.1.Aplus b₀.val.1.Hplus
  have hE₀ (x : Ω) : R.XENN k 0 x = E₀ := by
    simp only [ModifiedRun.XENN, hRun.1.2.1, E₀]
  have hEfin : E₀ ≠ ⊤ := by
    obtain ⟨x, hx⟩ := (actualEnergy_lt_top R P k hγ 0).exists
    exact (hE₀ x ▸ hx).ne
  let bound := ENNReal.ofReal (Cu p) * (E₀ ^ (4 * p) + ENNReal.ofReal L₀ ^ (4 * p))
  have hFinite : bound ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
      ⟨(ENNReal.rpow_lt_top_of_nonneg (by positivity) hEfin).ne,
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne⟩)
  have hBoth := lintegral_realTimeMoments_of_condLExp (𝓕.le 0) hFinite
    (fun s hs => (hZt s hs).2) (hEnvelope.mono fun x hx => by
      rw [hE₀ x] at hx
      exact ⟨hx.2.2.1, hx.2.2.2⟩)
  exact ⟨⟨bound, hFinite, hBoth.1⟩, hBoth.2⟩

/-- The level at the crossing successor has finite uniformly bounded moments
and a limit superior controlled by the preceding-history level coefficient
and the energy coefficient at order `p / 10` (TeX L15620–15624). -/
theorem lintegral_crossingSuccessor_level_moments_internal [IsProbabilityMeasure P]
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R) (hγ : 0 ≤ k.γ₁)
    {p : ℝ} (hp : 10 ≤ p) {Crare : ℝ → ℝ → ℝ} {L₀ : ℝ} {Cu : ℝ → ℝ}
    (hRare : RareErrorsAt D k R P W Crare) (hUniform : UniformAt D k R P W L₀ Cu) :
    let C := ENNReal.ofReal (Crare 1 p)
    let moment (s : ℝ) := ∫⁻ x, ENNReal.ofReal (R.L (R.crossing D W s x + 1) x) ^ p ∂P
    (∃ bound : ℝ≥0∞, bound ≠ ⊤ ∧ ∀ s > 0, moment s ≤ bound) ∧
      limsup moment atTop ≤ C * ENNReal.ofReal (Cu (p / 10)) + C := by
  intro C moment
  let energy (s : ℝ) := ∫⁻ x, R.XENN k (R.crossing D W s x + 1) x ^ (p / 10) ∂P
  have hp₁ : 1 ≤ p / 10 := by linarith
  have hp₀ : 0 < p := by linarith
  have hCompare (s : ℝ) (hs : 0 < s) : moment s ≤ C * energy s + C := by
    have hsNN : 0 < s.toNNReal := Real.toNNReal_pos.2 hs
    have h := lintegral_crossingSuccessor_level_rpow_le_energy_internal
      hRun hp₀ hγ hRare hUniform hsNN
    simpa only [Real.coe_toNNReal s hs.le, C, moment, energy] using h
  obtain ⟨⟨bound, hFinite, hEnergy⟩, hLim⟩ :=
    lintegral_crossingSuccessor_energy_moments_internal hRun hγ hp₁ hUniform
  have hC : C ≠ ⊤ := ENNReal.ofReal_ne_top
  constructor
  · exact ⟨C * bound + C, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hC hFinite, hC⟩,
      fun s hs => (hCompare s hs).trans (add_le_add_left (mul_le_mul_right (hEnergy s hs) _) _)⟩
  · calc
      _ ≤ limsup (fun s => C * energy s + C) atTop :=
        limsup_le_limsup ((eventually_gt_atTop (0 : ℝ)).mono hCompare)
      _ = C * limsup energy atTop + C := by
        rw [limsup_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault),
          ENNReal.limsup_const_mul_of_ne_top hC]
      _ ≤ _ := add_le_add_left (mul_le_mul_right hLim _) _

end Modified

end CrossingMoments

/-- A short sum of positive time steps forces a large mean inverse moment. -/
theorem rpow_div_le_mean_inverse_time_steps_of_sum_le {m : ℕ} (hm : 0 < m)
    {T p : ℝ} (hT : 0 < T) (hp : 1 ≤ p) {τ : Fin m → ℝ} (hτ : ∀ j, 0 < τ j)
    (hshort : (∑ j, τ j) ≤ T) :
    ((m : ℝ) / T) ^ p ≤ (∑ j, (τ j)⁻¹ ^ p) / m := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hsum : 0 < ∑ j, τ j := Finset.sum_pos (fun j _ => hτ j) Finset.univ_nonempty
  have hinv : 0 ≤ ∑ j, (τ j)⁻¹ := Finset.sum_nonneg fun j _ => (inv_pos.mpr (hτ j)).le
  have hcs : (m : ℝ) ^ 2 / (∑ j, τ j) ≤ ∑ j, (τ j)⁻¹ := by
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one,
      one_pow, one_div] using
      (Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun _ : Fin m => (1 : ℝ))
        (g := τ) (fun j _ => hτ j))
  have hmean : (m : ℝ) / T ≤ (∑ j, (τ j)⁻¹) / m := by
    apply (div_le_div_iff₀ hT hm').mpr
    rw [← pow_two]
    exact ((div_le_iff₀ hsum).mp hcs).trans (mul_le_mul_of_nonneg_left hshort hinv)
  have hmass : ∑ _ : Fin m, (m : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      mul_inv_cancel₀ hm'.ne']
  have hJ := (convexOn_rpow hp).map_sum_le (t := Finset.univ)
    (w := fun _ : Fin m => (m : ℝ)⁻¹) (p := fun j => (τ j)⁻¹)
    (fun _ _ => inv_nonneg.mpr hm'.le) hmass (fun j _ => (inv_pos.mpr (hτ j)).le)
  refine (Real.rpow_le_rpow (div_nonneg hm'.le hT.le) hmean (zero_le_one.trans hp)).trans ?_
  simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
  simpa only [div_eq_inv_mul] using hJ

private theorem one_le_scaled_sum_inverse_time_steps {m : ℕ} (hm : 0 < m)
    {T p : ℝ} (hT : 0 < T) (hp : 1 ≤ p) {τ : Fin m → ℝ} (hτ : ∀ j, 0 < τ j)
    (hshort : (∑ j, τ j) ≤ T) :
    1 ≤ ((T / m) ^ p / m) * ∑ j, (τ j)⁻¹ ^ p := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hstep := rpow_div_le_mean_inverse_time_steps_of_sum_le hm hT hp hτ hshort
  have hprod : ((m : ℝ) / T) * (T / m) = 1 := by
    field_simp [hT.ne', hm'.ne']
  calc
    1 = ((m : ℝ) / T) ^ p * (T / m) ^ p := by
      rw [← Real.mul_rpow (by positivity) (by positivity), hprod, Real.one_rpow]
    _ ≤ ((∑ j, (τ j)⁻¹ ^ p) / m) * (T / m) ^ p :=
      mul_le_mul_of_nonneg_right hstep (by positivity)
    _ = ((T / m) ^ p / m) * ∑ j, (τ j)⁻¹ ^ p := by ring

/-- Conditional probability that the `m`-th endpoint is reached by `T`, from
a common conditional inverse-step moment bound. This is the probabilistic
part of the inverse-time tail estimate, with `Q` kept as a random bound. -/
theorem condExp_indicator_early_endpoint_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (𝓖 : MeasurableSpace Ω)
    {m : ℕ} (hm : 0 < m) {T p : ℝ} (hT : 0 < T) (hp : 1 ≤ p)
    (τ : Fin m → Ω → ℝ) (hτ : ∀ᵐ ω ∂P, ∀ i, 0 < τ i ω)
    (hτm : ∀ i, Measurable[mΩ, borel ℝ] (τ i))
    (hInt : ∀ i, Integrable (fun ω => (τ i ω)⁻¹ ^ p) P) {Q : Ω → ℝ}
    (hQ : ∀ i, P[(fun ω => (τ i ω)⁻¹ ^ p) | 𝓖] ≤ᵐ[P] Q) :
    P[({ω | (∑ i, τ i ω) ≤ T} : Set Ω).indicator (fun _ => (1 : ℝ)) | 𝓖] ≤ᵐ[P]
      fun ω => (T / m) ^ p * Q ω := by
  classical
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  let E : Set Ω := {ω | (∑ i, τ i ω) ≤ T}
  let f (i : Fin m) (ω : Ω) := (τ i ω)⁻¹ ^ p
  let c : ℝ := (T / m) ^ p / m
  have hc : 0 ≤ c := by positivity
  have hE : MeasurableSet[mΩ] E := measurableSet_le
    (Finset.measurable_sum Finset.univ fun i _ => hτm i) measurable_const
  have hsumInt : Integrable (∑ i, f i) P := integrable_finsetSum' _ (fun i _ => hInt i)
  have hscaledInt : Integrable (c • ∑ i, f i) P := hsumInt.smul c
  have hpoint : E.indicator (fun _ => (1 : ℝ)) ≤ᵐ[P] c • ∑ i, f i := by
    filter_upwards [hτ] with ω hω
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    by_cases he : ω ∈ E
    · rw [indicator_of_mem he]
      exact one_le_scaled_sum_inverse_time_steps hm hT hp hω he
    · rw [indicator_of_notMem he]
      exact mul_nonneg hc (Finset.sum_nonneg fun i _ =>
        Real.rpow_nonneg (inv_nonneg.mpr (hω i).le) p)
  have hEInt : Integrable (E.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hE
  have hmono := condExp_mono (μ := P) (m := 𝓖) hEInt hscaledInt hpoint
  have hscale := condExp_smul c (∑ i, f i) 𝓖 (μ := P)
  have hsplit := condExp_finsetSum (μ := P) (s := Finset.univ) (f := f) (fun i _ => hInt i) 𝓖
  have hQall : ∀ᵐ ω ∂P, ∀ i, P[f i | 𝓖] ω ≤ Q ω := ae_all_iff.mpr hQ
  filter_upwards [hmono, hscale, hsplit, hQall] with ω hω h₁ h₂ hQω
  calc
    P[E.indicator (fun _ => (1 : ℝ)) | 𝓖] ω ≤ P[c • ∑ i, f i | 𝓖] ω := hω
    _ = c * ∑ i, P[f i | 𝓖] ω := by rw [h₁, Pi.smul_apply, h₂, Finset.sum_apply, smul_eq_mul]
    _ ≤ c * ((m : ℝ) * Q ω) := by
      apply mul_le_mul_of_nonneg_left _ hc
      simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => hQω i)
    _ = (T / m) ^ p * Q ω := by
      dsimp [c]
      rw [← mul_assoc, div_mul_cancel₀ _ hm'.ne']

/-- The early-endpoint probability bound for nonnegative conditional expectation.
The inverse-step moments may be bounded by a random variable with infinite mean. -/
theorem condLExp_indicator_early_endpoint_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} (𝓖 : MeasurableSpace Ω) {m : ℕ} (hm : 0 < m) {T p : ℝ}
    (hT : 0 < T) (hp : 1 ≤ p) (τ : Fin m → Ω → ℝ)
    (hτ : ∀ᵐ ω ∂P, ∀ i, 0 < τ i ω)
    (hτm : ∀ i, Measurable[mΩ, borel ℝ] (τ i)) {Q : Ω → ℝ≥0∞}
    (hQ : ∀ i, condLExp 𝓖 P (fun ω => ENNReal.ofReal ((τ i ω)⁻¹ ^ p)) ≤ᵐ[P] Q) :
    condLExp 𝓖 P (({ω | (∑ i, τ i ω) ≤ T} : Set Ω).indicator (fun _ => (1 : ℝ≥0∞)))
      ≤ᵐ[P] fun ω => ENNReal.ofReal ((T / m) ^ p) * Q ω := by
  classical
  let A : Set Ω := {ω | (∑ i, τ i ω) ≤ T}
  let f (i : Fin m) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal ((τ i ω)⁻¹ ^ p)
  let c : ℝ := (T / m) ^ p / m
  have hc : 0 ≤ c := by positivity
  have hpoint : A.indicator (fun _ => (1 : ℝ≥0∞)) ≤ᵐ[P] ENNReal.ofReal c • ∑ i, f i := by
    filter_upwards [hτ] with ω hω
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    by_cases ha : ω ∈ A
    · rw [indicator_of_mem ha]
      have hb := one_le_scaled_sum_inverse_time_steps hm hT hp hω ha
      have hf (i : Fin m) (_ : i ∈ Finset.univ) : 0 ≤ (τ i ω)⁻¹ ^ p :=
        Real.rpow_nonneg (inv_nonneg.mpr (hω i).le) _
      simp only [f]
      rw [← ENNReal.ofReal_sum_of_nonneg hf, ← ENNReal.ofReal_mul hc]
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hb
    · rw [indicator_of_notMem ha]
      exact zero_le
  have hf (i : Fin m) : Measurable[mΩ, borel ℝ≥0∞] (f i) := by
    have hi := hτm i
    dsimp [f]
    fun_prop
  have hmono := condLExp_mono (mΩ := 𝓖) hpoint
  have hscale := condLExp_smul' (mΩ := 𝓖) (P := P) (∑ i, f i)
    (c := ENNReal.ofReal c) ENNReal.ofReal_ne_top
  have hsum := condLExp_finsetSum (P := P) 𝓖 Finset.univ
    (fun i => (hf i).aemeasurable)
  have hn : ENNReal.ofReal c * (m : ℝ≥0∞) = ENNReal.ofReal ((T / m) ^ p) := by
    have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    have hcast : (m : ℝ≥0∞) = ENNReal.ofReal (m : ℝ) := by simp
    rw [hcast, ← ENNReal.ofReal_mul hc]
    congr 1
    exact div_mul_cancel₀ _ hm'
  filter_upwards [hmono, hscale, hsum, ae_all_iff.mpr hQ] with ω h₁ h₂ h₃ h₄
  rw [h₂, Pi.smul_apply, h₃, Finset.sum_apply, smul_eq_mul] at h₁
  have hbound : (∑ i, condLExp 𝓖 P (f i) ω) ≤ (m : ℝ≥0∞) * Q ω := by
    calc
      (∑ i, condLExp 𝓖 P (f i) ω) ≤ ∑ _ : Fin m, Q ω :=
        Finset.sum_le_sum fun i _ => h₄ i
      _ = (m : ℝ≥0∞) * Q ω := by simp [Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ ENNReal.ofReal c * (∑ i, condLExp 𝓖 P (f i) ω) := h₁
    _ ≤ ENNReal.ofReal c * ((m : ℝ≥0∞) * Q ω) := mul_le_mul_right hbound _
    _ = ENNReal.ofReal ((T / m) ^ p) * Q ω := by rw [← mul_assoc, hn]

private theorem le_inv_add_mul_sq {a x : ℝ≥0∞} (ha : a ≠ 0) (hat : a ≠ ⊤) :
    x ≤ a⁻¹ + a * x ^ (2 : ℕ) := by
  rcases le_or_gt x a⁻¹ with h | h
  · exact h.trans le_self_add
  · have hax : 1 ≤ a * x := by
      rw [← ENNReal.mul_inv_cancel ha hat]
      exact mul_le_mul_right h.le _
    calc
      x = 1 * x := (one_mul x).symm
      _ ≤ (a * x) * x := mul_le_mul_left hax _
      _ = a * x ^ (2 : ℕ) := by rw [pow_two, mul_assoc]
      _ ≤ _ := le_add_self

/-- The contribution on an early-endpoint event is controlled by its conditional
probability and the conditional second moment. The positive scale `a` balances the
two bounds before summing over the endpoints. -/
theorem condLExp_indicator_le_of_secondMoment_and_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure[mΩ] Ω} (𝓖 : MeasurableSpace Ω) {A : Set Ω} (hA : MeasurableSet[mΩ] A)
    {X Qtail Qsquare : Ω → ℝ≥0∞} {a : ℝ≥0∞} (ha : a ≠ 0) (hat : a ≠ ⊤)
    (hTail : condLExp 𝓖 P (A.indicator (fun _ => (1 : ℝ≥0∞))) ≤ᵐ[P]
      fun ω => a ^ (2 : ℕ) * Qtail ω)
    (hSquare : condLExp 𝓖 P (fun ω => X ω ^ (2 : ℕ)) ≤ᵐ[P] Qsquare) :
    condLExp 𝓖 P (A.indicator X) ≤ᵐ[P] fun ω => a * (Qtail ω + Qsquare ω) := by
  let I : Ω → ℝ≥0∞ := A.indicator (fun _ => 1)
  let W : Ω → ℝ≥0∞ := fun ω => X ω ^ (2 : ℕ)
  have hM : Measurable[mΩ, borel ℝ≥0∞] I := (measurable_const.indicator hA)
  have hpoint : A.indicator X ≤ᵐ[P] a⁻¹ • I + a • W := ae_of_all _ fun ω => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, I, W]
    by_cases h : ω ∈ A
    · simpa only [indicator_of_mem h, mul_one] using le_inv_add_mul_sq (x := X ω) ha hat
    · rw [indicator_of_notMem h]
      exact zero_le
  have hmono := condLExp_mono (mΩ := 𝓖) hpoint
  have hadd := condLExp_add_left (mΩ := 𝓖) (P := P) (a • W)
    (hM.aemeasurable.const_smul a⁻¹)
  have hi := condLExp_smul' (mΩ := 𝓖) (P := P) I (ENNReal.inv_ne_top.2 ha)
  have hw := condLExp_smul' (mΩ := 𝓖) (P := P) W hat
  filter_upwards [hmono, hadd, hi, hw, hTail, hSquare] with ω h₀ h₁ h₂ h₃ h₄ h₅
  rw [h₁, Pi.add_apply, h₂, h₃] at h₀
  simp only [Pi.smul_apply, smul_eq_mul] at h₀
  refine h₀.trans ((add_le_add (mul_le_mul_right h₄ _) (mul_le_mul_right h₅ _)).trans_eq ?_)
  have he : a⁻¹ * (a ^ (2 : ℕ) * Qtail ω) = a * Qtail ω := by
    calc
      _ = ((a⁻¹ * a) * a) * Qtail ω := by rw [pow_two]; ac_rfl
      _ = _ := by rw [mul_comm a⁻¹ a, ENNReal.mul_inv_cancel ha hat, one_mul]
  rw [he, mul_add]

/-- The conditional short-time maximum is bounded by summing the early-endpoint
contributions, with weight `(T/(n+1))^(2p)` for the `(n+1)`-st endpoint.
In the restart application `X n` is the inverse `p`-th power of its step length. -/
theorem condLExp_iSup_early_endpoint_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure[mΩ] Ω} (𝓖 : MeasurableSpace Ω) {T p : ℝ} (hT : 0 < T) (hp : 1 ≤ p)
    (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet[mΩ] (A n))
    (X : ℕ → Ω → ℝ≥0∞) (hX : ∀ n, Measurable[mΩ, borel ℝ≥0∞] (X n))
    {Qtail Qsquare : Ω → ℝ≥0∞}
    (hTail : ∀ n, condLExp 𝓖 P ((A n).indicator (fun _ => (1 : ℝ≥0∞))) ≤ᵐ[P]
      fun ω => ENNReal.ofReal ((T / ((n : ℝ) + 1)) ^ (4 * p)) * Qtail ω)
    (hSquare : ∀ n, condLExp 𝓖 P (fun ω => X n ω ^ (2 : ℕ)) ≤ᵐ[P] Qsquare) :
    condLExp 𝓖 P (fun ω => ⨆ n, (A n).indicator (X n) ω) ≤ᵐ[P] fun ω =>
      ENNReal.ofReal (∑' n : ℕ, (T / ((n : ℝ) + 1)) ^ (2 * p)) * (Qtail ω + Qsquare ω) := by
  let w (n : ℕ) : ℝ := (T / ((n : ℝ) + 1)) ^ (2 * p)
  let Y (n : ℕ) : Ω → ℝ≥0∞ := (A n).indicator (X n)
  have hw (n : ℕ) : 0 < w n := Real.rpow_pos_of_pos (div_pos hT (by positivity)) _
  have hsumW : Summable w := by
    have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (2 * p)) := by
      have hq : 1 < 2 * p := by linarith
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hq)
    have he : w = fun n : ℕ => T ^ (2 * p) * (1 / ((n : ℝ) + 1) ^ (2 * p)) := by
      funext n
      change (T / ((n : ℝ) + 1)) ^ (2 * p) =
        T ^ (2 * p) * (1 / ((n : ℝ) + 1) ^ (2 * p))
      rw [Real.div_rpow hT.le (by positivity), div_eq_mul_inv, one_div]
    rw [he]
    exact hs.mul_left _
  have hY (n : ℕ) : condLExp 𝓖 P (Y n) ≤ᵐ[P] fun ω =>
      ENNReal.ofReal (w n) * (Qtail ω + Qsquare ω) := by
    have hpow : (ENNReal.ofReal (w n)) ^ (2 : ℕ) =
        ENNReal.ofReal ((T / ((n : ℝ) + 1)) ^ (4 * p)) := by
      rw [← ENNReal.ofReal_pow (hw n).le, pow_two]
      congr 1
      exact (Real.rpow_add (div_pos hT (by positivity)) (2 * p) (2 * p)).symm.trans
        (by ring_nf)
    have ht : condLExp 𝓖 P ((A n).indicator (fun _ => (1 : ℝ≥0∞))) ≤ᵐ[P]
        fun ω => (ENNReal.ofReal (w n)) ^ (2 : ℕ) * Qtail ω := by
      simpa only [hpow] using hTail n
    exact condLExp_indicator_le_of_secondMoment_and_tail (mΩ := mΩ) (P := P) 𝓖 (hA n)
      (ENNReal.ofReal_pos.mpr (hw n)).ne' ENNReal.ofReal_ne_top ht (hSquare n)
  have hpt : (fun ω => ⨆ n, Y n ω) ≤ᵐ[P] ∑' n, Y n := ae_of_all _ fun ω => by
    simp only [ENNReal.tsum_apply]
    exact iSup_le fun n => le_tsum (fun n => Y n ω) n
  have hmono := condLExp_mono (mΩ := 𝓖) hpt
  have hsum := condLExp_tsum 𝓖 (P := P) (X := Y)
    (fun n => ((hX n).indicator (hA n)).aemeasurable)
  filter_upwards [hmono, hsum, ae_all_iff.mpr hY] with ω h₁ h₂ h₃
  rw [h₂, ENNReal.tsum_apply] at h₁
  refine h₁.trans ((tsum_le_tsum h₃).trans_eq ?_)
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun n => (hw n).le) hsumW]

/-- Conditional maximum of the inverse restart lengths through the short-time
window, given uniform conditional inverse-step moments at orders `4 * p`
and `2 * p`. The zero-based length `τ n` ends at the `n + 1`-st endpoint. -/
theorem condLExp_iSup_inverse_time_steps_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} (𝓖 : MeasurableSpace Ω) {T p : ℝ} (hT : 0 < T) (hp : 1 ≤ p)
    (τ : ℕ → Ω → ℝ) (hτ : ∀ᵐ ω ∂P, ∀ n, 0 < τ n ω)
    (hτm : ∀ n, Measurable[mΩ, borel ℝ] (τ n)) {Q₄ Q₂ : Ω → ℝ≥0∞}
    (h₄ : ∀ n, condLExp 𝓖 P (fun ω => ENNReal.ofReal ((τ n ω)⁻¹ ^ (4 * p))) ≤ᵐ[P] Q₄)
    (h₂ : ∀ n, condLExp 𝓖 P (fun ω => ENNReal.ofReal ((τ n ω)⁻¹ ^ (2 * p))) ≤ᵐ[P] Q₂) :
    condLExp 𝓖 P (fun ω => ⨆ n : ℕ,
      ({ω' | (∑ i : Fin (n + 1), τ i ω') ≤ T} : Set Ω).indicator
        (fun ω' => ENNReal.ofReal ((τ n ω')⁻¹ ^ p)) ω) ≤ᵐ[P] fun ω =>
        ENNReal.ofReal (∑' n : ℕ, (T / ((n : ℝ) + 1)) ^ (2 * p)) * (Q₄ ω + Q₂ ω) := by
  let A (n : ℕ) : Set Ω := {ω | (∑ i : Fin (n + 1), τ i ω) ≤ T}
  let X (n : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal ((τ n ω)⁻¹ ^ p)
  have hA (n : ℕ) : MeasurableSet[mΩ] (A n) :=
    measurableSet_le (Finset.measurable_sum Finset.univ fun i _ => hτm i) measurable_const
  have hX (n : ℕ) : Measurable[mΩ, borel ℝ≥0∞] (X n) := by
    have hm := hτm n
    dsimp [X]
    fun_prop
  have hTail (n : ℕ) : condLExp 𝓖 P ((A n).indicator (fun _ => (1 : ℝ≥0∞))) ≤ᵐ[P]
      fun ω => ENNReal.ofReal ((T / ((n : ℝ) + 1)) ^ (4 * p)) * Q₄ ω := by
    have hp₄ : 1 ≤ 4 * p := by linarith
    have hpos : ∀ᵐ ω ∂P, ∀ i : Fin (n + 1), 0 < τ i ω :=
      hτ.mono fun _ h i => h i
    simpa only [A, Nat.cast_succ] using
      condLExp_indicator_early_endpoint_le (mΩ := mΩ) (P := P) 𝓖 (Nat.succ_pos n) hT hp₄
        (fun i : Fin (n + 1) => τ i) hpos (fun i => hτm i) (fun i => h₄ i)
  have hSquare (n : ℕ) : condLExp 𝓖 P (fun ω => X n ω ^ (2 : ℕ)) ≤ᵐ[P] Q₂ := by
    have he : (fun ω => X n ω ^ (2 : ℕ)) =ᵐ[P]
        (fun ω => ENNReal.ofReal ((τ n ω)⁻¹ ^ (2 * p))) := hτ.mono fun ω hω => by
      have hpos : 0 < (τ n ω)⁻¹ := inv_pos.mpr (hω n)
      change ENNReal.ofReal ((τ n ω)⁻¹ ^ p) ^ (2 : ℕ) =
        ENNReal.ofReal ((τ n ω)⁻¹ ^ (2 * p))
      rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hpos.le p), pow_two]
      congr 1
      rw [← Real.rpow_add hpos]
      ring_nf
    filter_upwards [condLExp_congr_ae (mΩ := 𝓖) he, h₂ n] with ω hEq hLe
    exact hEq.le.trans hLe
  exact condLExp_iSup_early_endpoint_le (mΩ := mΩ) (P := P) 𝓖 hT hp A hA X hX hTail hSquare

/-- The time-zero case of the deterministic-time gauge moment bound (TeX L15610).
The prescribed initial datum gives the same finite value under initial conditioning. -/
theorem condLExp_gaugeInvNorm_at_zero {n : ℕ} {𝔤 V Ω : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓖 : MeasurableSpace Ω) (h𝓖 : 𝓖 ≤ mΩ)
    (S : YMHSetting n 𝔤 V) {κ p : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hp : 1 ≤ p)
    {A₀ : TestDual (OneFormVal 𝔤)} {Φ₀ : TestDual V}
    (hA₀ : A₀ ∈ negHolderSpace (-κ)) (hΦ₀ : Φ₀ ∈ negHolderSpace (-κ))
    {A : Ω → ℝ → TestDual (OneFormVal 𝔤)} {Φ : Ω → ℝ → TestDual V}
    (hzero : ∀ ω, A ω 0 = A₀ ∧ Φ ω 0 = Φ₀) :
    condLExp 𝓖 P (fun ω => gaugeInvNorm S κ (A ω 0) (Φ ω 0) ^ p) =
        (fun _ => gaugeInvNorm S κ A₀ Φ₀ ^ p) ∧
      gaugeInvNorm S κ A₀ Φ₀ ^ p < ⊤ := by
  have hconst : (fun ω => gaugeInvNorm S κ (A ω 0) (Φ ω 0) ^ p) =
      (fun _ => gaugeInvNorm S κ A₀ Φ₀ ^ p) := by
    funext ω
    rw [(hzero ω).1, (hzero ω).2]
  rw [hconst, condLExp_const h𝓖 P]
  exact ⟨rfl, ENNReal.rpow_lt_top_of_nonneg (zero_le_one.trans hp)
    (gaugeInvNorm_lt_top S hκ hκ' hA₀ hΦ₀).ne⟩

end YangMillsGlobal

namespace YangMillsGlobal.Modified

open ProbabilityTheory
open scoped NNReal Topology

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Noise" => NoiseSpace 𝔤 V
local notation "Conn" => OneFormVal 𝔤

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

private theorem inverse_length_tower_before_Young_internal [IsProbabilityMeasure P]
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
      condLExp (R.G m) P
        (fun x => ENNReal.ofReal B * (1 + ENNReal.ofReal (R.X k (m + 1) x ^ q))) := by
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
  exact (condLExp_condLExp_of_le (R.G.mono (Nat.le_succ m)) (R.G.le j) _).symm.le.trans
    ((condLExp_mono hDom).trans hBound)

/-- A coefficient for the inverse-length moments, determined by the numeric
run parameters and the existing level and energy moment coefficients. -/
noncomputable def inverseLengthMomentBoundCoefficient (ϰ ε δ c q Clevel Cenergy : ℝ) : ℝ :=
  let A := 2 / ε + δ⁻¹ + ε⁻¹ + 1
  let lam := lambda1Of ϰ
  let J := q / (lam * c ^ (1 + q / lam)) * Real.Gamma (q / lam)
  let H := (3 * A) ^ q + J
  max (H * (2 + (2 : ℝ) ^ q)) (H * (1 + Clevel) * (1 + Cenergy)) + 1

/-- The inverse lengths have uniform conditional moments at the initial history,
with the energy and level exponent `4 * q` from the discrete moment row. -/
theorem condLExp_inverse_length_le_initial_energy_internal [IsProbabilityMeasure P]
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R)
    {c q L₀ : ℝ} {Cshort : ℝ → ℝ} {Crare : ℝ → ℝ → ℝ} {CU : ℝ → ℝ}
    (hγ : 0 ≤ k.γ₁) (hϰ : 0 < ϰ) (hε : 0 < ε) (hδ : 0 < δ)
    (hq : 1 ≤ q) (hL₀ : 1 ≤ L₀) (hLinit : (b₀.val.2 : ℝ) ≤ 2 * L₀)
    (hInverse : ModifiedInverseAt D k R P W c Cshort)
    (hRare : RareErrorsAt D k R P W Crare) (hUniform : UniformAt D k R P W L₀ CU) :
    let C := inverseLengthMomentBoundCoefficient ϰ ε δ c q (Crare 1 q) (CU q)
    0 < C ∧ ∀ m : ℕ,
      condLExp (𝓕 0) P (fun x => ENNReal.ofReal (R.τ D W (m + 1) x ^ (-q))) ≤ᵐ[P]
        fun x => ENNReal.ofReal C *
          (1 + R.XENN k 0 x ^ (4 * q) + ENNReal.ofReal L₀ ^ (4 * q)) := by
  intro C
  let A : ℝ := 2 / ε + δ⁻¹ + ε⁻¹ + 1
  let lam := lambda1Of ϰ
  let J : ℝ := q / (lam * c ^ (1 + q / lam)) * Real.Gamma (q / lam)
  let M := Crare 1 q
  let H := (3 * A) ^ q + J
  let B := H * (1 + M)
  let D₀ := H * (2 + (2 : ℝ) ^ q)
  let D₁ := B * (1 + CU q)
  let Q (x : Ω) : ℝ≥0∞ :=
    1 + R.XENN k 0 x ^ (4 * q) + ENNReal.ofReal L₀ ^ (4 * q)
  have hqPos : 0 < q := zero_lt_one.trans_le hq
  have hL₀n : 0 ≤ L₀ := zero_le_one.trans hL₀
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hLam : 0 < lam := pow_pos hϰ _
  have hJ : 0 ≤ J := by
    dsimp only [J]
    exact mul_nonneg (div_nonneg hqPos.le (mul_nonneg hLam.le (Real.rpow_nonneg hInverse.1.le _)))
      (Real.Gamma_pos_of_pos (div_pos hqPos hLam)).le
  obtain ⟨hM, hRareQ⟩ := hRare 1 q zero_lt_one hqPos
  obtain ⟨hU, Zn, _, hZn, _, hUnif⟩ := hUniform.2.2 q hq
  have hH : 0 ≤ H := add_nonneg (Real.rpow_nonneg (by positivity) _) hJ
  have hB : 0 ≤ B := mul_nonneg hH (by dsimp only [M]; linarith)
  have hC : 0 < C := by
    change 0 < max D₀ D₁ + 1
    dsimp only [D₀, D₁]
    positivity
  have hC₀ : D₀ ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hC₁ : D₁ ≤ C := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hG₀ := uniform_G_zero hRun.1
  have hLpos (m : ℕ) (x : Ω) : 0 ≤ R.L m x := Nat.cast_nonneg _
  have hXpos (m : ℕ) (x : Ω) : 0 ≤ R.X k m x := ENNReal.toReal_nonneg
  have hCap (m : ℕ) (x : Ω) :
      (R.T (m + 1) x)⁻¹ ≤ A * (1 + R.X k m x + R.L m x) := by
    have hb := hInverse.2.1 m x
    have he : 0 ≤ 2 / ε := by positivity
    have hd : 0 ≤ δ⁻¹ + ε⁻¹ := by positivity
    have hx := hXpos m x
    have hl := hLpos m x
    dsimp only [A]
    nlinarith only [hb, mul_nonneg hl he, mul_nonneg hx hd, mul_nonneg hl hd, hx, he]
  have hInv (m : ℕ) : condLExp (R.G m) P
        (fun x => ENNReal.ofReal (R.τ D W (m + 1) x ^ (-q))) ≤ᵐ[P]
      fun x => ENNReal.ofReal (R.T (m + 1) x ^ (-q) + J) :=
    ((hInverse.2.2 q hq).2 m).2.1
  have hLevel (m : ℕ) : condMoment P (R.G m) q (R.L (m + 1)) ≤ᵐ[P] fun x =>
      ENNReal.ofReal M * condMoment P (R.G m) (q / 10) (R.X k (m + 1)) x + ENNReal.ofReal M :=
    (hRareQ m).mono fun _ hx => hx.2.2.2.1
  have hUbound (n : ℕ) : condLExp (𝓕 0) P (fun x => R.XENN k n x ^ q) ≤ᵐ[P]
      fun x => ENNReal.ofReal (CU q) * (R.XENN k 0 x ^ (4 * q) + ENNReal.ofReal L₀ ^ (4 * q)) := by
    filter_upwards [(hZn n).2.2, hUnif] with x hx hbound
    exact hx.symm.le.trans ((le_iSup (fun i => Zn i x) n).trans hbound.1)
  refine ⟨hC, ?_⟩
  intro m
  cases m with
  | zero =>
    have hStep := hInv 0
    rw [hG₀] at hStep
    filter_upwards [hStep, uniform_X_lower (P := P) (R := R) hγ 0,
      uniform_X_moment_eq (P := P) (R := R) hγ (4 * q) (by positivity)] with x hx hXone hXeq
    have hK := uniform_cap_power_bound (hXpos 0 x) (hLpos 0 x)
      (NNReal.coe_nonneg (R.TNN 1 x)) hqPos.le hA hJ (hCap 0 x)
    have hL : R.L 0 x ≤ 2 * L₀ := by
      change ((R.state 0 x).val.2 : ℝ) ≤ 2 * L₀
      rw [congrFun hRun.1.2.1 x]
      exact hLinit
    have hXq : ENNReal.ofReal (R.X k 0 x ^ q) ≤ R.XENN k 0 x ^ (4 * q) := by
      rw [← hXeq 0]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le
        (by linarith : 1 ≤ R.X k 0 x) (by linarith))
    have hLq : ENNReal.ofReal (R.L 0 x ^ q) ≤
        ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal L₀ ^ (4 * q) := by
      have hw : R.L 0 x ^ q ≤ (2 : ℝ) ^ q * L₀ ^ (4 * q) := calc
        _ ≤ (2 * L₀) ^ q := Real.rpow_le_rpow (hLpos 0 x) hL hqPos.le
        _ = (2 : ℝ) ^ q * L₀ ^ q := Real.mul_rpow (by norm_num) hL₀n
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hL₀ (by linarith)) (Real.rpow_nonneg (by norm_num) _)
      simpa only [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
        ENNReal.ofReal_rpow_of_nonneg hL₀n (by positivity : 0 ≤ 4 * q)] using
          ENNReal.ofReal_le_ofReal hw
    have hQone : (1 : ℝ≥0∞) ≤ Q x := le_self_add.trans le_self_add
    have hQX : R.XENN k 0 x ^ (4 * q) ≤ Q x := le_add_self.trans le_self_add
    have hQL : ENNReal.ofReal L₀ ^ (4 * q) ≤ Q x := le_add_self
    have hCapPow : ENNReal.ofReal ((R.T 1 x) ^ (-q) + J) ≤
        ENNReal.ofReal H * (1 + ENNReal.ofReal (R.X k 0 x ^ q) + ENNReal.ofReal (R.L 0 x ^ q)) := by
      refine (ENNReal.ofReal_le_ofReal hK).trans_eq ?_
      rw [ENNReal.ofReal_mul hH,
        ENNReal.ofReal_add (add_nonneg zero_le_one (Real.rpow_nonneg (hXpos 0 x) _))
          (Real.rpow_nonneg (hLpos 0 x) _),
        ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (hXpos 0 x) _), ENNReal.ofReal_one]
    calc
      _ ≤ ENNReal.ofReal H * (1 + ENNReal.ofReal (R.X k 0 x ^ q) +
          ENNReal.ofReal (R.L 0 x ^ q)) := hx.trans hCapPow
      _ ≤ ENNReal.ofReal H * (Q x + Q x + ENNReal.ofReal ((2 : ℝ) ^ q) * Q x) :=
        mul_le_mul_right (add_le_add (add_le_add hQone (hXq.trans hQX))
          (hLq.trans (mul_le_mul_right hQL _))) _
      _ = ENNReal.ofReal D₀ * Q x := by
        dsimp only [D₀]
        rw [ENNReal.ofReal_mul hH, ENNReal.ofReal_add (by norm_num)
          (Real.rpow_nonneg (by norm_num) _), ENNReal.ofReal_ofNat, mul_assoc, add_mul, two_mul]
      _ ≤ ENNReal.ofReal C * Q x := mul_le_mul_left (ENNReal.ofReal_le_ofReal hC₀) _
  | succ m =>
    let j := m + 1
    let F (x : Ω) := ENNReal.ofReal (R.τ D W (m + 2) x ^ (-q))
    let Xq (x : Ω) := ENNReal.ofReal (R.X k j x ^ q)
    let G (x : Ω) := ENNReal.ofReal B * (1 + Xq x)
    have hHist := inverse_length_tower_before_Young_internal hRun hγ hA hJ hM.le hq
      hCap hInv hLevel m
    have hGle : 𝓕 0 ≤ R.G m := hG₀ ▸ R.G.mono (Nat.zero_le m)
    have hDom : condLExp (𝓕 0) P F ≤ᵐ[P] condLExp (𝓕 0) P G :=
      (condLExp_condLExp_of_le hGle (R.G.le m) F).symm.le.trans
        ((condLExp_mono hHist).trans (condLExp_condLExp_of_le hGle (R.G.le m) G).le)
    have hXm : Measurable[mΩ] (R.X k j) :=
      (hRun.2.2.1 j).2.ennreal_toReal.mono (R.G.le j) le_rfl
    have hXq : AEMeasurable Xq P := (hXm.pow_const q).ennreal_ofReal.aemeasurable
    have hLift := condLExp_smul (mΩ := 𝓕 0) (fun x => 1 + Xq x)
      (aemeasurable_const.add hXq) (ENNReal.ofReal B)
    have hAdd := condLExp_add_left (mΩ := 𝓕 0) Xq
      (aemeasurable_const : AEMeasurable (fun _ : Ω => (1 : ℝ≥0∞)) P)
    rw [condLExp_const (𝓕.le 0) P 1] at hAdd
    have hXE : Xq =ᵐ[P] fun x => R.XENN k j x ^ q :=
      (uniform_X_moment_eq (P := P) (R := R) hγ q hqPos.le).mono fun _ hx => hx j
    have hCX := condLExp_congr_ae (mΩ := 𝓕 0) hXE
    filter_upwards [hDom, hLift, hAdd, hCX, hUbound j] with x hdom hmul hadd hcx hu
    let Q₀ := R.XENN k 0 x ^ (4 * q) + ENNReal.ofReal L₀ ^ (4 * q)
    have hQ : Q x = 1 + Q₀ := by simp only [Q, Q₀, add_assoc]
    change condLExp (𝓕 0) P F x ≤ _
    calc
      _ ≤ condLExp (𝓕 0) P G x := hdom
      _ = ENNReal.ofReal B * (1 + condLExp (𝓕 0) P Xq x) := by
        calc
          _ = ENNReal.ofReal B * condLExp (𝓕 0) P (fun y => 1 + Xq y) x := hmul
          _ = _ := congrArg (ENNReal.ofReal B * ·) hadd
      _ ≤ ENNReal.ofReal B * (1 + ENNReal.ofReal (CU q) * Q₀) := by
        rw [hcx]
        exact mul_le_mul_right (add_le_add le_rfl hu) _
      _ ≤ ENNReal.ofReal B * ((1 + ENNReal.ofReal (CU q)) * Q x) := by
        have hOneQ : (1 : ℝ≥0∞) ≤ Q x := by rw [hQ]; exact le_self_add
        have hSubQ : Q₀ ≤ Q x := by rw [hQ]; exact le_add_self
        rw [add_mul, one_mul]
        exact mul_le_mul_right (add_le_add hOneQ (mul_le_mul_right hSubQ _)) _
      _ = ENNReal.ofReal D₁ * Q x := by
        dsimp only [D₁]
        rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_add zero_le_one hU.le,
          ENNReal.ofReal_one, mul_assoc]
      _ ≤ ENNReal.ofReal C * Q x := mul_le_mul_left (ENNReal.ofReal_le_ofReal hC₁) _

/-- Initial-window conditional maximum of the inverse lengths, at the exponent
used by the short-slab gauge-norm bound. -/
theorem condLExp_short_inverse_length_sup_le_initial_energy_internal [IsProbabilityMeasure P]
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R)
    {c p L₀ : ℝ} {Cshort : ℝ → ℝ} {Crare : ℝ → ℝ → ℝ} {CU : ℝ → ℝ}
    (hγ : 0 ≤ k.γ₁) (hϰ : 0 < ϰ) (hε : 0 < ε) (hδ : 0 < δ)
    (hp : 1 ≤ p) (hL₀ : 1 ≤ L₀) (hLevel : (b₀.val.2 : ℝ) ≤ 2 * L₀)
    (hInverse : ModifiedInverseAt D k R P W c Cshort)
    (hRare : RareErrorsAt D k R P W Crare) (hUniform : UniformAt D k R P W L₀ CU) :
    let τ (m : ℕ) := R.τ D W (m + 1)
    let C₄ := inverseLengthMomentBoundCoefficient ϰ ε δ c (4 * (4 * p))
      (Crare 1 (4 * (4 * p))) (CU (4 * (4 * p)))
    let C₂ := inverseLengthMomentBoundCoefficient ϰ ε δ c (2 * (4 * p))
      (Crare 1 (2 * (4 * p))) (CU (2 * (4 * p)))
    0 < C₄ + C₂ ∧
      condLExp (𝓕 0) P (fun x => ⨆ m : ℕ,
        ({y | (∑ i : Fin (m + 1), τ i y) ≤ 10 * δ} : Set Ω).indicator
          (fun y => ENNReal.ofReal ((τ m y)⁻¹ ^ (4 * p))) x) ≤ᵐ[P]
        fun x => ENNReal.ofReal (∑' m : ℕ, (10 * δ / ((m : ℝ) + 1)) ^ (8 * p)) *
          (ENNReal.ofReal (C₄ + C₂) *
            (1 + R.XENN k 0 x ^ (64 * p) + ENNReal.ofReal L₀ ^ (64 * p))) := by
  intro τ C₄ C₂
  have hPos : ∀ᵐ x ∂P, ∀ m, 0 < τ m x := by
    rw [ae_all_iff]
    intro m
    exact (hRun.1.2.2.2.2 m).mono fun _ hx => NNReal.coe_pos.mpr hx.1
  have hMeas (m : ℕ) : Measurable[mΩ, borel ℝ] (τ m) :=
    measurable_coe_nnreal_real.comp ((hInverse.2.2 1 le_rfl).2 m).1
  have hE (q : ℝ) (m : ℕ) :
      (fun x => ENNReal.ofReal (τ m x ^ (-q))) =
        (fun x => ENNReal.ofReal ((τ m x)⁻¹ ^ q)) := by
    funext x
    congr 1
    have hn : 0 ≤ τ m x := NNReal.coe_nonneg _
    rw [Real.rpow_neg hn, Real.inv_rpow hn]
  obtain ⟨hC₄, hI₄⟩ := condLExp_inverse_length_le_initial_energy_internal
    (q := 4 * (4 * p)) hRun hγ hϰ hε hδ (by linarith) hL₀ hLevel hInverse hRare hUniform
  obtain ⟨hC₂, hI₂⟩ := condLExp_inverse_length_le_initial_energy_internal
    (q := 2 * (4 * p)) hRun hγ hϰ hε hδ (by linarith) hL₀ hLevel hInverse hRare hUniform
  let Q (x : Ω) : ℝ≥0∞ := 1 + R.XENN k 0 x ^ (64 * p) + ENNReal.ofReal L₀ ^ (64 * p)
  have h₄ (m : ℕ) : condLExp (𝓕 0) P (fun x => ENNReal.ofReal ((τ m x)⁻¹ ^ (4 * (4 * p)))) ≤ᵐ[P]
      fun x => ENNReal.ofReal C₄ * Q x := by
    have h := hI₄ m
    change condLExp (𝓕 0) P (fun x => ENNReal.ofReal (τ m x ^ (-(4 * (4 * p))))) ≤ᵐ[P] _ at h
    rw [hE (4 * (4 * p)) m] at h
    simpa only [Q, show 4 * (4 * (4 * p)) = 64 * p by ring] using h
  have h₂ (m : ℕ) : condLExp (𝓕 0) P (fun x => ENNReal.ofReal ((τ m x)⁻¹ ^ (2 * (4 * p)))) ≤ᵐ[P]
      fun x => ENNReal.ofReal C₂ * Q x := by
    have h := hI₂ m
    change condLExp (𝓕 0) P (fun x => ENNReal.ofReal (τ m x ^ (-(2 * (4 * p))))) ≤ᵐ[P] _ at h
    rw [hE (2 * (4 * p)) m, show 4 * (2 * (4 * p)) = 32 * p by ring] at h
    refine h.trans (ae_of_all P fun x => ?_)
    have hX : (1 : ℝ≥0∞) ≤ R.XENN k 0 x :=
      (by norm_num : (1 : ℝ≥0∞) ≤ 10).trans (show 10 ≤ R.XENN k 0 x from le_add_self)
    have hL : (1 : ℝ≥0∞) ≤ ENNReal.ofReal L₀ := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hL₀
    have hExp : 32 * p ≤ 64 * p := by linarith
    exact mul_le_mul_right (add_le_add
      (add_le_add le_rfl (ENNReal.rpow_le_rpow_of_exponent_le hX hExp))
      (ENNReal.rpow_le_rpow_of_exponent_le hL hExp)) _
  refine ⟨add_pos hC₄ hC₂, ?_⟩
  have hMax := condLExp_iSup_inverse_time_steps_le (𝓕 0)
    (show 0 < 10 * δ by positivity) (p := 4 * p) (by linarith) τ hPos hMeas h₄ h₂
  have hCoeff : ENNReal.ofReal (C₄ + C₂) = ENNReal.ofReal C₄ + ENNReal.ofReal C₂ :=
    ENNReal.ofReal_add hC₄.le hC₂.le
  simpa only [Q, show 2 * (4 * p) = 8 * p by ring, hCoeff, add_mul] using hMax

/-- At every positive time in the first five caps, the actual pasted field has
its gauge-norm power bounded by the inverse-length maximum through ten caps. -/
theorem actual_run_shortWindow_gaugeInvNorm_rpow_le_internal
    (hRun : RunData D k χ ρ P 𝓕 W b₀ R)
    {L₀ : ℝ} {CU : ℝ → ℝ} (hUniform : UniformAt D k R P W L₀ CU)
    {X : Ω → ℝ → TestDual (OneFormVal 𝔤) × TestDual V}
    (hGlue : ∀ᵐ x ∂P, ∀ m (t : ℝ),
      t ∈ Ioc (R.tReal m x) (R.tReal (m + 1) x) →
      X x t = let u := D.base.path (R.runInput W m x)
        (u.A (t - R.tReal m x), u.H (t - R.tReal m x)))
    {C p : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hrow : ∀ m : ℕ, ∀ᵐ x ∂P,
      let u := D.base.path (R.runInput W m x)
      let τ := R.τ D W (m + 1) x
      ∀ s ∈ Ioc (0 : ℝ) τ,
        gaugeInvNorm S (kappaOf ϰ) (u.A s) (u.H s) ≤
          ENNReal.ofReal (C * τ⁻¹ ^ (4 : ℕ))) :
    let τ (m : ℕ) := R.τ D W (m + 1)
    ∀ᵐ x ∂P, ∀ t ∈ Ioc (0 : ℝ) (5 * δ),
      gaugeInvNorm S (kappaOf ϰ) (X x t).1 (X x t).2 ^ p ≤
        (ENNReal.ofReal C) ^ p * ⨆ m : ℕ,
          ({y | (∑ i : Fin (m + 1), τ i y) ≤ 10 * δ} : Set Ω).indicator
            (fun y => ENNReal.ofReal ((τ m y)⁻¹ ^ (4 * p))) x := by
  intro τ
  have hSteps := ae_all_iff.mpr hRun.2.2.2.2
  have hAll := ae_all_iff.mpr hrow
  filter_upwards [hSteps, hAll, hUniform.1, hGlue] with x hxStep hxRow hxDiv hxGlue
  let e (m : ℕ) : ℝ≥0 := ∑ j ∈ Finset.range m, R.τNN D W (j + 1) x
  have hzero : e 0 = 0 := by simp [e]
  have hT (m : ℕ) : R.t m x = (e m : WithTop ℝ≥0) := clock_sum hRun m x
  have he : StrictMono e := by
    apply strictMono_nat_of_lt_succ
    intro m
    dsimp only [e]
    rw [Finset.sum_range_succ]
    exact lt_add_of_pos_right _ (hxStep m).1
  have hcof (r : ℝ≥0) : ∃ m, r ≤ e m := by
    have hneigh : Ioi (r : WithTop ℝ≥0) ∈ 𝓝 (⊤ : WithTop ℝ≥0) :=
      Ioi_mem_nhds (WithTop.coe_lt_top r)
    obtain ⟨m, hm⟩ := (hxDiv.eventually hneigh).exists
    change (r : WithTop ℝ≥0) < R.t m x at hm
    rw [hT m] at hm
    exact ⟨m, (WithTop.coe_lt_coe.mp hm).le⟩
  have hReal (m : ℕ) : (e m : ℝ) = R.tReal m x := by
    rw [realClock_sum hRun m x]
    simp only [e, NNReal.coe_sum, ModifiedRun.τ]
  have hGap (m : ℕ) : (e (m + 1) : ℝ) - (e m : ℝ) = τ m x := by
    simp only [e, τ, Finset.sum_range_succ, NNReal.coe_add, ModifiedRun.τ,
      add_sub_cancel_left]
  have hCap (m : ℕ) : (e (m + 1) : ℝ) - (e m : ℝ) ≤ δ := by
    rw [hGap]
    have hBound := (forecast_cap_le_min_internal S (r := rOf ϰ) (γ₀ := γ₀) hε hδ.le
      (R.state m x).val.1.Aplus (R.state m x).val.1.Hplus
      (R.state m x).val.2).trans (min_le_right _ _)
    exact (NNReal.coe_le_coe.mpr (hxStep m).2.1).trans hBound
  intro t ht
  obtain ⟨m, _, hLocal, hEnd⟩ :=
    exists_stoppedEndpoint_Ioc_of_mem_shortWindow he hzero hcof hCap 0 ht
  have hLoc : t ∈ Ioc (e m : ℝ) (e (m + 1)) := by
    simpa only [hzero, NNReal.coe_zero, zero_add] using hLocal
  have hTime : t - (e m : ℝ) ∈ Ioc 0 (τ m x) := by
    rw [← hGap m]
    exact ⟨sub_pos.mpr hLoc.1, sub_le_sub_right hLoc.2 _⟩
  have hFin : (∑ i : Fin (m + 1), τ i x) = (e (m + 1) : ℝ) := by
    exact (Fin.sum_univ_eq_sum_range (fun i => τ i x) (m + 1)).trans
      ((realClock_sum hRun (m + 1) x).symm.trans (hReal (m + 1)).symm)
  have hMember : x ∈ {y | (∑ i : Fin (m + 1), τ i y) ≤ 10 * δ} := by
    change (∑ i : Fin (m + 1), τ i x) ≤ 10 * δ
    rw [hFin]
    have hEnd' : (e (m + 1) : ℝ) ≤ 6 * δ := by
      simpa only [hzero, NNReal.coe_zero, zero_add] using hEnd
    linarith
  have hEv : X x t = let u := D.base.path (R.runInput W m x)
      (u.A (t - (e m : ℝ)), u.H (t - (e m : ℝ))) := by
    rw [hReal m]
    exact hxGlue m t (by simpa only [hReal] using hLoc)
  have hNorm : gaugeInvNorm S (kappaOf ϰ) (X x t).1 (X x t).2 ≤
      ENNReal.ofReal (C * (τ m x)⁻¹ ^ (4 : ℕ)) := by
    rw [hEv]
    exact hxRow m _ hTime
  have hNonneg : 0 ≤ (τ m x)⁻¹ := inv_nonneg.mpr (NNReal.coe_nonneg _)
  have hTerm : (ENNReal.ofReal (C * (τ m x)⁻¹ ^ (4 : ℕ))) ^ p =
      (ENNReal.ofReal C) ^ p * ENNReal.ofReal ((τ m x)⁻¹ ^ (4 * p)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC (pow_nonneg hNonneg _)) hp,
      ENNReal.ofReal_rpow_of_nonneg hC hp, Real.mul_rpow hC (pow_nonneg hNonneg _),
      ENNReal.ofReal_mul (Real.rpow_nonneg hC _)]
    congr 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNonneg]
    norm_num
  refine ((ENNReal.rpow_le_rpow hNorm hp).trans_eq hTerm).trans ?_
  apply mul_le_mul_right
  refine le_iSup_of_le m ?_
  rw [Set.indicator_of_mem hMember]

/-- The actual gauge-norm moment at every time in the initial short window,
conditional on the initial filtration (TeX L15612–15617). -/
theorem condLExp_actual_run_shortWindow_gaugeInvNorm_rpow_le_internal [IsProbabilityMeasure P]
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R)
    {c C p L₀ : ℝ} {Cshort : ℝ → ℝ} {Crare : ℝ → ℝ → ℝ} {CU : ℝ → ℝ}
    (hγ : 0 ≤ k.γ₁) (hϰ : 0 < ϰ) (hε : 0 < ε) (hδ : 0 < δ)
    (hp : 1 ≤ p) (hL₀ : 1 ≤ L₀) (hLinit : (b₀.val.2 : ℝ) ≤ 2 * L₀) (hC : 0 ≤ C)
    (hInverse : ModifiedInverseAt D k R P W c Cshort)
    (hRare : RareErrorsAt D k R P W Crare)
    (hUniform : UniformAt D k R P W L₀ CU)
    {X : Ω → ℝ → TestDual (OneFormVal 𝔤) × TestDual V}
    (hGlue : ∀ᵐ x ∂P, ∀ m (t : ℝ),
      t ∈ Ioc (R.tReal m x) (R.tReal (m + 1) x) →
      X x t = let u := D.base.path (R.runInput W m x)
        (u.A (t - R.tReal m x), u.H (t - R.tReal m x)))
    (hrow : ∀ m : ℕ, ∀ᵐ x ∂P,
      let u := D.base.path (R.runInput W m x)
      let τ := R.τ D W (m + 1) x
      ∀ s ∈ Ioc (0 : ℝ) τ,
        gaugeInvNorm S (kappaOf ϰ) (u.A s) (u.H s) ≤
          ENNReal.ofReal (C * τ⁻¹ ^ (4 : ℕ))) :
    let coeff (q : ℝ) := inverseLengthMomentBoundCoefficient ϰ ε δ c q (Crare 1 q) (CU q)
    ∀ t ∈ Ioc (0 : ℝ) (5 * δ),
      condLExp (𝓕 0) P (fun x => gaugeInvNorm S (kappaOf ϰ) (X x t).1 (X x t).2 ^ p)
        ≤ᵐ[P] fun x => (ENNReal.ofReal C) ^ p *
          (ENNReal.ofReal (∑' m : ℕ, (10 * δ / ((m : ℝ) + 1)) ^ (8 * p)) *
            (ENNReal.ofReal (coeff (4 * (4 * p)) + coeff (2 * (4 * p))) *
              (1 + R.XENN k 0 x ^ (64 * p) + ENNReal.ofReal L₀ ^ (64 * p)))) := by
  intro coeff t ht
  let τ (m : ℕ) := R.τ D W (m + 1)
  let F (x : Ω) := gaugeInvNorm S (kappaOf ϰ) (X x t).1 (X x t).2 ^ p
  let Z (x : Ω) := ⨆ m : ℕ, ({y | (∑ i : Fin (m + 1), τ i y) ≤ 10 * δ} : Set Ω).indicator
    (fun y => ENNReal.ofReal ((τ m y)⁻¹ ^ (4 * p))) x
  let K := (ENNReal.ofReal C) ^ p
  have hτ (m : ℕ) : Measurable[mΩ, borel ℝ] (τ m) :=
    measurable_coe_nnreal_real.comp ((hInverse.2.2 1 le_rfl).2 m).1
  have hZm : Measurable Z := by
    dsimp only [Z]
    refine Measurable.iSup fun m => ?_
    have hS : MeasurableSet {y : Ω | (∑ i : Fin (m + 1), τ i y) ≤ 10 * δ} :=
      measurableSet_le (Finset.measurable_sum Finset.univ fun i _ => hτ i) measurable_const
    exact (((hτ m).inv.pow_const (4 * p)).ennreal_ofReal).indicator hS
  have hPath : F ≤ᵐ[P] fun x => K * Z x :=
    (actual_run_shortWindow_gaugeInvNorm_rpow_le_internal hRun.1 hUniform hGlue hC
      (zero_le_one.trans hp) hε.le hδ hrow).mono fun _ hx => hx t ht
  have hScale := condLExp_smul (mΩ := 𝓕 0) (P := P) Z hZm.aemeasurable K
  have hMax := (condLExp_short_inverse_length_sup_le_initial_energy_internal hRun hγ hϰ hε hδ
    hp hL₀ hLinit hInverse hRare hUniform).2
  filter_upwards [condLExp_mono (mΩ := 𝓕 0) hPath, hScale, hMax] with x h_le h_scale h_max
  calc
    _ ≤ condLExp (𝓕 0) P (fun y => K * Z y) x := h_le
    _ = K * condLExp (𝓕 0) P Z x := h_scale
    _ ≤ _ := mul_le_mul_right h_max K

/-- The initial short window has a finite bound uniform over deterministic
times. Only the prescribed initial energy and the run-uniform constants enter. -/
theorem lintegral_actual_run_shortWindow_gaugeInvNorm_rpow_bounded_internal
    [IsProbabilityMeasure P] (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R)
    {c C p L₀ : ℝ} {Cshort : ℝ → ℝ} {Crare : ℝ → ℝ → ℝ} {CU : ℝ → ℝ}
    (hγ : 0 ≤ k.γ₁) (hϰ : 0 < ϰ) (hε : 0 < ε) (hδ : 0 < δ)
    (hp : 1 ≤ p) (hL₀ : 1 ≤ L₀) (hLinit : (b₀.val.2 : ℝ) ≤ 2 * L₀) (hC : 0 ≤ C)
    (hInverse : ModifiedInverseAt D k R P W c Cshort)
    (hRare : RareErrorsAt D k R P W Crare)
    (hUniform : UniformAt D k R P W L₀ CU)
    {X : Ω → ℝ → TestDual (OneFormVal 𝔤) × TestDual V}
    (hGlue : ∀ᵐ x ∂P, ∀ m (t : ℝ),
      t ∈ Ioc (R.tReal m x) (R.tReal (m + 1) x) →
      X x t = let u := D.base.path (R.runInput W m x)
        (u.A (t - R.tReal m x), u.H (t - R.tReal m x)))
    (hrow : ∀ m : ℕ, ∀ᵐ x ∂P,
      let u := D.base.path (R.runInput W m x)
      let τ := R.τ D W (m + 1) x
      ∀ s ∈ Ioc (0 : ℝ) τ,
        gaugeInvNorm S (kappaOf ϰ) (u.A s) (u.H s) ≤
          ENNReal.ofReal (C * τ⁻¹ ^ (4 : ℕ))) :
    ∃ bound : ℝ≥0∞, bound ≠ ⊤ ∧ ∀ t ∈ Ioc (0 : ℝ) (5 * δ),
      (∫⁻ x, gaugeInvNorm S (kappaOf ϰ) (X x t).1 (X x t).2 ^ p ∂P) ≤ bound := by
  let E₀ := covEnergy S (rOf ϰ) k.γ₁ 3 b₀.val.1.Aplus b₀.val.1.Hplus
  have hEnergy (x : Ω) : R.XENN k 0 x = E₀ := by
    simp only [ModifiedRun.XENN, hRun.1.2.1, E₀]
  have hEnergyFinite : E₀ ≠ ⊤ := by
    obtain ⟨x, hx⟩ := (actualEnergy_lt_top R P k hγ 0).exists
    exact (hEnergy x ▸ hx).ne
  let coeff (q : ℝ) := inverseLengthMomentBoundCoefficient ϰ ε δ c q (Crare 1 q) (CU q)
  let bound := (ENNReal.ofReal C) ^ p *
    (ENNReal.ofReal (∑' m : ℕ, (10 * δ / ((m : ℝ) + 1)) ^ (8 * p)) *
      (ENNReal.ofReal (coeff (4 * (4 * p)) + coeff (2 * (4 * p))) *
        (1 + E₀ ^ (64 * p) + ENNReal.ofReal L₀ ^ (64 * p))))
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hp₆₄ : 0 ≤ 64 * p := mul_nonneg (by norm_num) hp₀
  have hBound : bound ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg hp₀ ENNReal.ofReal_ne_top).ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.add_ne_top.2
            ⟨ENNReal.add_ne_top.2
                ⟨ENNReal.one_ne_top, (ENNReal.rpow_lt_top_of_nonneg hp₆₄ hEnergyFinite).ne⟩,
              (ENNReal.rpow_lt_top_of_nonneg hp₆₄ ENNReal.ofReal_ne_top).ne⟩)))
  refine ⟨bound, hBound, fun t ht => ?_⟩
  let F (x : Ω) := gaugeInvNorm S (kappaOf ϰ) (X x t).1 (X x t).2 ^ p
  have hConditional := condLExp_actual_run_shortWindow_gaugeInvNorm_rpow_le_internal
    hRun hγ hϰ hε hδ hp hL₀ hLinit hC hInverse hRare hUniform hGlue hrow t ht
  let : IsFiniteMeasure (P.trim (𝓕.le 0)) := isFiniteMeasure_trim (𝓕.le 0)
  have hConstant : condLExp (𝓕 0) P F ≤ᵐ[P] fun _ => bound := by
    filter_upwards [hConditional] with x hx
    simpa only [F, hEnergy x, bound, coeff] using hx
  change (∫⁻ x, F x ∂P) ≤ bound
  rw [← lintegral_condLExp (𝓕.le 0) P F]
  simpa only [lintegral_const, measure_univ, mul_one] using lintegral_mono_ae hConstant

/-- Aggregate the checked crossing-successor energy and level moments at the
source exponent `64 * p`. The numeric `K` is the coefficient of the already
integrated later-window estimate. -/
private theorem crossingSuccessorAggregate64_internal [IsProbabilityMeasure P]
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R) (hγ : 0 ≤ k.γ₁)
    {p : ℝ} (hp : 1 ≤ p) (K : ℝ)
    {Crare : ℝ → ℝ → ℝ} {L₀ : ℝ} {Cu : ℝ → ℝ}
    (hRare : RareErrorsAt D k R P W Crare)
    (hUniform : UniformAt D k R P W L₀ Cu) :
    let energy (s : ℝ) :=
      ∫⁻ x, R.XENN k (R.crossing D W s x + 1) x ^ (64 * p) ∂P
    let level (s : ℝ) :=
      ∫⁻ x, ENNReal.ofReal (R.L (R.crossing D W s x + 1) x) ^ (64 * p) ∂P
    let kENN := ENNReal.ofReal K
    let Q (s : ℝ) := kENN * (energy s + level s) + kENN
    let CE := ENNReal.ofReal (Cu (64 * p))
    let CR := ENNReal.ofReal (Crare 1 (64 * p))
    let CL := CR * ENNReal.ofReal (Cu ((64 * p) / 10)) + CR
    let limit := kENN * ((CE + 1) + (CL + 1)) + kENN
    (∃ bound : ℝ≥0∞, bound ≠ ⊤ ∧ ∀ s > 0, Q s ≤ bound) ∧
      limit ≠ ⊤ ∧ limsup Q atTop ≤ limit := by
  intro energy level kENN Q CE CR CL limit
  have hp64 : 1 ≤ 64 * p := by linarith only [hp]
  have hpLevel : 10 ≤ 64 * p := by linarith only [hp]
  obtain ⟨⟨boundE, hBoundE, hEnergyUniformRaw⟩, hEnergyLimsupRaw⟩ :=
    lintegral_crossingSuccessor_energy_moments_internal
      (p := 64 * p) hRun hγ hp64 hUniform
  obtain ⟨⟨boundL, hBoundL, hLevelUniformRaw⟩, hLevelLimsupRaw⟩ :=
    lintegral_crossingSuccessor_level_moments_internal
      (p := 64 * p) hRun hγ hpLevel hRare hUniform
  have hEnergyUniform : ∀ s > 0, energy s ≤ boundE := by
    intro s hs
    exact hEnergyUniformRaw s hs
  have hLevelUniform : ∀ s > 0, level s ≤ boundL := by
    intro s hs
    exact hLevelUniformRaw s hs
  have hEnergyLimsup : limsup energy atTop ≤ CE := hEnergyLimsupRaw
  have hLevelLimsup : limsup level atTop ≤ CL := hLevelLimsupRaw
  have hKfinite : kENN ≠ ⊤ := ENNReal.ofReal_ne_top
  have hCEfinite : CE ≠ ⊤ := ENNReal.ofReal_ne_top
  have hCRfinite : CR ≠ ⊤ := ENNReal.ofReal_ne_top
  have hCLfinite : CL ≠ ⊤ := by
    dsimp only [CL, CR]
    exact ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top hCRfinite ENNReal.ofReal_ne_top, hCRfinite⟩
  have hCE1finite : CE + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hCEfinite, by simp⟩
  have hCL1finite : CL + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hCLfinite, by simp⟩
  have hCE1CL1finite : (CE + 1) + (CL + 1) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hCE1finite, hCL1finite⟩
  have hLimitFinite : limit ≠ ⊤ := by
    dsimp only [limit]
    exact ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top hKfinite hCE1CL1finite, hKfinite⟩
  let boundQ := kENN * (boundE + boundL) + kENN
  have hBoundQ : boundQ ≠ ⊤ := by
    dsimp only [boundQ]
    exact ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top hKfinite (ENNReal.add_ne_top.2 ⟨hBoundE, hBoundL⟩),
        hKfinite⟩
  have hQUniform : ∀ s > 0, Q s ≤ boundQ := by
    intro s hs
    dsimp only [Q, boundQ]
    exact add_le_add_left
      (mul_le_mul_right (add_le_add (hEnergyUniform s hs) (hLevelUniform s hs)) kENN) _
  have hEnergyBounded : IsBoundedUnder (· ≤ ·) atTop energy := by
    refine isBoundedUnder_of_eventually_le (a := boundE) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact hEnergyUniform s hs
  have hLevelBounded : IsBoundedUnder (· ≤ ·) atTop level := by
    refine isBoundedUnder_of_eventually_le (a := boundL) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact hLevelUniform s hs
  have hEnergyEvent : ∀ᶠ s : ℝ in atTop, energy s < CE + 1 := by
    have h := (limsup_le_iff (f := atTop) (u := energy) (x := CE)
      (by isBoundedDefault) hEnergyBounded).mp hEnergyLimsup
    exact h (CE + 1) (by
      simpa only [add_zero] using ENNReal.add_lt_add_of_le_of_lt hCEfinite
        (le_rfl : CE ≤ CE) (zero_lt_one : (0 : ℝ≥0∞) < 1))
  have hLevelEvent : ∀ᶠ s : ℝ in atTop, level s < CL + 1 := by
    have h := (limsup_le_iff (f := atTop) (u := level) (x := CL)
      (by isBoundedDefault) hLevelBounded).mp hLevelLimsup
    exact h (CL + 1) (by
      simpa only [add_zero] using ENNReal.add_lt_add_of_le_of_lt hCLfinite
        (le_rfl : CL ≤ CL) (zero_lt_one : (0 : ℝ≥0∞) < 1))
  have hQEvent : ∀ᶠ s : ℝ in atTop, Q s ≤ limit := by
    filter_upwards [hEnergyEvent, hLevelEvent] with s hEs hLs
    dsimp only [Q, limit]
    have hsum : energy s + level s ≤ (CE + 1) + (CL + 1) :=
      add_le_add (le_of_lt hEs) (le_of_lt hLs)
    exact add_le_add_left (mul_le_mul_right hsum kENN) _
  have hQBounded : IsBoundedUnder (· ≤ ·) atTop Q :=
    isBoundedUnder_of_eventually_le hQEvent
  have hQLimsup : limsup Q atTop ≤ limit := by
    apply (limsup_le_iff (f := atTop) (u := Q) (x := limit)
      (by isBoundedDefault) hQBounded).2
    intro y hLimitY
    exact hQEvent.mono fun s hs => hs.trans_lt hLimitY
  exact ⟨⟨boundQ, hBoundQ, hQUniform⟩, hLimitFinite, hQLimsup⟩

/-- The asymptotic gauge-moment constant uses only the run-uniform coefficients. -/
@[expose] noncomputable def softGaugeMomentLimit_internal (K : ℝ) (Cu : ℝ → ℝ)
    (Crare : ℝ → ℝ → ℝ) (p : ℝ) : ℝ :=
  let CE := ENNReal.ofReal (Cu (64 * p))
  let CR := ENNReal.ofReal (Crare 1 (64 * p))
  let CL := CR * ENNReal.ofReal (Cu ((64 * p) / 10)) + CR
  (ENNReal.ofReal K * ((CE + 1) + (CL + 1)) + ENNReal.ofReal K).toReal

/-- Uniform and limiting deterministic-time gauge moment bounds on the actual pasted run. -/
theorem actual_run_deterministicTimeGaugeMomentBounds_internal [IsProbabilityMeasure P]
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R)
    {c C p L₀ : ℝ} {Cshort : ℝ → ℝ} {Crare : ℝ → ℝ → ℝ} {Cu : ℝ → ℝ}
    (hγ : 0 ≤ k.γ₁) (hϰ : 0 < ϰ) (hκ : 0 < kappaOf ϰ) (hκHalf : kappaOf ϰ < 1 / 2)
    (hε : 0 < ε) (hδ : 0 < δ) (hp : 1 ≤ p) (hL₀ : 1 ≤ L₀)
    (hLinit : (b₀.val.2 : ℝ) ≤ 2 * L₀) (hC : 0 ≤ C)
    (hInverse : ModifiedInverseAt D k R P W c Cshort)
    (hRare : RareErrorsAt D k R P W Crare) (hUniform : UniformAt D k R P W L₀ Cu)
    {A₀ : TestDual (OneFormVal 𝔤)} {Φ₀ : TestDual V}
    (hA₀ : A₀ ∈ negHolderSpace (-kappaOf ϰ)) (hΦ₀ : Φ₀ ∈ negHolderSpace (-kappaOf ϰ))
    {X : Ω → ℝ → TestDual (OneFormVal 𝔤) × TestDual V}
    (hZero : ∀ x, X x 0 = (A₀, Φ₀))
    (hGlue : ∀ᵐ x ∂P, ∀ m (t : ℝ), t ∈ Ioc (R.tReal m x) (R.tReal (m + 1) x) →
      X x t = let u := D.base.path (R.runInput W m x)
        (u.A (t - R.tReal m x), u.H (t - R.tReal m x)))
    (hrow : ∀ m : ℕ, ∀ᵐ x ∂P, let u := D.base.path (R.runInput W m x)
      let τ := R.τ D W (m + 1) x
      ∀ s ∈ Ioc (0 : ℝ) τ,
        gaugeInvNorm S (kappaOf ϰ) (u.A s) (u.H s) ≤ ENNReal.ofReal (C * τ⁻¹ ^ (4 : ℕ)))
    (K : ℝ) :
    let normMoment (t : ℝ) := ∫⁻ x, gaugeInvNorm S (kappaOf ϰ) (X x t).1 (X x t).2 ^ p ∂P
    let energy (s : ℝ) := ∫⁻ x, R.XENN k (R.crossing D W s x + 1) x ^ (64 * p) ∂P
    let level (s : ℝ) := ∫⁻ x, ENNReal.ofReal (R.L (R.crossing D W s x + 1) x) ^ (64 * p) ∂P
    (∀ t, 3 * δ < t → normMoment t ≤
      ENNReal.ofReal K * (energy (t - 3 * δ) + level (t - 3 * δ)) + ENNReal.ofReal K) →
    (⨆ t ∈ Ici (0 : ℝ), normMoment t) < ⊤ ∧
      limsup normMoment atTop ≤ ENNReal.ofReal (softGaugeMomentLimit_internal K Cu Crare p) := by
  intro normMoment energy level hLater
  let N (t : ℝ) (x : Ω) := gaugeInvNorm S (kappaOf ϰ) (X x t).1 (X x t).2 ^ p
  let Bzero := gaugeInvNorm S (kappaOf ϰ) A₀ Φ₀ ^ p
  have hBfinite : Bzero ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (zero_le_one.trans hp)
      (gaugeInvNorm_lt_top S hκ hκHalf hA₀ hΦ₀).ne).ne
  have hBzero : (∫⁻ x, N 0 x ∂P) ≤ Bzero := by
    have hNzero : N 0 = fun _ => Bzero := funext fun x => by simp only [N, Bzero, hZero x]
    rw [hNzero, lintegral_const, measure_univ, mul_one]
  obtain ⟨Binitial, hBinitial, hInitial⟩ :=
    lintegral_actual_run_shortWindow_gaugeInvNorm_rpow_bounded_internal hRun
      hγ hϰ hε hδ hp hL₀ hLinit hC hInverse hRare hUniform hGlue hrow
  obtain ⟨⟨Bcross, hBcross, hCrossBound⟩, hLimitFinite, hCrossLim⟩ :=
    crossingSuccessorAggregate64_internal hRun hγ hp K hRare hUniform
  have hBoth := deterministicTimeMoment_windows_internal hδ hBfinite hBzero
    hBinitial hInitial hBcross hCrossBound hCrossLim hLater
  simpa only [softGaugeMomentLimit_internal, ENNReal.ofReal_toReal hLimitFinite] using hBoth

/-- Deterministic-time moments on an actual modified run, given the integrated
later-window bound and measurability for the same pasted solution. -/
theorem actual_run_deterministicTimeGaugeMoments_internal [IsProbabilityMeasure P]
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R)
    {c C p L₀ : ℝ} {Cshort : ℝ → ℝ} {Crare : ℝ → ℝ → ℝ} {Cu : ℝ → ℝ}
    (hγ : 0 ≤ k.γ₁) (hϰ : 0 < ϰ) (hκ : 0 < kappaOf ϰ) (hκHalf : kappaOf ϰ < 1 / 2)
    (hε : 0 < ε) (hδ : 0 < δ) (hp : 1 ≤ p) (hL₀ : 1 ≤ L₀)
    (hLinit : (b₀.val.2 : ℝ) ≤ 2 * L₀) (hC : 0 ≤ C)
    (hInverse : ModifiedInverseAt D k R P W c Cshort)
    (hRare : RareErrorsAt D k R P W Crare) (hUniform : UniformAt D k R P W L₀ Cu)
    {A₀ : TestDual (OneFormVal 𝔤)} {Φ₀ : TestDual V}
    (hA₀ : A₀ ∈ negHolderSpace (-kappaOf ϰ)) (hΦ₀ : Φ₀ ∈ negHolderSpace (-kappaOf ϰ))
    {X : Ω → ℝ → TestDual (OneFormVal 𝔤) × TestDual V}
    (hZero : ∀ x, X x 0 = (A₀, Φ₀))
    (hMeas : ∀ t ≥ 0, AEMeasurable (fun x => gaugeInvNorm S (kappaOf ϰ) (X x t).1 (X x t).2) P)
    (hGlue : ∀ᵐ x ∂P, ∀ m (t : ℝ), t ∈ Ioc (R.tReal m x) (R.tReal (m + 1) x) →
      X x t = let u := D.base.path (R.runInput W m x)
        (u.A (t - R.tReal m x), u.H (t - R.tReal m x)))
    (hrow : ∀ m : ℕ, ∀ᵐ x ∂P, let u := D.base.path (R.runInput W m x)
      let τ := R.τ D W (m + 1) x
      ∀ s ∈ Ioc (0 : ℝ) τ,
        gaugeInvNorm S (kappaOf ϰ) (u.A s) (u.H s) ≤ ENNReal.ofReal (C * τ⁻¹ ^ (4 : ℕ)))
    (K : ℝ) :
    let normMoment (t : ℝ) := ∫⁻ x, gaugeInvNorm S (kappaOf ϰ) (X x t).1 (X x t).2 ^ p ∂P
    let energy (s : ℝ) := ∫⁻ x, R.XENN k (R.crossing D W s x + 1) x ^ (64 * p) ∂P
    let level (s : ℝ) := ∫⁻ x, ENNReal.ofReal (R.L (R.crossing D W s x + 1) x) ^ (64 * p) ∂P
    (∀ t, 3 * δ < t → normMoment t ≤
      ENNReal.ofReal K * (energy (t - 3 * δ) + level (t - 3 * δ)) + ENNReal.ofReal K) →
    (∀ t ≥ 0, AEMeasurable (fun x => gaugeInvNorm S (kappaOf ϰ) (X x t).1 (X x t).2) P) ∧
      (⨆ t ∈ Ici (0 : ℝ), normMoment t) < ⊤ ∧ limsup normMoment atTop ≤
        ENNReal.ofReal (softGaugeMomentLimit_internal K Cu Crare p) := by
  intro normMoment energy level hLater
  exact ⟨hMeas, actual_run_deterministicTimeGaugeMomentBounds_internal hRun
    hγ hϰ hκ hκHalf hε hδ hp hL₀ hLinit hC hInverse hRare hUniform hA₀ hΦ₀ hZero
      hGlue hrow K hLater⟩

end Run
end YangMillsGlobal.Modified

end
