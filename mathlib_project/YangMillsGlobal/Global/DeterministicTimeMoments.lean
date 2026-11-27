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
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.InvNorm.GaugeInvNormMeasurability
import YangMillsGlobal.Probability.CondLExp

/-! # Conditional bounds for early restart endpoints

This file proves the inverse-time tail bound (L15561–15582 of `Yang-Mills_Global.tex`)
using Cauchy–Schwarz, Jensen's inequality and conditional linearity. The inputs are
positive step lengths and conditional moments of their inverses.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal MeasureTheory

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

end
