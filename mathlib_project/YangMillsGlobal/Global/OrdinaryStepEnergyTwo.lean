/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryStepEnergy
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Deterministic.DecreaseEnergy
import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Deterministic.IterationParameters
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagation
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagationCurv
import YangMillsGlobal.Frozen.Section5.LargeHiggsUniqueness
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.AdmissibleRestartHiggs
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Heat.CovariantHolderNormBounds
import YangMillsGlobal.Heat.CovHeatPropagationLinear
import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.GlobalSmooth
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureEnergy
import YangMillsGlobal.YMFlow.RoughBackgroundLateHessianLimit
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import YangMillsGlobal.YMFlow.RoughBackgroundRestartIdentification

/-! # Transfer rows for the ordinary step energy -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#100; C6). The scalar replacement exponent is in the Young range under the
packet's small-parameter choices. -/
private theorem stepEnergy_higgsParameters_internal :
    ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      let p := (γ₀⁻¹ + (rOf ϰ)⁻¹ + deltaLossOf ϰ)⁻¹
      let e := (1 - lambdaOf ϰ - 2 * deltaLossOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ
      let b := γ₁ - 1 - p * e
      0 < p ∧ 0 < e ∧ 0 < b ∧ b / (γ₁ + 2 - b) ≤ 1 - kappaOf ϰ ∧
        2 * deltaLossOf ϰ < 1 - lambdaOf ϰ := by
  filter_upwards [Ioo_mem_nhdsGT (show (2 : ℝ) < 5 / 2 by norm_num)] with γ₀ hγ₀
  have hγ₀p : 0 < γ₀ := by linarith only [hγ₀.1]
  filter_upwards [Ioo_mem_nhdsGT (show (4 : ℝ) < γ₀ + 2 by linarith only [hγ₀.1])]
    with γ₁ hγ₁
  let q (x : ℝ) := γ₀⁻¹ + x ^ (128 : ℕ) + deltaLossOf x
  let e (x : ℝ) := (1 - lambdaOf x - 2 * deltaLossOf x) / 2 - γ₀⁻¹ - lambda2Of x
  let b (x : ℝ) := γ₁ - 1 - (q x)⁻¹ * e x
  let d (x : ℝ) := γ₁ + 2 - b x
  let gap (x : ℝ) := 1 - kappaOf x - b x / d x
  let hasRoom (x : ℝ) := 1 - lambdaOf x - 2 * deltaLossOf x
  have hq0 : q 0 = γ₀⁻¹ := by simp [q, deltaLossOf]
  have he0 : e 0 = 1 / 2 - γ₀⁻¹ := by simp [e, lambdaOf, deltaLossOf, lambda2Of]
  have hb0 : b 0 = γ₁ - γ₀ / 2 := by
    dsimp only [b]
    rw [hq0, he0, inv_inv]
    field_simp [hγ₀p.ne']
    ring
  have hd0 : d 0 = 2 + γ₀ / 2 := by dsimp only [d]; rw [hb0]; ring
  have hQ : 0 < q 0 := by rw [hq0]; exact inv_pos.mpr hγ₀p
  have hE : 0 < e 0 := by
    rw [he0, sub_pos, inv_eq_one_div]
    exact (div_lt_iff₀ hγ₀p).2 (by linarith only [hγ₀.1])
  have hB : 0 < b 0 := by rw [hb0]; linarith only [hγ₁.1, hγ₀.2]
  have hD : 0 < d 0 := by rw [hd0]; positivity
  have hGap : 0 < gap 0 := by
    dsimp [gap, kappaOf]
    simp only [zero_pow (by decide : (64 : ℕ) ≠ 0), sub_zero, sub_pos]
    exact (div_lt_iff₀ hD).2 (by rw [hb0, hd0]; linarith only [hγ₁.2])
  have hRoom : 0 < hasRoom 0 := by simp [hasRoom, lambdaOf, deltaLossOf]
  have cq : ContinuousAt q 0 := by unfold q deltaLossOf; fun_prop
  have ce : ContinuousAt e 0 := by unfold e lambdaOf lambda2Of deltaLossOf; fun_prop
  have cb : ContinuousAt b 0 :=
    continuousAt_const.sub ((cq.inv₀ hQ.ne').mul ce)
  have cd : ContinuousAt d 0 := continuousAt_const.sub cb
  have cκ : ContinuousAt kappaOf 0 := by unfold kappaOf; fun_prop
  have cg : ContinuousAt gap 0 :=
    (continuousAt_const.sub cκ).sub (cb.div cd hD.ne')
  have cRoom : ContinuousAt hasRoom 0 := by unfold hasRoom lambdaOf deltaLossOf; fun_prop
  have hI {f : ℝ → ℝ} (hf : ContinuousAt f 0) (hpos : 0 < f 0) :
      ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < f x :=
    (hf.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hpos)
  filter_upwards [hI cq hQ, hI ce hE, hI cb hB, hI cg hGap, hI cRoom hRoom]
    with ϰ hq he hb hg hr
  have hInv : (rOf ϰ)⁻¹ = ϰ ^ (128 : ℕ) := by
    unfold rOf
    rw [zpow_neg, inv_inv]
    rfl
  have hg' : b ϰ / d ϰ ≤ 1 - kappaOf ϰ := (sub_pos.mp hg).le
  have hr' : 2 * deltaLossOf ϰ < 1 - lambdaOf ϰ := sub_pos.mp hr
  simpa only [hInv, q, e, b, d] using ⟨inv_pos.mpr hq, he, hb, hg', hr'⟩

/-- Internal (#100; C6). The first-derivative replacement has room for the two rough losses. -/
private theorem stepEnergy_curvatureParameters_internal :
    ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      let β := (1 - lambdaOf ϰ - 2 * γ₀⁻¹ - 2 * lambda2Of ϰ) / 10
      0 < a ∧ a ≤ 1 / 100 ∧ 0 < kappaOf ϰ ∧ kappaOf ϰ ≤ a ∧
      0 ≤ deltaLossOf ϰ ∧ deltaLossOf ϰ ≤ a ∧
      2 * deltaLossOf ϰ ≤ β ∧ β < 1 - lambdaOf ϰ ∧ 8 * a ≤ β ∧ β ≤ 1 / 10 := by
  filter_upwards [self_mem_nhdsWithin] with γ₀ hγ₀
  have hγ : (2 : ℝ) < γ₀ := hγ₀
  have hγp : 0 < γ₀ := by linarith
  have hInv := (div_lt_iff₀ hγp).2 (show 1 < (1 / 2 : ℝ) * γ₀ by linarith)
  let β₀ := (1 - 2 * γ₀⁻¹) / 10
  have hβ : 0 < β₀ := by
    dsimp [β₀]
    rw [← one_div]
    linarith
  filter_upwards [Ioo_mem_nhdsGT
    (lt_min (show (0 : ℝ) < 1 / 100 by norm_num) (div_pos hβ (by norm_num : 0 < (16 : ℝ))))]
    with a ha
  filter_upwards [Ioo_mem_nhdsGT ha.1] with ϰ hϰ
  have ha₁ := ha.2.trans_le (min_le_left _ _)
  have ha₂ := ha.2.trans_le (min_le_right _ _)
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (ha₁.le.trans (by norm_num))
  have hPow {k : ℕ} (hk : 1 ≤ k) : ϰ ^ k ≤ a :=
    (pow_le_pow_of_le_one hϰ.1.le hϰ₁ hk).trans (by simpa using hϰ.2.le)
  have hκ : kappaOf ϰ ≤ a := hPow (by norm_num)
  have hκp : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hδ : deltaLossOf ϰ ≤ a := hPow (by norm_num)
  have hδp : 0 ≤ deltaLossOf ϰ := pow_nonneg hϰ.1.le _
  have hLam : lambdaOf ϰ ≤ a := hPow (by norm_num)
  have hLamPos : 0 ≤ lambdaOf ϰ := pow_nonneg hϰ.1.le _
  have h₂ : lambda2Of ϰ ≤ a := hϰ.2.le
  have h₂p : 0 ≤ lambda2Of ϰ := hϰ.1.le
  dsimp only
  refine ⟨ha.1, ha₁.le, hκp, hκ, hδp, hδ, ?_, ?_, ?_, ?_⟩
  · linarith only [ha₂, hLam, h₂, hδ, show β₀ = (1 - 2 * γ₀⁻¹) / 10 from rfl, ha.1]
  · linarith only [ha₁, hLam, hLamPos, h₂p, inv_pos.mpr hγp]
  · linarith only [ha₂, hLam, h₂, show β₀ = (1 - 2 * γ₀⁻¹) / 10 from rfl, ha.1]
  · linarith only [hLamPos, h₂p, inv_pos.mpr hγp]

/-- Internal (#100; C6). The large scalar field uses Young absorption and the small field uses
only the time error. -/
private theorem stepEnergy_higgs_absorb_internal {γ κ c p e K J : ℝ}
    (hγ : 1 < γ) (hκ : κ ∈ Icc (0 : ℝ) 1) (hc : 0 < c) (hp : 0 < p) (he : 0 < e)
    (hK : 0 ≤ K) (hJ : 0 < J) (hb : 0 < γ - 1 - p * e)
    (hRatio : (γ - 1 - p * e) / (γ + 2 - (γ - 1 - p * e)) ≤ 1 - κ) :
    ∃ C > (0 : ℝ), ∀ {X t τ : ℝ}, 0 ≤ X → t ∈ Ioc 0 1 → 0 < τ → τ ≤ J →
      (1 ≤ X → τ ≤ J * X ^ (-p)) →
      K * X ^ (γ - 1) * τ ^ e ≤ (if 1 ≤ X then c / 4 * X ^ (γ + 2) * t else 0) +
        C * t ^ (-1 + κ) := by
  let b := γ - 1 - p * e
  let A := K * J ^ e
  have hb' : b < γ + 2 := by
    dsimp [b]
    linarith only [mul_pos hp he]
  have hA : 0 ≤ A := mul_nonneg hK (Real.rpow_nonneg hJ.le _)
  obtain ⟨C₀, hC₀, hYoung⟩ :=
    ordinary_higgs_replacement_young_internal_thm hb hb' hκ.1 hRatio hc hA
  let C := max A C₀ + 1
  have hC : 0 < C := by
    dsimp [C]
    linarith only [hA, le_max_left A C₀]
  refine ⟨C, hC, ?_⟩
  intro X t τ hX ht hτ hτJ hXτ
  have hCT₀ : C₀ * t ^ (-1 + κ) ≤ C * t ^ (-1 + κ) :=
    mul_le_mul_of_nonneg_right ((le_max_right A C₀).trans (by dsimp [C]; linarith))
      (Real.rpow_nonneg ht.1.le _)
  by_cases hX₁ : 1 ≤ X
  · rw [ite_eq_left hX₁]
    have hXp := zero_lt_one.trans_le hX₁
    calc
      _ ≤ K * X ^ (γ - 1) * ((J * X ^ (-p)) ^ e) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hτ.le (hXτ hX₁) he.le)
          (mul_nonneg hK (Real.rpow_nonneg hX _))
      _ = A * X ^ b := by
        rw [Real.mul_rpow hJ.le (Real.rpow_nonneg hX _), ← Real.rpow_mul hX]
        calc
          _ = (K * J ^ e) * (X ^ (γ - 1) * X ^ (-p * e)) := by ring
          _ = _ := by rw [← Real.rpow_add hXp]; congr 2; ring
      _ ≤ c / 4 * X ^ (γ + 2) * t + C₀ * t ^ (-1 + κ) := hYoung hX ht
      _ ≤ _ := add_le_add_right hCT₀ _
  · rw [ite_eq_right hX₁, zero_add]
    have hx : X ^ (γ - 1) ≤ 1 :=
      Real.rpow_le_one hX (le_of_not_ge hX₁) (by linarith)
    have hT : 1 ≤ t ^ (-1 + κ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (by linarith [hκ.2])
    calc
      _ ≤ K * 1 * J ^ e := mul_le_mul
        (mul_le_mul_of_nonneg_left hx hK) (Real.rpow_le_rpow hτ.le hτJ he.le)
        (Real.rpow_nonneg hτ.le _) (mul_nonneg hK zero_le_one)
      _ = A := by simp [A]
      _ ≤ C := (le_max_left A C₀).trans (by dsimp [C]; linarith)
      _ ≤ _ := le_mul_of_one_le_right hC.le hT

/-- Internal (#100; C6). The absolute change of the four terms when replacing the actual incoming
rough fields by the incoming linear fields. -/
@[expose] def ordinaryStep_replacement_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ γ₁ : ℝ in 𝓝[>] 4,
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∀ (ε c₄ cᵣ Kmid Cbasic δ₀ : ℝ) (Krem : ℝ → ℝ),
    ε ∈ Ioc (0 : ℝ) 1 → 0 < c₄ → 0 < cᵣ → 0 < Kmid → 0 < Cbasic → 0 < δ₀ →
    (∀ β, 0 < Krem β) →
    ∃ C > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀,
    ∀ {z : Split 𝔤 V} {L : ℕ} {d : Prepared S} {τ t : ℝ≥0}
      {U : TestDual Conn} {Z : TestDual V},
    let T := capOf S ε δ (rOf ϰ) γ₀ z.Aplus z.Hplus L
    IsLAdmissible S ϰ a ε δ γ₀ L z → 0 < τ → 0 < t → t ≤ T →
    IsPrepared S ϰ T z d → PreparedSlabBounds S C₀ ϰ a γ₀ T z d →
    OrdinaryBasicBounds S ϰ a ε δ γ₀ Cbasic T τ L d z U Z →
    (∀ β, 2 * deltaLossOf ϰ ≤ β → β < 1 - lambdaOf ϰ →
      RemainderAtSplit S ϰ ε δ γ₀ (Krem β) τ β z U Z) →
    ∀ h Hplus v vlin, IsStepEnergyTransfer S ϰ t d z U Z h Hplus v vlin →
    eLpNorm (v.hplus t) 4 volume ≤ eLpNorm z.Hplus 4 volume →
    let D := deterministicDecrease S (rOf ϰ) γ₁ c₄ cᵣ t d.Bplus (d.B + d.C) z.Hplus h
    let obj := iterationTerms S γ₁ Kmid t d.Bplus z.Hplus
    |obj v - obj vlin| ≤ D / 4 + C * (t : ℝ) ^ (-1 + kappaOf ϰ)

/-- Internal (#100; C6). The three connection terms in the absolute replacement estimate. -/
@[expose] def ordinaryStep_curvatureReplacement_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ γ₁ : ℝ in 𝓝[>] 4,
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∀ (ε Cbasic δ₀ : ℝ) (Krem : ℝ → ℝ),
    ε ∈ Ioc (0 : ℝ) 1 → 0 < Cbasic → 0 < δ₀ → (∀ β, 0 < Krem β) →
    ∃ C > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀,
    ∀ {z : Split 𝔤 V} {L : ℕ} {d : Prepared S} {τ t : ℝ≥0}
      {U : TestDual Conn} {Z : TestDual V},
    let T := capOf S ε δ (rOf ϰ) γ₀ z.Aplus z.Hplus L
    IsLAdmissible S ϰ a ε δ γ₀ L z → 0 < τ → 0 < t → t ≤ T →
    IsPrepared S ϰ T z d → PreparedSlabBounds S C₀ ϰ a γ₀ T z d →
    OrdinaryBasicBounds S ϰ a ε δ γ₀ Cbasic T τ L d z U Z →
    (∀ β, 2 * deltaLossOf ϰ ≤ β → β < 1 - lambdaOf ϰ →
      RemainderAtSplit S ϰ ε δ γ₀ (Krem β) τ β z U Z) →
    ∀ h Hplus v vlin, IsStepEnergyTransfer S ϰ t d z U Z h Hplus v vlin →
    let obj := iterationTerms S γ₁ 0 t d.Bplus z.Hplus
    |obj v - obj vlin| ≤ C * (t : ℝ) ^ (-1 + kappaOf ϰ)

/-- Internal (#100; C6). A propagation on a nonnegative horizon supplies its initial trace. -/
private theorem stepEnergy_propagationTrace_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {κ T : ℝ} (hT : 0 ≤ T) {u₀ : TestDual E}
    {L : ℝ → (Torus2 → E) → Torus2 → E} {u : ℝ → Torus2 → E}
    (hu : IsPropagationFrom L κ T u₀ u) : u₀ ∈ negHolderSpace (-κ) := by
  obtain ⟨w, hw, hw₀, _⟩ := hu.2.1
  exact hw₀ ▸ hw.1 0 ⟨le_rfl, hT⟩

/-- Internal (#100; C6). Subtract the two negative Hölder traces of a connection propagation. -/
private theorem stepEnergy_connTraceSub_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α : ℝ} (hα : α < 0) {I : Set ℝ}
    {U V : ℝ → TestDual E} (hU : IsContNegHolderOn α I U) (hV : IsContNegHolderOn α I V) :
    IsContNegHolderOn α I (U - V) := by
  have hsub {ι : Type} {l : Filter ι} {u v : ι → TestDual E}
      (hu : ∀ᶠ i in l, IsDistribution (u i)) (hv : ∀ᶠ i in l, IsDistribution (v i))
      (h₁ : Tendsto (fun i => negHolderNorm α (u i)) l (𝓝 0))
      (h₂ : Tendsto (fun i => negHolderNorm α (v i)) l (𝓝 0)) :
      Tendsto (fun i => negHolderNorm α (u i - v i)) l (𝓝 0) := by
    have hSum := h₁.add h₂
    rw [zero_add] at hSum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [hu, hv] with i hui hvi
    rw [sub_eq_add_neg]
    exact (negHolderNorm_add_le_of_isDistribution hα hui hvi.neg).trans_eq
      (by rw [negHolderNorm_neg])
  have hint {f : Torus2 → E} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) : Integrable f :=
    integrable_of_continuous_torus (continuous_of_continuous_comp_torusProj hf.continuous)
  constructor
  · intro t ht
    obtain ⟨hu, f, a, ha, hA⟩ := hU.1 t ht
    obtain ⟨hv, g, b, hb, hB⟩ := hV.1 t ht
    have hfa n := hint (ha n).1
    have hgb n := hint (hb n).1
    refine ⟨hu.sub hv, f - g, a - b, fun n =>
      ⟨(ha n).1.sub (hb n).1, (ha n).2.sub (hb n).2 (hfa n) (hgb n)⟩, ?_⟩
    have h := hsub (.of_forall fun n => hu.sub ((ha n).2.isDistribution (hfa n)))
      (.of_forall fun n => hv.sub ((hb n).2.isDistribution (hgb n))) hA hB
    convert h using 1
    funext n
    exact congrArg (negHolderNorm α) (sub_sub_sub_comm (U t) (V t) (a n) (b n))
  · intro t ht
    have hDU : ∀ᶠ s in 𝓝[I] t, IsDistribution (U s - U t) :=
      eventually_mem_nhdsWithin.mono fun s hs => (hU.1 s hs).1.sub (hU.1 t ht).1
    have hDV : ∀ᶠ s in 𝓝[I] t, IsDistribution (V s - V t) :=
      eventually_mem_nhdsWithin.mono fun s hs => (hV.1 s hs).1.sub (hV.1 t ht).1
    have h := hsub hDU hDV (hU.2 t ht) (hV.2 t ht)
    convert h using 1
    funext s
    exact congrArg (negHolderNorm α) (sub_sub_sub_comm (U s) (V s) (U t) (V t))

/-- Internal (#100; C6). The difference of two curvature propagations carries the difference
of their initial traces. -/
private theorem stepEnergy_curvedSub_internal (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    (hκ : 0 < κ) {B : ℝ → Torus2 → Conn}
    (hB : ∀ t ∈ Ioc 0 T, ContDiff ℝ (⊤ : ℕ∞) (B t ∘ torusProj))
    {u₀ v₀ : TestDual Conn} {u v : ℝ → Torus2 → Conn}
    (hu : IsCovHeatPropagationCurv S S.bracket κ T B u₀ u)
    (hv : IsCovHeatPropagationCurv S S.bracket κ T B v₀ v) :
    IsCovHeatPropagationCurv S S.bracket κ T B (u₀ - v₀) (u - v) := by
  let : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  obtain ⟨hu, ⟨U, hU, hU₀, hRepU⟩, C, hC⟩ := hu
  obtain ⟨hv, ⟨V, hV, hV₀, hRepV⟩, D, hD⟩ := hv
  refine ⟨⟨hu.1.sub hv.1, fun t ht x => ?_⟩,
    ⟨U - V, stepEnergy_connTraceSub_internal (neg_lt_zero.mpr hκ) hU hV,
      by simp only [Pi.sub_apply, hU₀, hV₀], fun t ht => ?_⟩, C + D, fun t ht x => ?_⟩
  · have hs := interior_subset ht
    have hLap := covLapCurv_sub_of_spatialContDiff S S.bracket ((hB t hs).of_le (by simp))
      ((contDiff_torusLift_slice hu.1 hs).of_le (by simp))
      ((contDiff_torusLift_slice hv.1 hs).of_le (by simp)) x
    change HasDerivAt (fun r => u r x - v r x)
      (covLapCurv S S.bracket (B t) (fun y => u t y - v t y) x) t
    rw [hLap]
    exact (hu.2 t ht x).sub (hv.2 t ht x)
  · have hi {f : Torus2 → Conn} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) :
        Integrable f :=
      integrable_of_continuous_torus (continuous_of_continuous_comp_torusProj hf.continuous)
    exact (hRepU t ht).sub (hRepV t ht) (hi (contDiff_torusLift_slice hu.1 ht))
      (hi (contDiff_torusLift_slice hv.1 ht))
  · change t ^ (κ / 2) * ‖u t x - v t x‖ ≤ C + D
    calc
      _ ≤ t ^ (κ / 2) * (‖u t x‖ + ‖v t x‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.rpow_nonneg ht.1.le _)
      _ ≤ C + D := by rw [mul_add]; exact add_le_add (hC t ht x) (hD t ht x)

/-- Internal (#100; C6). Evaluate the covariant norm on the chosen curvature propagation. -/
private theorem stepEnergy_curvatureNormOf_internal (S : YMHSetting n 𝔤 V)
    {κ α ε δ r γ₀ t : ℝ} {A : Torus2 → Conn} {Bs : ℝ → Torus2 → Conn}
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hBs : IsSmoothYMFlowFrom S A Bs)
    (htH : t ≤ (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal)
    {U : TestDual Conn} {u : ℝ → Torus2 → Conn}
    (hu : IsCovHeatPropagationCurv S S.bracket κ t Bs U u) :
    covHolderNormOf (fun s i => covDOneForm S.bracket (Bs s) i) α t u ≤
      globalCovHolderNormCurv S S.bracket κ α ε δ r γ₀ A U := by
  let D := fun s i => covDOneForm S.bracket (Bs s) i
  have hBsI : IsYMFlowOn S (Icc 0 t) Bs := hBs.1.mono Icc_subset_Ici_self
  have hU := stepEnergy_propagationTrace_internal ht.1.le
    (L := fun s => covLapCurv S S.bracket (Bs s)) hu
  have hUni := (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc S
    hκ.1 hκ.2 ht.1 ht.2 hBsI hU).2
  have hShort : covHolderNormOf D α t u ≤ covHolderNormCurv S S.bracket κ α t Bs U := by
    unfold covHolderNormCurv
    exact le_iInf fun w => le_iInf fun hw =>
      (covHolderNormOf_congr_Ioc D α t (hUni u w hu hw)).le
  rw [globalCovHolderNormCurv_eq_covHolderNormCurv_of_isSmoothYMFlowFrom S S.bracket hBs]
  exact hShort.trans (covHolderNormCurv_le_of_horizon_le S S.bracket htH Bs U)

/-- Internal (#100; C6). Restrict the incoming connection budgets to the actual and linear
transfer rows and their difference at both replacement exponents. -/
theorem ordinaryStep_curvatureRowBudgets_internal (S : YMHSetting n 𝔤 V)
    {ϰ a ε δ γ₀ Cbasic R β : ℝ} (hκ : kappaOf ϰ ∈ Ioo (0 : ℝ) (1 / 2))
    (hε : ε ∈ Ioc (0 : ℝ) 1) {z : Split 𝔤 V} {L : ℕ}
    {d : Prepared S} {τ t : ℝ≥0} {U : TestDual Conn} {Z : TestDual V}
    {h : ℝ → Torus2 → V} {Hplus : TestDual V} {v vlin : TransferRows 𝔤 V} :
    let T := capOf S ε δ (rOf ϰ) γ₀ z.Aplus z.Hplus L
    0 < t → t ≤ T → IsPrepared S ϰ T z d →
    OrdinaryBasicBounds S ϰ a ε δ γ₀ Cbasic T τ L d z U Z →
    RemainderAtSplit S ϰ ε δ γ₀ R τ β z U Z →
    IsStepEnergyTransfer S ϰ t d z U Z h Hplus v vlin →
    let N := fun α u => covHolderNormOf (fun s i => covDOneForm S.bracket (d.Bplus s) i) α t u
    let H₀ := (min (timeScale1 S ε δ (rOf ϰ) γ₀ z.Aplus 0) (timeScale2 S ε z.Aplus)).toReal
    N (-kappaOf ϰ) vlin.a + N (-kappaOf ϰ) v.a ≤ ENNReal.ofReal (Cbasic * (L : ℝ) ^ a) ∧
    N 0 (v.a - vlin.a) ≤ ENNReal.ofReal (Cbasic * (τ : ℝ) ^ (100 * a)) ∧
    N (β - 2 * deltaLossOf ϰ) (v.a - vlin.a) ≤ ENNReal.ofReal
      (R * (τ : ℝ) ^ ((1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ) *
        ((τ : ℝ) ^ (-β / 2) + H₀ ^ (-β / 2))) := by
  intro T ht htT hPrep hBasic hRem hTrans N H₀
  let r := rOf ϰ
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have htCap : (t : ℝ) ≤ (min (min (timeScale1 S ε δ r γ₀ z.Aplus z.Hplus)
      (timeScale2 S ε z.Aplus)) (ENNReal.ofReal ((L : ℝ)⁻¹))).toReal := by
    simpa only [T, capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg] using NNReal.coe_le_coe.mpr htT
  have ht₁ : (t : ℝ) ≤ 1 := (htCap.trans
    (AdmissibleRestart.restartHorizon_le_eps S δ r γ₀ L hε.1.le _ _)).trans hε.2
  have htH := htCap.trans (restartHorizon_toReal_le_timeScale_zero S ε δ r γ₀ L
    z.Aplus z.Hplus)
  obtain ⟨_, _, _, _, hBs, _⟩ := hPrep
  have hBsI : IsYMFlowOn S (Icc 0 (t : ℝ)) d.Bplus := hBs.1.mono Icc_subset_Ici_self
  have hVa := hTrans.2.2.1.1
  have hVl := hTrans.2.2.2.1
  have hDifference := stepEnergy_curvedSub_internal S hκ.1
    (fun _ hs => contDiff_torusLift_slice hBsI.1 (Ioc_subset_Icc_self hs)) hVa hVl
  have hNorm {α : ℝ} {u₀ : TestDual Conn} {u : ℝ → Torus2 → Conn}
      (hu : IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) t d.Bplus u₀ u) :
      N α u ≤ globalCovHolderNormCurv S S.bracket (kappaOf ϰ) α ε δ r γ₀ z.Aplus u₀ :=
    stepEnergy_curvatureNormOf_internal S hκ ⟨ht', ht₁⟩ hBs htH hu
  obtain ⟨_, _, _, _, _, hSizes, _, hZero, _⟩ := hBasic
  exact ⟨(add_le_add (hNorm hVl) (hNorm hVa)).trans hSizes,
    (hNorm hDifference).trans hZero, (hNorm hDifference).trans hRem.1⟩

/-- Internal (#100; C6). Compare the first three rows via two expansions of the same curvature. -/
private theorem stepEnergy_curvatureCompare_internal (S : YMHSetting n 𝔤 V)
    {γ t a b p q : ℝ} (ht : 0 < t) {B : ℝ → Torus2 → Conn}
    (hB : IsYMFlowOn S (Icc 0 t) B) {f : Torus2 → V} {v w : TransferRows 𝔤 V}
    (hv : ContDiff ℝ 1 (v.a t ∘ torusProj)) (hw : ContDiff ℝ 1 (w.a t ∘ torusProj))
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hq : 0 ≤ q) (hab : a ^ 2 ≤ b) (hap : a * p ≤ q) (hqb : q ≤ b)
    (hV : ∀ x, ‖v.a t x‖ ≤ a) (hW : ∀ x, ‖w.a t x‖ ≤ a)
    (hR : ∀ x, ‖(v.a t - w.a t) x‖ ≤ p)
    (hDv : ∀ x i j, ‖covD S.bracket (B t) i (fun y => v.a t y j) x‖ ≤ b)
    (hDw : ∀ x i j, ‖covD S.bracket (B t) i (fun y => w.a t y j) x‖ ≤ b)
    (hDr : ∀ x i j, ‖covD S.bracket (B t) i (fun y => (v.a t - w.a t) y j) x‖ ≤ q) :
    let c := ‖S.bracket.toContinuousBilinearMap‖
    let F (x : Torus2) := curvature S (B t) x 0 1
    let U (s : ℝ) := covariantGradient S.bracket (B s) (fun x => curvature S (B s) x 0 1)
    let m := (volume (univ : Set Torus2)).toReal
    let obj := iterationTerms S γ 0 t B f
    |obj v - obj w| ≤
      (2 * (4 * c + c ^ 2) * (b * a ^ 2) +
        (2 * (2 + c) * (2 + 3 * c) + (2 + 3 * c) ^ 2) * (b * q)) * m +
      6 * c * a * p * Real.sqrt m * Real.sqrt (∫ x, ‖F x‖ ^ 2) +
      2 * (p * Real.sqrt m) *
        ((1 + 2 * c * (curvNorm S B (fun s => curvature S (B s)) 0 t 0).toReal) *
          Real.sqrt (∫ s in 0..t, ∫ x, ‖U s x‖ ^ 2) / Real.sqrt t) := by
  intro c F U m obj
  let E := (∫ x, ‖curvature S (B t + v.a t) x 0 1‖ ^ 2) - (∫ x, ‖F x‖ ^ 2)
  have hBs : ContDiff ℝ 1 (B t ∘ torusProj) :=
    (contDiff_torusLift_slice hB.1 ⟨ht.le, le_rfl⟩).of_le (by simp)
  have h₂ (x : Torus2) : ‖v.a t x‖ ≤ 2 * a := (hV x).trans (by linarith)
  have hb : 0 ≤ b := hq.trans hqb
  have hForm (u : TransferRows 𝔤 V) (hu : ContDiff ℝ 1 (u.a t ∘ torusProj)) :
      (∫ x, ‖covariantCurl S (B t) (u.a t) x‖ ^ 2) +
        2 * (∫ x, inner ℝ (F x)
          (covariantCurl S (B t) (u.a t) x + S.bracket (u.a t x 0) (u.a t x 1))) =
        obj u := by
    let proj (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
    have hproj (i : Fin 2) : ContDiff ℝ 1 ((fun x => u.a t x i) ∘ torusProj) :=
      (proj i).contDiff.comp hu
    have huC := continuous_of_continuous_comp_torusProj hu.continuous
    have hJ : Continuous (covariantCurl S (B t) (u.a t)) :=
      (continuous_covD_bracket S hBs (hproj 1) 0).sub
        (continuous_covD_bracket S hBs (hproj 0) 1)
    have hQ : Continuous (fun x => S.bracket (u.a t x 0) (u.a t x 1)) :=
      (S.bracket.toContinuousBilinearMap.continuous.comp ((proj 0).continuous.comp huC)).clm_apply
        ((proj 1).continuous.comp huC)
    have hF : Continuous F := continuous_curvature_zero_one S hBs
    have hi₁ : Integrable (fun x => inner ℝ (F x) (covariantCurl S (B t) (u.a t) x)) :=
      (hF.inner hJ).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hi₂ : Integrable (fun x => inner ℝ (F x) (S.bracket (u.a t x 0) (u.a t x 1))) :=
      (hF.inner hQ).integrable_of_hasCompactSupport (.of_compactSpace _)
    simp only [inner_add_right, integral_add hi₁ hi₂, obj, iterationTerms, zero_mul, add_zero]
    ring
  have hWerr := abs_integral_curvature_energy_error_le S ht hB hv hw hp hq hab hap hqb
    hW h₂ hR hDw hDr
  have hZero (x : Torus2) (i : Fin 2) :
      torusPartial i (fun _ => (0 : 𝔤)) x = 0 := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    rw [torusPartial_torusProj (differentiableAt_const (c := (0 : 𝔤)))]
    simp [Function.comp_def]
  have hVerr := abs_integral_curvature_energy_error_le S ht hB hv hv (p := 0) (q := 0)
    le_rfl le_rfl hab (by simp) hb hV h₂ (by simp) hDv (by simp [covD, hZero])
  have hWlhs : |E - obj w| =
      |E - (∫ x, ‖covariantCurl S (B t) (w.a t) x‖ ^ 2) -
        2 * (∫ x, inner ℝ (F x)
          (covariantCurl S (B t) (w.a t) x + S.bracket (w.a t x 0) (w.a t x 1)))| := by
    rw [← hForm w hw]
    congr 1
    ring
  have hVlhs : |E - obj v| =
      |E - (∫ x, ‖covariantCurl S (B t) (v.a t) x‖ ^ 2) -
        2 * (∫ x, inner ℝ (F x)
          (covariantCurl S (B t) (v.a t) x + S.bracket (v.a t x 0) (v.a t x 1)))| := by
    rw [← hForm v hv]
    congr 1
    ring
  have hWbound := hWlhs.le.trans hWerr
  have hVbound := hVlhs.le.trans hVerr
  simp only [mul_zero, zero_mul, add_zero] at hVbound
  have herr : |(E - obj w) - (E - obj v)| ≤ |E - obj w| + |E - obj v| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (E - obj w) 0 (E - obj v)
  have hdiff : obj v - obj w = (E - obj w) - (E - obj v) := by ring
  rw [hdiff]
  exact herr.trans ((add_le_add hWbound hVbound).trans_eq (by dsimp only; ring))

/-- Internal (#100; C6). Remove a positive time weight from a real estimate. -/
private theorem stepEnergy_unweight_internal {t e x M : ℝ} (ht : 0 < t)
    (h : t ^ e * x ≤ M) : x ≤ M * t ^ (-e) := by
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ht e)).2 (by simpa only [mul_comm] using h)

/-- Internal (#100; C6). Extract the pointwise derivative on the terminal slice. -/
private theorem stepEnergy_endpointConnDerivative_internal (S : YMHSetting n 𝔤 V)
    {α t M : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (hα : α ≤ 1) (hM : 0 ≤ M)
    {B u : ℝ → Torus2 → Conn}
    (h : covHolderNormOf (fun s i => covDOneForm S.bracket (B s) i) α t u ≤
      ENNReal.ofReal M) (x : Torus2) (i j : Fin 2) :
    ‖covD S.bracket (B t) i (fun y => u t y j) x‖ ≤ M * t ^ ((α - 1) / 2) := by
  let e := (-α + 1) / 2
  let d (i : Fin 2) (y : Torus2) := covDOneForm S.bracket (B t) i (u t) y
  have he : 0 ≤ e := by dsimp [e]; linarith
  have h₁ : ‖d i x‖ₑ ≤ ∑ k : Fin 2, ⨆ y, ‖d k y‖ₑ :=
    (le_iSup (fun y => ‖d i y‖ₑ) x).trans
      (Finset.single_le_sum (f := fun k => ⨆ y, ‖d k y‖ₑ)
        (fun _ _ => zero_le) (Finset.mem_univ i))
  have h₂ : ENNReal.ofReal (t ^ e) * ‖d i x‖ₑ ≤ ENNReal.ofReal M := by
    refine (mul_le_mul_right h₁ _).trans ?_
    refine (le_max_of_le_right (le_iSup_of_le t (le_iSup_of_le ⟨ht.1, le_rfl⟩ ?_))).trans h
    dsimp only [d, e]
    rw [min_eq_left (Real.rpow_le_one ht.1.le ht.2 he)]
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)] at h₂
  have h₃ := stepEnergy_unweight_internal ht.1 ((ENNReal.ofReal_le_ofReal_iff hM).mp h₂)
  have hj : ‖covD S.bracket (B t) i (fun y => u t y j) x‖ ≤ ‖d i x‖ :=
    PiLp.norm_apply_le (d i x) j
  exact hj.trans (h₃.trans_eq (by congr 2; dsimp [e]; ring))

/-- Internal (#100; C6). Extract the pointwise value for a nonpositive Hölder exponent. -/
private theorem stepEnergy_endpointConnValue_internal (S : YMHSetting n 𝔤 V)
    {α t M : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (hα : α ≤ 0) (hM : 0 ≤ M)
    {B u : ℝ → Torus2 → Conn}
    (h : covHolderNormOf (fun s i => covDOneForm S.bracket (B s) i) α t u ≤
      ENNReal.ofReal M) (x : Torus2) :
    ‖u t x‖ ≤ M * t ^ (α / 2) := by
  have hf : covHolderNormOf (fun s i => covDOneForm S.bracket (B s) i) (-(-α)) t u ≠ ⊤ := by
    rw [neg_neg]
    exact (h.trans_lt ENNReal.ofReal_lt_top).ne
  have hv := weighted_norm_le_toReal_covHolderNormOf (neg_nonneg.mpr hα)
    ⟨ht.1, le_rfl⟩ ht.2 hf x
  rw [neg_neg] at hv
  exact (stepEnergy_unweight_internal ht.1
    (hv.trans (ENNReal.toReal_le_of_le_ofReal hM h))).trans_eq (by congr 2; ring)

/-- Internal (#100; C6). Consuming an interval of the smooth flow can only increase cumulative
curvature dissipation. -/
private theorem stepEnergy_curvatureDissipation_internal (S : YMHSetting n 𝔤 V)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) {B : ℝ → Torus2 → Conn}
    (hB : IsYMFlowOn S (Icc 0 T) B) :
    Real.sqrt (∫ s in 0..t, ∫ x,
      ‖covariantGradient S.bracket (B s) (fun y => curvature S (B s) y 0 1) x‖ ^ 2) ≤
    Real.sqrt (∫ s in 0..T, ∫ x, ‖covDivCurvature S (B s) x‖ ^ 2) := by
  simp only [← Proofs.norm_covDivCurvature_eq_norm_covariantGradient_curvature01]
  apply Real.sqrt_le_sqrt
  have h₁ := (hB.mono (Icc_subset_Icc_right htT)).curvature_energy_identity S ht
  have h₂ := hB.curvature_energy_identity S (ht.trans htT)
  have h₃ := (hB.mono (Icc_subset_Icc_left ht)).curvature_energy_identity S htT
  have h₄ : 0 ≤ ∫ s in t..T, ∫ x, ‖covDivCurvature S (B s) x‖ ^ 2 :=
    intervalIntegral.integral_nonneg htT fun _ _ => integral_nonneg fun _ => sq_nonneg _
  linarith only [h₁, h₂, h₃, h₄]

/-- Internal (#100; C6). The cap's Grönwall budget also bounds the shorter gradient loss. -/
private theorem stepEnergy_curvatureLoss_internal (S : YMHSetting n 𝔤 V)
    {C₀ t T a : ℝ} (hC₀ : 0 ≤ C₀) (ha : 0 ≤ a) (ht : t ∈ Ioc (0 : ℝ) 1) (htT : t ≤ T)
    {B : ℝ → Torus2 → Conn}
    (hLoss : gronwallPertLoss S C₀ T B 100 ≤ ENNReal.ofReal (T ^ (-a))) :
    let c := ‖S.bracket.toContinuousBilinearMap‖
    1 + 2 * c * (curvNorm S B (fun s => curvature S (B s)) 0 t 0).toReal ≤
      (1 + 2 * c) * t ^ (-a) := by
  intro c
  let F := fun s => curvature S (B s)
  have hN : curvNorm S B F 0 t 0 ≤ gronwallPertLoss S C₀ t B 100 := by
    unfold gronwallPertLoss
    have hX := curvNorm_mono_k S B F 0 t (show (0 : ℕ) ≤ 2 by decide)
    have hY : (1 + curvNorm S B F 0 t 2) ^ (1 : ℕ) ≤
        (1 + curvNorm S B F 0 t 2) ^ (100 : ℕ) := pow_le_pow_right₀ le_self_add (by decide)
    rw [pow_one] at hY
    exact ((hX.trans le_add_self).trans hY).trans
      (le_mul_of_one_le_left zero_le (one_le_gronwallFactor hC₀ F 0 t))
  have hReal := ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg (ht.1.le.trans htT) _)
    (hN.trans ((gronwallPertLoss_mono_horizon S hC₀ B 100 htT).trans hLoss))
  have h₁ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (neg_nonpos.mpr ha)
  have h₂ := hReal.trans (Real.rpow_le_rpow_of_nonpos ht.1 htT (neg_nonpos.mpr ha))
  rw [add_mul, one_mul]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by dsimp [c]; positivity))

/-- Internal (#100; C6). A previous-step power transfers to the smooth cap. -/
private theorem stepEnergy_tauPower_internal {τ H C b : ℝ}
    (hτ : 0 < τ) (hH : 0 < H) (hC : 0 < C) (hb : 0 ≤ b) (h : τ ≤ C * H ^ (1 / 10 : ℝ)) :
    τ ^ b ≤ C ^ b * H ^ (b / 10) := by
  refine (Real.rpow_le_rpow hτ.le h hb).trans_eq ?_
  rw [Real.mul_rpow hC.le (Real.rpow_nonneg hH.le _), ← Real.rpow_mul hH.le]
  congr 2
  ring

/-- Internal (#100; C6). The two time powers in the positive-regularity remainder are bounded. -/
private theorem stepEnergy_remainderFactor_internal {τ H C β : ℝ} (hτ : 0 < τ)
    (hH : H ∈ Ioc (0 : ℝ) 1) (hC : 0 < C) (hβ : 0 < β)
    (h : τ ≤ C * H ^ (1 / 10 : ℝ)) :
    τ ^ (5 * β) * (τ ^ (-β / 2) + H ^ (-β / 2)) ≤
      C ^ (9 * β / 2) + C ^ (5 * β) := by
  have hτC := h.trans (mul_le_of_le_one_right hC.le
    (Real.rpow_le_one hH.1.le hH.2 (by norm_num)))
  rw [mul_add, ← Real.rpow_add hτ, show 5 * β + -β / 2 = 9 * β / 2 by ring]
  refine add_le_add (Real.rpow_le_rpow hτ.le hτC (by positivity)) ?_
  have hP := stepEnergy_tauPower_internal hτ hH.1 hC (show 0 ≤ 5 * β by positivity) h
  rw [show 5 * β / 10 = β / 2 by ring] at hP
  refine (mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg hH.1.le _)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hH.1, show β / 2 + -β / 2 = 0 by ring,
    Real.rpow_zero, mul_one]

/-- Internal (#100; C6). Multiply two scalar time bounds and weaken the exponent. -/
private theorem stepEnergy_mulPower_internal {t x y z A B : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hz : z ≤ x + y) :
    (A * t ^ x) * (B * t ^ y) ≤ (A * B) * t ^ z := by
  rw [show (A * t ^ x) * (B * t ^ y) = (A * B) * (t ^ x * t ^ y) by ring,
    ← Real.rpow_add ht.1]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 hz) (mul_nonneg hA hB)

/-- Internal (#100; C6). Bound the spatial curvature norm and accumulated dissipation at the
outgoing time by the smooth-cap budgets. -/
private theorem stepEnergy_smoothCurvature_internal (S : YMHSetting n 𝔤 V)
    {t T H C a Δ : ℝ} (ht : 0 < t) (htT : t ≤ T) {B : ℝ → Torus2 → Conn}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    (hF : curvatureL2 S (B t) ≤ C * H ^ (-1 - a))
    (hD : Real.sqrt (∫ s in (0 : ℝ)..T, ∫ x, ‖covDivCurvature S (B s) x‖ ^ 2) ≤
      C * H ^ (-1 / 2 - Δ)) :
    (Real.sqrt (∫ x, ‖curvature S (B t) x 0 1‖ ^ 2) ≤ C * H ^ (-1 - a)) ∧
    (Real.sqrt (∫ s in 0..t, ∫ x,
      ‖covariantGradient S.bracket (B s) (fun y => curvature S (B s) y 0 1) x‖ ^ 2) ≤
      C * H ^ (-1 / 2 - Δ)) := by
  refine ⟨?_, (stepEnergy_curvatureDissipation_internal S ht.le htT hB).trans hD⟩
  have hBt : ContDiff ℝ 1 (B t ∘ torusProj) :=
    (contDiff_torusLift_slice hB.1 ⟨ht.le, htT⟩).of_le (by simp)
  have hEq : curvatureL2 S (B t) ^ 2 = ∫ x, ‖curvature S (B t) x 0 1‖ ^ 2 := by
    rw [curvatureL2, ← ENNReal.toReal_pow,
      eLpNorm_twoFormNorm_curvature_sq S ((continuous_curvature_zero_one S hBt).norm.pow 2),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  rw [← hEq, Real.sqrt_sq (show 0 ≤ curvatureL2 S (B t) from ENNReal.toReal_nonneg)]
  exact hF

/-- Internal (#100; C6). The connection replacement on an arbitrary incoming split. -/
theorem ordinaryStep_curvatureReplacement_internal_thm (S : YMHSetting n 𝔤 V) :
    ordinaryStep_curvatureReplacement_internal S := by
  unfold ordinaryStep_curvatureReplacement_internal
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with C₀ hC₀
  filter_upwards [stepEnergy_curvatureParameters_internal] with γ₀ hSmall
  filter_upwards [self_mem_nhdsWithin] with γ₁ _hγ₁
  filter_upwards [hSmall] with a hSmall
  filter_upwards [hSmall] with ϰ hSmall
  let κ := kappaOf ϰ
  let Δ := deltaLossOf ϰ
  let β := (1 - lambdaOf ϰ - 2 * γ₀⁻¹ - 2 * lambda2Of ϰ) / 10
  change 0 < a ∧ a ≤ 1 / 100 ∧ 0 < κ ∧ κ ≤ a ∧ 0 ≤ Δ ∧ Δ ≤ a ∧
    2 * Δ ≤ β ∧ β < 1 - lambdaOf ϰ ∧ 8 * a ≤ β ∧ β ≤ 1 / 10 at hSmall
  obtain ⟨ha, ha₁, hκ, hκa, hΔ, hΔa, hβΔ, hβroom, hβa, hβ₁⟩ := hSmall
  have hβ : 0 < β := by linarith only [ha, hβa]
  intro ε Cb δ₀ Krem hε hCb _hδ₀ hKrem
  let R := Krem β
  let P₀ := Cb * Cb ^ (100 * a)
  let R₀ := R * (Cb ^ (9 * β / 2) + Cb ^ (5 * β))
  let Q₀ := R₀ + Cb * P₀
  let B₀ := Cb + Cb ^ 2 + Q₀
  let c := ‖S.bracket.toContinuousBilinearMap‖
  let m := (volume (univ : Set Torus2)).toReal
  let c₁ := 2 * (4 * c + c ^ 2)
  let c₂ := 2 * (2 + c) * (2 + 3 * c) + (2 + 3 * c) ^ 2
  let CF := P₀ * Cb
  let C := 1 + (c₁ * (B₀ * Cb ^ 2) + c₂ * (B₀ * Q₀)) * m +
    6 * c * Real.sqrt m * (Cb * CF) + 2 * Real.sqrt m * ((1 + 2 * c) * CF)
  have hP₀ : 0 ≤ P₀ := by dsimp [P₀]; positivity
  have hR₀ : 0 ≤ R₀ :=
    mul_nonneg (hKrem β).le (add_nonneg (Real.rpow_nonneg hCb.le _) (Real.rpow_nonneg hCb.le _))
  have hQ₀ : 0 ≤ Q₀ := add_nonneg hR₀ (mul_nonneg hCb.le hP₀)
  have hB₀ : 0 ≤ B₀ := add_nonneg (add_nonneg hCb.le (sq_nonneg _)) hQ₀
  have hC : 0 < C := by
    dsimp only [C, c₁, c₂, CF, c, m]
    positivity
  refine ⟨C, hC, ?_⟩
  intro δ _hδ z L d τ tn U Z T hAdm hτ ht htT hPrep hSlab hBasic hRem h Hplus v w hRows obj
  let t : ℝ := tn
  let r := rOf ϰ
  let H := (min (timeScale1 S ε δ r γ₀ z.Aplus z.Hplus) (timeScale2 S ε z.Aplus)).toReal
  let H₀ := (min (timeScale1 S ε δ r γ₀ z.Aplus 0) (timeScale2 S ε z.Aplus)).toReal
  have ht' : 0 < t := NNReal.coe_pos.mpr ht
  have hτ' : 0 < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have htT' : t ≤ (T : ℝ) := NNReal.coe_le_coe.mpr htT
  have hTf : (T : ℝ) = (min (min (timeScale1 S ε δ r γ₀ z.Aplus z.Hplus)
      (timeScale2 S ε z.Aplus)) (ENNReal.ofReal ((L : ℝ)⁻¹))).toReal := by
    dsimp only [T, capOf]
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
  have hHH₀ : H ≤ H₀ := ENNReal.toReal_mono (AdmissibleRestart.min_timeScale_ne_top S _ _ _ _ _ _)
    (min_le_min (timeScale1_le_timeScale1_zero S _ _ _ _ _ _) le_rfl)
  have hTH : (T : ℝ) ≤ H := by
    rw [hTf]
    exact ENNReal.toReal_mono
      (AdmissibleRestart.min_timeScale_ne_top S _ _ _ _ _ _) (min_le_left _ _)
  have hH₁ : H ≤ 1 := by
    have hy : H ≤ (ENNReal.ofReal ε).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top ((min_le_left _ _).trans
      (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ r γ₀ z.Aplus z.Hplus))
    exact (hy.trans_eq (ENNReal.toReal_ofReal hε.1.le)).trans hε.2
  have htH := htT'.trans hTH
  have hHp := ht'.trans_le htH
  have htI : t ∈ Ioc (0 : ℝ) 1 := ⟨ht', htH.trans hH₁⟩
  have hL : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans_le hAdm.1
  have htL : t ≤ (L : ℝ)⁻¹ := by
    rw [hTf] at htT'
    exact htT'.trans (AdmissibleRestart.toReal_min_ofReal_inv_le_inv _ hL.le)
  have hLpow : (L : ℝ) ^ a ≤ t ^ (-a) := by
    rw [Real.rpow_neg ht'.le, ← Real.inv_rpow ht'.le]
    exact Real.rpow_le_rpow hL.le ((le_inv_comm₀ hL ht').2 htL) ha.le
  have hBs : IsSmoothYMFlowFrom S z.Aplus d.Bplus := by
    obtain ⟨_, _, _, _, hBs, _⟩ := hPrep
    exact hBs
  have hBsT : IsYMFlowOn S (Icc 0 (T : ℝ)) d.Bplus := hBs.1.mono Icc_subset_Ici_self
  have hBst : IsYMFlowOn S (Icc 0 t) d.Bplus := hBsT.mono (Icc_subset_Icc_right htT')
  have hSlabLoss := hSlab.2.2.2.2.1
  have hR := hRem β hβΔ hβroom
  obtain ⟨hBase, hOrdZero, hPos⟩ :=
    ordinaryStep_curvatureRowBudgets_internal S ⟨hκ, by linarith⟩ hε ht htT hPrep hBasic hR hRows
  have hτH : (τ : ℝ) ≤ Cb * H ^ (1 / 10 : ℝ) := hBasic.2.2.2.2.1
  have hRpos : 0 ≤ R := (hKrem β).le
  have hHigh :
      covHolderNormOf (fun s i => covDOneForm S.bracket (d.Bplus s) i) (β - 2 * Δ) t
          (v.a - w.a) ≤ ENNReal.ofReal R₀ := by
    refine hPos.trans (ENNReal.ofReal_le_ofReal ?_)
    have hh := stepEnergy_remainderFactor_internal hτ' ⟨hHp.trans_le hHH₀, ?_⟩ hCb hβ
      (hτH.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hHp.le hHH₀ (by norm_num)) hCb.le))
    · have he : (1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ = 5 * β := by dsimp [β]; ring
      rw [he, mul_assoc]
      exact mul_le_mul_of_nonneg_left hh hRpos
    · have hh₁ : H₀ ≤ (ENNReal.ofReal ε).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top ((min_le_left _ _).trans
        (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ r γ₀ z.Aplus 0))
      exact (hh₁.trans_eq (ENNReal.toReal_ofReal hε.1.le)).trans hε.2
  let x := -κ / 2 - a
  let y := -(1 + κ) / 2 - a
  let zexp := (β - 2 * Δ - 1) / 2
  let A := Cb * t ^ x
  let B := B₀ * t ^ y
  let P := Cb * (τ : ℝ) ^ (100 * a)
  let Q := Q₀ * t ^ zexp
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hPH : P ≤ P₀ * H ^ (10 * a) := by
    have hh := stepEnergy_tauPower_internal (b := 100 * a) hτ' hHp hCb (by positivity) hτH
    rw [show 100 * a / 10 = 10 * a by ring] at hh
    exact (mul_le_mul_of_nonneg_left hh hCb.le).trans_eq (by dsimp [P₀]; ring)
  have hPC : P ≤ P₀ := hPH.trans
    (mul_le_of_le_one_right hP₀ (Real.rpow_le_one hHp.le hH₁ (by positivity)))
  have hView {u : ℝ → Torus2 → Conn} (hu :
      covHolderNormOf (fun s i => covDOneForm S.bracket (d.Bplus s) i) (-κ) t u ≤
        ENNReal.ofReal (Cb * (L : ℝ) ^ a)) :
      (∀ ξ, ‖u t ξ‖ ≤ A) ∧
        ∀ ξ i j, ‖covD S.bracket (d.Bplus t) i (fun η => u t η j) ξ‖ ≤ B := by
    have hN := hu.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hLpow hCb.le))
    have hC : 0 ≤ Cb * t ^ (-a) := by positivity
    refine ⟨fun ξ => (stepEnergy_endpointConnValue_internal S htI (by linarith) hC hN ξ).trans ?_,
      fun ξ i j => (stepEnergy_endpointConnDerivative_internal S htI
        (by linarith) hC hN ξ i j).trans ?_⟩
    · simpa only [A, one_mul, mul_one] using stepEnergy_mulPower_internal (B := 1) htI
        hCb.le zero_le_one
        (show x ≤ -a + (-κ) / 2 by dsimp [x]; linarith)
    · have hh : Cb ≤ B₀ := by dsimp [B₀]; linarith only [sq_nonneg Cb, hQ₀]
      have hPower : (Cb * t ^ (-a)) * t ^ ((-κ - 1) / 2) ≤ Cb * t ^ y := by
        simpa only [one_mul, mul_one] using stepEnergy_mulPower_internal (B := 1) htI
          hCb.le zero_le_one (show y ≤ -a + (-κ - 1) / 2 by dsimp [y]; linarith)
      refine hPower.trans ?_
      simpa only [B, mul_one] using mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg ht'.le y)
  obtain ⟨hV, hDv⟩ := hView (le_add_self.trans hBase)
  obtain ⟨hW, hDw⟩ := hView (le_self_add.trans hBase)
  have hdifference (ξ : Torus2) : ‖(v.a t - w.a t) ξ‖ ≤ P := by
    simpa only [Pi.sub_apply, zero_div, Real.rpow_zero, mul_one] using
      stepEnergy_endpointConnValue_internal S htI le_rfl hP hOrdZero ξ
  have hDr (ξ : Torus2) (i j : Fin 2) :
      ‖covD S.bracket (d.Bplus t) i (fun η => (v.a t - w.a t) η j) ξ‖ ≤ Q := by
    refine (stepEnergy_endpointConnDerivative_internal S htI (by linarith only [hβ₁, hΔ])
      hR₀ hHigh ξ i j).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hCb.le hP₀))
      (Real.rpow_nonneg ht'.le _)
  have hab : A ^ 2 ≤ B := by
    rw [sq]
    refine (stepEnergy_mulPower_internal htI hCb.le hCb.le
      (show y ≤ x + x by dsimp [x, y]; linarith)).trans ?_
    exact mul_le_mul_of_nonneg_right (by dsimp [B₀]; nlinarith only [hCb.le, hQ₀])
      (Real.rpow_nonneg ht'.le _)
  have hap : A * P ≤ Q := by
    refine (mul_le_mul_of_nonneg_left hPC hA).trans ?_
    have hxp : zexp ≤ x := by
      dsimp only [x, zexp]
      linarith only [ha₁, hκa, hΔ, hβ₁]
    have hAP : A * P₀ ≤ Cb * P₀ * t ^ zexp := by
      simpa only [A, Real.rpow_zero, mul_one] using stepEnergy_mulPower_internal htI
        hCb.le hP₀ (show zexp ≤ x + 0 by rwa [add_zero])
    refine hAP.trans ?_
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hR₀ : Cb * P₀ ≤ Q₀) (Real.rpow_nonneg ht'.le zexp)
  have hqb : Q ≤ B := mul_le_mul
    (by dsimp [B₀]; nlinarith only [hCb.le]) (Real.rpow_le_rpow_of_exponent_ge ht' htI.2
      (by dsimp [y, zexp]; linarith)) (Real.rpow_nonneg ht'.le zexp) hB₀
  have hvs : ContDiff ℝ 1 (v.a t ∘ torusProj) :=
    (contDiff_torusLift_slice hRows.2.2.1.1.1.1 ⟨ht', le_rfl⟩).of_le (by simp)
  have hws : ContDiff ℝ 1 (w.a t ∘ torusProj) :=
    (contDiff_torusLift_slice hRows.2.2.2.1.1.1 ⟨ht', le_rfl⟩).of_le (by simp)
  have hCmp := stepEnergy_curvatureCompare_internal S (γ := γ₁) (f := z.Hplus) ht' hBst
    hvs hws hA hP hQ hab hap hqb hV hW hdifference hDv hDw hDr
  have hBudget := stepEnergy_smoothCurvature_internal S ht' htT' hBsT
    (hBasic.2.1 t ⟨ht'.le, htT'⟩)
    (hBasic.2.2.1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hCb.le))
  let F := Real.sqrt (∫ ξ, ‖curvature S (d.Bplus t) ξ 0 1‖ ^ 2)
  let D := Real.sqrt (∫ s in 0..t, ∫ ξ,
    ‖covariantGradient S.bracket (d.Bplus s) (fun η => curvature S (d.Bplus s) η 0 1) ξ‖ ^ 2)
  let Loss := 1 + 2 * c * (curvNorm S d.Bplus
    (fun s => curvature S (d.Bplus s)) 0 t 0).toReal
  have hLoss := stepEnergy_curvatureLoss_internal S hC₀ ha.le htI htT' hSlabLoss
  let b := -1 + κ
  have hBA : B * A ^ 2 ≤ B₀ * Cb ^ 2 * t ^ b := by
    have hSq : (t ^ x) ^ (2 : ℕ) = t ^ (2 * x) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht'.le, Nat.cast_ofNat, mul_comm x]
    dsimp only [A]
    rw [mul_pow, hSq]
    exact stepEnergy_mulPower_internal htI hB₀ (sq_nonneg _) (by dsimp [b, x, y]; linarith)
  have hBQ : B * Q ≤ B₀ * Q₀ * t ^ b :=
    stepEnergy_mulPower_internal htI hB₀ hQ₀ (by dsimp [b, y, zexp]; linarith)
  have hTimes {Y e : ℝ} (hY : 0 ≤ Y) (hYe : Y ≤ Cb * H ^ e) (hneg : 10 * a + e ≤ 0) :
      P * Y ≤ CF * t ^ (10 * a + e) := by
    refine (mul_le_mul hPH hYe hY (by positivity)).trans ?_
    exact (stepEnergy_mulPower_internal ⟨hHp, hH₁⟩ hP₀ hCb.le le_rfl).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht' htH hneg)
        (mul_nonneg hP₀ hCb.le))
  have hPF := hTimes (Y := F) (Real.sqrt_nonneg _) hBudget.1 (by linarith)
  have hPD := hTimes (Y := D) (Real.sqrt_nonneg _) hBudget.2 (by linarith)
  have hAPF : A * (P * F) ≤ Cb * CF * t ^ b :=
    (mul_le_mul_of_nonneg_left hPF hA).trans
      (stepEnergy_mulPower_internal htI hCb.le (mul_nonneg hP₀ hCb.le)
        (by dsimp [b, x]; linarith))
  have hLossD : Loss * (P * D) * t ^ (-(1 / 2 : ℝ)) ≤ (1 + 2 * c) * CF * t ^ b := by
    have hL : 0 ≤ 1 + 2 * c := by dsimp [c]; positivity
    have hh := (mul_le_mul hLoss hPD (by positivity) (by positivity)).trans
      (stepEnergy_mulPower_internal htI hL (mul_nonneg hP₀ hCb.le)
        (show -a + (10 * a + (-1 / 2 - Δ)) ≤ -a + (10 * a + (-1 / 2 - Δ)) from le_rfl))
    refine (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg ht'.le _)).trans ?_
    simpa only [mul_one, one_mul] using stepEnergy_mulPower_internal (B := 1) htI
      (mul_nonneg hL (mul_nonneg hP₀ hCb.le)) zero_le_one
      (show b ≤ -a + (10 * a + (-1 / 2 - Δ)) + -(1 / 2 : ℝ) by dsimp [b]; linarith)
  change |obj v - obj w| ≤ C * t ^ b
  refine hCmp.trans ?_
  change (c₁ * (B * A ^ 2) + c₂ * (B * Q)) * m +
    6 * c * A * P * Real.sqrt m * F + 2 * (P * Real.sqrt m) * (Loss * D / Real.sqrt t) ≤ _
  have hInv : (Real.sqrt t)⁻¹ = t ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg ht'.le]
  rw [div_eq_mul_inv, hInv]
  calc
    _ = (c₁ * (B * A ^ 2) + c₂ * (B * Q)) * m +
        (6 * c * Real.sqrt m) * (A * (P * F)) +
        (2 * Real.sqrt m) * (Loss * (P * D) * t ^ (-(1 / 2 : ℝ))) := by ring
    _ ≤ (c₁ * (B₀ * Cb ^ 2 * t ^ b) + c₂ * (B₀ * Q₀ * t ^ b)) * m +
        (6 * c * Real.sqrt m) * (Cb * CF * t ^ b) +
        (2 * Real.sqrt m) * ((1 + 2 * c) * CF * t ^ b) := by
      gcongr
    _ ≤ C * t ^ b := by
      dsimp [C]
      linarith only [Real.rpow_nonneg ht'.le b]
/-- Internal (#100; C6). Finiteness of a propagation norm gives initial data in the trace space. -/
private theorem stepEnergy_trace_of_iInf_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {κ T : ℝ} (hT : 0 ≤ T) {u₀ : TestDual E}
    {L : ℝ → (Torus2 → E) → Torus2 → E} {F : (ℝ → Torus2 → E) → ℝ≥0∞}
    (h : (⨅ u, ⨅ _ : IsPropagationFrom L κ T u₀ u, F u) < ⊤) :
    u₀ ∈ negHolderSpace (-κ) := by
  by_contra hn
  exact h.ne (iInf_eq_top.mpr fun _ => iInf_eq_top.mpr fun hu =>
    (hn (stepEnergy_propagationTrace_internal hT hu)).elim)

/-- Internal (#100; C6). The bounded global norms put the two linear inputs in the trace space. -/
private theorem stepEnergy_linearTrace_internal (S : YMHSetting n 𝔤 V)
    {ϰ a ε δ γ₀ C : ℝ} {z : Split 𝔤 V} {d : Prepared S} {L : ℕ} {T τ : ℝ≥0}
    {U : TestDual Conn} {Z : TestDual V}
    (hBasic : OrdinaryBasicBounds S ϰ a ε δ γ₀ C T τ L d z U Z) :
    U ∈ negHolderSpace (-kappaOf ϰ) ∧ Z ∈ negHolderSpace (-kappaOf ϰ) := by
  obtain ⟨_, _, _, _, _, hA, hH, _, _⟩ := hBasic
  have ha := (le_self_add.trans hA).trans_lt ENNReal.ofReal_lt_top
  have hh := (le_self_add.trans hH).trans_lt ENNReal.ofReal_lt_top
  constructor
  · by_contra hn
    unfold globalCovHolderNormCurv at ha
    have he : ∀ B (_ : IsSmoothYMFlowFrom S z.Aplus B),
        covHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ)
          (min (timeScale1 S ε δ (rOf ϰ) γ₀ z.Aplus 0) (timeScale2 S ε z.Aplus)).toReal B U =
          ⊤ := by
      intro B _
      by_contra! h
      exact hn (stepEnergy_trace_of_iInf_internal ENNReal.toReal_nonneg
        ((lt_top_iff_ne_top).2 h))
    rw [iInf_eq_top.2 fun B => iInf_eq_top.2 (he B)] at ha
    exact lt_irrefl _ ha
  · by_contra hn
    unfold globalCovHolderNorm at hh
    have he : ∀ B (_ : IsSmoothYMFlowFrom S z.Aplus B),
        covHolderNorm (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ)
          (min (timeScale1 S ε δ (rOf ϰ) γ₀ z.Aplus 0) (timeScale2 S ε z.Aplus)).toReal B Z =
          ⊤ := by
      intro B _
      by_contra! h
      exact hn (stepEnergy_trace_of_iInf_internal ENNReal.toReal_nonneg
        ((lt_top_iff_ne_top).2 h))
    rw [iInf_eq_top.2 fun B => iInf_eq_top.2 (he B)] at hh
    exact lt_irrefl _ hh

/-- Internal (#100; C6). The large Higgs row and its trace restrict to a shorter slab. -/
private theorem stepEnergy_largeHiggs_restrict_internal (S : YMHSetting n 𝔤 V)
    {r T t : ℝ} {B C : ℝ → Torus2 → Conn} {h₀ : Torus2 → V}
    {h : ℝ → Torus2 → V} (ht : t ≤ T) (hh : IsLargeHiggs S r T B C h₀ h) :
    IsLargeHiggs S r t B C h₀ h := by
  have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht
  exact ⟨⟨hh.1.1.mono (prod_mono hsub Subset.rfl),
    fun s hs => hh.1.2 s (interior_mono hsub hs)⟩,
    ⟨hh.2.1, hh.2.2.mono_left (nhdsWithin_mono 0 hsub)⟩⟩

/-- Internal (#100; C6). The decrease only uses the large Higgs path on the positive slab. -/
private theorem stepEnergy_decrease_congr_internal (S : YMHSetting n 𝔤 V)
    {r γ₁ c₄ cᵣ t : ℝ} {Bs A : ℝ → Torus2 → Conn} {h₀ : Torus2 → V}
    {h h' : ℝ → Torus2 → V} (ht : 0 < t) (he : EqOn h h' (Ioc 0 t)) :
    deterministicDecrease S r γ₁ c₄ cᵣ t Bs A h₀ h =
      deterministicDecrease S r γ₁ c₄ cᵣ t Bs A h₀ h' := by
  have hD : higgsFourDissipation S t A h = higgsFourDissipation S t A h' := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only
    rw [he hs]
  unfold deterministicDecrease
  rw [he ⟨ht, le_rfl⟩, hD]

/-- Internal (#100; C6). Restrict any scalar covariant Hölder exponent to the reference slab. -/
private theorem stepEnergy_scalarNormOn_internal (S : YMHSetting n 𝔤 V)
    {κ α ε δ r γ₀ t : ℝ} {A : Torus2 → Conn} {Bs : ℝ → Torus2 → Conn}
    (hBs : IsSmoothYMFlowFrom S A Bs)
    (ht : t ≤ (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal)
    (Z : TestDual V) :
    covHolderNorm (higgsAct S) κ α t Bs Z ≤
      globalCovHolderNorm S (higgsAct S) κ α ε δ r γ₀ A Z := by
  unfold globalCovHolderNorm covHolderNorm
  refine le_iInf fun B' => le_iInf fun hB' => le_iInf fun z => le_iInf fun hz => ?_
  have hz' : IsCovHeatPropagation (higgsAct S) κ t B' Z z :=
    isPropagationFrom_of_horizon_le ht hz
  have he : EqOn Bs B' (Ioc 0 t) := fun s hs =>
    isSmoothYMFlowFrom_unique_on_Ici S Bs B' hBs hB' s hs.1.le
  have hzB : IsCovHeatPropagation (higgsAct S) κ t Bs Z z := by
    refine ⟨⟨hz'.1.1, fun s hs x => ?_⟩, hz'.2⟩
    change HasDerivAt (fun q => z q x) (covLap (higgsAct S) (Bs s) (z s) x) s
    rw [he (interior_subset hs)]
    exact hz'.1.2 s hs x
  refine iInf_le_of_le z (iInf_le_of_le hzB ?_)
  have hNorm :
      covHolderNormOf (fun s i => covD (higgsAct S) (Bs s) i) α t z =
        covHolderNormOf (fun s i => covD (higgsAct S) (B' s) i) α t z := by
    unfold covHolderNormOf
    congr 1
    exact iSup_congr fun s => iSup_congr fun hs => by simp only [he hs]
  rw [hNorm]
  exact covHolderNormOf_le_of_horizon_le _ α ht z

/-- Internal (#100; C6). A spatial uniform bound implies the unnormalized fourth-norm bound. -/
private theorem stepEnergy_lpFour_internal {f : Torus2 → V} (hf : Continuous f) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ x, ‖f x‖ ≤ M) :
    lpNorm f 4 volume ≤ (volume (univ : Set Torus2)).toReal ^ (1 / 4 : ℝ) * M := by
  have hVol : (volume (univ : Set Torus2)) ≠ ⊤ := measure_ne_top _ _
  have hbound := eLpNorm_le_of_ae_bound (p := 4) (μ := volume) hf.aestronglyMeasurable
    (Eventually.of_forall h)
  apply (ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hVol) ENNReal.ofReal_ne_top) hbound).trans_eq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, ← ENNReal.toReal_rpow]
  norm_num

/-- Internal (#100; C6). The fourth-power pairing changes by the fourth norm of the rough
difference times the cube of the fourth norm of the shared regular row. -/
private theorem stepEnergy_fourPairing_internal {γ K X A : ℝ} (hγ : 4 < γ)
    (hK : 0 ≤ K) (hX : 0 ≤ X) {p q q' : Torus2 → V}
    (hp : Continuous p) (hq : Continuous q) (hq' : Continuous q')
    (hP : lpNorm p 4 volume ≤ X) (hQ : lpNorm (q - q') 4 volume ≤ A) :
    let I (s : Torus2 → V) := ∫ x, ‖p x‖ ^ 2 * inner ℝ (p x) (s x)
    abs (K * X ^ (γ - 4) * |I q| - K * X ^ (γ - 4) * |I q'|) ≤
      K * X ^ (γ - 1) * A := by
  intro I
  have hmem {f : Torus2 → V} (hf : Continuous f) : MemLp f 4 volume :=
    hf.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hPair : |I q - I q'| ≤ lpNorm p 4 volume ^ 3 * lpNorm (q - q') 4 volume := by
    have he := abs_integral_higgsCubicPairing_sub_le_L4 (hmem hp) (hmem hp) (hmem hq) (hmem hq')
    dsimp only at he
    simpa only [sub_self, lpNorm_zero, mul_zero, zero_mul, zero_add] using he
  have hKX := mul_nonneg hK (Real.rpow_nonneg hX (γ - 4))
  rw [← mul_sub, abs_mul, abs_of_nonneg hKX]
  calc
    _ ≤ K * X ^ (γ - 4) * |I q - I q'| :=
      mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) hKX
    _ ≤ K * X ^ (γ - 4) * (X ^ 3 * A) := by
      apply mul_le_mul_of_nonneg_left (hPair.trans _) hKX
      exact mul_le_mul (pow_le_pow_left₀ lpNorm_nonneg hP _) hQ lpNorm_nonneg (pow_nonneg hX _)
    _ = K * X ^ (γ - 1) * A := by
      rw [show K * X ^ (γ - 4) * (X ^ (3 : ℕ) * A) =
        K * (X ^ (γ - 4) * X ^ (3 : ℕ)) * A by ring, ← Real.rpow_natCast]
      have he : γ - 4 + (↑(3 : ℕ) : ℝ) = γ - 1 := by norm_num; ring
      have he' : γ - 4 + (↑(3 : ℕ) : ℝ) ≠ 0 := by rw [he]; linarith
      rw [← Real.rpow_add' hX he', he]

/-- Internal (#100; C6). The weighted fourth-power pairing in the step expansion. -/
@[expose] noncomputable def ordinaryStep_higgsTerm_internal (γ K t : ℝ)
    (Hplus : Torus2 → V) (v : TransferRows 𝔤 V) : ℝ :=
  K * (lpNorm Hplus 4 volume) ^ (γ - 4) *
    |∫ x, ‖v.hplus t x‖ ^ 2 * inner ℝ (v.hplus t x) (v.hminus t x)|

/-- Internal (#100; C6). The fourth replacement bound follows from the order-zero Higgs
remainder and the inverse time bound. -/
theorem ordinaryStep_higgsReplacement_internal (S : YMHSetting n 𝔤 V)
    {ϰ γ₀ γ₁ a ε c₄ cᵣ Kmid Cbasic R : ℝ} (hγ : 4 < γ₁)
    (hκ : kappaOf ϰ ∈ Ioo (0 : ℝ) (1 / 2)) (hε : ε ∈ Ioc (0 : ℝ) 1)
    (hc₄ : 0 < c₄) (hcᵣ : 0 < cᵣ) (hK : 0 ≤ Kmid) (hCb : 0 < Cbasic) (hR : 0 ≤ R)
    (hp : 0 < (γ₀⁻¹ + (rOf ϰ)⁻¹ + deltaLossOf ϰ)⁻¹)
    (he : 0 < (1 - lambdaOf ϰ - 2 * deltaLossOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ)
    (hScalar :
      let p := (γ₀⁻¹ + (rOf ϰ)⁻¹ + deltaLossOf ϰ)⁻¹
      let e := (1 - lambdaOf ϰ - 2 * deltaLossOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ
      let b := γ₁ - 1 - p * e
      0 < b ∧ b / (γ₁ + 2 - b) ≤ 1 - kappaOf ϰ) :
    ∃ C > (0 : ℝ), ∀ {δ : ℝ} {z : Split 𝔤 V} {L : ℕ} {d : Prepared S} {τ t : ℝ≥0}
      {U : TestDual Conn} {Z : TestDual V},
    let T := capOf S ε δ (rOf ϰ) γ₀ z.Aplus z.Hplus L
    IsLAdmissible S ϰ a ε δ γ₀ L z → 0 < τ → 0 < t → t ≤ T →
    IsPrepared S ϰ T z d → OrdinaryBasicBounds S ϰ a ε δ γ₀ Cbasic T τ L d z U Z →
    RemainderAtSplit S ϰ ε δ γ₀ R τ (2 * deltaLossOf ϰ) z U Z →
    ∀ h Hplus v vlin, IsStepEnergyTransfer S ϰ t d z U Z h Hplus v vlin →
    eLpNorm (v.hplus t) 4 volume ≤ eLpNorm z.Hplus 4 volume →
    let D := deterministicDecrease S (rOf ϰ) γ₁ c₄ cᵣ t d.Bplus (d.B + d.C) z.Hplus h
    let row := ordinaryStep_higgsTerm_internal γ₁ Kmid t z.Hplus
    |row v - row vlin| ≤ D / 4 + C * (t : ℝ) ^ (-1 + kappaOf ϰ) := by
  let κ := kappaOf ϰ
  let r := rOf ϰ
  let p := (γ₀⁻¹ + r⁻¹ + deltaLossOf ϰ)⁻¹
  let e := (1 - lambdaOf ϰ - 2 * deltaLossOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ
  let M := (volume (univ : Set Torus2)).toReal ^ (1 / 4 : ℝ)
  have hM : 0 < M := by
    dsimp [M]
    rw [torus_volume_univ, ENNReal.toReal_ofReal (sq_nonneg _)]
    exact Real.rpow_pos_of_pos (sq_pos_of_pos (mul_pos zero_lt_two Real.pi_pos)) _
  let J := Cbasic * max 1 (M ^ p)
  have hJ : 0 < J := mul_pos hCb (zero_lt_one.trans_le (le_max_left _ _))
  obtain ⟨C, hC, hAbs⟩ :=
    stepEnergy_higgs_absorb_internal (p := p) (e := e) (K := Kmid * (M * R)) (J := J)
      (by linarith) ⟨hκ.1.le, hκ.2.le.trans (by norm_num)⟩ hc₄ hp he
      (mul_nonneg hK (mul_nonneg hM.le hR)) hJ hScalar.1 hScalar.2
  refine ⟨C, hC, ?_⟩
  intro δ z L d τ t U Z T hAdm hτ ht htT hPrep hBasic hRem h Hplus v vlin hRows hFour D row
  have hτ' : 0 < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have htCap : (t : ℝ) ≤ (min (min (timeScale1 S ε δ r γ₀ z.Aplus z.Hplus)
      (timeScale2 S ε z.Aplus)) (ENNReal.ofReal ((L : ℝ)⁻¹))).toReal := by
    simpa only [T, capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg] using NNReal.coe_le_coe.mpr htT
  have ht₁ : (t : ℝ) ≤ 1 := (htCap.trans
    (AdmissibleRestart.restartHorizon_le_eps S δ r γ₀ L hε.1.le _ _)).trans hε.2
  have htH := htCap.trans (restartHorizon_toReal_le_timeScale_zero S ε δ r γ₀ L
    z.Aplus z.Hplus)
  obtain ⟨Aplus, _, hAplus, _, hBs, _⟩ := hPrep
  have hBsI : IsYMFlowOn S (Icc 0 (t : ℝ)) d.Bplus := hBs.1.mono Icc_subset_Ici_self
  have hInit := Proofs.restart_isInitialClassFlow_of_smooth_slab S hκ.1 ⟨ht', ht₁⟩ hBsI
    (hBs.2.symm ▸ hAplus)
  obtain ⟨⟨_, hFlow, B, hB, _, hBRep⟩, hF, hDF⟩ := hInit
  have hUnique {u : TestDual V} {P Q : ℝ → Torus2 → V}
      (hP : IsCovHeatPropagation (higgsAct S) κ t d.Bplus u P)
      (hQ : IsCovHeatPropagation (higgsAct S) κ t d.Bplus u Q) : EqOn P Q (Ioc 0 (t : ℝ)) :=
    (existsUnique_isCovHeatPropagation S hκ.1 hκ.2 ht' hFlow ⟨B, hB, hBRep⟩ hF hDF
      (stepEnergy_propagationTrace_internal ht'.le
        (L := fun s => covLap (higgsAct S) (d.Bplus s)) hP)).2 P Q hP hQ
  have htI : (t : ℝ) ∈ Ioc 0 (t : ℝ) := ⟨ht', le_rfl⟩
  have hP := hRows.2.2.1.2.1
  have hQ := hRows.2.2.1.2.2
  have hQ' := hRows.2.2.2.2.2
  have hRegEq := hUnique hP hRows.2.2.2.2.1 htI
  have hSub := Proofs.IsCovHeatPropagation.sub hκ.1
    (fun _ hs => contDiff_torusLift_slice hBsI.1 (Ioc_subset_Icc_self hs)) hQ hQ'
  have hNorm := (stepEnergy_scalarNormOn_internal S hBs (α := 0) (κ := κ) htH
    (z.Hminus - Z)).trans (show _ ≤ ENNReal.ofReal (R * (τ : ℝ) ^ e) by
      simpa only [RemainderAtSplit, sub_self] using hRem.2)
  have hNormOf : covHolderNormOf (fun s i => covD (higgsAct S) (d.Bplus s) i) 0 t
      (v.hminus - vlin.hminus) ≤ ENNReal.ofReal (R * (τ : ℝ) ^ e) := by
    refine le_trans ?_ hNorm
    unfold covHolderNorm
    exact le_iInf fun f => le_iInf fun hf => (covHolderNormOf_congr_Ioc _ _ _
      (hUnique hSub hf)).le
  have hDifference (x : Torus2) : ‖v.hminus t x - vlin.hminus t x‖ ≤ R * (τ : ℝ) ^ e := by
    have hFin : covHolderNormOf (fun s i => covD (higgsAct S) (d.Bplus s) i) (-(0 : ℝ)) t
        (v.hminus - vlin.hminus) ≠ ⊤ := by
      rw [neg_zero]
      exact (hNormOf.trans_lt ENNReal.ofReal_lt_top).ne
    have hm := weighted_norm_le_toReal_covHolderNormOf (κ := 0)
      (D := fun s i => covD (higgsAct S) (d.Bplus s) i)
      (v := v.hminus - vlin.hminus) le_rfl htI ht₁ hFin x
    simp only [zero_div, Real.rpow_zero, one_mul, neg_zero, Pi.sub_apply] at hm
    exact hm.trans (ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg hR (Real.rpow_nonneg hτ'.le _)) hNormOf)
  have hPc :=
    continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hP.1.1 htI).continuous
  have hQc :=
    continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hQ.1.1 htI).continuous
  have hQc' :=
    continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hQ'.1.1 htI).continuous
  have hXc := continuous_of_continuous_comp_torusProj hAdm.2.2.1.continuous
  let X := lpNorm z.Hplus 4 volume
  have hX₀ : 0 ≤ X := lpNorm_nonneg
  have hXMem : MemLp z.Hplus 4 volume := hXc.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hPX : lpNorm (v.hplus t) 4 volume ≤ X :=
    ENNReal.toReal_mono hXMem.eLpNorm_ne_top hFour
  have hQnorm : lpNorm (v.hminus t - vlin.hminus t) 4 volume ≤ M * (R * (τ : ℝ) ^ e) :=
    stepEnergy_lpFour_internal (hQc.sub hQc')
      (mul_nonneg hR (Real.rpow_nonneg hτ'.le _)) hDifference
  let N := ⨆ x, ‖z.Hplus x‖ₑ
  let Fc : C(Torus2, V) := ⟨z.Hplus, hXc⟩
  have hNF : N ≠ ⊤ := (iSup_le (fun x => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (ContinuousMap.norm_coe_le_norm Fc x))).trans_lt
      ENNReal.ofReal_lt_top |>.ne
  have hXN : X ≤ M * N.toReal :=
    stepEnergy_lpFour_internal hXc ENNReal.toReal_nonneg fun x => by
      rw [← toReal_enorm]
      exact ENNReal.toReal_mono hNF (le_iSup (fun x => ‖z.Hplus x‖ₑ) x)
  have hτbound := hBasic.2.2.2.1
  have hτC : (τ : ℝ) ≤ Cbasic := by
    apply (ENNReal.ofReal_le_ofReal_iff hCb.le).mp
    refine hτbound.trans ?_
    have hmin : ENNReal.ofReal (min δ ε) ≤ 1 := ENNReal.ofReal_le_one.2
      ((min_le_right _ _).trans hε.2)
    simpa only [mul_one] using mul_le_mul'
      (le_refl (ENNReal.ofReal Cbasic)) ((min_le_left _ _).trans hmin)
  have hτJ : (τ : ℝ) ≤ J := hτC.trans
    (le_mul_of_one_le_right hCb.le (le_max_left _ _))
  have hτX (hX₁ : 1 ≤ X) : (τ : ℝ) ≤ J * X ^ (-p) := by
    have hNpos : 0 < N.toReal := by
      by_contra! h
      have hh : M * N.toReal ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM.le h
      linarith only [hXN, hX₁, hh]
    have hNpos' : 0 < N := ENNReal.toReal_pos_iff.1 hNpos |>.1
    have hτN := hτbound.trans (mul_le_mul_right
      ((min_le_right _ _).trans (min_le_right _ _)) (ENNReal.ofReal Cbasic))
    have hτN' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg' hNpos' hNF)) hτN
    rw [ENNReal.toReal_ofReal hτ'.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCb.le,
      ← ENNReal.toReal_rpow] at hτN'
    have hNorm : X / M ≤ N.toReal := (div_le_iff₀ hM).2 (by simpa [mul_comm] using hXN)
    have hXp : 0 < X := zero_lt_one.trans_le hX₁
    calc
      (τ : ℝ) ≤ Cbasic * (X / M) ^ (-p) :=
        hτN'.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (div_pos hXp hM) hNorm (neg_nonpos.mpr hp.le)) hCb.le)
      _ = Cbasic * M ^ p * X ^ (-p) := by
        rw [Real.div_rpow hX₀ hM.le, Real.rpow_neg hM.le, div_inv_eq_mul]
        ring
      _ ≤ J * X ^ (-p) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hCb.le) (Real.rpow_nonneg hX₀ _)
  have hRaw : |row v - row vlin| ≤ Kmid * (M * R) * X ^ (γ₁ - 1) * (τ : ℝ) ^ e := by
    have hpair := stepEnergy_fourPairing_internal hγ hK hX₀ hPc hQc hQc' hPX hQnorm
    simpa only [row, ordinaryStep_higgsTerm_internal, ← hRegEq] using hpair.trans_eq (by ring)
  have hD : (if 1 ≤ X then c₄ / 4 * X ^ (γ₁ + 2) * (t : ℝ) else 0) ≤ D / 4 := by
    let left := 2 * (∫ s in Ioc (0 : ℝ) (t : ℝ),
        ∫ x, ‖covDivCurvature S (d.Bplus s) x‖ ^ 2) +
        (if 1 ≤ (eLpNorm z.Hplus (ENNReal.ofReal r) volume).toReal then
          cᵣ * ((eLpNorm z.Hplus (ENNReal.ofReal r) volume).toReal) ^ (3 + 2 : ℝ) * t
        else 0)
    have hLeft : 0 ≤ left := by
      dsimp only [left]
      apply add_nonneg (mul_nonneg zero_le_two (integral_nonneg fun _ =>
        integral_nonneg fun _ => sq_nonneg _))
      split <;> positivity
    let y := c₄ * X ^ (γ₁ + 2) * (t : ℝ)
    have hDrop : (if 1 ≤ X then y else 0) ≤ D := by
      change (if 1 ≤ X then y else 0) ≤ left +
        (if 1 ≤ X then max (γ₁ * (eLpNorm (h t) 4 volume).toReal ^ (γ₁ - 4) *
          higgsFourDissipation S t (d.B + d.C) h) y else 0)
      split_ifs
      · exact (le_max_right _ _).trans (le_add_of_nonneg_left hLeft)
      · simpa only [add_zero] using hLeft
    have heq : (if 1 ≤ X then c₄ / 4 * X ^ (γ₁ + 2) * (t : ℝ) else 0) =
        (if 1 ≤ X then y else 0) / 4 := by
      by_cases hx : 1 ≤ X
      · simp only [ite_eq_left hx, y]
        ring
      · simp only [ite_eq_right hx, zero_div]
    rw [heq]
    exact div_le_div_of_nonneg_right hDrop (by norm_num)
  exact hRaw.trans ((hAbs hX₀ ⟨ht', ht₁⟩ hτ' hτJ hτX).trans (add_le_add_left hD _))

/-- Internal (#100; C6). Combine the connection replacement with the proved Higgs replacement. -/
private theorem ordinaryStep_replacement_of_curvature_internal (S : YMHSetting n 𝔤 V)
    (hCurv : ordinaryStep_curvatureReplacement_internal S) :
    ordinaryStep_replacement_internal S := by
  unfold ordinaryStep_curvatureReplacement_internal at hCurv
  unfold ordinaryStep_replacement_internal
  filter_upwards [hCurv] with C₀ hCurv
  filter_upwards [hCurv, stepEnergy_higgsParameters_internal,
    Proofs.eventually_iterationParameterBounds_internal] with γ₀ hCurv hs hp
  filter_upwards [hCurv, hs, hp] with γ₁ hCurv hs hp
  filter_upwards [hCurv, hp] with a hCurv hp
  filter_upwards [hCurv, hs, hp] with ϰ hCurv hs hp
  obtain ⟨hP, hE, hB, hRatio, hRoom⟩ := hs
  intro ε c₄ cᵣ Kmid Cbasic δ₀ Krem hε hc₄ hcᵣ hKmid hCbasic hδ₀ hKrem
  let β := 2 * deltaLossOf ϰ
  obtain ⟨CF, hCF, hCurv⟩ := hCurv ε Cbasic δ₀ Krem hε hCbasic hδ₀ hKrem
  obtain ⟨CH, hCH, hHiggs⟩ :=
    ordinaryStep_higgsReplacement_internal S (a := a) hp.gammaOne_gt
      ⟨hp.kappa_pos, hp.kappa_lt_half⟩ hε hc₄ hcᵣ hKmid.le hCbasic (hKrem β).le hP hE
      ⟨hB, hRatio⟩
  refine ⟨CF + CH, add_pos hCF hCH, ?_⟩
  intro δ hδ z L d τ t U Z T hAdm hτ ht htT hPrep hSlab hBasic hRem h Hplus v vlin hRows hFour
  have hF := hCurv δ hδ hAdm hτ ht htT hPrep hSlab hBasic hRem h Hplus v vlin hRows
  have hH := hHiggs hAdm hτ ht htT hPrep hBasic (hRem β le_rfl hRoom) h Hplus v vlin hRows hFour
  let D := deterministicDecrease S (rOf ϰ) γ₁ c₄ cᵣ t d.Bplus (d.B + d.C) z.Hplus h
  let powT := (t : ℝ) ^ (-1 + kappaOf ϰ)
  let F := iterationTerms S γ₁ 0 t d.Bplus z.Hplus
  let H : TransferRows 𝔤 V → ℝ := ordinaryStep_higgsTerm_internal γ₁ Kmid t z.Hplus
  let obj := iterationTerms S γ₁ Kmid t d.Bplus z.Hplus
  have hSum (v : TransferRows 𝔤 V) : obj v = F v + H v := by
    simp only [obj, F, H, ordinaryStep_higgsTerm_internal, lpNorm, iterationTerms,
      zero_mul, add_zero]
  change |F v - F vlin| ≤ CF * powT at hF
  change |H v - H vlin| ≤ D / 4 + CH * powT at hH
  change |obj v - obj vlin| ≤ D / 4 + (CF + CH) * powT
  rw [hSum, hSum, add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hF hH).trans_eq (by ring))

/-- Internal (#98). Assemble mollifier-uniform energy and absolute replacement bounds from the
connection replacement bound. -/
theorem restartEnergyAndReplacement_of_curvatureReplacement_uniform_internal
    (S : YMHSetting n 𝔤 V)
    (hCurvature : ordinaryStep_curvatureReplacement_internal S) :
    restartEnergyAndReplacement_uniform_internal S := by
  intro χ _hχ
  have hReplacement := ordinaryStep_replacement_of_curvature_internal S hCurvature
  unfold ordinaryStep_replacement_internal at hReplacement
  have hMid := ordinaryStep_midEnergy_internal S
  filter_upwards [hMid, hReplacement] with C₀ hMid hReplace
  filter_upwards [hMid, hReplace, Proofs.eventually_iterationParameterBounds_internal]
    with γ₀ hMid hReplace hp
  filter_upwards [hMid, hReplace, hp] with γ₁ hMid hReplace hp
  filter_upwards [hMid, hReplace, hp] with a hMid hReplace hp
  filter_upwards [hMid, hReplace, hp, largeHiggs_eqOn S] with ϰ hMid hReplace hp hLarge
  obtain ⟨c₄, hc₄, cᵣ, hcᵣ, hMid⟩ := hMid
  refine ⟨c₄, hc₄, cᵣ, hcᵣ, fun Krough hKrough => ?_⟩
  obtain ⟨Kmid, hKmid, ε₀, hε₀, hMid⟩ := hMid Krough hKrough
  refine ⟨Kmid, hKmid, ε₀, hε₀.1, ?_⟩
  intro ε hε Cbasic δ₀ Krem hCbasic hδ₀ hKrem _hγ₁
  obtain ⟨C', hC', hReplace⟩ :=
    hReplace ε c₄ cᵣ Kmid Cbasic δ₀ Krem
      ⟨hε.1, hε.2.trans hε₀.2⟩ hc₄ hcᵣ hKmid hCbasic hδ₀ hKrem
  let C := max C' Kmid
  refine ⟨C, hC'.trans_le (le_max_left _ _), ?_⟩
  intro ρ _hρ δ hδ z L d Bext w u τ t U Z T hAdm hτ ht htT hCap hSlab hWitness hClosed hBasic hRem
  let κ := kappaOf ϰ
  let r := rOf ϰ
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have htT' : (t : ℝ) ≤ T := NNReal.coe_le_coe.mpr htT
  have hT : 0 < (T : ℝ) := ht'.trans_le htT'
  have hTε : (T : ℝ) ≤ ε := by
    dsimp only [T, capOf]
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    exact AdmissibleRestart.restartHorizon_le_eps S δ r γ₀ L hε.1.le z.Aplus z.Hplus
  have hT₁ := hTε.trans (hε.2.trans hε₀.2)
  have ht₁ := htT'.trans hT₁
  have hMidData := hMid ⟨hT, hTε.trans hε.2⟩ hAdm.2.2.1 hCap.1 hSlab hWitness
  obtain ⟨h, Hplus, v, hh, hHplus, hv, ⟨B₀, hB₀⟩, hE⟩ := hMidData
  obtain ⟨Aplus, _, hAplus, _, hBs, _, _, _, _, _, _, _, hSol, _⟩ := hCap.1
  have hBsI : IsYMFlowOn S (Icc 0 (t : ℝ)) d.Bplus := hBs.1.mono Icc_subset_Ici_self
  have hAplus' : IsRepresentedBy Aplus (d.Bplus 0) := hBs.2.symm ▸ hAplus
  have hInit :=
    Proofs.restart_isInitialClassFlow_of_smooth_slab S hp.kappa_pos ⟨ht', ht₁⟩ hBsI hAplus'
  obtain ⟨⟨_, hFlow, A, hA, _, hRep⟩, hF, hDF⟩ := hInit
  have huv := stepEnergy_linearTrace_internal S hBasic
  have hUniA {U₀ : TestDual Conn} (hu : U₀ ∈ negHolderSpace (-κ)) :=
    existsUnique_isCovHeatPropagationCurv S hp.kappa_pos hp.kappa_lt_half ht' hFlow
      ⟨A, hA, hRep⟩ hF hDF hu
  have hUniH {Z₀ : TestDual V} (hz : Z₀ ∈ negHolderSpace (-κ)) :=
    existsUnique_isCovHeatPropagation S hp.kappa_pos hp.kappa_lt_half ht' hFlow
      ⟨A, hA, hRep⟩ hF hDF hz
  have hva := isPropagationFrom_of_horizon_le htT' hv.1
  have hvp := isPropagationFrom_of_horizon_le htT' hv.2.1
  have hvm := isPropagationFrom_of_horizon_le htT' hv.2.2
  have hU := hUniA huv.1
  have hZ := hUniH huv.2
  obtain ⟨Alin, hAlin⟩ := hU.1
  obtain ⟨Hlin, hHlin⟩ := hZ.1
  let vlin : TransferRows 𝔤 V := ⟨Alin, v.hplus, Hlin⟩
  have hh' := stepEnergy_largeHiggs_restrict_internal S htT' hh
  have hTransfer : IsStepEnergyTransfer S ϰ t d z U Z h Hplus v vlin :=
    ⟨hh', hHplus, ⟨hva, hvp, hvm⟩, hAlin, hvp, hHlin⟩
  have htI : (t : ℝ) ∈ Ioc (0 : ℝ) (t : ℝ) := ⟨ht', le_rfl⟩
  have hs := hClosed.2.2.2.2.2.2.2 t htI
  obtain ⟨he, hFour⟩ := hE t ⟨ht', htT'⟩
  have hFin₀ : covEnergy S r γ₁ 3 z.Aplus z.Hplus < ⊤ := by simpa only [hBs.2] using he.1
  have hFin₁ : covEnergy S r γ₁ 3 (u.state t).Aplus (u.state t).Hplus < ⊤ := by
    simpa only [hs.1, hs.2.1, Pi.add_apply] using he.2.1
  intro _hγ
  refine ⟨hFin₀, hFin₁, ⟨h, Hplus, v, vlin, hTransfer⟩, ?_⟩
  intro h' Hplus' v' vlin' hRows
  have heq := hHplus.testDual_eq hRows.2.1
  subst Hplus'
  have hHiggsEq : EqOn h h' (Ioc 0 (t : ℝ)) :=
    hLarge ht' ht₁ (Proofs.isDeterministicBackground_mono_horizon hB₀ ht' htT')
      (Proofs.isDeterministicSystemSol_mono_horizon hSol ht' htT') hh' hRows.1
  have hD := stepEnergy_decrease_congr_internal S (r := r) (γ₁ := γ₁) (c₄ := c₄) (cᵣ := cᵣ)
    (Bs := d.Bplus) (A := d.B + d.C) (h₀ := z.Hplus) ht' hHiggsEq
  have hVa := stepEnergy_propagationTrace_internal hT.le
    (L := fun s => covLapCurv S S.bracket (d.Bplus s)) hv.1
  have hVp := stepEnergy_propagationTrace_internal hT.le
    (L := fun s => covLap (higgsAct S) (d.Bplus s)) hv.2.1
  have hVm := stepEnergy_propagationTrace_internal hT.le
    (L := fun s => covLap (higgsAct S) (d.Bplus s)) hv.2.2
  have hV₁ := (hUniA hVa).2 _ _ hva hRows.2.2.1.1 t htI
  have hV₂ := (hUniH hVp).2 _ _ hvp hRows.2.2.1.2.1 t htI
  have hV₃ := (hUniH hVm).2 _ _ hvm hRows.2.2.1.2.2 t htI
  have hObj : iterationTerms S γ₁ Kmid t d.Bplus z.Hplus v =
      iterationTerms S γ₁ Kmid t d.Bplus z.Hplus v' := by
    simp only [iterationTerms, hV₁, hV₂, hV₃]
  have hMono₁ : Kmid * (t : ℝ) ^ (-1 + κ) ≤ C * (t : ℝ) ^ (-1 + κ) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht'.le _)
  have hMono₂ : C' * (t : ℝ) ^ (-1 + κ) ≤ C * (t : ℝ) ^ (-1 + κ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht'.le _)
  have hR := hReplace δ hδ (U := U) (Z := Z) hAdm hτ ht htT hCap.1 hSlab hBasic hRem
    h' Hplus v' vlin' hRows (hV₂ ▸ hFour)
  let D := deterministicDecrease S r γ₁ c₄ cᵣ t d.Bplus (d.B + d.C) z.Hplus h'
  let E₀ := (covEnergy S r γ₁ 3 z.Aplus z.Hplus).toReal
  let E₁ := (covEnergy S r γ₁ 3 (u.state t).Aplus (u.state t).Hplus).toReal
  let obj := iterationTerms S γ₁ Kmid t d.Bplus z.Hplus
  let b := C * (t : ℝ) ^ (-1 + κ)
  change E₁ ≤ E₀ - D / 2 + b + obj v' ∧
    |obj v' - obj vlin'| ≤ D / 4 + b ∧ E₁ ≤ E₀ - D / 4 + 2 * b + obj vlin'
  have hMidI : E₁ ≤ E₀ - D / 2 + Kmid * (t : ℝ) ^ (-1 + κ) + obj v' := by
    have hi := he.2.2.1
    dsimp only [E₀, E₁, D, obj]
    rw [hs.1, hs.2.1, ← hD, ← hObj]
    simp only [hBs.2, Pi.add_apply] at hi
    dsimp only [iterationTerms]
    linarith only [hi]
  have hMidI' : E₁ ≤ E₀ - D / 2 + b + obj v' := by linarith only [hMidI, hMono₁]
  have hR' : |obj v' - obj vlin'| ≤ D / 4 + b :=
    hR.trans (add_le_add_right hMono₂ _)
  have hSigned := (le_abs_self (obj v' - obj vlin')).trans hR'
  exact ⟨hMidI', hR', by linarith only [hMidI', hSigned]⟩

/-- Internal (#98). Mollifier-uniform energy and absolute replacement bounds on the ordinary
restart cap. -/
theorem restartEnergyAndReplacement_uniform_internal_thm (S : YMHSetting n 𝔤 V) :
    restartEnergyAndReplacement_uniform_internal S :=
  restartEnergyAndReplacement_of_curvatureReplacement_uniform_internal S
    (ordinaryStep_curvatureReplacement_internal_thm S)

/-- Internal (#100; C6). Assemble the mid-step inequality and the absolute replacement estimate
once the connection replacement bound is available. -/
theorem restartEnergyAndReplacement_of_curvatureReplacement_internal (S : YMHSetting n 𝔤 V)
    (hCurvature : ordinaryStep_curvatureReplacement_internal S) :
    restartEnergyAndReplacement_internal S := by
  intro χ hχ
  have hUniform := restartEnergyAndReplacement_of_curvatureReplacement_uniform_internal
    S hCurvature χ hχ
  filter_upwards [hUniform] with C₀ hUniform
  filter_upwards [hUniform] with γ₀ hUniform
  filter_upwards [hUniform] with γ₁ hUniform
  filter_upwards [hUniform] with a hUniform
  filter_upwards [hUniform] with ϰ hUniform
  obtain ⟨c₄, hc₄, cᵣ, hcᵣ, hUniform⟩ := hUniform
  refine ⟨c₄, hc₄, cᵣ, hcᵣ, fun Krough hKrough => ?_⟩
  obtain ⟨Kmid, hKmid, ε₀, hε₀, hUniform⟩ := hUniform Krough hKrough
  refine ⟨Kmid, hKmid, ε₀, hε₀, ?_⟩
  intro ε hε ρ hρ Cbasic δ₀ Krem hCbasic hδ₀ hKrem hγ₁
  obtain ⟨C, hC, hRows⟩ := hUniform ε hε Cbasic δ₀ Krem hCbasic hδ₀ hKrem hγ₁
  exact ⟨C, hC, hRows ρ hρ⟩

/-- Internal (#100; C6). The mid-step energy inequality and absolute replacement on the
ordinary restart cap. -/
theorem restartEnergyAndReplacement_internal_thm (S : YMHSetting n 𝔤 V) :
    restartEnergyAndReplacement_internal S :=
  restartEnergyAndReplacement_of_curvatureReplacement_internal S
    (ordinaryStep_curvatureReplacement_internal_thm S)

end YangMillsGlobal

end
