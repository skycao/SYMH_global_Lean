/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.LocalTheory.LocalMap
public import YangMillsGlobal.Frozen.Section8.EnhancedDataSize
public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.LocalMapRows
import YangMillsGlobal.LocalTheory.NonlinearDataRows
import YangMillsGlobal.LocalTheory.NonlinearYHighHigh
import YangMillsGlobal.LocalTheory.ParacontrolledTensors
import YangMillsGlobal.LocalTheory.ParacontrolledSpecific
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# Data, paracontrolled and resonant rows of the local self-map

The joint `Y`-valued solution norm bounds for groups G1–G3 of the local fixed-point map.
Source `Yang-Mills_Global.tex`, L8136–8189 and L10611–10625.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

private theorem solNorm_blockDuhamel_le_nlNorm (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ) (f : ℝ → Torus2 → Y) :
    solNorm (yAct S) B T (α + 2) η (blockDuhamel K χ f) ≤ nlNorm (yAct S) B K χ T α η f := by
  refine (solNorm_le_iff _ _ _).2 fun j hj => ?_
  refine le_trans ?_ ((nlNorm_le_iff K χ α η f).1 le_rfl j hj)
  by_cases h : nlBlockNorm (yAct S) B K χ T α η ((2 : ℝ) ^ j) f = ⊤
  · rw [h]
    exact le_top
  · rw [nlBlockNorm_eq_of_integrableOn K χ α η _ (integrableOn_of_nlBlockNorm_ne_top h)]
    rfl

private theorem solNorm_yPair_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ)
    (f : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (g : ℕ → ℝ → Torus2 → V) :
    solNorm (yAct S) B T α η (fun j t x => yInl (f j t x) + yInr (g j t x)) ≤
      solNorm (oneFormAct S.bracket) B T α η f + solNorm (higgsAct S) B T α η g := by
  refine (solNorm_le_iff _ _ _).2 fun j hj => ?_
  refine (solBlockNorm_add_le α η _ _ _).trans ?_
  rw [solBlockNorm_yInl, solBlockNorm_yInr]
  exact add_le_add ((solNorm_le_iff α η f).1 le_rfl j hj)
    ((solNorm_le_iff α η g).1 le_rfl j hj)

private theorem solNorm_det_le_of_mem (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ α η : ℝ)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (hm : (α, η) ∈
      let κ := kappaOf ϰ
      [(2 * κ, -3 * κ), (1 - 3 * κ, -1 + 2 * κ), (1 + 2 * κ, -1 - 3 * κ),
        (lambdaOf ϰ - κ, -lambdaOf ϰ), (1 - reg1Of ϰ, -1 + reg1Of ϰ - κ),
        (reg1Of ϰ + κ, -reg1Of ϰ - 2 * κ), (5 * κ, -lambdaOf ϰ)]) :
    solNorm (yAct S) B T α η (localDetY Sd hd) ≤ detBlockSize S B T ϰ Sd hd := by
  refine (solNorm_yPair_le S B T α η Sd hd).trans ?_
  let f (p : ℝ × ℝ) :=
    solNorm (oneFormAct S.bracket) B T p.1 p.2 Sd + solNorm (higgsAct S) B T p.1 p.2 hd
  change f (α, η) ≤ _
  exact List.le_sum_of_mem (List.mem_map_of_mem (f := f) hm)

private theorem yRpow_mul {T : ℝ} (hT : 0 < T) (s z : ℝ) :
    ENNReal.ofReal (T ^ s) * ENNReal.ofReal (T ^ z) = ENNReal.ofReal (T ^ (s + z)) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT]

private theorem yRpow_le {T s z : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1) (hs : s ≤ z) :
    ENNReal.ofReal (T ^ z) ≤ ENNReal.ofReal (T ^ s) :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hT₁ hs)

private theorem yParams_of_small {ϰ : ℝ} (hϰ : ϰ ∈ Ioo (0 : ℝ) (1 / 2)) :
    reg1Of ϰ + lambdaOf ϰ ≤ lambda1Of ϰ ∧ lambda1Of ϰ ≤ 1 ∧ 0 ≤ kappaOf ϰ := by
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  have hp : ϰ ^ (32 : ℕ) ≤ ϰ ^ (4 : ℕ) :=
    pow_le_pow_of_le_one hϰ.1.le hϰ₁ (by decide)
  have hsq : ϰ ^ (2 : ℕ) ≤ (1 / 2 : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ hϰ.1.le hϰ.2.le _
  have h4 : 2 * ϰ ^ (4 : ℕ) ≤ ϰ ^ (2 : ℕ) := by
    calc
      2 * ϰ ^ (4 : ℕ) = (2 * ϰ ^ (2 : ℕ)) * ϰ ^ (2 : ℕ) := by ring
      _ ≤ 1 * ϰ ^ (2 : ℕ) := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = _ := one_mul _
  exact ⟨by unfold reg1Of lambdaOf lambda1Of; linarith,
    pow_le_one₀ hϰ.1.le hϰ₁, pow_nonneg hϰ.1.le _⟩

/-- Internal (G2, L8139–8140 and L8174–8175). The paracontrolled rows contribute term six
of the local self-map estimate. -/
theorem localMap_selfMapY_paracontrolled_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧ ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {ρ : ℝ → ℝ} (m : ℕ)
          (input : EnhancedAnsatz 𝔤 V)
          (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
          (u : LocalUnknowns 𝔤 V),
          ρ ∈ mollifierClass →
          0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (oneFormAct S.bracket) T B p' →
          IsCovHeatKernel (higgsAct S) T B p →
          VanishesEarly T (1 / 16) input.linearConn →
          VanishesEarly T (1 / 16) input.linearHiggs →
          VanishesEarly T (1 / 16) input.quadraticConn →
          VanishesEarly T (1 / 16) input.quadraticHiggsCurrent →
          VanishesEarly T (1 / 16) input.quadraticMixed →
          VanishesEarly T (1 / 16) Sd → VanishesEarly T (1 / 16) hd →
          IsLocalBlockSupported T (1 / 16) u.xWhite →
          IsLocalBlockSupported T (1 / 16) u.xBlack →
          IsLocalBlockSupported T (1 / 16) u.xHiggs →
          IsLocalBlockSupported T (1 / 16) u.yConn →
          IsLocalBlockSupported T (1 / 16) u.yHiggs →
          let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
          let θ := thetaOf ϰ
          let ε : ℝ := ((2 : ℝ) ^ m)⁻¹
          let cst := sigmaSq ρ ε + cRho ρ ε
          let K := yKernel q p
          let J := m + 1
          let g := D.ansatz.linear
          let W := localW Sd hd D u
          let a := ENNReal.ofReal (T ^ ((1 / 2 : ℝ) - lambda1Of ϰ))
          let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
          let ξ := enhancedDataSize S B ϰ T D
          let h := detBlockSize S B T ϰ Sd hd
          let R := remainderNorm S B T ϰ D u
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
              (blockDuhamel K χ (paraRowOne S B T θ J g W K χ cst) +
                blockDuhamel K χ (paraRowTwo S B T θ J g W K χ cst) +
                blockDuhamel K χ (paraRowThree S B T θ J g W K χ cst) +
                blockDuhamel K χ (paraRowFour S B T θ J g W K χ)) ≤
            ENNReal.ofReal C * (a * ξ ^ 2 * (h + r * R)) := by
  filter_upwards [paracontrolled_specific_one S, paracontrolled_specific_two S,
    paracontrolled_specific_three S, paracontrolled_specific_four S] with C₀ hOne hTwo hThree hFour
  filter_upwards [hOne, hTwo, hThree, hFour,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hOne hTwo hThree hFour hϰ
  obtain ⟨hGap, hLambda, hKappa⟩ := yParams_of_small hϰ
  intro χ hχ
  obtain ⟨T₁, hT₁, hT₁max, e₁⟩ := hOne χ hχ
  obtain ⟨T₂, hT₂, _, e₂⟩ := hTwo χ hχ
  obtain ⟨T₃, hT₃, _, e₃⟩ := hThree χ hχ
  obtain ⟨T₄, hT₄, _, e₄⟩ := hFour χ hχ
  obtain ⟨C₁, hC₁, e₁⟩ := e₁ (1 / 16) (by norm_num)
  obtain ⟨C₂, hC₂, e₂⟩ := e₂ (1 / 16) (by norm_num)
  obtain ⟨C₃, hC₃, e₃⟩ := e₃ (1 / 16) (by norm_num)
  obtain ⟨C₄, hC₄, e₄⟩ := e₄ (1 / 16) (by norm_num)
  refine ⟨min (min T₁ T₂) (min T₃ T₄), by positivity,
    (min_le_left _ _).trans ((min_le_left _ _).trans hT₁max), C₁ + C₂ + C₃ + C₄,
    by positivity, ?_⟩
  intro T A₀ B q p' p ρ m input Sd hd u hρ hT hT₀ hFlow hLoss hq hp' hp _ _ hqc hqh hqm
    hSd hhd hxw hxb hxh hyc hyh D θ ε cst K J g W a r ξ h R
  obtain ⟨⟨hTT₁, hTT₂⟩, hTT₃, hTT₄⟩ := le_min_iff.mp hT₀ |>.imp le_min_iff.mp le_min_iff.mp
  have hTle : T ≤ 1 := hTT₁.trans (hT₁max.trans (by norm_num))
  have hWearly : ∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      ∀ t ∈ Ioc (0 : ℝ) T, t < (1 / 16) / ((2 : ℝ) ^ j) ^ 2 → W j t = 0 := by
    intro j hj t ht he
    have ht' : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
    have hu : ¬ lowDyadicScale T ≤ (2 : ℝ) ^ j ∨
        t ≤ (1 / 16) / ((2 : ℝ) ^ j) ^ 2 ∨ T < t := Or.inr (Or.inl he.le)
    funext x
    simp [W, localW, localDetY, localRemY, D, makeEnhancedData, hSd j hj t ht' he,
      hhd j hj t ht' he, hqc j hj t ht' he, hqh j hj t ht' he, hqm j hj t ht' he,
      hxw j t hu, hxb j t hu, hxh j t hu, hyc j t hu, hyh j t hu]
  let α := 1 - reg1Of ϰ
  let η := -1 + reg1Of ϰ - kappaOf ϰ
  let gain := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  let shift := ENNReal.ofReal (T ^ ((-lambdaOf ϰ - η) / 2))
  have hη : η ≤ -lambdaOf ϰ := by dsimp [η]; linarith
  have hDet : solNorm (yAct S) B T α η (localDetY Sd hd) ≤ h :=
    solNorm_det_le_of_mem S B T ϰ α η Sd hd (by simp [α, η])
  have hRem : solNorm (yAct S) B T α (-lambdaOf ϰ) (localRemY D u) ≤ R :=
    solNorm_yPair_le S B T α (-lambdaOf ϰ) _ _
  have hW : solNorm (yAct S) B T α η W ≤ h + shift * R :=
    (solNorm_add_le α η (localDetY Sd hd) (localRemY D u)).trans
      (add_le_add hDet ((solNorm_le_rpow_mul_of_eta_le hT hη α _).trans
        (mul_le_mul' le_rfl hRem)))
  have hGain : gain ≤ a := by
    apply yRpow_le hT hTle
    have : 0 ≤ lambda1Of ϰ := sq_nonneg _
    linarith
  have hGainShift : gain * shift ≤ a * r := by
    dsimp [gain, shift, a, r, η]
    rw [yRpow_mul hT, yRpow_mul hT]
    exact yRpow_le hT hTle (by linarith)
  have hFactor : gain * solNorm (yAct S) B T α η W * ξ ^ 2 ≤ a * ξ ^ 2 * (h + r * R) := by
    have hWeighted : gain * solNorm (yAct S) B T α η W ≤ a * (h + r * R) := by
      refine (mul_le_mul' (le_refl gain) hW).trans ?_
      rw [mul_add, mul_add, ← mul_assoc gain, ← mul_assoc a]
      exact add_le_add (mul_le_mul' hGain le_rfl) (mul_le_mul' hGainShift le_rfl)
    simpa only [mul_right_comm a] using mul_le_mul' hWeighted (le_refl (ξ ^ 2))
  let F₁ := paraRowOne S B T θ J g W K χ cst
  let F₂ := paraRowTwo S B T θ J g W K χ cst
  let F₃ := paraRowThree S B T θ J g W K χ cst
  let F₄ := paraRowFour S B T θ J g W K χ
  let γ := -1 + reg2Of ϰ
  let ν := -lambdaOf ϰ
  have hγ : γ + 2 = 1 + reg2Of ϰ := by dsimp [γ]; ring
  have row_le (F : ℝ → Torus2 → Y) (C : ℝ)
      (hF : nlNorm (yAct S) B K χ T γ ν F ≤
        ENNReal.ofReal C * gain * solNorm (yAct S) B T α η W * ξ ^ 2) :
      solNorm (yAct S) B T (1 + reg2Of ϰ) ν (blockDuhamel K χ F) ≤
        ENNReal.ofReal C * (a * ξ ^ 2 * (h + r * R)) := by
    rw [← hγ]
    exact (solNorm_blockDuhamel_le_nlNorm S B T γ ν K χ F).trans
      (hF.trans (by simpa only [mul_assoc] using mul_le_mul' (le_refl (ENNReal.ofReal C)) hFactor))
  have h₁ := row_le F₁ C₁ (e₁ m input hρ hT hTT₁ hFlow hLoss hq hp' hp hWearly)
  have h₂ := row_le F₂ C₂ (e₂ m input hρ hT hTT₂ hFlow hLoss hq hp' hp hWearly)
  have h₃ := row_le F₃ C₃ (e₃ m input hρ hT hTT₃ hFlow hLoss hq hp' hp hWearly)
  have h₄ := row_le F₄ C₄ (e₄ m input hρ hT hTT₄ hFlow hLoss hq hp' hp hWearly)
  rw [ENNReal.ofReal_add (by positivity) hC₄.le,
    ENNReal.ofReal_add (by positivity) hC₃.le, ENNReal.ofReal_add hC₁.le hC₂.le,
    add_mul, add_mul, add_mul]
  refine (solNorm_add_le _ _ _ _).trans (add_le_add ?_ h₄)
  refine (solNorm_add_le _ _ _ _).trans (add_le_add ?_ h₃)
  exact (solNorm_add_le _ _ _ _).trans (add_le_add h₁ h₂)

private theorem solNorm_le_modSolNorm_y (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T α : ℝ) (g : ℕ → ℝ → Torus2 → Y) :
    solNorm (yAct S) B T α 0 g ≤ modSolNorm (yAct S) B ϰ T α g := by
  refine (solNorm_le_iff α 0 g).2 fun j hj => ?_
  exact le_self_add.trans ((modSolNorm_le_iff ϰ α g).1 le_rfl j hj)

private theorem solNorm_highHighPairForcing_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T θ α γ ν : ℝ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ)
    (g W : ℕ → ℝ → Torus2 → Y) :
    let F := fun (i : Fin 2) (v : ResonantPairs T θ) t x =>
      (specificOutputOne S i + specificOutputTwo S i + specificOutputThree S i +
        specificOutputFour S i).flip (covD (yAct S) (B t) i (g v.1.1 t) x) (W v.1.2 t x)
    (∀ k : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ k → ∀ (i : Fin 2) v,
      nlBlockNorm (yAct S) B K χ T γ ν ((2 : ℝ) ^ k) (F i v) ≠ ⊤) →
    (∀ k : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ k → ∀ (i : Fin 2) t,
      t ∈ Ioc (0 : ℝ) T → ∀ x : Torus2,
        Summable fun v => ‖dyadicDuhamel K χ ((2 : ℝ) ^ k) (F i v) t x‖) →
    solNorm (yAct S) B T α ν (pairDuhamel K χ
        (fun v : ResonantPairs T θ => highHighPairForcing S B g W v.1.1 v.1.2)) ≤
      ∑ i : Fin 2, solNorm (yAct S) B T α ν (pairDuhamel K χ (F i)) := by
  intro F hfin hsums
  have hSplit := solNorm_pairDuhamel_finset_sum_le S B K χ Finset.univ F α γ ν ν
    (fun k hk i _ v => hfin k hk i v) (fun k hk i _ => hsums k hk i)
  refine (solNorm_le_iff α ν _).2 fun k hk => ?_
  have hEq : ∀ t ∈ Ioc (0 : ℝ) T,
      pairDuhamel K χ (fun v : ResonantPairs T θ => highHighPairForcing S B g W v.1.1 v.1.2)
        k t = pairDuhamel K χ (fun v => ∑ i : Fin 2, F i v) k t := by
    intro t ht
    funext x
    unfold pairDuhamel
    apply congrArg (fun f : ResonantPairs T θ → Y => ∑' v, f v)
    funext v
    apply dyadicDuhamel_congr_Ioo K χ _ ?_ x
    intro s hs
    funext y
    simpa only [Finset.sum_apply] using
      highHighPairForcing_eq_sum S B g W v.1.1 v.1.2 s ⟨hs.1, hs.2.le.trans ht.2⟩ y
  rw [solBlockNorm_congr_Ioc α ν ((2 : ℝ) ^ k) hEq]
  exact (solNorm_le_iff α ν _).1 hSplit k hk

/-- Internal (G3, L8141 and L8177–8178). The resonant linear–smooth interaction contributes
to term two of the local self-map estimate. -/
theorem localMap_selfMapY_resonant_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧ ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {ρ : ℝ → ℝ} (m : ℕ)
          (input : EnhancedAnsatz 𝔤 V)
          (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
          (u : LocalUnknowns 𝔤 V),
          ρ ∈ mollifierClass →
          0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (oneFormAct S.bracket) T B p' →
          IsCovHeatKernel (higgsAct S) T B p →
          VanishesEarly T (1 / 16) input.linearConn →
          VanishesEarly T (1 / 16) input.linearHiggs →
          VanishesEarly T (1 / 16) input.quadraticConn →
          VanishesEarly T (1 / 16) input.quadraticHiggsCurrent →
          VanishesEarly T (1 / 16) input.quadraticMixed →
          VanishesEarly T (1 / 16) Sd → VanishesEarly T (1 / 16) hd →
          IsLocalBlockSupported T (1 / 16) u.xWhite →
          IsLocalBlockSupported T (1 / 16) u.xBlack →
          IsLocalBlockSupported T (1 / 16) u.xHiggs →
          IsLocalBlockSupported T (1 / 16) u.yConn →
          IsLocalBlockSupported T (1 / 16) u.yHiggs →
          let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
          let θ := thetaOf ϰ
          let K := yKernel q p
          let g := D.ansatz.linear
          let Ws := localDetSmoothY Sd hd u
          let b := ENNReal.ofReal (T ^ (-lambda1Of ϰ))
          let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
          let ξ := enhancedDataSize S B ϰ T D
          let h := detBlockSize S B T ϰ Sd hd
          let R := remainderNorm S B T ϰ D u
          let Yn := smoothNorm S B T ϰ u
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
              (pairDuhamel K χ
                (fun v : ResonantPairs T θ => highHighPairForcing S B g Ws v.1.1 v.1.2)) ≤
            ENNReal.ofReal C * (b * ξ * (h + r * R + r * Yn)) := by
  filter_upwards [nlYHighHigh_bilinear_le S] with C₀ hP₂
  filter_upwards [hP₂] with ϰ hP₂
  let Q := fun i : Fin 2 => (specificOutputOne S i + specificOutputTwo S i +
    specificOutputThree S i + specificOutputFour S i).flip
  intro χ hχ
  have hP (i : Fin 2) := hP₂ (Q i) (highHighPairMap_equivariant S i) χ hχ (1 / 16) (by norm_num)
  obtain ⟨C₀', hC₀', e₀⟩ := hP 0
  obtain ⟨C₁, hC₁, e₁⟩ := hP 1
  refine ⟨1 / 128, by norm_num, le_rfl, C₀' + C₁, add_pos hC₀' hC₁, ?_⟩
  intro T A₀ B q p' p ρ m input Sd hd u _ hT hTmax hFlow hLoss hq _ hp hLc hLh _ _ _
    hSd hhd _ _ _ hyc hyh D θ K g Ws b r ξ h R Yn
  have hT₁ : T ≤ 1 := hTmax.trans (by norm_num)
  have hG : VanishesEarly T (1 / 16) g := by
    intro j hj t ht he
    funext x
    by_cases hjm : j ≤ m + 1 <;>
      simp [g, D, makeEnhancedData, EnhancedAnsatz.linear, hjm, hLc j hj t ht he,
        hLh j hj t ht he]
  have hWd : VanishesEarly T (1 / 16) (localDetY Sd hd) := by
    intro j hj t ht he
    funext x
    simp [localDetY, hSd j hj t ht he, hhd j hj t ht he]
  have hWr : VanishesEarly T (1 / 16) (localSmoothY u) := by
    intro j _ t _ he
    have hu : ¬ lowDyadicScale T ≤ (2 : ℝ) ^ j ∨
        t ≤ (1 / 16) / ((2 : ℝ) ^ j) ^ 2 ∨ T < t := Or.inr (Or.inl he.le)
    funext x
    simp [localSmoothY, hyc j t hu, hyh j t hu]
  let α := 1 + reg2Of ϰ
  let γ := -1 + reg2Of ϰ
  let ν := -lambdaOf ϰ
  let gain := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  let U := solNorm (yAct S) B T (-kappaOf ϰ) 0 g
  let A := solNorm (yAct S) B T (1 + 2 * kappaOf ϰ) (-1 - 3 * kappaOf ϰ) (localDetY Sd hd)
  let Z := solNorm (yAct S) B T α ν (localSmoothY u)
  let rhs := b * ξ * (h + r * R + r * Yn)
  have hU : U ≤ ξ := (solNorm_le_modSolNorm_y S B ϰ T _ g).trans (by
    dsimp only [ξ, enhancedDataSize, g]
    repeat' (first | exact le_rfl | apply le_add_right))
  have hA : A ≤ h := solNorm_det_le_of_mem S B T ϰ
    (1 + 2 * kappaOf ϰ) (-1 - 3 * kappaOf ϰ) Sd hd (by simp)
  have hZ : Z ≤ Yn := solNorm_yPair_le S B T α ν _ _
  have hb : 1 ≤ b := by
    change 1 ≤ ENNReal.ofReal (T ^ (-lambda1Of ϰ))
    rw [← ENNReal.ofReal_one, ← Real.rpow_zero T]
    exact yRpow_le hT hT₁ (neg_nonpos.mpr (sq_nonneg ϰ))
  have hGain : gain ≤ b * r := by
    dsimp only [gain, b, r]
    rw [yRpow_mul hT]
    exact yRpow_le hT hT₁ (by have := sq_nonneg ϰ; change 0 ≤ lambda1Of ϰ at this; linarith)
  have hBase : U * (A + gain * Z) ≤ rhs := by
    have hWeighted : A + gain * Z ≤ b * (h + r * R + r * Yn) := by
      rw [mul_add, mul_add, ← mul_assoc b, ← mul_assoc b]
      have hh : A ≤ b * h := hA.trans (by simpa only [one_mul] using mul_le_mul' hb (le_refl h))
      exact add_le_add (hh.trans le_self_add) (mul_le_mul' hGain hZ)
    calc
      _ ≤ ξ * (b * (h + r * R + r * Yn)) := mul_le_mul' hU hWeighted
      _ = rhs := by dsimp only [rhs]; ac_rfl
  have hRescale (C : ℝ) : ENNReal.ofReal C * U * (A + gain * Z) ≤ ENNReal.ofReal C * rhs := by
    rw [mul_assoc]
    exact mul_le_mul' le_rfl hBase
  by_cases htop : rhs = ⊤
  · change _ ≤ ENNReal.ofReal (C₀' + C₁) * rhs
    rw [htop, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (add_pos hC₀' hC₁)))]
    exact le_top
  have hFin (C : ℝ) : ENNReal.ofReal C * U * (A + gain * Z) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) (hRescale C)
  let F := fun (i : Fin 2) (v : ResonantPairs T θ) t x =>
    Q i (covD (yAct S) (B t) i (g v.1.1 t) x) (Ws v.1.2 t x)
  have e₀ := e₀ hT hTmax hFlow hLoss hp hq hG hWd hWr 0
  have e₁ := e₁ hT hTmax hFlow hLoss hp hq hG hWd hWr 1
  have hGuard₀ := e₀.2 (hFin C₀')
  have hGuard₁ := e₁.2 (hFin C₁)
  have h₀ : solNorm (yAct S) B T α ν (pairDuhamel K χ (F 0)) ≤ ENNReal.ofReal C₀' * rhs :=
    le_self_add.trans (e₀.1.trans (hRescale C₀'))
  have h₁ : solNorm (yAct S) B T α ν (pairDuhamel K χ (F 1)) ≤ ENNReal.ofReal C₁ * rhs :=
    le_self_add.trans (e₁.1.trans (hRescale C₁))
  have hsum : (∑ i : Fin 2, solNorm (yAct S) B T α ν (pairDuhamel K χ (F i))) ≤
      ENNReal.ofReal (C₀' + C₁) * rhs := by
    rw [Fin.sum_univ_two, ENNReal.ofReal_add hC₀'.le hC₁.le, add_mul]
    exact add_le_add h₀ h₁
  have hSplit := solNorm_highHighPairForcing_le S B T θ α γ ν K χ g Ws
    (fun k hk => Fin.forall_fin_two.2 ⟨(hGuard₀ k hk).1, (hGuard₁ k hk).1⟩)
    (fun k hk => Fin.forall_fin_two.2 ⟨(hGuard₀ k hk).2.2.1, (hGuard₁ k hk).2.2.1⟩)
  exact hSplit.trans hsum

private theorem yData_continuousOn_closed {E : Type*} [NormedAddCommGroup E]
    {T c : ℝ} {f : ℝ × Torus2 → E} (hc : 0 < c)
    (hf : ContinuousOn f (Ioc (0 : ℝ) T ×ˢ univ))
    (hzero : ∀ z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Torus2), z.1 < c → f z = 0) :
    ContinuousOn f (Icc (0 : ℝ) T ×ˢ univ) := by
  intro z hz
  by_cases hpos : 0 < z.1
  · apply (hf z ⟨⟨hpos, hz.1.2⟩, hz.2⟩).mono_of_mem_nhdsWithin
    have ho : IsOpen {w : ℝ × Torus2 | 0 < w.1} := isOpen_lt continuous_const continuous_fst
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hpos)] with w hw hwpos
    exact ⟨⟨hwpos, hw.1.2⟩, hw.2⟩
  · have hlt : z.1 < c := (le_of_not_gt hpos).trans_lt hc
    apply (continuousWithinAt_const (b := (0 : E))).congr_of_eventuallyEq_of_mem _ hz
    have ho : IsOpen {w : ℝ × Torus2 | w.1 < c} := isOpen_lt continuous_fst continuous_const
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hlt)] with w hw hwlt
    exact hzero w hw hwlt

omit [FiniteDimensional ℝ 𝔤] in
private theorem yData_continuousOn_block {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤} {T α c M : ℝ}
    {f : ℝ → Torus2 → E} (hc : 0 < c)
    (hf : solBlockNorm act B T α 0 M f ≠ ⊤)
    (hz : ∀ t ∈ Icc (0 : ℝ) T, t < c → f t = 0) :
    ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) T ×ˢ univ) ∧
      ∀ i : Fin 2, ContinuousOn (fun z : ℝ × Torus2 => covD act (B z.1) i (f z.1) z.2)
        (Icc (0 : ℝ) T ×ˢ univ) := by
  have hclass := isParabolicC10On_of_solBlockNorm_ne_top hf
  refine ⟨yData_continuousOn_closed hc (hclass [] (by decide)).1 ?_, fun i =>
    yData_continuousOn_closed hc (hclass [some i] (by change 1 ≤ 10; decide)).1 ?_⟩
  · intro z hmem hlt
    change f z.1 z.2 = 0
    rw [hz z.1 hmem.1 hlt]
    rfl
  · intro z hmem hlt
    simp [hz z.1 hmem.1 hlt, covD, torusPartial]

private theorem yData_continuousOn_resonant {E : Type*} [NormedAddCommGroup E]
    {T θ : ℝ} {J : ℕ} {s : Set (ℝ × Torus2)}
    {f : ResonantPairs T θ → ℝ × Torus2 → E} (hθ : θ ≤ 1 / 2)
    (hf : ∀ v, ContinuousOn (f v) s) (hz : ∀ v, J < v.1.1 → J < v.1.2 → f v = 0) :
    ContinuousOn (fun z => ∑' v, f v z) s := by
  classical
  let L := ((Finset.range (2 * J + 1)) ×ˢ (Finset.range (2 * J + 1))).preimage
    (Subtype.val : ResonantPairs T θ → ℕ × ℕ) Subtype.val_injective.injOn
  have hcap (v : ResonantPairs T θ) (hv : v ∉ L) : J < v.1.1 ∧ J < v.1.2 := by
    have H := paracontrolled_resonant_cap (J := J) hθ v
    constructor
    · by_contra! hv₁
      exact hv (by simp [L, Nat.lt_succ_of_le (by omega : v.1.1 ≤ 2 * J),
        Nat.lt_succ_of_le (H.2 hv₁)])
    · by_contra! hv₂
      exact hv (by simp [L, Nat.lt_succ_of_le (H.1 hv₂),
        Nat.lt_succ_of_le (by omega : v.1.2 ≤ 2 * J)])
  apply (continuousOn_finsetSum L (fun v _ => hf v)).congr
  intro z _
  exact tsum_eq_sum (fun v hv => by rw [hz v (hcap v hv).1 (hcap v hv).2]; rfl)

private theorem yData_continuousOn_bilinear {X E F G : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Q : E →ₗ[ℝ] F →ₗ[ℝ] G) {s : Set X} {f : X → E} {g : X → F}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun z => Q (f z) (g z)) s :=
  Q.toContinuousBilinearMap.continuous₂.comp_continuousOn (hf.prodMk hg)

omit [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤] in
private theorem yData_continuousOn_oneForm {X : Type*} [TopologicalSpace X]
    {s : Set X} {f : Fin 2 → X → 𝔤} (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun z => (WithLp.toLp 2 (fun i => f i z) : OneFormVal 𝔤)) s :=
  (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 hf)

private theorem yData_continuousOn_entries (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (K₀ : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ ρ : ℝ → ℝ) (m : ℕ)
    (input : EnhancedAnsatz 𝔤 V) (hθ : thetaOf ϰ ≤ 1 / 2) :
    let D := makeEnhancedData S B ϰ T K₀ χ ρ m input
    let A := D.ansatz
    let s := Icc (0 : ℝ) T ×ˢ (univ : Set Torus2)
    (∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      ContinuousOn (Function.uncurry (A.linearConn j)) s ∧
      (∀ i, ContinuousOn (fun z : ℝ × Torus2 =>
        covD (oneFormAct S.bracket) (B z.1) i (A.linearConn j z.1) z.2) s)) →
    (∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      ContinuousOn (Function.uncurry (A.linearHiggs j)) s ∧
      (∀ i, ContinuousOn (fun z : ℝ × Torus2 =>
        covD (higgsAct S) (B z.1) i (A.linearHiggs j z.1) z.2) s)) →
    (∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      ContinuousOn (Function.uncurry (A.quadraticConn j)) s) →
    (∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      ContinuousOn (Function.uncurry (A.quadraticHiggsCurrent j)) s) →
    (∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      ContinuousOn (Function.uncurry (A.quadraticMixed j)) s) →
    ContinuousOn (Function.uncurry (D.derivative.connBracket)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.higgsCurrentBracket)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.mixedCurrent)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.connHiggs)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.higgsCurrentHiggs)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.divConnMixed)) s := by
  intro D A s hc hh hqc hqh hqm
  let J := m + 1
  let Res := ResonantPairs T (thetaOf ϰ)
  let I := cappedScales T J
  let dc i k (z : ℝ × Torus2) := covD (oneFormAct S.bracket) (B z.1) i (A.linearConn k z.1) z.2
  let dh i k (z : ℝ × Torus2) := covD (higgsAct S) (B z.1) i (A.linearHiggs k z.1) z.2
  let bracket := S.bracket
  let ρlin := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  let current := (TensorProduct.mk ℝ V V).compr₂ (bil S)
  have hdc_zero (i : Fin 2) (k : ℕ) (hk : J < k) (z : ℝ × Torus2) : dc i k z = 0 := by
    simp [dc, A, D, makeEnhancedData, J, not_le_of_gt hk, covD, torusPartial]
  have hdh_zero (i : Fin 2) (k : ℕ) (hk : J < k) (z : ℝ × Torus2) : dh i k z = 0 := by
    simp [dh, A, D, makeEnhancedData, J, not_le_of_gt hk, covD, torusPartial]
  have hform {f : ℝ × Torus2 → OneFormVal 𝔤} (hf : ContinuousOn f s) (i : Fin 2) :
      ContinuousOn (fun z => f z i) s :=
    (PiLp.continuous_apply 2 _ i).comp_continuousOn hf
  have hlb (q : ℕ → ℝ → Torus2 → OneFormVal 𝔤)
      (hq : ∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j → ContinuousOn (Function.uncurry (q j)) s) :
      ContinuousOn (fun z : ℝ × Torus2 => (WithLp.toLp 2 (fun i : Fin 2 =>
        (2 : ℝ) • ∑ j : Fin 2, ∑' v : Res, (
          bracket (q v.1.1 z.1 z.2 j) ((dc j v.1.2 z i) - (dc i v.1.2 z j)) +
            bracket (q v.1.1 z.1 z.2 i) (dc j v.1.2 z j))) : OneFormVal 𝔤)) s := by
    apply yData_continuousOn_oneForm
    intro i
    apply ContinuousOn.const_smul _ (2 : ℝ)
    refine continuousOn_finsetSum _ fun j _ => yData_continuousOn_resonant (J := J) hθ ?_ ?_
    · intro v
      have hqv := hq v.1.1 v.property.1
      have hdv := (hc v.1.2 v.property.2.1).2
      exact (yData_continuousOn_bilinear bracket (hform hqv j)
        ((hform (hdv j) i).sub (hform (hdv i) j))).add
          (yData_continuousOn_bilinear bracket (hform hqv i) (hform (hdv j) j))
    · intro v _ hv
      funext z
      simp [bracket, hdc_zero _ _ hv]
  have hda (q : ℕ → ℝ → Torus2 → OneFormVal 𝔤)
      (hq : ∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j → ContinuousOn (Function.uncurry (q j)) s) :
      ContinuousOn (fun z : ℝ × Torus2 => ∑ i : Fin 2, ∑' v : Res,
        ρlin (q v.1.1 z.1 z.2 i) (dh i v.1.2 z)) s := by
    refine continuousOn_finsetSum _ fun i _ => yData_continuousOn_resonant (J := J) hθ ?_ ?_
    · intro v
      exact yData_continuousOn_bilinear ρlin (hform (hq v.1.1 v.property.1) i)
        ((hh v.1.2 v.property.2.1).2 i)
    · intro v _ hv
      funext z
      simp [hdh_zero _ _ hv]
  have hdiv : ContinuousOn (fun z : ℝ × Torus2 => ∑ i : Fin 2, ∑' v : Res,
      ρlin (dc i v.1.1 z i) (A.quadraticMixed v.1.2 z.1 z.2)) s := by
    refine continuousOn_finsetSum _ fun i _ => yData_continuousOn_resonant (J := J) hθ ?_ ?_
    · intro v
      exact yData_continuousOn_bilinear ρlin (hform ((hc v.1.1 v.property.1).2 i) i)
        (hqm v.1.2 v.property.2.1)
    · intro v hv _
      funext z
      simp [hdc_zero _ _ hv, LinearMap.zero_apply]
  have hmix (i : Fin 2) : ContinuousOn (fun z : ℝ × Torus2 => ∑' v : Res,
      current (A.quadraticMixed v.1.1 z.1 z.2) (dh i v.1.2 z)) s := by
    refine yData_continuousOn_resonant (J := J) hθ ?_ ?_
    · intro v
      exact yData_continuousOn_bilinear current (hqm v.1.1 v.property.1)
        ((hh v.1.2 v.property.2.1).2 i)
    · intro v _ hv
      funext z
      simp [hdh_zero _ _ hv]
  have hScale (j : ℕ) (hj : j ∈ I) : lowDyadicScale T ≤ (2 : ℝ) ^ j :=
    (Finset.mem_filter.mp hj).2
  have hConnSum (i : Fin 2) : ContinuousOn (fun z : ℝ × Torus2 =>
      ∑ k ∈ I, A.linearConn k z.1 z.2 i) s :=
    continuousOn_finsetSum _ fun k hk => hform (hc k (hScale k hk)).1 i
  have hHiggsSum : ContinuousOn (fun z : ℝ × Torus2 =>
      ∑ k ∈ I, A.linearHiggs k z.1 z.2) s :=
    continuousOn_finsetSum _ fun k hk => (hh k (hScale k hk)).1
  let b := sigmaSq ρ (((2 : ℝ) ^ m)⁻¹) + cRho ρ (((2 : ℝ) ^ m)⁻¹)
  have hGG := yData_continuousOn_oneForm fun i =>
    (casimirGG S (stdOrthonormalBasis ℝ 𝔤)).toContinuousLinearMap.continuous.comp_continuousOn
      (hConnSum i)
  have hGV := yData_continuousOn_oneForm fun i => (hmix i).add
    (((casimirGV S (stdOrthonormalBasis ℝ V)).toContinuousLinearMap.continuous.comp_continuousOn
      (hConnSum i)).const_smul (b / 2))
  have hVG := ((casimirVG S (stdOrthonormalBasis ℝ 𝔤)).toContinuousLinearMap.continuous
    |>.comp_continuousOn hHiggsSum).const_smul (b / 2)
  exact ⟨(hlb A.quadraticConn hqc).add (hGG.const_smul b), hlb A.quadraticHiggsCurrent hqh,
    hGV, hda A.quadraticConn hqc, (hda A.quadraticHiggsCurrent hqh).add hVG, hdiv⟩

private theorem yData_continuousOn_of_size (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (K₀ : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ ρ : ℝ → ℝ) (m : ℕ)
    (input : EnhancedAnsatz 𝔤 V) (hθ : thetaOf ϰ ≤ 1 / 2)
    (hLc : VanishesEarly T (1 / 16) input.linearConn)
    (hLh : VanishesEarly T (1 / 16) input.linearHiggs)
    (hQc : VanishesEarly T (1 / 16) input.quadraticConn)
    (hQh : VanishesEarly T (1 / 16) input.quadraticHiggsCurrent)
    (hQm : VanishesEarly T (1 / 16) input.quadraticMixed) :
    let D := makeEnhancedData S B ϰ T K₀ χ ρ m input
    let s := Icc (0 : ℝ) T ×ˢ (univ : Set Torus2)
    enhancedDataSize S B ϰ T D < ⊤ →
    ContinuousOn (Function.uncurry (D.derivative.connBracket)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.higgsCurrentBracket)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.mixedCurrent)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.connHiggs)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.higgsCurrentHiggs)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.divConnMixed)) s := by
  intro D s hξ
  let A := D.ansatz
  let α := 1 - 2 * kappaOf ϰ
  let αlin := -kappaOf ϰ
  let qc := solNorm (oneFormAct S.bracket) B T α 0 A.quadraticConn
  let qh := solNorm (oneFormAct S.bracket) B T α 0 A.quadraticHiggsCurrent
  let qm := solNorm (higgsAct S) B T α 0 A.quadraticMixed
  have hlin : modSolNorm (yAct S) B ϰ T αlin A.linear < ⊤ :=
    (enhancedDataSize_linear_and_para_le S B ϰ T D 0 0).1.trans_lt hξ
  have hTriple : qc ^ (1 / 2 : ℝ) + qh ^ (1 / 2 : ℝ) + qm ^ (1 / 2 : ℝ) ≤
      enhancedDataSize S B ϰ T D := by
    unfold enhancedDataSize
    calc
      _ ≤ modSolNorm (yAct S) B ϰ T αlin A.linear + qc ^ (1 / 2 : ℝ) + qh ^ (1 / 2 : ℝ) +
          qm ^ (1 / 2 : ℝ) := add_le_add (add_le_add (le_add_left le_rfl) le_rfl) le_rfl
      _ ≤ _ := le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have hHalf : 0 < (1 / 2 : ℝ) := by norm_num
  have hQcFin : qc < ⊤ := (ENNReal.rpow_lt_top_iff_of_pos hHalf).1
    ((le_self_add.trans le_self_add).trans_lt (hTriple.trans_lt hξ))
  have hQhFin : qh < ⊤ := (ENNReal.rpow_lt_top_iff_of_pos hHalf).1
    ((le_add_left le_rfl).trans_lt (le_self_add.trans_lt (hTriple.trans_lt hξ)))
  have hQmFin : qm < ⊤ := (ENNReal.rpow_lt_top_iff_of_pos hHalf).1
    ((le_add_left le_rfl).trans_lt (hTriple.trans_lt hξ))
  have hC (j : ℕ) : 0 < (1 / 16 : ℝ) / ((2 : ℝ) ^ j) ^ 2 := by positivity
  have hLinBlock (j : ℕ) (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) :=
    ((solNorm_le_iff αlin 0 A.linear).1 (solNorm_le_modSolNorm_y S B ϰ T αlin A.linear) j hj)
      |>.trans_lt hlin
  have hFst (j : ℕ) : (fun t x => (A.linear j t x).fst) = A.linearConn j := by
    funext t x
    simp [EnhancedAnsatz.linear, yInl, yInr]
  have hSnd (j : ℕ) : (fun t x => (A.linear j t x).snd) = A.linearHiggs j := by
    funext t x
    simp [EnhancedAnsatz.linear, yInl, yInr]
  apply yData_continuousOn_entries S B T ϰ K₀ χ ρ m input hθ
  · intro j hj
    change ContinuousOn (Function.uncurry (A.linearConn j)) s ∧ _
    have hf := (solBlockNorm_y_fst_le S B T αlin 0 ((2 : ℝ) ^ j) (A.linear j)).trans_lt
      (hLinBlock j hj)
    rw [hFst] at hf
    refine yData_continuousOn_block (hC j) hf.ne fun t ht he => ?_
    change A.linearConn j t = 0
    by_cases hjm : j ≤ m + 1 <;> simp [A, D, makeEnhancedData, hjm, hLc j hj t ht he]
  · intro j hj
    change ContinuousOn (Function.uncurry (A.linearHiggs j)) s ∧ _
    have hf := (solBlockNorm_y_snd_le S B T αlin 0 ((2 : ℝ) ^ j) (A.linear j)).trans_lt
      (hLinBlock j hj)
    rw [hSnd] at hf
    refine yData_continuousOn_block (hC j) hf.ne fun t ht he => ?_
    by_cases hjm : j ≤ m + 1 <;> simp [A, D, makeEnhancedData, hjm, hLh j hj t ht he]
  · intro j hj
    have hf := ((solNorm_le_iff α 0 A.quadraticConn).1 le_rfl j hj).trans_lt hQcFin
    exact (yData_continuousOn_block (hC j) hf.ne (hQc j hj)).1
  · intro j hj
    have hf := ((solNorm_le_iff α 0 A.quadraticHiggsCurrent).1 le_rfl j hj).trans_lt hQhFin
    exact (yData_continuousOn_block (hC j) hf.ne (hQh j hj)).1
  · intro j hj
    have hf := ((solNorm_le_iff α 0 A.quadraticMixed).1 le_rfl j hj).trans_lt hQmFin
    exact (yData_continuousOn_block (hC j) hf.ne (hQm j hj)).1

private theorem yData_integrable_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) T ×ˢ univ)) :
    Integrable (Function.uncurry f) ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) := by
  have h := hf.integrableOn_compact (μ := (volume : Measure ℝ).prod (volume : Measure Torus2))
    (isCompact_Icc.prod isCompact_univ)
  have h' := h.mono_set (prod_mono Ioc_subset_Icc_self (Subset.refl (univ : Set Torus2)))
  simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] using h'

private theorem yData_timeRegLrENorm_clm_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (hL : ∀ v, ‖L v‖ₑ ≤ ‖v‖ₑ) {T a : ℝ} {r : ℝ≥0∞}
    {f : ℝ → Torus2 → E} (ha : a < 0)
    (hf : Integrable (Function.uncurry f) ((volume.restrict (Ioc (0 : ℝ) T)).prod volume)) :
    timeRegLrENorm T a r (fun t x => L (f t x)) ≤ timeRegLrENorm T a r f := by
  have hLf : Integrable (Function.uncurry (fun t x => L (f t x)))
      ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) := L.integrable_comp hf
  rw [timeRegLrENorm, ite_eq_left ha, ite_eq_left ⟨hLf.aestronglyMeasurable, hLf.prod_left_ae⟩,
    timeRegLrENorm, ite_eq_left ha, ite_eq_left ⟨hf.aestronglyMeasurable, hf.prod_left_ae⟩]
  let G (t : ℝ) (x : Torus2) := ∫ s in (0 : ℝ)..t, f s x
  let H (t : ℝ) (x : Torus2) := ∫ s in (0 : ℝ)..t, L (f s x)
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : H t =ᵐ[volume] fun x => L (G t x) := by
    filter_upwards [hf.prod_left_ae] with x hx
    have hx' : IntegrableOn (fun s => f s x) (Ioc 0 T) := hx
    exact L.intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (hx'.mono_set (Ioc_subset_Ioc_right ht.2)))
  have hLp (g : Torus2 → E) : eLpNorm (fun x => L (g x)) r volume ≤ eLpNorm g r volume := by
    by_cases hg : AEStronglyMeasurable g volume
    · exact eLpNorm_mono_enorm_ae (L.continuous.comp_aestronglyMeasurable hg)
        (Eventually.of_forall fun x => hL (g x))
    · rw [eLpNorm_of_not_aestronglyMeasurable hg]
      exact le_top
  change timeHolderLrENorm T (1 + a) r H ≤ timeHolderLrENorm T (1 + a) r G
  unfold timeHolderLrENorm
  refine add_le_add (iSup₂_le fun t ht => ?_) (iSup₂_le fun s hs => iSup₂_le fun t ht => ?_)
  · rw [eLpNorm_congr_ae (heq t ht)]
    exact le_iSup₂_of_le t ht (hLp (G t))
  · have ht' : t ∈ Icc (0 : ℝ) T := ⟨hs.1.trans ht.1.le, ht.2⟩
    have hdiff : H t - H s =ᵐ[volume] fun x => L ((G t - G s) x) := by
      filter_upwards [heq t ht', heq s hs] with x htx hsx
      simp only [Pi.sub_apply, map_sub, htx, hsx]
    rw [eLpNorm_congr_ae hdiff]
    refine le_iSup₂_of_le s hs (le_iSup₂_of_le t ht ?_)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (hLp (G t - G s)) le_rfl

private theorem yData_forcing_estimates (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (D : EnhancedData 𝔤 V)
    (hθ : 0 < thetaOf ϰ) (hr : 1 ≤ ENNReal.ofReal (rOf ϰ)) :
    let s := Icc (0 : ℝ) T ×ˢ (univ : Set Torus2)
    ContinuousOn (Function.uncurry (D.derivative.connBracket)) s →
    ContinuousOn (Function.uncurry (D.derivative.higgsCurrentBracket)) s →
    ContinuousOn (Function.uncurry (D.derivative.mixedCurrent)) s →
    ContinuousOn (Function.uncurry (D.derivative.connHiggs)) s →
    ContinuousOn (Function.uncurry (D.derivative.higgsCurrentHiggs)) s →
    ContinuousOn (Function.uncurry (D.derivative.divConnMixed)) s →
    Integrable (Function.uncurry (dataRowForcing D))
      ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) ∧
    timeRegLrENorm T (-thetaOf ϰ) (ENNReal.ofReal (rOf ϰ)) (dataRowForcing D) ≤
      2 * enhancedDataSize S B ϰ T D ^ 3 := by
  intro s h₁ h₂ h₃ h₄ h₅ h₆
  let A := D.derivative
  let f₁ := fun t x => yInl (V := V) (A.connBracket t x)
  let f₂ := fun t x => yInl (V := V) (A.higgsCurrentBracket t x)
  let f₃ := fun t x => yInl (V := V) (A.mixedCurrent t x)
  let f₄ := fun t x => yInr (𝔤 := 𝔤) (A.connHiggs t x)
  let f₅ := fun t x => yInr (𝔤 := 𝔤) (A.higgsCurrentHiggs t x)
  let f₆ := fun t x => yInr (𝔤 := 𝔤) (A.divConnMixed t x)
  have hEq : dataRowForcing D = f₁ + f₂ + (2 : ℝ) • f₃ +
      ((2 : ℝ) • f₄ + (2 : ℝ) • f₅ + (-2 : ℝ) • f₆) := by
    funext t x
    simp [dataRowForcing, A, f₁, f₂, f₃, f₄, f₅, f₆, sub_eq_add_neg]
  rw [hEq]
  constructor
  · have hc₁ := (yInl (𝔤 := 𝔤) (V := V)).continuous.comp_continuousOn h₁
    have hc₂ := (yInl (𝔤 := 𝔤) (V := V)).continuous.comp_continuousOn h₂
    have hc₃ := (yInl (𝔤 := 𝔤) (V := V)).continuous.comp_continuousOn h₃
    have hc₄ := (yInr (𝔤 := 𝔤) (V := V)).continuous.comp_continuousOn h₄
    have hc₅ := (yInr (𝔤 := 𝔤) (V := V)).continuous.comp_continuousOn h₅
    have hc₆ := (yInr (𝔤 := 𝔤) (V := V)).continuous.comp_continuousOn h₆
    exact yData_integrable_of_continuousOn
      (((hc₁.add hc₂).add (hc₃.const_smul (2 : ℝ))).add
        (((hc₄.const_smul (2 : ℝ)).add (hc₅.const_smul (2 : ℝ))).add (hc₆.const_smul (-2 : ℝ))))
  let a := -thetaOf ϰ
  let r := ENNReal.ofReal (rOf ϰ)
  let N := timeRegLrENorm (E := Y) T a r
  let Nc := timeRegLrENorm (E := OneFormVal 𝔤) T a r
  let Nh := timeRegLrENorm (E := V) T a r
  have hl (u : OneFormVal 𝔤) : ‖yInl (V := V) u‖ₑ ≤ ‖u‖ₑ := by
    change ‖WithLp.toLp 2 (u, (0 : V))‖ₑ ≤ _
    simp only [enorm_eq_nnnorm, WithLp.nnnorm_toLp_inl, le_refl]
  have hh (v : V) : ‖yInr (𝔤 := 𝔤) v‖ₑ ≤ ‖v‖ₑ := by
    change ‖WithLp.toLp 2 ((0 : OneFormVal 𝔤), v)‖ₑ ≤ _
    simp only [enorm_eq_nnnorm, WithLp.nnnorm_toLp_inr, le_refl]
  have hNc {f : ℝ → Torus2 → OneFormVal 𝔤} (hf : ContinuousOn (Function.uncurry f) s) :
      N (fun t x => yInl (V := V) (f t x)) ≤ Nc f :=
    yData_timeRegLrENorm_clm_le _ hl (neg_neg_of_pos hθ) (yData_integrable_of_continuousOn hf)
  have hNh {f : ℝ → Torus2 → V} (hf : ContinuousOn (Function.uncurry f) s) :
      N (fun t x => yInr (𝔤 := 𝔤) (f t x)) ≤ Nh f :=
    yData_timeRegLrENorm_clm_le _ hh (neg_neg_of_pos hθ) (yData_integrable_of_continuousOn hf)
  have hNadd (f g : ℝ → Torus2 → Y) : N (f + g) ≤ N f + N g := timeRegLrENorm_add_le T a hr f g
  have hNtwo (f : ℝ → Torus2 → Y) : N ((2 : ℝ) • f) = 2 * N f := by
    dsimp only [N]
    rw [timeRegLrENorm_smul]
    norm_num [enorm_eq_nnnorm]
  have hNneg (f : ℝ → Torus2 → Y) : N ((-2 : ℝ) • f) = 2 * N f := by
    dsimp only [N]
    rw [timeRegLrENorm_smul]
    norm_num [enorm_eq_nnnorm, nnnorm_neg]
  let L₁ := Nc A.connBracket
  let L₂ := Nc A.higgsCurrentBracket
  let L₃ := Nc A.mixedCurrent
  let L₄ := Nh A.connHiggs
  let L₅ := Nh A.higgsCurrentHiggs
  let L₆ := Nh A.divConnMixed
  let M := L₁ + L₂ + L₃ + L₄ + L₅ + L₆
  have hTwo (x : ℝ≥0∞) : x ≤ 2 * x := by
    simpa only [one_mul] using mul_le_mul' (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (le_refl x)
  have hLeft : N (f₁ + f₂ + (2 : ℝ) • f₃) ≤ 2 * L₁ + 2 * L₂ + 2 * L₃ := by
    apply (hNadd _ _).trans
    rw [hNtwo]
    exact add_le_add ((hNadd _ _).trans (add_le_add ((hNc h₁).trans (hTwo L₁))
      ((hNc h₂).trans (hTwo L₂)))) (mul_le_mul' le_rfl (hNc h₃))
  have hRight : N ((2 : ℝ) • f₄ + (2 : ℝ) • f₅ + (-2 : ℝ) • f₆) ≤
      2 * L₄ + 2 * L₅ + 2 * L₆ := by
    apply (hNadd _ _).trans
    rw [hNneg]
    refine add_le_add ((hNadd _ _).trans ?_) (mul_le_mul' le_rfl (hNh h₆))
    rw [hNtwo, hNtwo]
    exact add_le_add (mul_le_mul' le_rfl (hNh h₄)) (mul_le_mul' le_rfl (hNh h₅))
  have hM : M ^ (1 / 3 : ℝ) ≤ enhancedDataSize S B ϰ T D := by
    unfold enhancedDataSize
    exact (le_add_left le_rfl).trans (le_self_add.trans (le_self_add.trans le_self_add))
  have hCube := ENNReal.rpow_le_rpow hM (by norm_num : (0 : ℝ) ≤ 3)
  rw [← ENNReal.rpow_mul, show (1 / 3 : ℝ) * 3 = 1 by norm_num, ENNReal.rpow_one,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] at hCube
  calc
    _ ≤ (2 * L₁ + 2 * L₂ + 2 * L₃) + (2 * L₄ + 2 * L₅ + 2 * L₆) :=
      (hNadd _ _).trans (add_le_add hLeft hRight)
    _ = 2 * M := by dsimp only [M]; ring
    _ ≤ _ := mul_le_mul' le_rfl hCube

/-- Internal (G1, L8136–8137 and L8173). The enhanced derivative data contribute term one
of the local self-map estimate. -/
theorem localMap_selfMapY_data_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧ ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {ρ : ℝ → ℝ} (m : ℕ)
          (input : EnhancedAnsatz 𝔤 V)
          (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
          (u : LocalUnknowns 𝔤 V),
          ρ ∈ mollifierClass →
          0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (oneFormAct S.bracket) T B p' →
          IsCovHeatKernel (higgsAct S) T B p →
          VanishesEarly T (1 / 16) input.linearConn →
          VanishesEarly T (1 / 16) input.linearHiggs →
          VanishesEarly T (1 / 16) input.quadraticConn →
          VanishesEarly T (1 / 16) input.quadraticHiggsCurrent →
          VanishesEarly T (1 / 16) input.quadraticMixed →
          VanishesEarly T (1 / 16) Sd → VanishesEarly T (1 / 16) hd →
          IsLocalBlockSupported T (1 / 16) u.xWhite →
          IsLocalBlockSupported T (1 / 16) u.xBlack →
          IsLocalBlockSupported T (1 / 16) u.xHiggs →
          IsLocalBlockSupported T (1 / 16) u.yConn →
          IsLocalBlockSupported T (1 / 16) u.yHiggs →
          let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
          let K := yKernel q p
          let a := ENNReal.ofReal (T ^ ((1 / 2 : ℝ) - lambda1Of ϰ))
          let ξ := enhancedDataSize S B ϰ T D
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
              (blockDuhamel K χ (dataRowForcing D)) ≤
            ENNReal.ofReal C * (a * ξ ^ 3) := by
  filter_upwards [nlDataRow_le S] with C₀ hP₉
  filter_upwards [hP₉, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hP₉ hϰ
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  have hθ : 0 < thetaOf ϰ := pow_pos hϰ.1 _
  have hθmax : thetaOf ϰ ≤ 1 / 2 := by
    unfold thetaOf
    calc
      ϰ ^ (16 : ℕ) ≤ ϰ ^ (1 : ℕ) := pow_le_pow_of_le_one hϰ.1.le hϰ₁ (by decide)
      _ ≤ _ := by simpa only [pow_one] using hϰ.2.le
  have hr := ENNReal.one_le_ofReal.mpr (one_le_rOf hϰ.1 hϰ₁)
  intro χ hχ
  obtain ⟨C, hC, hP₉⟩ := hP₉ χ hχ
  refine ⟨1 / 128, by norm_num, le_rfl, C * 2, by positivity, ?_⟩
  intro T A₀ B q p' p ρ m input Sd hd u _ hT hTmax hFlow hLoss hq _ hp hLc hLh hQc hQh hQm
    _ _ _ _ _ _ _ D K a ξ
  by_cases hξ : ξ = ⊤
  · have ha : a ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _))
    have hCube : (⊤ : ℝ≥0∞) ^ (3 : ℕ) = ⊤ := by
      rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, pow_two,
        ENNReal.mul_top ENNReal.top_ne_zero, ENNReal.mul_top ENNReal.top_ne_zero]
    rw [hξ, hCube, ENNReal.mul_top ha,
      ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))]
    exact le_top
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := yData_continuousOn_of_size S B T ϰ
    (yKernel p' p) χ ρ m input hθmax hLc hLh hQc hQh hQm (lt_top_iff_ne_top.mpr hξ)
  obtain ⟨hf, hNorm⟩ := yData_forcing_estimates S B T ϰ D hθ hr h₁ h₂ h₃ h₄ h₅ h₆
  let γ := -1 + reg2Of ϰ
  let ν := -lambdaOf ϰ
  let gain := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  have hγ : γ + 2 = 1 + reg2Of ϰ := by dsimp only [γ]; ring
  have hGain : gain ≤ a := yRpow_le hT (hTmax.trans (by norm_num)) (by
    have hLam : 0 ≤ lambda1Of ϰ := sq_nonneg ϰ
    linarith)
  rw [← hγ]
  calc
    _ ≤ nlNorm (yAct S) B K χ T γ ν (dataRowForcing D) :=
      solNorm_blockDuhamel_le_nlNorm S B T γ ν K χ (dataRowForcing D)
    _ ≤ ENNReal.ofReal C * gain * timeRegLrENorm T (-thetaOf ϰ)
        (ENNReal.ofReal (rOf ϰ)) (dataRowForcing D) :=
      hP₉ (dataRowForcing D) hT hTmax hFlow hLoss hp (Or.inl hq) hf
    _ ≤ ENNReal.ofReal C * a * (2 * ξ ^ 3) :=
      mul_le_mul' (mul_le_mul' le_rfl hGain) hNorm
    _ = _ := by rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_ofNat]; ring

end YangMillsGlobal.Proofs
