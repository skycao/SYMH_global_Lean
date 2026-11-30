/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section8.EnhancedDataDistance
public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData
public import YangMillsGlobal.LocalTheory.LocalMap
public import YangMillsGlobal.LocalTheory.ParacontrolledStructure
public import YangMillsGlobal.LocalTheory.ParacontrolledTensors

import Mathlib.Tactic.NormNum
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.FixedPoint
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.ParacontrolledEstimate
import YangMillsGlobal.LocalTheory.ParacontrolledReconstruction
import YangMillsGlobal.LocalTheory.ParacontrolledSpecific
import YangMillsGlobal.LocalTheory.ProductEstimateInputs
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# Data differences of the paracontrolled rows of the local map

Whole-entry norm bounds, estimates for the two-packet tensor decomposition, and the cases of
the four-row estimate with zero data distance or an infinite right-hand side.
Source `Yang-Mills_Global.tex`, L8136–8189 and L10610.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace TensorProduct Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)
local notation "Bilin" => Y →ₗ[ℝ] Y →ₗ[ℝ] Y
local notation "Pt" => weightedPointwiseENorm

section FiniteNorms

variable (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T : ℝ)

local notation "ηw" => (-1 + reg1Of ϰ - kappaOf ϰ)
local notation "θw" => thetaOf ϰ
local notation "M" => modSolNorm (yAct S) B ϰ T (-kappaOf ϰ)
local notation "AType" => (ℕ → ℝ → Torus2 → Y)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem paraDifference_projection_pointwise (L : Y₂ →L[ℝ] Y) (f : ℝ → Torus2 → Y₂) :
    Pt T ηw (fun t x => L (f t x)) ≤ ENNReal.ofReal ‖L‖ * Pt T ηw f := by
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  have hl : ‖L (f t x)‖ₑ ≤ ENNReal.ofReal ‖L‖ * ‖f t x‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm (f t x), ← ENNReal.ofReal_mul L.opNorm_nonneg]
    exact ENNReal.ofReal_le_ofReal (L.le_opNorm (f t x))
  refine (mul_le_mul_right hl _).trans ?_
  rw [mul_left_comm]
  have hf : ENNReal.ofReal (t ^ (-ηw / 2)) * ‖f t x‖ₑ ≤ Pt T ηw f :=
    le_iSup₂_of_le t ht (le_iSup_of_le x le_rfl)
  exact mul_le_mul_right hf _

private theorem paraDifference_resonant_weighted_le (E g : AType) (l : Fin 2)
    (A Z : ℝ≥0∞) (hE : ∀ j, lowDyadicScale T ≤ d j →
      Pt T ηw (E j) ≤ A * ENNReal.ofReal ((d j) ^ (-1 - 2 * θw)))
    (hZ : (∑' v : ResonantPairs T θw, ENNReal.ofReal ((d v.1.1) ^ (-1 - 2 * θw) *
      (d v.1.2) ^ (1 + kappaOf ϰ))) ≤ Z) :
    Pt T ηw (paracontrolledResonantTensor T θw E (fun j t x => linDeriv S B g l j t x)) ≤
      Z * A * M g := by
  let w (v : ResonantPairs T θw) :=
    ENNReal.ofReal ((d v.1.1) ^ (-1 - 2 * θw) * (d v.1.2) ^ (1 + kappaOf ϰ))
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  change ENNReal.ofReal (t ^ (-ηw / 2)) *
    ‖∑' v : ResonantPairs T θw, E v.1.1 t x ⊗ₜ[ℝ] linDeriv S B g l v.1.2 t x‖ₑ ≤ _
  refine (mul_le_mul_right enorm_tsum_le_tsum_enorm _).trans ?_
  rw [← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' v : ResonantPairs T θw, A * M g * w v := by
      apply tsum_le_tsum
      intro v
      have hE₁ : ENNReal.ofReal (t ^ (-ηw / 2)) * ‖E v.1.1 t x‖ₑ ≤ Pt T ηw (E v.1.1) :=
        le_iSup₂_of_le t ht (le_iSup_of_le x le_rfl)
      have h₁ := hE₁.trans (hE _ v.2.1)
      have hb := (modSolNorm_le_iff (act := yAct S) (B := B) (T := T) ϰ
        (-kappaOf ϰ) g).mp le_rfl v.1.2 v.2.2.1
      have hw := enorm_word_le_modSolBlockNorm (act := yAct S) (B := B)
        (ϰ := ϰ) (α := -kappaOf ϰ) (f := g v.1.2) (w := [some l])
        (by positivity : 0 < d v.1.2) (by change 1 ≤ 10; decide) ht x
      have h₂ : ‖linDeriv S B g l v.1.2 t x‖ₑ ≤
          ENNReal.ofReal ((d v.1.2) ^ (1 + kappaOf ϰ)) * M g := by
        simpa only [linDeriv, spaceTimeDerivativeWord, show parabolicOrder [some l] = 1 from rfl,
          Nat.cast_one, neg_neg, add_comm] using hw.trans (mul_le_mul_right hb _)
      dsimp only
      rw [TensorProduct.enorm_tmul, ← mul_assoc]
      refine (mul_le_mul' h₁ h₂).trans_eq ?_
      rw [show w v = ENNReal.ofReal ((d v.1.1) ^ (-1 - 2 * θw)) *
        ENNReal.ofReal ((d v.1.2) ^ (1 + kappaOf ϰ)) from ENNReal.ofReal_mul (by positivity)]
      ac_rfl
    _ = A * M g * (∑' v, w v) := by rw [ENNReal.tsum_mul_left]
    _ ≤ A * M g * Z := mul_le_mul_right hZ _
    _ = _ := by ac_rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem paraDifference_reconstruction_continuous (W : AType)
    (hW : ContinuousOn (Function.uncurry (fun t x =>
      if t = 0 then 0 else t ^ (-ηw / 2) • blockSum T W t x)) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (Function.uncurry (blockSum T W)) (Ioc 0 T ×ˢ univ) := by
  have ht : ContinuousOn (fun z : ℝ × Torus2 => z.1 ^ (ηw / 2)) (Ioc 0 T ×ˢ univ) :=
    continuous_fst.continuousOn.rpow_const fun _ hz => Or.inl hz.1.1.ne'
  refine (ht.smul (hW.mono (prod_mono Ioc_subset_Icc_self Subset.rfl))).congr ?_
  intro z hz
  change blockSum T W z.1 z.2 = z.1 ^ (ηw / 2) •
    (if z.1 = 0 then 0 else z.1 ^ (-ηw / 2) • blockSum T W z.1 z.2)
  rw [ite_eq_right hz.1.1.ne', smul_smul, ← Real.rpow_add hz.1.1,
    show ηw / 2 + -ηw / 2 = 0 by ring, Real.rpow_zero, one_smul]

private theorem paraDifference_contraction_integrable (Q : Bilin) (L : Y₂ →ₗ[ℝ] Y)
    (hT : 0 < T) (hηw : -2 < ηw) (u : ℝ → Torus2 → Y) (v : ℝ → Torus2 → Y₂)
    (hu : ContinuousOn (Function.uncurry u) (Ioc 0 T ×ˢ univ)) (huf : Pt T ηw u < ⊤)
    (hv : ContinuousOn (Function.uncurry v) (Ioc 0 T ×ˢ univ))
    (hvb : ∃ A : ℝ, ∀ t ∈ Ioc 0 T, ∀ x, ‖v t x‖ ≤ A) :
    Integrable (Function.uncurry (fun t x => L (paracontrolledContraction Q (u t x) (v t x))))
      (schauderCylinder T) := by
  let F := (LinearMap.llcomp ℝ Y₂ Y₂ Y L).comp (paracontrolledContraction Q)
  let U := F.toContinuousBilinearMap
  obtain ⟨C, hC, hb⟩ := U.isBoundedBilinearMap.bound
  obtain ⟨A, ha⟩ := hvb
  let f := fun t x => L (paracontrolledContraction Q (u t x) (v t x))
  have hf : ContinuousOn (Function.uncurry f) (Ioc 0 T ×ˢ univ) :=
    (U.continuous.comp_continuousOn hu).clm_apply hv
  refine paracontrolled_integrable_of_pointwise_bound hT hηw f hf ?_
  refine lt_of_le_of_lt (b := ENNReal.ofReal C * ENNReal.ofReal A * Pt T ηw u) ?_
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) huf)
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  have hnorm : ‖f t x‖ₑ ≤ ENNReal.ofReal C * ‖u t x‖ₑ * ENNReal.ofReal A := by
    have h := (hb (u t x) (v t x)).trans
      (mul_le_mul_of_nonneg_left (ha t ht x) (mul_nonneg hC.le (norm_nonneg _)))
    rw [← ofReal_norm, ← ofReal_norm (u t x), ← ENNReal.ofReal_mul hC.le,
      ← ENNReal.ofReal_mul (mul_nonneg hC.le (norm_nonneg _))]
    exact ENNReal.ofReal_le_ofReal h
  refine (mul_le_mul_right hnorm _).trans ?_
  have hbnd : ENNReal.ofReal (t ^ (-ηw / 2)) * ‖u t x‖ₑ ≤ Pt T ηw u :=
    le_iSup₂_of_le t ht (le_iSup_of_le x le_rfl)
  convert mul_le_mul_left hbnd (ENNReal.ofReal C * ENNReal.ofReal A) using 1 <;> ac_rfl

end FiniteNorms

section ContractionEstimate

variable (S : YMHSetting n 𝔤 V)

/-- Internal (L10462–10482). A projected contraction is bounded by the product of the block
norm of its first argument and the negative temporal norm of its tensor argument. The tensor
argument can be a whole-entry difference. -/
theorem localMap_paraContraction_le (Q : Bilin) (L : Y₂ →ₗ[ℝ] Y) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          (W : ℕ → ℝ → Torus2 → Y) (v : ℝ → Torus2 → Y₂),
          0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q → IsCovHeatKernel (higgsAct S) T B p →
          VanishesEarly T (1 / 16) W →
          ContinuousOn (Function.uncurry v) (Ioc 0 T ×ˢ univ) →
          (∃ U : ℝ, ∀ t ∈ Ioc 0 T, ∀ x, ‖v t x‖ ≤ U) →
          let Z := solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) W
          let X := timeRegLrENorm T (-thetaOf ϰ) (ENNReal.ofReal (rOf ϰ)) v
          Z < ⊤ → X < ⊤ →
          nlNorm (yAct S) B (yKernel q p) χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
            (fun t x => L (paracontrolledContraction Q (blockSum T W t x) (v t x))) ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) * Z * X := by
  filter_upwards [paracontrolled_weighted_schauder_inputs S] with C₀ hs
  filter_upwards [hs, paracontrolled_estimate_exponents] with ϰ hs hexp
  obtain ⟨_, hθ, hθ', h2θ, h2θ', hgap, hr, _, _, _, _, _, _, hη, _, _, hgain⟩ := hexp
  let θ := thetaOf ϰ
  let α := 1 - reg1Of ϰ
  let η := -1 + reg1Of ϰ - kappaOf ϰ
  let s := (α - 4 * θ) / 2
  let e := (lambdaOf ϰ - 3 * θ - kappaOf ϰ) / 2 - deltaLossOf ϰ
  have hα : 0 < α := by dsimp [α]; linarith
  have hαθ : 2 * (2 * θ) < α := by dsimp [α, θ]; linarith
  have hr' : 1 ≤ ENNReal.ofReal (rOf ϰ) := ENNReal.one_le_ofReal.mpr hr
  have htime : (1 - lambda1Of ϰ) / 2 ≤ e + s := by dsimp [e, s, θ, α]; linarith
  obtain ⟨Cy, hCy, hy⟩ := paracontrolled_p2_temporal_le_of_regular Q L hθ hθ'.le hr'
  obtain ⟨Ch, hCh, hh⟩ := xStructure_weighted_reconstruction_holder (yAct S)
    (η := η) h2θ h2θ' hαθ (show 0 < (1 / 16 : ℝ) by norm_num)
  obtain ⟨Cp, _, hpw⟩ := xStructure_weighted_reconstruction_le (yAct S) hα
  intro χ hχ
  obtain ⟨Cw, hCw, hw⟩ := hs χ hχ
  refine ⟨Cw * (Cy * Ch), by positivity, ?_⟩
  intro T A₀ B q p W v hT hT' hB hLoss hq hp hW hv hvb Z X hZ hX
  have hT₁ : T ≤ 1 := hT'.trans (by norm_num)
  have hsupp : ∀ j, lowDyadicScale T ≤ d j →
      ∀ t ∈ Ioc 0 T, t < (1 / 16) / (d j) ^ 2 → W j t = 0 :=
    fun j hj t ht => hW j hj t ⟨ht.1.le, ht.2⟩
  obtain ⟨hcont, hhold⟩ := hh W hT hT' hsupp hZ
  have hhold' : timeRegLrENorm T (2 * θ) ⊤ (fun t x =>
      if t = 0 then 0 else t ^ (-η / 2) • blockSum T W t x) ≤ ENNReal.ofReal (Ch * T ^ s) * Z := by
    change _ ≤ ENNReal.ofReal (Ch * T ^ ((α - 2 * (2 * θ)) / 2)) * Z at hhold
    rwa [show (α - 2 * (2 * θ)) / 2 = s from by dsimp [s]; ring] at hhold
  have hpt : Pt T η (blockSum T W) < ⊤ :=
    (hpw W hT hT').trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZ)
  let f := fun t x => L (paracontrolledContraction Q (blockSum T W t x) (v t x))
  have hf := paraDifference_contraction_integrable ϰ T Q L hT hη _ _
    (paraDifference_reconstruction_continuous ϰ T W hcont) hpt hv hvb
  have hN := (hw (f₁ := 0) (f₂ := f) hT hT' hB hLoss hq hp continuousOn_const hf).2
  have hprod := hy hT hT₁ hcont
    (hhold'.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZ)) hv hvb hX
  refine hN.trans ((mul_le_mul_right (hprod.trans (mul_le_mul_left
    (mul_le_mul_right hhold' _) _)) _).trans ?_)
  change ENNReal.ofReal (Cw * T ^ e) * (ENNReal.ofReal Cy * (ENNReal.ofReal (Ch * T ^ s) * Z) * X)
    ≤ ENNReal.ofReal (Cw * (Cy * Ch)) * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) * Z * X
  rw [ENNReal.ofReal_mul hCw.le, ENNReal.ofReal_mul hCh.le,
    ENNReal.ofReal_mul hCw.le, ENNReal.ofReal_mul hCy.le]
  have hhorizon : ENNReal.ofReal (T ^ e) * ENNReal.ofReal (T ^ s) ≤
      ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hT₁ htime)
  convert mul_le_mul_left hhorizon (ENNReal.ofReal Cw * ENNReal.ofReal Cy * ENNReal.ofReal Ch *
    Z * X) using 1 <;> ac_rfl

end ContractionEstimate

/-- Internal (B1–B4, L8139–8140 and L8174–8175). Finite data and block norms give the outer
Duhamel integrability guards for all four original paracontrolled forcings. -/
theorem localMap_paraRows_nlNorm_lt_top (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {ρ : ℝ → ℝ} (m : ℕ)
          (input : EnhancedAnsatz 𝔤 V) (W : ℕ → ℝ → Torus2 → Y),
          ρ ∈ mollifierClass → 0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (oneFormAct S.bracket) T B p' → IsCovHeatKernel (higgsAct S) T B p →
          VanishesEarly T (1 / 16) W →
          let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
          let g := D.ansatz.linear
          let K := yKernel q p
          let θ := thetaOf ϰ
          let cst := sigmaSq ρ (d m)⁻¹ + cRho ρ (d m)⁻¹
          let N := nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
          enhancedDataSize S B ϰ T D < ⊤ →
          solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) W < ⊤ →
          N (paraRowOne S B T θ (m + 1) g W K χ cst) < ⊤ ∧
          N (paraRowTwo S B T θ (m + 1) g W K χ cst) < ⊤ ∧
          N (paraRowThree S B T θ (m + 1) g W K χ cst) < ⊤ ∧
          N (paraRowFour S B T θ (m + 1) g W K χ) < ⊤ := by
  filter_upwards [paracontrolled_specific_one S, paracontrolled_specific_two S,
    paracontrolled_specific_three S, paracontrolled_specific_four S] with C₀ h₁ h₂ h₃ h₄
  filter_upwards [h₁, h₂, h₃, h₄] with ϰ h₁ h₂ h₃ h₄
  intro χ hχ
  obtain ⟨T₁, hT₁, hTmax, e₁⟩ := h₁ χ hχ
  obtain ⟨T₂, hT₂, _, e₂⟩ := h₂ χ hχ
  obtain ⟨T₃, hT₃, _, e₃⟩ := h₃ χ hχ
  obtain ⟨T₄, hT₄, _, e₄⟩ := h₄ χ hχ
  obtain ⟨C₁, _, e₁⟩ := e₁ (1 / 16) (by norm_num)
  obtain ⟨C₂, _, e₂⟩ := e₂ (1 / 16) (by norm_num)
  obtain ⟨C₃, _, e₃⟩ := e₃ (1 / 16) (by norm_num)
  obtain ⟨C₄, _, e₄⟩ := e₄ (1 / 16) (by norm_num)
  refine ⟨min (min T₁ T₂) (min T₃ T₄), by positivity,
    (min_le_left _ _).trans ((min_le_left _ _).trans hTmax), ?_⟩
  intro T A₀ B q p' p ρ m input W hρ hT hT₀ hB hLoss hq hp' hp hW D g K θ cst N hX hZ
  obtain ⟨⟨ht₁, ht₂⟩, ht₃, ht₄⟩ := (le_min_iff.mp hT₀).imp le_min_iff.mp le_min_iff.mp
  have hsupp : ∀ j, lowDyadicScale T ≤ d j → ∀ t ∈ Ioc 0 T,
      t < (1 / 16) / (d j) ^ 2 → W j t = 0 := fun j hj t ht => hW j hj t ⟨ht.1.le, ht.2⟩
  have hfin (C : ℝ) : ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
      solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) W *
      (enhancedDataSize S B ϰ T D) ^ 2 < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ENNReal.ofReal_lt_top) hZ) (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top hX.ne))
  exact ⟨(e₁ m input hρ hT ht₁ hB hLoss hq hp' hp hsupp).trans_lt (hfin C₁),
    (e₂ m input hρ hT ht₂ hB hLoss hq hp' hp hsupp).trans_lt (hfin C₂),
    (e₃ m input hρ hT ht₃ hB hLoss hq hp' hp hsupp).trans_lt (hfin C₃),
    (e₄ m input hρ hT ht₄ hB hLoss hq hp' hp hsupp).trans_lt (hfin C₄)⟩

/-- Internal (L7887–7895). For finite nonlinear norms, the outer Duhamel block commutes with
subtraction on the positive cylinder. The finite norms supply the two integrability guards. -/
theorem localMap_blockDuhamel_sub_eqOn_of_finite (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ)
    (F G : ℝ → Torus2 → Y)
    (hF : nlNorm (yAct S) B K χ T α η F < ⊤) (hG : nlNorm (yAct S) B K χ T α η G < ⊤) :
    ∀ j, lowDyadicScale T ≤ d j → ∀ t ∈ Ioc 0 T,
      blockDuhamel K χ (F - G) j t = (blockDuhamel K χ F - blockDuhamel K χ G) j t := by
  intro j hj t ht
  funext x
  have hFb := (nlNorm_le_iff K χ α η F).1 le_rfl j hj |>.trans_lt hF
  have hGb := (nlNorm_le_iff K χ α η G).1 le_rfl j hj |>.trans_lt hG
  have hFi := integrableOn_of_nlBlockNorm_ne_top hFb.ne t ht x
  have hGi := integrableOn_of_nlBlockNorm_ne_top hGb.ne t ht x
  simp only [blockDuhamel, dyadicDuhamel, Pi.sub_apply, map_sub]
  exact integral_sub hFi hGi

/-- Internal (L7887–7895, L10610). Transfer a forcing-difference bound to the difference of the
two outer Duhamel blocks after obtaining the original finite nonlinear norms. -/
theorem localMap_blockDuhamel_sub_solNorm_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ) (F G : ℝ → Torus2 → Y)
    (hF : nlNorm (yAct S) B K χ T α η F < ⊤) (hG : nlNorm (yAct S) B K χ T α η G < ⊤) :
    solNorm (yAct S) B T (α + 2) η (blockDuhamel K χ F - blockDuhamel K χ G) ≤
      nlNorm (yAct S) B K χ T α η (F - G) := by
  refine (solNorm_le_iff _ _ _).2 fun j hj => ?_
  refine le_trans ?_ ((nlNorm_le_iff K χ α η (F - G)).1 le_rfl j hj)
  rw [← solBlockNorm_congr_Ioc (α + 2) η (d j)
    (localMap_blockDuhamel_sub_eqOn_of_finite S B T α η K χ F G hF hG j hj)]
  by_cases h : nlBlockNorm (yAct S) B K χ T α η (d j) (F - G) = ⊤
  · rw [h]
    exact le_top
  · rw [nlBlockNorm_eq_of_integrableOn K χ α η _ (integrableOn_of_nlBlockNorm_ne_top h)]
    rfl

private theorem paraDifference_resonant_continuous (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T : ℝ) (Q : Bilin) (i l : Fin 2) {J : ℕ}
    (K K₀ : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ)
    (Wsum G F : ℝ → Torus2 → Y) (g : ℕ → ℝ → Torus2 → Y)
    (hθ : thetaOf ϰ ≤ 1 / 2) (hcap : ∀ j, J < j → g j = 0)
    (hW : ContinuousOn (Function.uncurry Wsum) (Ioc 0 T ×ˢ univ))
    (hrow : ∀ j, lowDyadicScale T ≤ d j →
      solBlockNorm (yAct S) B T 2 0 (d j) (dyadicDuhamel K χ (d j) F) < ⊤ ∧
      solBlockNorm (yAct S) B T 2 0 (d j) (dyadicDuhamel K₀ χ (d j) G) < ⊤)
    (hg : modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) g < ⊤) :
    let err := paracontrolledStructureError S B K K₀ χ Q i Wsum G F
    let dg := fun j t x => linDeriv S B g l j t x
    ContinuousOn (Function.uncurry (paracontrolledResonantTensor T (thetaOf ϰ) err dg))
      (Ioc 0 T ×ˢ univ) := by
  intro err dg
  have hcap' (j : ℕ) (hj : J < j) : dg j = 0 := by
    funext t x
    simp [dg, linDeriv, hcap j hj, covD, torusPartial]
  have heq := paracontrolledResonantTensor_eq_sum T (thetaOf ϰ) hθ err dg hcap'
  let s := paracontrolledResonantFinset T (thetaOf ϰ) J
  let f (a : ResonantPairs T (thetaOf ϰ)) (z : ℝ × Torus2) :=
    err a.1.1 z.1 z.2 ⊗ₜ[ℝ] dg a.1.2 z.1 z.2
  have heq' : Function.uncurry (paracontrolledResonantTensor T (thetaOf ϰ) err dg) =
      fun z => ∑ a ∈ s, f a z := funext fun z => heq z.1 z.2
  rw [heq']
  apply continuousOn_finsetSum s
  intro a _
  obtain ⟨hF, hG⟩ := hrow a.1.1 a.2.1
  have hb := (modSolNorm_le_iff (act := yAct S) (B := B) (T := T) ϰ
    (-kappaOf ϰ) g).1 le_rfl a.1.2 a.2.2.1
  have hb' : solBlockNorm (yAct S) B T (-kappaOf ϰ) 0 (d a.1.2) (g a.1.2) < ⊤ :=
    (le_self_add.trans hb).trans_lt hg
  have h₁ := (isParabolicC10On_of_solBlockNorm_ne_top hF.ne [] (by decide)).1
  have h₂ := (isParabolicC10On_of_solBlockNorm_ne_top hG.ne [some i] (by change 1 ≤ 10; decide)).1
  have h₃ := (isParabolicC10On_of_solBlockNorm_ne_top hb'.ne [some l] (by change 1 ≤ 10; decide)).1
  let A := Ioc (0 : ℝ) T ×ˢ (univ : Set Torus2)
  have hf : ContinuousOn (Function.uncurry (dyadicDuhamel K χ (d a.1.1) F)) A := h₁
  have hg₀ : ContinuousOn (fun z : ℝ × Torus2 => covD (yAct S) (B z.1) i
      (dyadicDuhamel K₀ χ (d a.1.1) G z.1) z.2) A := h₂
  have hright : ContinuousOn (Function.uncurry (dg a.1.2)) A := h₃
  have hcomp : ContinuousOn (fun z : ℝ × Torus2 => Q (Wsum z.1 z.2)
      (covD (yAct S) (B z.1) i (dyadicDuhamel K₀ χ (d a.1.1) G z.1) z.2)) A :=
    (Q.toContinuousBilinearMap.continuous.comp_continuousOn hW).clm_apply hg₀
  have herr : ContinuousOn (Function.uncurry (err a.1.1)) A := hf.sub hcomp
  exact TensorProduct.continuous_tmul.comp_continuousOn (herr.prodMk hright)

/-- Internal (L10435–10462). The resonant structure-error estimate permits independent linear
families on its two legs and applies to a whole linear difference in either slot. -/
theorem localMap_paraMixedStructure_le (S : YMHSetting n 𝔤 V) (Q : Bilin)
    (hQ : IsYEquivariant S Q) (L : Y₂ →ₗ[ℝ] Y) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧ ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          (J : ℕ) (i l : Fin 2) (W g g' : ℕ → ℝ → Torus2 → Y),
          0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (oneFormAct S.bracket) T B p' → IsCovHeatKernel (higgsAct S) T B p →
          VanishesEarly T (1 / 16) W → (∀ k, J < k → g' k = 0) →
          let θ := thetaOf ϰ
          let K := yKernel q p
          let K₀ := yKernel p' p
          let Z := solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) W
          let X := modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) (xStructureCappedBlocks g J)
          let X' := modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) g'
          Z < ⊤ → X < ⊤ → X' < ⊤ →
          let err := paracontrolledStructureError S B K K₀ χ Q i (blockSum T W)
            (linSum T J g) (xStructureLowSource S B T θ J Q i W g)
          nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ) (fun t x => L
              (paracontrolledResonantTensor T θ err (fun j s y => linDeriv S B g' l j s y) t x)) ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) * Z * X * X' := by
  filter_upwards [paracontrolled_structure_internal S, xStructure_duhamel_regular_of_bounded S,
    paracontrolled_weighted_schauder_inputs S] with C₀ hs hr hw
  filter_upwards [hs, hr, hw, paracontrolled_estimate_exponents, paracontrolled_resonant_majorant]
    with ϰ hs hr hw hexp hres
  obtain ⟨_, _, hθ, h2θ, h2θ', hgap, _, _, _, _, _, _, hη, _, _, _, he, _⟩ := hexp
  let η := -1 + reg1Of ϰ - kappaOf ϰ
  let θ := thetaOf ϰ
  let e := (lambdaOf ϰ - kappaOf ϰ) / 2 - deltaLossOf ϰ
  have he₀ : 0 ≤ e := by dsimp only [e]; linarith
  obtain ⟨_, _, hrec⟩ := xStructure_weighted_reconstruction_holder (yAct S)
    (η := η) h2θ h2θ' (by linarith : 2 * (2 * thetaOf ϰ) < 1 - reg1Of ϰ)
    (show 0 < (1 / 16 : ℝ) by norm_num)
  obtain ⟨Cr, hCr, hres⟩ := hres
  intro χ hχ
  obtain ⟨T₀, hT₀, hTmax, hs⟩ := hs χ hχ
  obtain ⟨Cs, hCs, hs⟩ := hs η le_rfl hη.le _ (by norm_num : 0 < (1 / 16 : ℝ)) Q hQ
  obtain ⟨Cw, hCw, hweight⟩ := hw χ hχ
  let F := L.toContinuousLinearMap
  let C := Cw * (‖F‖ * (Cr * Cs)) + 1
  refine ⟨T₀, hT₀, hTmax, C, by dsimp only [C]; positivity, ?_⟩
  intro T A₀ B q p' p J i l W g g' hT hT' hB hLoss hq hp' hp hW hcap θ' K K₀ Z X X' hZ hX hX' err
  have hTmax' := hT'.trans hTmax
  have hT₁ : T ≤ 1 := hTmax'.trans (by norm_num)
  have hsupp : ∀ j, lowDyadicScale T ≤ d j →
      ∀ t ∈ Ioc 0 T, t < (1 / 16) / (d j) ^ 2 → W j t = 0 :=
    fun j hj t ht => hW j hj t ⟨ht.1.le, ht.2⟩
  have hinputs := xStructure_capped_sources_regular S B J Q i W g
    (by norm_num : (0 : ℝ) < 1 / 16) hsupp hZ hX
  have hcont := paraDifference_reconstruction_continuous ϰ T W (hrec W hT hTmax' hsupp hZ).1
  let dg := fun j t x => linDeriv S B g' l j t x
  let v := paracontrolledResonantTensor T θ err dg
  let F₀ := xStructureLowSource S B T θ J Q i W g
  let G := linSum T J g
  have hrow (j : ℕ) (hj : lowDyadicScale T ≤ d j) :
      solBlockNorm (yAct S) B T 2 0 (d j) (dyadicDuhamel K χ (d j) F₀) < ⊤ ∧
      solBlockNorm (yAct S) B T 2 0 (d j) (dyadicDuhamel K₀ χ (d j) G) < ⊤ := by
    have hF := hr χ hχ (f := F₀) hT hTmax' hB hLoss hq hp' hp hj hinputs.2.2.2.1 hinputs.2.2.2.2
    have hG := hr χ hχ (f := G) hT hTmax' hB hLoss hq hp' hp hj hinputs.1.1 hinputs.1.2
    exact ⟨hF.2.1, hG.2.2.1⟩
  have hvc : ContinuousOn (Function.uncurry v) (Ioc 0 T ×ˢ univ) :=
    paraDifference_resonant_continuous S B ϰ T Q i l K K₀ χ (blockSum T W) G F₀ g'
      hθ.le hcap hcont hrow hX'
  let a := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  have hE (j : ℕ) (hj : lowDyadicScale T ≤ d j) :
      Pt T η (err j) ≤ ENNReal.ofReal Cs * a * Z * X * ENNReal.ofReal ((d j) ^ (-1 - 2 * θ)) := by
    refine (hs J hT hT' hB hLoss hq hp' hp hj hsupp i).trans_eq ?_
    change ENNReal.ofReal Cs * a * ENNReal.ofReal ((d j) ^ (-1 - 2 * θ)) * Z * X = _
    ac_rfl
  have hv := paraDifference_resonant_weighted_le S B ϰ T err g' l _ _ hE (hres T)
  let f := fun t x => F (v t x)
  have hf : ContinuousOn (Function.uncurry f) (Ioc 0 T ×ˢ univ) :=
    F.continuous.comp_continuousOn hvc
  have hn := (hweight (f₁ := f) (f₂ := 0) hT hTmax' hB hLoss hq hp hf (integrable_zero _ _ _)).1
  refine hn.trans ((mul_le_mul_right ((paraDifference_projection_pointwise ϰ T F v).trans
    (mul_le_mul_right hv _)) _).trans ?_)
  change ENNReal.ofReal (Cw * T ^ e) * (ENNReal.ofReal ‖F‖ * (ENNReal.ofReal Cr *
    (ENNReal.ofReal Cs * a * Z * X) * X')) ≤ ENNReal.ofReal C * a * Z * X * X'
  have hor : ENNReal.ofReal (Cw * T ^ e) ≤ ENNReal.ofReal Cw :=
    ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hCw.le (Real.rpow_le_one hT.le hT₁ he₀))
  refine (mul_le_mul_left hor _).trans ?_
  calc
    _ = ENNReal.ofReal (Cw * (‖F‖ * (Cr * Cs))) * a * Z * X * X' := by
      rw [ENNReal.ofReal_mul hCw.le, ENNReal.ofReal_mul F.opNorm_nonneg, ENNReal.ofReal_mul hCr.le]
      ac_rfl
    _ ≤ _ := by
      exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)) _) _) _) _

private theorem paraDifference_square_le {v a : ℝ≥0∞} (h : v ^ (1 / 2 : ℝ) ≤ a) : v ≤ a ^ 2 := by
  have hs := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
  rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.rpow_two] at hs

private theorem paraDifference_root_bound {v a b dist : ℝ≥0∞}
    (hv : v ≤ a ^ 2 + b ^ 2) (hd : v ^ (1 / 2 : ℝ) ≤ dist) : v ≤ (a + b) * dist := by
  have hsum : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
    simp only [pow_two, add_mul, mul_add]
    exact add_le_add (le_self_add) (le_add_self)
  have hroot := ENNReal.rpow_le_rpow (hv.trans hsum) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one] at hroot
  calc
    v = v ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ) := by
      rw [← pow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    _ ≤ (a + b) * dist := mul_le_mul' hroot hd

private theorem paraDifference_quadratic_roots (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T : ℝ) (D : EnhancedData 𝔤 V) :
    let α := 1 - 2 * kappaOf ϰ
    let ξ := enhancedDataSize S B ϰ T D
    solNorm (oneFormAct S.bracket) B T α 0 D.ansatz.quadraticConn ^ (1 / 2 : ℝ) ≤ ξ ∧
    solNorm (oneFormAct S.bracket) B T α 0 D.ansatz.quadraticHiggsCurrent ^ (1 / 2 : ℝ) ≤ ξ ∧
    solNorm (higgsAct S) B T α 0 D.ansatz.quadraticMixed ^ (1 / 2 : ℝ) ≤ ξ := by
  dsimp only [enhancedDataSize]
  exact ⟨le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
      (le_self_add.trans (le_self_add.trans le_self_add))))),
    le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
      (le_self_add.trans le_self_add)))),
    le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))⟩

private theorem paraDifference_time_root (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T : ℝ) (D : EnhancedData 𝔤 V) (i l : Fin 2) :
    timeRegLrENorm T (-thetaOf ϰ) (ENNReal.ofReal (rOf ϰ)) (D.paracontrolled i l) ^
      (1 / 2 : ℝ) ≤ enhancedDataSize S B ϰ T D := by
  let N (i' l' : Fin 2) :=
    timeRegLrENorm T (-thetaOf ϰ) (ENNReal.ofReal (rOf ϰ)) (D.paracontrolled i' l')
  have hrow : N i l ≤ ∑ l', N i l' :=
    Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ l)
  have hcol : (∑ l', N i l') ≤ ∑ i', ∑ l', N i' l' :=
    Finset.single_le_sum (f := fun i' => ∑ l', N i' l') (fun _ _ => zero_le) (Finset.mem_univ i)
  exact (ENNReal.rpow_le_rpow (hrow.trans hcol) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    (show (∑ i', ∑ l', N i' l') ^ (1 / 2 : ℝ) ≤ enhancedDataSize S B ϰ T D from
      le_add_self.trans (le_self_add.trans le_self_add))

omit [FiniteDimensional ℝ 𝔤] in
private theorem paraDifference_solNorm_sub_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ) (f g : ℕ → ℝ → Torus2 → E) :
    solNorm act B T α η (f - g) ≤ solNorm act B T α η f + solNorm act B T α η g := by
  refine (solNorm_le_iff α η (f - g)).2 fun j hj => ?_
  exact (solBlockNorm_sub_le α η (d j) (f j) (g j)).trans
    (add_le_add ((solNorm_le_iff α η f).1 le_rfl j hj) ((solNorm_le_iff α η g).1 le_rfl j hj))

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem paraDifference_timeNorm_sub_le {T a : ℝ} {r : ℝ≥0∞} (hr : 1 ≤ r)
    (f g : ℝ → Torus2 → Y ⊗[ℝ] Y) :
    timeRegLrENorm T a r (f - g) ≤ timeRegLrENorm T a r f + timeRegLrENorm T a r g := by
  have hn : timeRegLrENorm T a r (-g) = timeRegLrENorm T a r g := by
    simpa using timeRegLrENorm_smul T a r (-1 : ℝ) g
  simpa only [sub_eq_add_neg, hn] using timeRegLrENorm_add_le T a hr f (-g)

/-- Internal (L9327–9349). The linear difference is bounded by the data distance. The quadratic
and paracontrolled differences are bounded by the distance times the sum of the packet sizes. -/
theorem localMap_paraDataDifference_norms (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T : ℝ) (D D' : EnhancedData 𝔤 V)
    (hr : 1 ≤ ENNReal.ofReal (rOf ϰ)) :
    let α := 1 - 2 * kappaOf ϰ
    let ξ := enhancedDataSize S B ϰ T D
    let ξ' := enhancedDataSize S B ϰ T D'
    let dist := enhancedDataDistance S B ϰ T D D'
    let A := oneFormAct S.bracket
    let H := higgsAct S
    modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) (D.ansatz.linear - D'.ansatz.linear) ≤ dist ∧
    solNorm A B T α 0 (D.ansatz.quadraticConn - D'.ansatz.quadraticConn) ≤ (ξ + ξ') * dist ∧
    solNorm A B T α 0 (D.ansatz.quadraticHiggsCurrent - D'.ansatz.quadraticHiggsCurrent) ≤
      (ξ + ξ') * dist ∧
    solNorm H B T α 0 (D.ansatz.quadraticMixed - D'.ansatz.quadraticMixed) ≤ (ξ + ξ') * dist ∧
    ∀ i l : Fin 2, timeRegLrENorm T (-thetaOf ϰ) (ENNReal.ofReal (rOf ϰ))
      (D.paracontrolled i l - D'.paracontrolled i l) ≤ (ξ + ξ') * dist := by
  intro α ξ ξ' dist A H
  let Δ : EnhancedData 𝔤 V :=
    { ansatz :=
        { linearConn := D.ansatz.linearConn - D'.ansatz.linearConn
          linearHiggs := D.ansatz.linearHiggs - D'.ansatz.linearHiggs
          quadraticConn := D.ansatz.quadraticConn - D'.ansatz.quadraticConn
          quadraticHiggsCurrent := D.ansatz.quadraticHiggsCurrent - D'.ansatz.quadraticHiggsCurrent
          quadraticMixed := D.ansatz.quadraticMixed - D'.ansatz.quadraticMixed }
      derivative :=
        { connBracket := D.derivative.connBracket - D'.derivative.connBracket
          higgsCurrentBracket :=
            D.derivative.higgsCurrentBracket - D'.derivative.higgsCurrentBracket
          mixedCurrent := D.derivative.mixedCurrent - D'.derivative.mixedCurrent
          connHiggs := D.derivative.connHiggs - D'.derivative.connHiggs
          higgsCurrentHiggs := D.derivative.higgsCurrentHiggs - D'.derivative.higgsCurrentHiggs
          divConnMixed := D.derivative.divConnMixed - D'.derivative.divConnMixed }
      paracontrolled := D.paracontrolled - D'.paracontrolled
      powerTwo := D.powerTwo - D'.powerTwo
      powerThree := D.powerThree - D'.powerThree }
  obtain ⟨hc, hh, hm⟩ := paraDifference_quadratic_roots S B ϰ T D
  obtain ⟨hc', hh', hm'⟩ := paraDifference_quadratic_roots S B ϰ T D'
  obtain ⟨hcd, hhd, hmd⟩ := paraDifference_quadratic_roots S B ϰ T Δ
  have hlin : Δ.ansatz.linear = D.ansatz.linear - D'.ansatz.linear := by
    funext j t x
    simp only [Δ, EnhancedAnsatz.linear, Pi.sub_apply, map_sub, sub_add_sub_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hlin]
    exact (enhancedDataSize_linear_and_para_le S B ϰ T Δ 0 0).1
  · apply paraDifference_root_bound _ hcd
    exact (paraDifference_solNorm_sub_le A B T α 0 _ _).trans
      (add_le_add (paraDifference_square_le hc) (paraDifference_square_le hc'))
  · apply paraDifference_root_bound _ hhd
    exact (paraDifference_solNorm_sub_le A B T α 0 _ _).trans
      (add_le_add (paraDifference_square_le hh) (paraDifference_square_le hh'))
  · apply paraDifference_root_bound _ hmd
    exact (paraDifference_solNorm_sub_le H B T α 0 _ _).trans
      (add_le_add (paraDifference_square_le hm) (paraDifference_square_le hm'))
  · intro i l
    apply paraDifference_root_bound _ (paraDifference_time_root S B ϰ T Δ i l)
    exact (paraDifference_timeNorm_sub_le hr _ _).trans
      (add_le_add (enhancedDataSize_linear_and_para_le S B ϰ T D i l).2
        (enhancedDataSize_linear_and_para_le S B ϰ T D' i l).2)

/-- Internal (L10462–10482, L10610). The projected contraction with the difference of two
complete paracontrolled entries is controlled by the sealed data distance. -/
theorem localMap_paraContraction_entryDifference_le (S : YMHSetting n 𝔤 V)
    (Q : Bilin) (L : Y₂ →ₗ[ℝ] Y) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          (ρ : ℝ → ℝ) (m m' : ℕ) (input input' : EnhancedAnsatz 𝔤 V)
          (W : ℕ → ℝ → Torus2 → Y) (i l : Fin 2),
          0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (oneFormAct S.bracket) T B p' → IsCovHeatKernel (higgsAct S) T B p →
          VanishesEarly T (1 / 16) W →
          let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
          let D' := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m' input'
          let X := enhancedDataSize S B ϰ T D
          let X' := enhancedDataSize S B ϰ T D'
          let Z := solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) W
          X < ⊤ → X' < ⊤ → Z < ⊤ →
          nlNorm (yAct S) B (yKernel q p) χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
            (fun t x => L (paracontrolledContraction Q (blockSum T W t x)
              ((D.paracontrolled i l - D'.paracontrolled i l) t x))) ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) * Z *
              ((X + X') * enhancedDataDistance S B ϰ T D D') := by
  filter_upwards [localMap_paraContraction_le S Q L, xStructure_duhamel_regular_of_bounded S]
    with C₀ hc hr
  filter_upwards [hc, hr, paracontrolled_estimate_exponents] with ϰ hc hr hparams
  obtain ⟨_, _, hθ, _, _, _, hr', _⟩ := hparams
  have hr₁ : 1 ≤ ENNReal.ofReal (rOf ϰ) := ENNReal.one_le_ofReal.mpr hr'
  intro χ hχ
  obtain ⟨C, hC, hc⟩ := hc χ hχ
  refine ⟨C, hC, ?_⟩
  intro T A₀ B q p' p ρ m m' input input' W i l hT hT' hB hLoss hq hp' hp hW D D' X X' Z hX hX' hZ
  have hsupp : ∀ j, lowDyadicScale T ≤ d j →
      ∀ t ∈ Ioc 0 T, t < (1 / 16) / (d j) ^ 2 → W j t = 0 :=
    fun j hj t ht => hW j hj t ⟨ht.1.le, ht.2⟩
  let K₀ := yKernel p' p
  have hregular (b : ℕ) (packet : EnhancedAnsatz 𝔤 V) :
      let D₀ := makeEnhancedData S B ϰ T K₀ χ ρ b packet
      enhancedDataSize S B ϰ T D₀ < ⊤ →
      ContinuousOn (Function.uncurry (D₀.paracontrolled i l)) (Ioc 0 T ×ˢ univ) ∧
        ∃ U : ℝ, ∀ t ∈ Ioc 0 T, ∀ x, ‖D₀.paracontrolled i l t x‖ ≤ U := by
    intro D₀ hfin
    let g := D₀.ansatz.linear
    let G := linSum T (b + 1) g
    have hg : modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) g < ⊤ :=
      (enhancedDataSize_linear_and_para_le S B ϰ T D₀ i l).1.trans_lt hfin
    have hgcap := (makeEnhancedData_linear_cap S B ϰ T K₀ χ ρ b packet).2
    have hgc : modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) (xStructureCappedBlocks g (b + 1)) < ⊤ := by
      change xStructureCappedBlocks g (b + 1) = g at hgcap
      rwa [hgcap]
    have hG := (xStructure_capped_sources_regular S B (b + 1) Q i W g
      (by norm_num : 0 < (1 / 16 : ℝ)) hsupp hZ hgc).1
    refine paracontrolled_para_regular S B K₀ χ ρ ϰ T b packet i l hθ.le hfin (fun j _ hj => ?_)
    exact (hr χ hχ (f := G) hT hT' hB hLoss hq hp' hp hj hG.1 hG.2).2.2.1
  obtain ⟨hV, U, hU⟩ := hregular m input hX
  obtain ⟨hV', U', hU'⟩ := hregular m' input' hX'
  let v := D.paracontrolled i l - D'.paracontrolled i l
  have hvb : ∃ U₀ : ℝ, ∀ t ∈ Ioc 0 T, ∀ x, ‖v t x‖ ≤ U₀ :=
    ⟨U + U', fun t ht x => (norm_sub_le _ _).trans (add_le_add (hU t ht x) (hU' t ht x))⟩
  have hVn := (enhancedDataSize_linear_and_para_le S B ϰ T D i l).2.trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top hX.ne))
  have hVn' := (enhancedDataSize_linear_and_para_le S B ϰ T D' i l).2.trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top hX'.ne))
  have hvfin := (paraDifference_timeNorm_sub_le hr₁ (D.paracontrolled i l)
    (D'.paracontrolled i l)).trans_lt (ENNReal.add_lt_top.mpr ⟨hVn, hVn'⟩)
  have hdist := (localMap_paraDataDifference_norms S B ϰ T D D' hr₁).2.2.2.2 i l
  exact (hc W v hT hT' hB hLoss hq hp hW (hV.sub hV') hvb hZ hvfin).trans
    (mul_le_mul_right hdist _)

omit [FiniteDimensional ℝ 𝔤] in
private theorem paraDifference_component_block_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T α β : ℝ} (f : ℕ → ℝ → Torus2 → E)
    {b : ℝ≥0∞} {j : ℕ} (hα : α ≤ β) (hj : lowDyadicScale T ≤ d j)
    (hf : solNorm act B T β 0 f ≤ b) : solBlockNorm act B T α 0 (d j) (f j) ≤ b :=
  (solBlockNorm_mono_alpha 0 (d j) (f j) hα (one_le_pow₀ (by norm_num))).trans
    ((solNorm_le_iff β 0 f).1 hf j hj)

/-- Internal (L10601–10602, L10610). Only the quadratic blocks change in `W` when the
deterministic blocks and the unknown are held fixed. -/
theorem localMap_paraW_dataDifference_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T α η : ℝ) (D D' : EnhancedData 𝔤 V)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V) (u : LocalUnknowns 𝔤 V)
    (hr : 1 ≤ ENNReal.ofReal (rOf ϰ)) (hT : 0 < T) (hα : α ≤ 1 - 2 * kappaOf ϰ) (hη : η ≤ 0) :
    let ξ := enhancedDataSize S B ϰ T D
    let ξ' := enhancedDataSize S B ϰ T D'
    let dist := enhancedDataDistance S B ϰ T D D'
    solNorm (yAct S) B T α η (localW Sd hd D u - localW Sd hd D' u) ≤
      3 * ENNReal.ofReal (T ^ (-η / 2)) * ((ξ + ξ') * dist) := by
  intro ξ ξ' dist
  obtain ⟨_, hc, hh, hm, _⟩ := localMap_paraDataDifference_norms S B ϰ T D D' hr
  let fc := D.ansatz.quadraticConn - D'.ansatz.quadraticConn
  let fh := D.ansatz.quadraticHiggsCurrent - D'.ansatz.quadraticHiggsCurrent
  let fm := D.ansatz.quadraticMixed - D'.ansatz.quadraticMixed
  have hW : localW Sd hd D u - localW Sd hd D' u =
      fun j t x => yInl (fc j t x + fh j t x) + yInr (fm j t x) := by
    funext j t x
    simp only [localW, localRemY, fc, fh, fm, Pi.sub_apply, map_sub, map_add]
    abel
  rw [hW]
  refine (solNorm_le_rpow_mul_of_eta_le hT hη α _).trans ?_
  let b := (ξ + ξ') * dist
  have hblock : solNorm (yAct S) B T α 0
      (fun j t x => yInl (fc j t x + fh j t x) + yInr (fm j t x)) ≤ b + b + b := by
    refine (solNorm_le_iff α 0 _).2 fun j hj => ?_
    let C : ℝ → Torus2 → Y := fun t x => yInl (fc j t x + fh j t x)
    let H : ℝ → Torus2 → Y := fun t x => yInr (fm j t x)
    change solBlockNorm (yAct S) B T α 0 (d j) (C + H) ≤ _
    refine (solBlockNorm_add_le α 0 (d j) C H).trans ?_
    dsimp only [C, H]
    rw [solBlockNorm_yInl, solBlockNorm_yInr]
    have hcb := paraDifference_component_block_le (oneFormAct S.bracket) B fc hα hj hc
    have hhb := paraDifference_component_block_le (oneFormAct S.bracket) B fh hα hj hh
    have hmb := paraDifference_component_block_le (higgsAct S) B fm hα hj hm
    exact add_le_add ((solBlockNorm_add_le (act := oneFormAct S.bracket) (B := B) (T := T)
      α 0 (d j) (fc j) (fh j)).trans (add_le_add hcb hhb)) hmb
  refine (mul_le_mul_right hblock _).trans_eq ?_
  rw [zero_sub]
  rw [← two_mul, ← add_one_mul, show (2 : ℝ≥0∞) + 1 = 3 by norm_num]
  dsimp only [b]
  ac_rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem paraDifference_resonant_sub (T θ : ℝ) {J : ℕ} (hθ : θ ≤ 1 / 2)
    (e e' g g' : ℕ → ℝ → Torus2 → Y)
    (hg : ∀ j, J < j → g j = 0) (hg' : ∀ j, J < j → g' j = 0) (t : ℝ) (x : Torus2) :
    paracontrolledResonantTensor T θ e g t x - paracontrolledResonantTensor T θ e' g' t x =
      paracontrolledResonantTensor T θ (e - e') g t x +
        paracontrolledResonantTensor T θ e' (g - g') t x := by
  have hsub : ∀ j, J < j → (g - g') j = 0 := by
    intro j hj
    simp [hg j hj, hg' j hj]
  rw [paracontrolledResonantTensor_eq_sum T θ hθ e g hg,
    paracontrolledResonantTensor_eq_sum T θ hθ e' g' hg',
    paracontrolledResonantTensor_eq_sum T θ hθ (e - e') g hg,
    paracontrolledResonantTensor_eq_sum T θ hθ e' (g - g') hsub]
  simp only [Pi.sub_apply, TensorProduct.sub_tmul, TensorProduct.tmul_sub, Finset.sum_sub_distrib]
  abel

private theorem paraDifference_source_split (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (K K₀ : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    (χ ρ : ℝ → ℝ) (ϰ T : ℝ) (hθ : thetaOf ϰ ≤ 1 / 2) (m : ℕ)
    (input : EnhancedAnsatz 𝔤 V) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (i l : Fin 2)
    (W : ℕ → ℝ → Torus2 → Y) (t : ℝ) (x : Torus2) :
    let D := makeEnhancedData S B ϰ T K₀ χ ρ m input
    let θ := thetaOf ϰ
    let g := D.ansatz.linear
    let dg := fun j s y => linDeriv S B g l j s y
    let F := xStructureLowSource S B T θ (m + 1) Q i W g
    let G := linSum T (m + 1) g
    let U := blockSum T W
    let e := paracontrolledStructureError S B K K₀ χ Q i U G F
    paracontrolledEstimateSource S B K K₀ χ ρ ϰ T m input Q i l W t x =
      paracontrolledResonantTensor T θ e dg t x +
        paracontrolledContraction Q (U t x) (D.paracontrolled i l t x) := by
  intro D θ g dg F G U e
  have hcap (k : ℕ) (hk : m + 1 < k) : dg k = 0 := by
    funext s y
    simp [dg, linDeriv, g, D, makeEnhancedData, EnhancedAnsatz.linear, hk.not_ge, covD,
      torusPartial]
  let c := if i = l then (sigmaSq ρ (d m)⁻¹ + cRho ρ (d m)⁻¹) / 4 else 0
  let v₁ := fun j => dyadicDuhamel K χ (d j) F
  let v₂ := fun j s y => covD (yAct S) (B s) i (dyadicDuhamel K₀ χ (d j) G s) y
  change paracontrolledRawTensor T θ c Q U v₁ dg t x = _
  exact paracontrolled_resonant_split T θ c Q U v₁ v₂ dg hθ hcap t x

/-- Internal (L10431–10461 and L10610). Subtract the two A-028 tensor sources using the whole
paracontrolled entry in the covariance contraction. Both right resonant legs are capped. -/
theorem localMap_paracontrolledSource_sub_eq (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (K K₀ : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    (χ ρ : ℝ → ℝ) (ϰ T : ℝ) (hθ : thetaOf ϰ ≤ 1 / 2) (m m' : ℕ)
    (input input' : EnhancedAnsatz 𝔤 V) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (i l : Fin 2)
    (W W' : ℕ → ℝ → Torus2 → Y) (t : ℝ) (x : Torus2) :
    let D := makeEnhancedData S B ϰ T K₀ χ ρ m input
    let D' := makeEnhancedData S B ϰ T K₀ χ ρ m' input'
    let θ := thetaOf ϰ
    let g := D.ansatz.linear
    let g' := D'.ansatz.linear
    let e := paracontrolledStructureError S B K K₀ χ Q i (blockSum T W)
      (linSum T (m + 1) g) (xStructureLowSource S B T θ (m + 1) Q i W g)
    let e' := paracontrolledStructureError S B K K₀ χ Q i (blockSum T W')
      (linSum T (m' + 1) g') (xStructureLowSource S B T θ (m' + 1) Q i W' g')
    let dg j s y := linDeriv S B g l j s y
    let dg' j s y := linDeriv S B g' l j s y
    let U := blockSum T W t x
    let U' := blockSum T W' t x
    let p := D.paracontrolled i l t x
    let p' := D'.paracontrolled i l t x
    paracontrolledEstimateSource S B K K₀ χ ρ ϰ T m input Q i l W t x -
      paracontrolledEstimateSource S B K K₀ χ ρ ϰ T m' input' Q i l W' t x =
      paracontrolledResonantTensor T θ (e - e') dg t x +
        paracontrolledResonantTensor T θ e' (dg - dg') t x +
        paracontrolledContraction Q (U - U') p + paracontrolledContraction Q U' (p - p') := by
  intro D D' θ g g' e e' dg dg' U U' p p'
  have hcap (k : ℕ) (hk : m + 1 < k) : dg k = 0 := by
    funext s y
    simp [dg, linDeriv, g, D, makeEnhancedData, EnhancedAnsatz.linear, hk.not_ge, covD,
      torusPartial]
  have hcap' (k : ℕ) (hk : m' + 1 < k) : dg' k = 0 := by
    funext s y
    simp [dg', linDeriv, g', D', makeEnhancedData, EnhancedAnsatz.linear, hk.not_ge, covD,
      torusPartial]
  have h₁ : paracontrolledEstimateSource S B K K₀ χ ρ ϰ T m input Q i l W t x =
      paracontrolledResonantTensor T θ e dg t x + paracontrolledContraction Q U p :=
    paraDifference_source_split S B K K₀ χ ρ ϰ T hθ m input Q i l W t x
  have h₂ : paracontrolledEstimateSource S B K K₀ χ ρ ϰ T m' input' Q i l W' t x =
      paracontrolledResonantTensor T θ e' dg' t x + paracontrolledContraction Q U' p' :=
    paraDifference_source_split S B K K₀ χ ρ ϰ T hθ m' input' Q i l W' t x
  rw [h₁, h₂, ← paraDifference_resonant_sub T θ (J := max (m + 1) (m' + 1)) hθ e e' dg dg'
    (fun j hj => hcap j ((le_max_left _ _).trans_lt hj))
    (fun j hj => hcap' j ((le_max_right _ _).trans_lt hj)) t x]
  simp only [map_sub, LinearMap.sub_apply]
  abel

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem paraDifference_solNorm_eqOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T α η : ℝ} {f g : ℕ → ℝ → Torus2 → E}
    (h : solNorm act B T α η (f - g) = 0) {j : ℕ} (hj : lowDyadicScale T ≤ d j)
    {t : ℝ} (ht : t ∈ Ioc 0 T) : f j t = g j t :=
  sub_eq_zero.mp (eq_zero_of_solNorm_eq_zero h hj t ht)

private theorem paraDifference_agreeOn (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T : ℝ) (D D' : EnhancedData 𝔤 V)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (u : LocalUnknowns 𝔤 V) (hr : 1 ≤ ENNReal.ofReal (rOf ϰ))
    (h0 : enhancedDataDistance S B ϰ T D D' = 0) :
    ∀ j, lowDyadicScale T ≤ d j → ∀ t ∈ Ioc 0 T,
      D.ansatz.linear j t = D'.ansatz.linear j t ∧
        localW Sd hd D u j t = localW Sd hd D' u j t := by
  have h := localMap_paraDataDifference_norms S B ϰ T D D' hr
  dsimp only at h
  obtain ⟨hg, hc, hh, hm, _⟩ := h
  rw [h0] at hg hc hh hm
  simp only [mul_zero, nonpos_iff_eq_zero] at hg hc hh hm
  intro j hj t ht
  constructor
  · let g := D.ansatz.linear - D'.ansatz.linear
    have hb := (modSolNorm_le_iff (act := yAct S) (B := B) (T := T) ϰ
      (-kappaOf ϰ) g).1 hg.le j hj
    have hs : solBlockNorm (yAct S) B T (-kappaOf ϰ) 0 (d j) (g j) = 0 :=
      le_antisymm (le_self_add.trans hb) zero_le
    exact sub_eq_zero.mp (eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B (by positivity)
      (g j) hs t ht).1
  · have hqc := paraDifference_solNorm_eqOn hc hj ht
    have hqh := paraDifference_solNorm_eqOn hh hj ht
    have hqm := paraDifference_solNorm_eqOn hm hj ht
    funext x
    simp only [localW, localRemY, congrFun hqc x, congrFun hqh x, congrFun hqm x]

private theorem paraDifference_capped_sum_eq {E : Type*} [AddCommMonoid E] {T : ℝ} {J J' : ℕ}
    (f f' : ℕ → E) (heq : ∀ j, lowDyadicScale T ≤ d j → f j = f' j)
    (hcap : ∀ j, J < j → f j = 0) (hcap' : ∀ j, J' < j → f' j = 0) :
    ∑ j ∈ cappedScales T J, f j = ∑ j ∈ cappedScales T J', f' j := by
  have enlarge (K : ℕ) (hK : K ≤ max J J') (a : ℕ → E) (ha : ∀ j, K < j → a j = 0) :
      ∑ j ∈ cappedScales T K, a j = ∑ j ∈ cappedScales T (max J J'), a j := by
    refine Finset.sum_subset ?_ ?_
    · intro j hj
      simp only [cappedScales, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hj ⊢
      exact ⟨hj.1.trans hK, hj.2⟩
    · intro j hj hn
      simp only [cappedScales, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hj hn
      exact ha j (lt_of_not_ge fun h => hn ⟨h, hj.2⟩)
  rw [enlarge J (le_max_left _ _) f hcap, enlarge J' (le_max_right _ _) f' hcap']
  exact Finset.sum_congr rfl fun j hj => heq j (Finset.mem_filter.mp hj).2

/-- Internal (L10390–10439). Extending the cap of an already capped linear input leaves both
sources in the structure error unchanged. -/
theorem localMap_paraStructure_cap_eq (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T θ : ℝ) (K K₀ : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    (χ : ℝ → ℝ) (Q : Bilin) (i : Fin 2) (W g : ℕ → ℝ → Torus2 → Y) {J J' : ℕ}
    (hJ : J ≤ J') (hg : ∀ j, J < j → g j = 0) :
    paracontrolledStructureError S B K K₀ χ Q i (blockSum T W) (linSum T J g)
        (xStructureLowSource S B T θ J Q i W g) =
      paracontrolledStructureError S B K K₀ χ Q i (blockSum T W) (linSum T J' g)
        (xStructureLowSource S B T θ J' Q i W g) := by
  have hG : linSum T J g = linSum T J' g := by
    funext t x
    exact paraDifference_capped_sum_eq (fun j => g j t x) (fun j => g j t x)
      (fun _ _ => rfl) (fun j h => by simp [hg j h])
      (fun j h => by simp [hg j (hJ.trans_lt h)])
  have hF : xStructureLowSource S B T θ J Q i W g = xStructureLowSource S B T θ J' Q i W g := by
    funext t x
    let f := fun j => ∑ k ∈ lowScales T θ j, Q (W k t x) (linDeriv S B g i j t x)
    have hf (j : ℕ) (h : J < j) : f j = 0 := by
      simp [f, linDeriv, hg j h, covD, torusPartial]
    exact paraDifference_capped_sum_eq f f (fun _ _ => rfl) hf (fun j h => hf j (hJ.trans_lt h))
  rw [hG, hF]

private theorem paraDifference_covD_sub (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    (u v : Torus2 → Y) (hu : Differentiable ℝ (u ∘ torusProj))
    (hv : Differentiable ℝ (v ∘ torusProj)) (i : Fin 2) (x : Torus2) :
    covD (yAct S) A i (u - v) x = covD (yAct S) A i u x - covD (yAct S) A i v x := by
  have h := covD_add_of_differentiable (yAct S) A (u := u - v) (v := v) (hu.sub hv) hv i x
  change covD (yAct S) A i (u - v + v) x = _ at h
  rwa [sub_add_cancel, eq_comm, ← eq_sub_iff_add_eq] at h

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem paraDifference_dyadicDuhamel_sub (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    (χ : ℝ → ℝ) (N : ℝ) (F G : ℝ → Torus2 → Y) (t : ℝ) (x : Torus2)
    (hF : IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ N t x z.1 z.2 (F z.1 z.2))
      (Ioo 0 t ×ˢ univ))
    (hG : IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ N t x z.1 z.2 (G z.1 z.2))
      (Ioo 0 t ×ˢ univ)) :
    dyadicDuhamel K χ N (F - G) t x = dyadicDuhamel K χ N F t x - dyadicDuhamel K χ N G t x := by
  simp only [dyadicDuhamel, Pi.sub_apply, map_sub]
  exact integral_sub hF hG

/-- Internal (L10390–10439). On the positive cylinder the difference of two structure errors
at a common cap splits into the two bilinear differences. The single-packet regularity
theorems supply the guards for the Duhamel integrals and the reconstructed series. -/
theorem localMap_paraStructure_sub_eqOn (S : YMHSetting n 𝔤 V) (Q : Bilin) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
        {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
        {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
        (J : ℕ) (i : Fin 2) (W W' g g' : ℕ → ℝ → Torus2 → Y),
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
        IsCovHeatKernelCurv S S.bracket T B q →
        IsCovHeatKernel (oneFormAct S.bracket) T B p' → IsCovHeatKernel (higgsAct S) T B p →
        VanishesEarly T (1 / 16) W → VanishesEarly T (1 / 16) W' →
        let Z := solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ)
        let X := fun f => modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) (xStructureCappedBlocks f J)
        Z W < ⊤ → Z W' < ⊤ → X g < ⊤ → X g' < ⊤ →
        let E := fun U f => paracontrolledStructureError S B (yKernel q p) (yKernel p' p) χ Q i
          (blockSum T U) (linSum T J f) (xStructureLowSource S B T (thetaOf ϰ) J Q i U f)
        ∀ j, lowDyadicScale T ≤ d j → ∀ t ∈ Ioc 0 T, ∀ x,
          E W g j t x - E W' g' j t x = E (W - W') g j t x + E W' (g - g') j t x := by
  filter_upwards [xStructure_duhamel_regular_of_bounded S] with C₀ hr
  filter_upwards [hr, paracontrolled_estimate_exponents] with ϰ hr he
  obtain ⟨_, _, _, _, _, hgap, _⟩ := he
  intro χ hχ T A₀ B q p' p J i W W' g g' hT hT' hB hLoss hq hp' hp hW hW' Z X hz hz' hX hX'
    E j hj t ht x
  let K := yKernel q p
  let K₀ := yKernel p' p
  let F := xStructureLowSource S B T (thetaOf ϰ) J Q i
  let G := linSum (𝔤 := 𝔤) (V := V) T J
  have sources (U f : ℕ → ℝ → Torus2 → Y) (hU : VanishesEarly T (1 / 16) U)
      (hzu : Z U < ⊤) (hxf : X f < ⊤) :=
    xStructure_capped_sources_regular S B J Q i U f (by norm_num : 0 < (1 / 16 : ℝ))
      (fun k hk s hs => hU k hk s ⟨hs.1.le, hs.2⟩) hzu hxf
  have hrows (U f : ℕ → ℝ → Torus2 → Y) (hU : VanishesEarly T (1 / 16) U)
      (hzu : Z U < ⊤) (hxf : X f < ⊤) := by
    have hsrc := sources U f hU hzu hxf
    exact hr χ hχ (f := F U f) hT hT' hB hLoss hq hp' hp hj hsrc.2.2.2.1 hsrc.2.2.2.2
  have h₁ := (hrows W g hW hz hX).1 t ht x |>.1
  have h₂ := (hrows W' g hW' hz' hX).1 t ht x |>.1
  have h₃ := (hrows W' g' hW' hz' hX').1 t ht x |>.1
  have hFG (f : ℕ → ℝ → Torus2 → Y) (hxf : X f < ⊤) := by
    have hsrc := (sources W f hW hz hxf).1
    exact hr χ hχ (f := G f) hT hT' hB hLoss hq hp' hp hj hsrc.1 hsrc.2
  have hG := hFG g hX
  have hG' := hFG g' hX'
  have hslice (f : ℕ → ℝ → Torus2 → Y) (hf : X f < ⊤) (k : ℕ) (hk : k ∈ cappedScales T J)
      (s : ℝ) (hs : s ∈ Ioc 0 T) : Differentiable ℝ (f k s ∘ torusProj) := by
    obtain ⟨hkc, hkad⟩ := Finset.mem_filter.mp hk
    have hle : k ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hkc)
    have hb' := (modSolNorm_le_iff (act := yAct S) (B := B) (T := T) ϰ
      (-kappaOf ϰ) (xStructureCappedBlocks f J)).1 le_rfl k hkad
    rw [xStructureCappedBlocks, ite_eq_left hle] at hb'
    have hsol : solBlockNorm (yAct S) B T (-kappaOf ϰ) 0 (d k) (f k) < ⊤ :=
      le_self_add.trans_lt (hb'.trans_lt hf)
    exact (schauderSliceC1_of_parabolic S B hB.2.1 (f k)
      (isParabolicC10On_of_solBlockNorm_ne_top hsol.ne) s hs).differentiable (by decide)
  have hFw : F (W - W') g = F W g - F W' g := by
    funext s y
    simp [F, xStructureLowSource, map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib]
  have hFg (s : ℝ) (hs : s ∈ Ioo 0 t) : F W' (g - g') s = (F W' g - F W' g') s := by
    have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
    funext y
    change (∑ k ∈ cappedScales T J, ∑ l ∈ lowScales T (thetaOf ϰ) k,
      Q (W' l s y) (covD (yAct S) (B s) i (g k s - g' k s) y)) =
      (∑ k ∈ cappedScales T J, ∑ l ∈ lowScales T (thetaOf ϰ) k,
        Q (W' l s y) (linDeriv S B g i k s y)) -
      (∑ k ∈ cappedScales T J, ∑ l ∈ lowScales T (thetaOf ϰ) k,
        Q (W' l s y) (linDeriv S B g' i k s y))
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun _ _ => by
      rw [paraDifference_covD_sub S (B s) _ _ (hslice g hX k hk s hs') (hslice g' hX' k hk s hs'),
        map_sub, linDeriv, linDeriv]
  have hGd : G (g - g') = G g - G g' := by
    funext s y
    simp [G, linSum, Finset.sum_sub_distrib]
  have hw₁ := xStructure_weighted_reconstruction_summable (yAct S) hT hT'
    (by linarith : 0 < 1 - reg1Of ϰ) W hz ht x
  have hw₂ := xStructure_weighted_reconstruction_summable (yAct S) hT hT'
    (by linarith : 0 < 1 - reg1Of ϰ) W' hz' ht x
  have hwSum : blockSum T (W - W') t x = blockSum T W t x - blockSum T W' t x :=
    hw₁.of_norm.tsum_sub hw₂.of_norm
  have hD₁ := paraDifference_dyadicDuhamel_sub K χ (d j) (F W g) (F W' g) t x h₁ h₂
  have hD₂ := paraDifference_dyadicDuhamel_sub K χ (d j) (F W' g) (F W' g') t x h₂ h₃
  have hD₀ : dyadicDuhamel K₀ χ (d j) (G (g - g')) t =
      dyadicDuhamel K₀ χ (d j) (G g) t - dyadicDuhamel K₀ χ (d j) (G g') t := by
    rw [hGd]
    funext y
    exact paraDifference_dyadicDuhamel_sub K₀ χ (d j) _ _ t y
      (hG.1 t ht y).2 (hG'.1 t ht y).2
  have hcov := paraDifference_covD_sub S (B t) (dyadicDuhamel K₀ χ (d j) (G g) t)
    (dyadicDuhamel K₀ χ (d j) (G g') t) (hG.2.2.2 t ht) (hG'.2.2.2 t ht) i x
  have hDd := (dyadicDuhamel_congr_Ioo K χ (d j) hFg x).trans hD₂
  dsimp only [E, paracontrolledStructureError]
  change _ = dyadicDuhamel K χ (d j) (F (W - W') g) t x - _ +
    (dyadicDuhamel K χ (d j) (F W' (g - g')) t x - _)
  rw [hFw, hD₁, hDd, hwSum, hD₀, hcov]
  simp only [map_sub, LinearMap.sub_apply]
  abel

private theorem paraDifference_nlNorm_congr (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ) {f g : ℝ → Torus2 → Y}
    (h : ∀ t ∈ Ioc 0 T, f t = g t) :
    nlNorm (yAct S) B K χ T α η f = nlNorm (yAct S) B K χ T α η g := by
  unfold nlNorm
  simp only [nlBlockNorm_congr_Ioc K χ α η _ h]

/-- Internal (L10435–10462, L10610). The projected resonant structure-error difference is bounded
by one whole `W` difference and one whole linear difference. The common cap is arbitrary. -/
theorem localMap_paraStructure_resonantDifference_le (S : YMHSetting n 𝔤 V)
    (Q : Bilin) (hQ : IsYEquivariant S Q) (L : Y₂ →ₗ[ℝ] Y) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧ ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          (J : ℕ) (i l : Fin 2) (W W' g g' : ℕ → ℝ → Torus2 → Y),
          0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (oneFormAct S.bracket) T B p' → IsCovHeatKernel (higgsAct S) T B p →
          VanishesEarly T (1 / 16) W → VanishesEarly T (1 / 16) W' →
          (∀ j, J < j → g j = 0) → (∀ j, J < j → g' j = 0) →
          let Z := solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ)
          let X := modSolNorm (yAct S) B ϰ T (-kappaOf ϰ)
          Z W < ⊤ → Z W' < ⊤ → X g < ⊤ → X g' < ⊤ → X (g - g') < ⊤ →
          let θ := thetaOf ϰ
          let K := yKernel q p
          let E := fun U f => paracontrolledStructureError S B K (yKernel p' p) χ Q i
            (blockSum T U) (linSum T J f) (xStructureLowSource S B T θ J Q i U f)
          let R := fun U f v => fun t x => L
            (paracontrolledResonantTensor T θ (E U f) (fun j s y => linDeriv S B v l j s y) t x)
          nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ) (R W g g - R W' g' g') ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
              (Z (W - W') * X g ^ 2 + Z W' * (X g + X g') * X (g - g')) := by
  filter_upwards [localMap_paraMixedStructure_le S Q hQ L, localMap_paraStructure_sub_eqOn S Q]
    with C₀ hm hs
  filter_upwards [hm, hs, paracontrolled_estimate_exponents] with ϰ hm hs hexp
  obtain ⟨_, _, hθ, _⟩ := hexp
  intro χ hχ
  obtain ⟨T₀, hT₀, hT₀', C, hC, hm⟩ := hm χ hχ
  refine ⟨T₀, hT₀, hT₀', C, hC, ?_⟩
  intro T A₀ B q p' p J i l W W' g g' hT hT' hB hLoss hq hp' hp hW hW' hc hc'
    Z X hz hz' hx hx' hxd θ K E R
  have hWΔ : VanishesEarly T (1 / 16) (W - W') := by
    intro j hj t ht he
    simp only [Pi.sub_apply, hW j hj t ht he, hW' j hj t ht he, sub_zero]
  have hcΔ (j : ℕ) (hj : J < j) : (g - g') j = 0 := by simp [hc j hj, hc' j hj]
  have hcd {f : ℕ → ℝ → Torus2 → Y} (hf : ∀ j, J < j → f j = 0) :
      xStructureCappedBlocks f J = f := by
    funext j
    by_cases hj : j ≤ J
    · simp [xStructureCappedBlocks, hj]
    · simp [xStructureCappedBlocks, hj, hf j (lt_of_not_ge hj)]
  have hxc : modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) (xStructureCappedBlocks g J) = X g :=
    congrArg X (hcd hc)
  have hxc' : modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) (xStructureCappedBlocks g' J) = X g' :=
    congrArg X (hcd hc')
  have hxcΔ : modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) (xStructureCappedBlocks (g - g') J) =
      X (g - g') := congrArg X (hcd hcΔ)
  have hzΔ := (paraDifference_solNorm_sub_le (yAct S) B T _ _ W W').trans_lt
    (ENNReal.add_lt_top.mpr ⟨hz, hz'⟩)
  have he := hs χ hχ J i W W' g g' hT (hT'.trans hT₀') hB hLoss hq hp' hp hW hW'
    hz hz' (hxc.trans_lt hx) (hxc'.trans_lt hx')
  let derv := fun f j t x => linDeriv S B f l j t x
  have hdc {f : ℕ → ℝ → Torus2 → Y} (hf : ∀ j, J < j → f j = 0) :
      ∀ j, J < j → derv f j = 0 := by
    intro j hj
    funext t x
    simp [derv, linDeriv, hf j hj, covD, torusPartial]
  have hdiff (f : ℕ → ℝ → Torus2 → Y) (hf : X f < ⊤) (j : ℕ) (hj : lowDyadicScale T ≤ d j)
      (t : ℝ) (ht : t ∈ Ioc 0 T) : Differentiable ℝ (f j t ∘ torusProj) := by
    have hn := (modSolNorm_le_iff (act := yAct S) (B := B) (T := T) ϰ
      (-kappaOf ϰ) f).1 le_rfl j hj
    have hb : solBlockNorm (yAct S) B T (-kappaOf ϰ) 0 (d j) (f j) < ⊤ :=
      le_self_add.trans_lt (hn.trans_lt hf)
    exact (schauderSliceC1_of_parabolic S B hB.2.1 _
      (isParabolicC10On_of_solBlockNorm_ne_top hb.ne) t ht).differentiable (by decide)
  have heq (t : ℝ) (ht : t ∈ Ioc 0 T) : (R W g g - R W' g' g') t =
      (R (W - W') g g + R W' (g - g') g + R W' g' (g - g')) t := by
    funext x
    simp only [R, Pi.sub_apply, Pi.add_apply, ← map_sub, ← map_add]
    apply congrArg L
    rw [paraDifference_resonant_sub T θ hθ.le _ _ _ _ (hdc hc) (hdc hc'),
      paracontrolledResonantTensor_eq_sum T θ hθ.le (E W g - E W' g') _ (hdc hc),
      paracontrolledResonantTensor_eq_sum T θ hθ.le (E (W - W') g) _ (hdc hc),
      paracontrolledResonantTensor_eq_sum T θ hθ.le (E W' (g - g')) _ (hdc hc)]
    have hleft : (∑ a ∈ paracontrolledResonantFinset T θ J,
        (E W g - E W' g') a.1.1 t x ⊗ₜ[ℝ] derv g a.1.2 t x) =
      (∑ a ∈ paracontrolledResonantFinset T θ J,
        E (W - W') g a.1.1 t x ⊗ₜ[ℝ] derv g a.1.2 t x) +
      (∑ a ∈ paracontrolledResonantFinset T θ J,
        E W' (g - g') a.1.1 t x ⊗ₜ[ℝ] derv g a.1.2 t x) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by
        have hE : E W g a.1.1 t x - E W' g' a.1.1 t x =
            E (W - W') g a.1.1 t x + E W' (g - g') a.1.1 t x := he _ a.2.1 t ht x
        rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hE, TensorProduct.add_tmul]
    rw [hleft]
    congr 1
    apply tsum_congr
    intro a
    have hu := hdiff g hx a.1.2 a.2.2.1 t ht
    have hv := hdiff g' hx' a.1.2 a.2.2.1 t ht
    simp only [derv, Pi.sub_apply, linDeriv, paraDifference_covD_sub S (B t) _ _ hu hv]
  let N := nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
  let a := ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  have e₁ := hm J i l (W - W') g g hT hT' hB hLoss hq hp' hp hWΔ hc hzΔ (hxc.trans_lt hx) hx
  have e₂ := hm J i l W' (g - g') g hT hT' hB hLoss hq hp' hp hW' hc hz' (hxcΔ.trans_lt hxd) hx
  have e₃ := hm J i l W' g' (g - g') hT hT' hB hLoss hq hp' hp hW' hcΔ hz' (hxc'.trans_lt hx') hxd
  have e₁' : N (R (W - W') g g) ≤ a * Z (W - W') * X g * X g := by rwa [hxc] at e₁
  have e₂' : N (R W' (g - g') g) ≤ a * Z W' * X (g - g') * X g := by rwa [hxcΔ] at e₂
  have e₃' : N (R W' g' (g - g')) ≤ a * Z W' * X g' * X (g - g') := by rwa [hxc'] at e₃
  rw [paraDifference_nlNorm_congr S B T _ _ K χ heq]
  refine (nlNorm_add_le K χ _ _ _ _).trans (add_le_add ((nlNorm_add_le K χ _ _ _ _).trans
    (add_le_add e₁' e₂')) e₃') |>.trans_eq ?_
  change _ = a * (Z (W - W') * X g ^ 2 + Z W' * (X g + X g') * X (g - g'))
  simp only [pow_two, mul_add, add_mul]
  ac_rfl

private theorem paraDifference_ae_const_eq_zero {T : ℝ} (hT : 0 < T) {a : ℝ}
    {r : ℝ≥0∞} (ha : -1 < a) (ha' : a < 0) (hr : 1 ≤ r) {f : ℝ → Torus2 → Y ⊗[ℝ] Y}
    {v : Y ⊗[ℝ] Y} (hv : ∀ t ∈ Ioc 0 T, ∀ x, f t x = v)
    (hzero : timeRegLrENorm T a r f = 0) : v = 0 := by
  have htime : ∀ᵐ z ∂schauderCylinder T, z.1 ∈ Ioc (0 : ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hfae : Function.uncurry f =ᵐ[schauderCylinder T] fun _ => v :=
    htime.mono fun z hz => hv z.1 hz z.2
  have hf : Integrable (Function.uncurry f) (schauderCylinder T) :=
    (integrable_const v).congr hfae.symm
  have hz := schauderAeZero_of_timeReg_eq_zero hT ha ha'.le hr hf hzero
  have hvz : ∀ᵐ _ ∂schauderCylinder T, v = 0 := hfae.symm.trans hz
  have hn : schauderCylinder T ≠ 0 := by
    intro h
    have h' := congrArg (fun μ : Measure (ℝ × Torus2) => μ univ) h
    rw [schauderCylinder, ← univ_prod_univ, Measure.prod_prod,
      Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero] at h'
    have hvol : (volume : Measure Torus2) univ ≠ 0 := by
      change (Measure.pi fun _ : Fin 2 => volume (α := AddCircle (2 * Real.pi))) univ ≠ 0
      rw [Measure.pi_univ]
      simp [Real.pi_pos]
    exact (mul_ne_zero (ENNReal.ofReal_pos.mpr hT).ne' hvol) (by simpa using h')
  let hne : (ae (schauderCylinder T)).NeBot := ae_neBot.mpr hn
  exact hvz.exists.choose_spec

private theorem paraDifference_covariance_ne_zero [Nontrivial Y] :
    noiseCovarianceTensor 𝔤 V ≠ 0 := by
  intro h
  have h' := congrArg (InnerProductSpace.canonicalContravariantTensor (E := Y)) h
  have hc : (InnerProductSpace.canonicalContravariantTensor (E := Y))
      (noiseCovarianceTensor 𝔤 V) = (Module.finrank ℝ Y : ℝ) := by
    rw [noiseCovarianceTensor, InnerProductSpace.canonicalCovariantTensor_eq_sum Y
      (stdOrthonormalBasis ℝ Y), map_sum]
    change (∑ i, inner ℝ (stdOrthonormalBasis ℝ Y i) (stdOrthonormalBasis ℝ Y i)) = _
    simp
  rw [hc, map_zero] at h'
  exact (ne_of_gt (Module.finrank_pos (R := ℝ) (M := Y))) (by exact_mod_cast h')

/-- Internal (G2, L8139–8140 and L8174–8175). The four Duhamel rows agree at zero data distance,
including when the deterministic or unknown blocks have infinite norm. -/
theorem localMap_paraRows_eqOn_of_dataDistance_eq_zero (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T : ℝ) (hT : 0 < T)
    (hθ : thetaOf ϰ ∈ Ioo 0 1) (hr : 1 ≤ ENNReal.ofReal (rOf ϰ))
    (K K₀ : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ ρ : ℝ → ℝ) (m m' : ℕ)
    (input input' : EnhancedAnsatz 𝔤 V)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V) (u : LocalUnknowns 𝔤 V) :
    let D := makeEnhancedData S B ϰ T K₀ χ ρ m input
    let D' := makeEnhancedData S B ϰ T K₀ χ ρ m' input'
    let θ := thetaOf ϰ
    let g := D.ansatz.linear
    let g' := D'.ansatz.linear
    let W := localW Sd hd D u
    let W' := localW Sd hd D' u
    let cst := sigmaSq ρ (d m)⁻¹ + cRho ρ (d m)⁻¹
    let cst' := sigmaSq ρ (d m')⁻¹ + cRho ρ (d m')⁻¹
    enhancedDataDistance S B ϰ T D D' = 0 →
    ∀ k : ℕ, ∀ t ∈ Ioc 0 T,
      (blockDuhamel K χ (paraRowOne S B T θ (m + 1) g W K χ cst) +
        blockDuhamel K χ (paraRowTwo S B T θ (m + 1) g W K χ cst) +
        blockDuhamel K χ (paraRowThree S B T θ (m + 1) g W K χ cst) +
        blockDuhamel K χ (paraRowFour S B T θ (m + 1) g W K χ)) k t =
      (blockDuhamel K χ (paraRowOne S B T θ (m' + 1) g' W' K χ cst') +
        blockDuhamel K χ (paraRowTwo S B T θ (m' + 1) g' W' K χ cst') +
        blockDuhamel K χ (paraRowThree S B T θ (m' + 1) g' W' K χ cst') +
        blockDuhamel K χ (paraRowFour S B T θ (m' + 1) g' W' K χ)) k t := by
  intro D D' θ g g' W W' cst cst' h0
  by_cases hY : Subsingleton Y
  · exact fun k t _ => funext fun x => Subsingleton.elim _ _
  let hnt : Nontrivial Y := not_subsingleton_iff_nontrivial.mp hY
  have hdata := paraDifference_agreeOn S B ϰ T D D' Sd hd u hr h0
  have hcap (j : ℕ) (hj : m + 1 < j) : g j = 0 := by
    funext t x
    simp [g, D, makeEnhancedData, EnhancedAnsatz.linear, hj.not_ge]
  have hcap' (j : ℕ) (hj : m' + 1 < j) : g' j = 0 := by
    funext t x
    simp [g', D', makeEnhancedData, EnhancedAnsatz.linear, hj.not_ge]
  have hdg (j : ℕ) (hj : lowDyadicScale T ≤ d j) {t : ℝ} (ht : t ∈ Ioc 0 T) (l : Fin 2)
      (x : Torus2) : linDeriv S B g l j t x = linDeriv S B g' l j t x := by
    have hg : g j t = g' j t := (hdata j hj t ht).1
    simp only [linDeriv, hg]
  have hgSum {t : ℝ} (ht : t ∈ Ioc 0 T) : linSum T (m + 1) g t = linSum T (m' + 1) g' t := by
    funext x
    exact paraDifference_capped_sum_eq (fun j => g j t x) (fun j => g' j t x)
      (fun j hj => congrFun (hdata j hj t ht).1 x)
      (fun j hj => by simp [hcap j hj]) (fun j hj => by simp [hcap' j hj])
  have hlinDuh {t : ℝ} (ht : t ∈ Ioc 0 T) (j : ℕ) :
      dyadicDuhamel K₀ χ (d j) (linSum T (m + 1) g) t =
        dyadicDuhamel K₀ χ (d j) (linSum T (m' + 1) g') t := by
    funext x
    exact dyadicDuhamel_congr_Ioo K₀ χ _
      (fun _ hs => hgSum ⟨hs.1, hs.2.le.trans ht.2⟩) x
  have hcst : cst = cst' := by
    let v := ((cst' - cst) / 4) • noiseCovarianceTensor 𝔤 V
    have hv {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
        (D.paracontrolled 0 0 - D'.paracontrolled 0 0) t x = v := by
      change (∑' p : ResonantPairs T θ, covD (yAct S) (B t) 0
          (dyadicDuhamel K₀ χ (d p.1.1) (linSum T (m + 1) g) t) x ⊗ₜ[ℝ]
            linDeriv S B g 0 p.1.2 t x) - (if (0 : Fin 2) = 0 then cst / 4 else 0) •
          noiseCovarianceTensor 𝔤 V -
        ((∑' p : ResonantPairs T θ, covD (yAct S) (B t) 0
          (dyadicDuhamel K₀ χ (d p.1.1) (linSum T (m' + 1) g') t) x ⊗ₜ[ℝ]
            linDeriv S B g' 0 p.1.2 t x) - (if (0 : Fin 2) = 0 then cst' / 4 else 0) •
          noiseCovarianceTensor 𝔤 V) = v
      simp only [hlinDuh ht, fun p : ResonantPairs T θ => hdg p.1.2 p.2.2.1 ht 0 x,
        ite_true, v, sub_div, sub_smul]
      abel
    have hN := (localMap_paraDataDifference_norms S B ϰ T D D' hr).2.2.2.2 0 0
    rw [h0, mul_zero] at hN
    have hv₀ := paraDifference_ae_const_eq_zero hT (neg_lt_neg hθ.2) (neg_neg_of_pos hθ.1)
      hr (fun _ ht x => hv ht x) (le_antisymm hN zero_le)
    have hsub := (smul_eq_zero.mp hv₀).resolve_right paraDifference_covariance_ne_zero
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hsub).resolve_right (by norm_num))).symm
  have hx {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
      xWhiteForcing S B T θ (m + 1) g W t x = xWhiteForcing S B T θ (m' + 1) g' W' t x ∧
      xBlackForcing S B T θ (m + 1) g W t x = xBlackForcing S B T θ (m' + 1) g' W' t x ∧
      xHiggsForcing S B T θ (m + 1) g W t x = xHiggsForcing S B T θ (m' + 1) g' W' t x := by
    have hf (j l : ℕ) (hl : l ∈ lowScales T θ j) : W l t x = W' l t x :=
      congrFun (hdata l (Finset.mem_filter.mp hl).2.1 t ht).2 x
    have hz (j : ℕ) (hj : m + 1 < j) (i : Fin 2) : linDeriv S B g i j t x = 0 := by
      simp [linDeriv, hcap j hj, covD, torusPartial]
    have hz' (j : ℕ) (hj : m' + 1 < j) (i : Fin 2) : linDeriv S B g' i j t x = 0 := by
      simp [linDeriv, hcap' j hj, covD, torusPartial]
    have hzero : WithLp.toLp 2 (fun _ : Fin 2 => (0 : 𝔤)) = 0 := rfl
    unfold xWhiteForcing xBlackForcing xHiggsForcing
    refine ⟨?_, ?_, ?_⟩ <;> apply paraDifference_capped_sum_eq
    all_goals
      intro j hj
      first
      | exact Finset.sum_congr rfl fun l hl => by simp only [hf j l hl, fun i => hdg j hj ht i x]
      | solve | simp [hz j hj, hzero]
      | solve | simp [hz' j hj, hzero]
  have hop (j : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
      xOp S B T θ (m + 1) g W K χ j t x = xOp S B T θ (m' + 1) g' W' K χ j t x ∧
      xHiggsOp S B T θ (m + 1) g W K χ j t x = xHiggsOp S B T θ (m' + 1) g' W' K χ j t x := by
    unfold xOp xHiggsOp
    have ht' (s : ℝ) (hs : s ∈ Ioo 0 t) : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
    exact ⟨congrArg₂ (· + ·)
      (dyadicDuhamel_congr_Ioo K χ _ (fun s hs => funext fun y => (hx (ht' s hs) y).1) x)
      (dyadicDuhamel_congr_Ioo K χ _ (fun s hs => funext fun y => (hx (ht' s hs) y).2.1) x),
      dyadicDuhamel_congr_Ioo K χ _ (fun s hs => funext fun y => (hx (ht' s hs) y).2.2) x⟩
  have hrows {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
      paraRowOne S B T θ (m + 1) g W K χ cst t x =
        paraRowOne S B T θ (m' + 1) g' W' K χ cst' t x ∧
      paraRowTwo S B T θ (m + 1) g W K χ cst t x =
        paraRowTwo S B T θ (m' + 1) g' W' K χ cst' t x ∧
      paraRowThree S B T θ (m + 1) g W K χ cst t x =
        paraRowThree S B T θ (m' + 1) g' W' K χ cst' t x ∧
      paraRowFour S B T θ (m + 1) g W K χ t x =
        paraRowFour S B T θ (m' + 1) g' W' K χ t x := by
    have hWsum : blockSum T W t x = blockSum T W' t x := by
      apply tsum_congr
      intro j
      exact congrFun (hdata j.1 j.2 t ht).2 x
    simp only [paraRowOne, paraRowTwo, paraRowThree, paraRowFour, hcst, hWsum,
      fun p : ResonantPairs T θ => (hop p.1.1 ht x).1,
      fun p : ResonantPairs T θ => (hop p.1.1 ht x).2,
      fun (p : ResonantPairs T θ) l => hdg p.1.2 p.2.2.1 ht l x, and_self]
  intro k t ht
  funext x
  have ht' (s : ℝ) (hs : s ∈ Ioo 0 t) : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
  have h₁ := dyadicDuhamel_congr_Ioo K χ (d k)
    (fun s hs => funext fun y => (hrows (ht' s hs) y).1) x
  have h₂ := dyadicDuhamel_congr_Ioo K χ (d k)
    (fun s hs => funext fun y => (hrows (ht' s hs) y).2.1) x
  have h₃ := dyadicDuhamel_congr_Ioo K χ (d k)
    (fun s hs => funext fun y => (hrows (ht' s hs) y).2.2.1) x
  have h₄ := dyadicDuhamel_congr_Ioo K χ (d k)
    (fun s hs => funext fun y => (hrows (ht' s hs) y).2.2.2) x
  simp only [Pi.add_apply, blockDuhamel, h₁, h₂, h₃, h₄]

/-- Internal (G2, L10610). The data-difference inequality in the zero-distance and infinite
right-hand-side cases. Zero distance gives equality regardless of the size of the prefactor. -/
theorem localMap_paraRows_dataDifference_le_of_degenerate (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T C : ℝ) (hT : 0 < T) (hC : 0 < C)
    (hθ : thetaOf ϰ ∈ Ioo 0 1) (hr : 1 ≤ ENNReal.ofReal (rOf ϰ))
    (K K₀ : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ ρ : ℝ → ℝ) (m m' : ℕ)
    (input input' : EnhancedAnsatz 𝔤 V)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (u : LocalUnknowns 𝔤 V) (R : ℝ≥0∞) :
    let D := makeEnhancedData S B ϰ T K₀ χ ρ m input
    let D' := makeEnhancedData S B ϰ T K₀ χ ρ m' input'
    let θ := thetaOf ϰ
    let g := D.ansatz.linear
    let g' := D'.ansatz.linear
    let W := localW Sd hd D u
    let W' := localW Sd hd D' u
    let cst := sigmaSq ρ (d m)⁻¹ + cRho ρ (d m)⁻¹
    let cst' := sigmaSq ρ (d m')⁻¹ + cRho ρ (d m')⁻¹
    let ξ := enhancedDataSize S B ϰ T D
    let ξ' := enhancedDataSize S B ϰ T D'
    let h := detBlockSize S B T ϰ Sd hd
    let dist := enhancedDataDistance S B ϰ T D D'
    let a := 1 + ξ + ξ' + h + R
    dist = 0 ∨ a = ⊤ ∨ dist = ⊤ →
    solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
      ((blockDuhamel K χ (paraRowOne S B T θ (m + 1) g W K χ cst) +
        blockDuhamel K χ (paraRowTwo S B T θ (m + 1) g W K χ cst) +
        blockDuhamel K χ (paraRowThree S B T θ (m + 1) g W K χ cst) +
        blockDuhamel K χ (paraRowFour S B T θ (m + 1) g W K χ)) -
        (blockDuhamel K χ (paraRowOne S B T θ (m' + 1) g' W' K χ cst') +
        blockDuhamel K χ (paraRowTwo S B T θ (m' + 1) g' W' K χ cst') +
        blockDuhamel K χ (paraRowThree S B T θ (m' + 1) g' W' K χ cst') +
        blockDuhamel K χ (paraRowFour S B T θ (m' + 1) g' W' K χ))) ≤
      ENNReal.ofReal C * ENNReal.ofReal (T ^ (-lambda1Of ϰ)) * a ^ 3 * dist := by
  intro D D' θ g g' W W' cst cst' ξ ξ' h dist a hcase
  by_cases hdist : dist = 0
  · have he := localMap_paraRows_eqOn_of_dataDistance_eq_zero S B ϰ T hT hθ hr
      K K₀ χ ρ m m' input input' Sd hd u hdist
    rw [hdist, mul_zero]
    refine (solNorm_le_iff _ _ _).2 fun k _ => ?_
    calc
      _ = solBlockNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (d k) 0 := by
        apply solBlockNorm_congr_Ioc
        intro t ht
        exact sub_eq_zero.mpr (he k t ht)
      _ ≤ 0 := by rw [solBlockNorm_zero]
  have hc : ENNReal.ofReal C * ENNReal.ofReal (T ^ (-lambda1Of ϰ)) ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr hC).ne'
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _)).ne'
  rcases hcase with hz | htop | htop
  · exact (hdist hz).elim
  · rw [htop, ENNReal.top_pow (by decide : (3 : ℕ) ≠ 0), ENNReal.mul_top hc, ENNReal.top_mul hdist]
    exact le_top
  · have ha : a ≠ 0 := by simp [a]
    rw [htop, ENNReal.mul_top (mul_ne_zero hc (pow_ne_zero 3 ha))]
    exact le_top

end YangMillsGlobal.Proofs

end
