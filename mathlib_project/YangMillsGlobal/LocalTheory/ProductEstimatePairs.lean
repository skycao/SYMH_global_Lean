/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.IsYEquivariant
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.LocalTheory.SolutionNorms

import YangMillsGlobal.Frozen.Section7.WeightedCovariantSchauderOne
import YangMillsGlobal.Frozen.Section7.WeightedCovariantSchauderThree
import YangMillsGlobal.Frozen.Section7.WeightedCovariantSchauderFour
import YangMillsGlobal.LocalTheory.ProductEstimateInputs
import YangMillsGlobal.LocalTheory.SolutionNormSeries
import YangMillsGlobal.LocalTheory.WeightedSpaces

/-! # Pair estimates for products and paraproducts

Internal single-pair estimates for `Yang-Mills_Global.tex` §7.3 (L8842–9180).
The weighted Schauder bounds control either placement of a spatial covariant
derivative on the inputs and the covariant derivative of the whole bilinear product.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)

private theorem productPair_scale {T L η ν : ℝ}
    (hT : 0 < T) (hT' : T ≤ 1 / 128) (hL : lowDyadicScale T ≤ L) (hην : η ≤ ν) :
    schauderWeightedScale T L η ν = ENNReal.ofReal (L ^ (ν - η)) := by
  have hLow : 0 ≤ lowDyadicScale T := by
    obtain ⟨j, hj⟩ := exists_lowDyadicScale_eq_two_pow hT hT'
    rw [hj]
    positivity
  exact congrArg ENNReal.ofReal (max_eq_left (Real.rpow_le_rpow hLow hL (sub_nonneg.mpr hην)))

private theorem productPair_unscale {L a : ℝ} {F R : ℝ≥0∞} (hL : 0 < L)
    (h : ENNReal.ofReal (L ^ (-a)) * F ≤ R) :
    F ≤ ENNReal.ofReal (L ^ a) * R := by
  have h' := mul_le_mul_right h (ENNReal.ofReal (L ^ a))
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _),
    ← Real.rpow_add hL, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h'

private theorem productPair_jointWord_le
    {S : YMHSetting n 𝔤 V} {B : SchauderCylinderField (OneFormVal 𝔤)}
    {T α η M : ℝ} {U : SchauderCylinderField Y} {w : List (Option (Fin 2))}
    (hM : 0 < M) (hw : parabolicOrder w ≤ 10)
    (hU : solBlockNorm (yAct S) B T α η M U < ⊤) :
    schauderWeightedJointENorm T η (spaceTimeDerivativeWord (yAct S) B T U w) ≤
      ENNReal.ofReal (M ^ (-α + (parabolicOrder w : ℝ))) *
        solBlockNorm (yAct S) B T α η M U :=
  (schauderWeightedJointENorm_word_le_weightedWordSup
    (isParabolicC10On_of_solBlockNorm_ne_top hU.ne) hw).trans
    (weightedWordSup_le_scaled_solBlockNorm (yAct S) B hM U w hw)

-- Schauder 3 puts the full derivative factor on the second input scale.
private theorem productPair_schauderThree (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ α β γ η₁ η₂ ν : ℝ, η₁ ≤ 0 → η₂ ≤ 0 → -2 < η₁ + η₂ → η₁ + η₂ ≤ ν → ν ≤ 0 →
      ∀ (Q : SchauderBilinear 𝔤 V), IsYEquivariant S Q →
      ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : SchauderCylinderField (OneFormVal 𝔤)}
          {p : OperatorKernel V} {P : OperatorKernel Y} {k m l : ℕ}
          {U W : SchauderCylinderField Y},
          0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          IsCovHeatKernel (schauderHiggsAct S) T B p → SchauderKernelChoice S T B p P →
          lowDyadicScale T ≤ d k →
          solBlockNorm (yAct S) B T α η₁ (d m) U < ⊤ →
          solBlockNorm (yAct S) B T β η₂ (d l) W < ⊤ →
          ∀ i : Fin 2,
            nlBlockNorm (yAct S) B P χ T γ ν (d k) (schauderProductInput S Q B i U W) ≤
              ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                ENNReal.ofReal ((d k) ^ (γ + (ν - (η₁ + η₂))) * (d m) ^ (-α) *
                  (d l) ^ (-β + 1)) *
                solBlockNorm (yAct S) B T α η₁ (d m) U *
                solBlockNorm (yAct S) B T β η₂ (d l) W := by
  filter_upwards [Section7Draft.weighted_covariant_schauder_three S] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  intro α β γ η₁ η₂ ν hη₁ hη₂ hη hην hν Q hQ χ hχ
  obtain ⟨C, hC⟩ := hϰ γ η₁ η₂ ν (by linarith) hη₁ (by linarith) hη₂
    (hη.trans_le hην) hν hη Q hQ χ hχ
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro T A₀ B p P k m l U W hT hT' hB hp hP hk hU hW i
  let L := d k
  let M := d m
  let N := d l
  let X := solBlockNorm (yAct S) B T α η₁ M U
  let Z := solBlockNorm (yAct S) B T β η₂ N W
  let Λ := lossFactor S C₀ ϰ T B
  change _ ≤ ENNReal.ofReal (max 1 C) * Λ *
    ENNReal.ofReal (L ^ (γ + (ν - (η₁ + η₂))) * M ^ (-α) * N ^ (-β + 1)) * X * Z
  have hL : 0 < L := by dsimp [L]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hU₀ : schauderWeightedJointENorm T η₁ U ≤ ENNReal.ofReal (M ^ (-α)) * X := by
    simpa [parabolicOrder, spaceTimeDerivativeWord] using productPair_jointWord_le
      (w := []) hM (by decide) hU
  have hW₁ : schauderWeightedJointENorm T η₂ (schauderSpatialInput (yAct S) B i W) ≤
      ENNReal.ofReal (N ^ (-β + 1)) * Z := by
    simpa [parabolicOrder, spaceTimeDerivativeWord] using productPair_jointWord_le
      (w := [some i]) hN (show 1 ≤ 10 by decide) hW
  have hAnchor := hC (j := k) (φ := U) (ψ := W) hT hT' hB hp hk i
  have hProduct : ENNReal.ofReal (L ^ (-γ)) *
      nlBlockNorm (yAct S) B P χ T γ ν L (schauderProductInput S Q B i U W) ≤
        ENNReal.ofReal C * Λ * schauderWeightedScale T L (η₁ + η₂) ν *
          schauderWeightedJointENorm T η₁ U *
          schauderWeightedJointENorm T η₂ (schauderSpatialInput (yAct S) B i W) := by
    rcases hP with ⟨q, hq, rfl⟩ | ⟨p', hp', rfl⟩
    · exact hAnchor.1 q hq
    · exact hAnchor.2 p' hp'
  rw [productPair_scale hT hT' hk hην] at hProduct
  calc
    _ ≤ ENNReal.ofReal (L ^ γ) *
        (ENNReal.ofReal C * Λ * ENNReal.ofReal (L ^ (ν - (η₁ + η₂))) *
          schauderWeightedJointENorm T η₁ U *
          schauderWeightedJointENorm T η₂ (schauderSpatialInput (yAct S) B i W)) :=
      productPair_unscale hL hProduct
    _ ≤ ENNReal.ofReal (L ^ γ) *
        (ENNReal.ofReal (max 1 C) * Λ * ENNReal.ofReal (L ^ (ν - (η₁ + η₂))) *
          (ENNReal.ofReal (M ^ (-α)) * X) * (ENNReal.ofReal (N ^ (-β + 1)) * Z)) := by
      gcongr
      exact le_max_right ..
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ L ^ (γ + (ν - (η₁ + η₂))) * M ^ (-α)),
        ENNReal.ofReal_mul (Real.rpow_nonneg hL.le (γ + (ν - (η₁ + η₂)))),
        Real.rpow_add hL, ENNReal.ofReal_mul (Real.rpow_nonneg hL.le γ)]
      ac_rfl

/-- Internal (L8989–8993). Flip the bilinear map and use weighted
Schauder 3 and the zeroth and first weighted words. -/
theorem nlBlockNorm_bilinear_covD_left_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ α β γ η ν : ℝ, -2 < η → η ≤ ν → ν ≤ 0 →
      ∀ (Q : SchauderBilinear 𝔤 V), IsYEquivariant S Q →
      ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : SchauderCylinderField (OneFormVal 𝔤)}
          {p : OperatorKernel V} {P : OperatorKernel Y} {k m l : ℕ}
          {U W : SchauderCylinderField Y},
          0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          IsCovHeatKernel (schauderHiggsAct S) T B p → SchauderKernelChoice S T B p P →
          lowDyadicScale T ≤ d k → lowDyadicScale T ≤ d m → lowDyadicScale T ≤ d l →
          lossFactor S C₀ ϰ T B < ⊤ →
          solBlockNorm (yAct S) B T α 0 (d m) U < ⊤ →
          solBlockNorm (yAct S) B T β η (d l) W < ⊤ →
          ∀ i : Fin 2,
            let L := d k
            let M := d m
            let N := d l
            let A := ENNReal.ofReal C * lossFactor S C₀ ϰ T B
            let X := solBlockNorm (yAct S) B T α 0 M U
            let Z := solBlockNorm (yAct S) B T β η N W
            nlBlockNorm (yAct S) B P χ T γ ν L
                (schauderProductInput S Q.flip B i W U) ≤
              A * ENNReal.ofReal (L ^ (γ + ν - η) * M ^ (1 - α) * N ^ (-β)) * X * Z := by
  filter_upwards [productPair_schauderThree S] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  intro α β γ η ν hη hην hν Q hQ χ hχ
  obtain ⟨C, hCpos, hC⟩ := hϰ β α γ η 0 ν (hην.trans hν) le_rfl
    (by rwa [add_zero]) (by rwa [add_zero]) hν Q.flip (isYEquivariant_flip hQ) χ hχ
  refine ⟨C, hCpos, ?_⟩
  intro T A₀ B p P k m l U W hT hT' hB hp hP hk _ _ _ hU hW i
  have h := hC hT hT' hB hp hP hk hW hU i
  dsimp only
  rw [add_zero, show γ + (ν - η) = γ + ν - η by ring,
    show -α + 1 = 1 - α by ring] at h
  convert h using 1
  ac_rfl

private theorem productPair_rpow_blend_le_max {L M δ : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    L ^ (1 - δ) * M ^ δ ≤ max L M := by
  have hMax : 0 < max L M := hL.trans_le (le_max_left ..)
  calc
    _ ≤ (max L M) ^ (1 - δ) * (max L M) ^ δ :=
      mul_le_mul (Real.rpow_le_rpow hL.le (le_max_left ..) (sub_nonneg.mpr hδ₁))
        (Real.rpow_le_rpow hM.le (le_max_right ..) hδ₀) (Real.rpow_nonneg hM.le _) (by positivity)
    _ = _ := by rw [← Real.rpow_add hMax, sub_add_cancel, Real.rpow_one]

-- Schauder 4 transfers the derivative to the first input or to the output.
-- Raising the first input's weight in the second term interpolates the two scales.
private theorem productPair_schauderFour (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ α β γ η₁ η₂ η₁' ν c : ℝ, η₁ ≤ η₁' → η₁' ≤ 0 → η₂ ≤ 0 →
      -2 < η₁ + η₂ → -1 < η₁' + η₂ → η₁' + η₂ ≤ ν → ν ≤ 0 → η₁' - η₁ ≤ 1 → 0 < c →
      ∀ (Q : SchauderBilinear 𝔤 V), IsYEquivariant S Q →
      ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : SchauderCylinderField (OneFormVal 𝔤)}
          {p : OperatorKernel V} {P : OperatorKernel Y} {k m l : ℕ}
          {U W : SchauderCylinderField Y},
          0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          IsCovHeatKernel (schauderHiggsAct S) T B p → SchauderKernelChoice S T B p P →
          lowDyadicScale T ≤ d k →
          (∀ t ∈ Icc (0 : ℝ) T, t < c / (d m) ^ 2 → U t = 0) →
          solBlockNorm (yAct S) B T α η₁ (d m) U < ⊤ →
          solBlockNorm (yAct S) B T β η₂ (d l) W < ⊤ →
          ∀ i : Fin 2,
            nlBlockNorm (yAct S) B P χ T γ ν (d k) (schauderProductInput S Q B i U W) ≤
              ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                ENNReal.ofReal ((d k) ^ (γ + (ν - (η₁ + η₂))) * (d m) ^ (-α) *
                  (d l) ^ (-β) * max (d k) (d m)) *
                solBlockNorm (yAct S) B T α η₁ (d m) U *
                solBlockNorm (yAct S) B T β η₂ (d l) W := by
  filter_upwards [Section7Draft.weighted_covariant_schauder_four S] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  intro α β γ η₁ η₂ η₁' ν c hRaise hη₁' hη₂ hη hη' hην hν hShift hc Q hQ χ hχ
  obtain ⟨C, hC⟩ := hϰ γ η₁ η₂ η₁' η₂ ν (by linarith) (hRaise.trans hη₁')
    (by linarith) hη₂ (by linarith) hη₁' (by linarith) hη₂ (by linarith) hν hη hη' Q hQ χ hχ
  let cη := c ^ ((η₁ - η₁') / 2)
  have hcη : 0 ≤ cη := Real.rpow_nonneg hc.le _
  have hCpos : 0 < max 1 C := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨max 1 C * (1 + cη), mul_pos hCpos (by positivity), ?_⟩
  intro T A₀ B p P k m l U W hT hT' hB hp hP hk hSupport hU hW i
  let L := d k
  let M := d m
  let N := d l
  let X := solBlockNorm (yAct S) B T α η₁ M U
  let Z := solBlockNorm (yAct S) B T β η₂ N W
  let Λ := lossFactor S C₀ ϰ T B
  let R := L ^ (γ + (ν - (η₁ + η₂))) * M ^ (-α) * N ^ (-β)
  let D := ENNReal.ofReal (max 1 C) * Λ * X * Z
  let δ := η₁' - η₁
  let U' := schauderSpatialInput (yAct S) B i U
  let W' := schauderSpatialInput (yAct S) B i W
  have hL : 0 < L := by dsimp [L]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hMax : 0 ≤ max L M := hL.le.trans (le_max_left ..)
  have hU₀ : schauderWeightedJointENorm T η₁ U ≤ ENNReal.ofReal (M ^ (-α)) * X := by
    simpa [parabolicOrder, spaceTimeDerivativeWord] using productPair_jointWord_le
      (w := []) hM (by decide) hU
  have hU₁ : schauderWeightedJointENorm T η₁ U' ≤ ENNReal.ofReal (M ^ (-α + 1)) * X := by
    simpa [U', parabolicOrder, spaceTimeDerivativeWord] using productPair_jointWord_le
      (w := [some i]) hM (show 1 ≤ 10 by decide) hU
  have hW₀ : schauderWeightedJointENorm T η₂ W ≤ ENNReal.ofReal (N ^ (-β)) * Z := by
    simpa [parabolicOrder, spaceTimeDerivativeWord] using productPair_jointWord_le
      (w := []) hN (by decide) hW
  have hW₁ : schauderWeightedJointENorm T η₂ W' ≤ ENNReal.ofReal (N ^ (-β + 1)) * Z := by
    simpa [W', parabolicOrder, spaceTimeDerivativeWord] using productPair_jointWord_le
      (w := [some i]) hN (show 1 ≤ 10 by decide) hW
  have hUraised : schauderWeightedJointENorm T η₁' U ≤
      ENNReal.ofReal (cη * M ^ δ * M ^ (-α)) * X := by
    have hJoint := schauderWeightedJointENorm_word_le_weightedWordSup (η := η₁') (w := [])
      (isParabolicC10On_of_solBlockNorm_ne_top hU.ne) (by decide)
    have hCutoff := weightedWordSup_le_of_cutoff (act := yAct S) (B := B) (w := [])
      hc hM hRaise (fun t ht => hSupport t (Ioc_subset_Icc_self ht))
    have hWord : weightedWordSup (yAct S) B T η₁ U [] ≤ ENNReal.ofReal (M ^ (-α)) * X := by
      simpa [parabolicOrder] using
        weightedWordSup_le_scaled_solBlockNorm (α := α) (η := η₁) (T := T)
          (yAct S) B hM U [] (by decide)
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ cη * M ^ δ), mul_assoc]
    exact hJoint.trans (hCutoff.trans (mul_le_mul_right hWord _))
  have hUreg := schauderSliceC1_of_solBlockNorm_lt_top S hB.2.1 hU
  have hWreg := schauderSliceC1_of_solBlockNorm_lt_top S hB.2.1 hW
  have hInt := integrable_bilinear_of_weightedJointENorm_lt_top Q hT hη
    (hU₀.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU))
    (hW₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW))
  have hAnchor := hC (j := k) (φ := U) (ψ := W) hT hT' hB hp hk hUreg hWreg i hInt
  let J₁ := schauderWeightedJointENorm T η₁ U'
  let J₂ := schauderWeightedJointENorm T η₂ W
  let J₃ := schauderWeightedJointENorm T η₁' U
  let J := ENNReal.ofReal C * Λ
  have hProduct : ENNReal.ofReal (L ^ (-γ)) *
      nlBlockNorm (yAct S) B P χ T γ ν L (schauderProductInput S Q B i U W) ≤
        J * schauderWeightedScale T L (η₁ + η₂) ν * J₁ * J₂ +
          J * schauderWeightedScale T L (η₁' + η₂) ν * ENNReal.ofReal L * J₃ * J₂ := by
    rcases hP with ⟨q, hq, rfl⟩ | ⟨p', hp', rfl⟩
    · exact hAnchor.1 q hq
    · exact hAnchor.2 p' hp'
  have hLscale : lowDyadicScale T ≤ L := hk
  rw [productPair_scale hT hT' hLscale (by linarith),
    productPair_scale hT hT' hLscale hην] at hProduct
  have hFirst : ENNReal.ofReal (L ^ γ) *
      (J * ENNReal.ofReal (L ^ (ν - (η₁ + η₂))) * J₁ * J₂) ≤
        D * ENNReal.ofReal (R * M) := by
    calc
      _ ≤ ENNReal.ofReal (L ^ γ) *
          (ENNReal.ofReal (max 1 C) * Λ * ENNReal.ofReal (L ^ (ν - (η₁ + η₂))) *
            (ENNReal.ofReal (M ^ (-α + 1)) * X) * (ENNReal.ofReal (N ^ (-β)) * Z)) := by
        dsimp [J, J₁, J₂]
        gcongr
        exact le_max_right ..
      _ = _ := by
        dsimp only [D, R]
        rw [Real.rpow_add hL, Real.rpow_add hM, Real.rpow_one]
        simp (disch := positivity) only [ENNReal.ofReal_mul]
        ac_rfl
  have hPower : L ^ γ * L ^ (ν - (η₁' + η₂)) * L =
      L ^ (γ + (ν - (η₁ + η₂))) * L ^ (1 - δ) := by
    calc
      _ = L ^ γ * L ^ (ν - (η₁' + η₂)) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by
        simp only [← Real.rpow_add hL]
        congr 1
        dsimp [δ]
        ring
  have hSecond : ENNReal.ofReal (L ^ γ) *
      (J * ENNReal.ofReal (L ^ (ν - (η₁' + η₂))) * ENNReal.ofReal L * J₃ * J₂) ≤
        D * ENNReal.ofReal (R * (cη * max L M)) := by
    calc
      _ ≤ ENNReal.ofReal (L ^ γ) *
          (ENNReal.ofReal (max 1 C) * Λ * ENNReal.ofReal (L ^ (ν - (η₁' + η₂))) *
            ENNReal.ofReal L * (ENNReal.ofReal (cη * M ^ δ * M ^ (-α)) * X) *
              (ENNReal.ofReal (N ^ (-β)) * Z)) := by
        dsimp [J, J₃, J₂]
        gcongr
        exact le_max_right ..
      _ = D * ENNReal.ofReal (R * (cη * (L ^ (1 - δ) * M ^ δ))) := by
        have hFactors : R * (cη * (L ^ (1 - δ) * M ^ δ)) =
            (L ^ γ * L ^ (ν - (η₁' + η₂)) * L) * (cη * M ^ δ * M ^ (-α)) * N ^ (-β) := by
          rw [hPower]
          dsimp only [R]
          ring
        rw [hFactors]
        dsimp only [D]
        simp (disch := positivity) only [ENNReal.ofReal_mul]
        ac_rfl
      _ ≤ _ := by
        gcongr
        exact productPair_rpow_blend_le_max hL hM (sub_nonneg.mpr hRaise) hShift
  change _ ≤ ENNReal.ofReal (max 1 C * (1 + cη)) * Λ * ENNReal.ofReal (R * max L M) * X * Z
  calc
    _ ≤ D * ENNReal.ofReal (R * M) + D * ENNReal.ofReal (R * (cη * max L M)) := by
      have h := productPair_unscale hL hProduct
      rw [mul_add] at h
      exact h.trans (add_le_add hFirst hSecond)
    _ ≤ D * ENNReal.ofReal (R * max L M) + D * ENNReal.ofReal (R * (cη * max L M)) := by
      gcongr
      exact le_max_right ..
    _ = _ := by
      dsimp only [D]
      rw [ENNReal.ofReal_mul hCpos.le, ENNReal.ofReal_add zero_le_one hcη, ENNReal.ofReal_one,
        ENNReal.ofReal_mul hR, ENNReal.ofReal_mul hR, ENNReal.ofReal_mul hcη]
      simp only [mul_add, add_mul, mul_one]
      ac_rfl

/-- Internal (L8874–8900, L8998–9002). Apply weighted Schauder 3
and 4 with auxiliary weights `(0, η₂)`, support comparison, and the weighted word bounds. -/
theorem nlBlockNorm_bilinear_covD_right_le_min (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ α β γ η₁ η₂ ν c : ℝ, -1 < η₁ → η₁ ≤ 0 → -1 < η₂ → η₂ ≤ 0 →
      η₂ ≤ ν → ν ≤ 0 → 0 < c →
      ∀ (Q : SchauderBilinear 𝔤 V), IsYEquivariant S Q →
      ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : SchauderCylinderField (OneFormVal 𝔤)}
          {p : OperatorKernel V} {P : OperatorKernel Y} {k m l : ℕ}
          {U W : SchauderCylinderField Y},
          0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          IsCovHeatKernel (schauderHiggsAct S) T B p → SchauderKernelChoice S T B p P →
          lowDyadicScale T ≤ d k → lowDyadicScale T ≤ d m → lowDyadicScale T ≤ d l →
          (∀ t ∈ Icc (0 : ℝ) T, t < c / (d m) ^ 2 → U t = 0) →
          lossFactor S C₀ ϰ T B < ⊤ →
          solBlockNorm (yAct S) B T α η₁ (d m) U < ⊤ →
          solBlockNorm (yAct S) B T β η₂ (d l) W < ⊤ →
          ∀ i : Fin 2,
            let L := d k
            let M := d m
            let N := d l
            let A := ENNReal.ofReal C * lossFactor S C₀ ϰ T B
            let X := solBlockNorm (yAct S) B T α η₁ M U
            let Z := solBlockNorm (yAct S) B T β η₂ N W
            nlBlockNorm (yAct S) B P χ T γ ν L (schauderProductInput S Q B i U W) ≤
              A * ENNReal.ofReal (min N (max L M) *
                L ^ (γ + ν - η₁ - η₂) * M ^ (-α) * N ^ (-β)) * X * Z := by
  filter_upwards [productPair_schauderThree S, productPair_schauderFour S] with C₀ h₃ h₄
  filter_upwards [h₃, h₄] with ϰ h₃ h₄
  intro α β γ η₁ η₂ ν c hη₁ hη₁₀ hη₂ hη₂₀ hην hν hc Q hQ χ hχ
  obtain ⟨C₃, hC₃, hDirect⟩ := h₃ α β γ η₁ η₂ ν hη₁₀ hη₂₀ (by linarith)
    (by linarith) hν Q hQ χ hχ
  obtain ⟨C₄, _, hTransfer⟩ := h₄ α β γ η₁ η₂ 0 ν c hη₁₀ le_rfl hη₂₀
    (by linarith) (by simpa) (by simpa) hν (by linarith) hc Q hQ χ hχ
  let C := max C₃ C₄
  refine ⟨C, hC₃.trans_le (le_max_left ..), ?_⟩
  intro T A₀ B p P k m l U W hT hT' hB hp hP hk _ _ hSupport _ hU hW i
  let L := d k
  let M := d m
  let N := d l
  let X := solBlockNorm (yAct S) B T α η₁ M U
  let Z := solBlockNorm (yAct S) B T β η₂ N W
  let Λ := lossFactor S C₀ ϰ T B
  let F := schauderProductInput S Q B i U W
  let R := L ^ (γ + ν - η₁ - η₂) * M ^ (-α) * N ^ (-β)
  have hExp : γ + (ν - (η₁ + η₂)) = γ + ν - η₁ - η₂ := by ring
  have hN : 0 < N := by dsimp [N]; positivity
  have hDirect' : nlBlockNorm (yAct S) B P χ T γ ν L F ≤
      ENNReal.ofReal C₃ * Λ * ENNReal.ofReal (L ^ (γ + (ν - (η₁ + η₂))) * M ^ (-α) *
        N ^ (-β + 1)) * X * Z :=
    hDirect hT hT' hB hp hP hk hU hW i
  have hTransfer' : nlBlockNorm (yAct S) B P χ T γ ν L F ≤
      ENNReal.ofReal C₄ * Λ * ENNReal.ofReal (L ^ (γ + (ν - (η₁ + η₂))) * M ^ (-α) *
        N ^ (-β) * max L M) * X * Z :=
    hTransfer hT hT' hB hp hP hk hSupport hU hW i
  rw [hExp, Real.rpow_add hN, Real.rpow_one, ← mul_assoc] at hDirect'
  rw [hExp] at hTransfer'
  change _ ≤ ENNReal.ofReal C * Λ *
    ENNReal.ofReal (min N (max L M) * L ^ (γ + ν - η₁ - η₂) * M ^ (-α) * N ^ (-β)) * X * Z
  rw [show min N (max L M) * L ^ (γ + ν - η₁ - η₂) * M ^ (-α) * N ^ (-β) =
    R * min N (max L M) by dsimp [R]; ring]
  rcases le_total N (max L M) with h | h
  · rw [min_eq_left h]
    exact hDirect'.trans (by gcongr; exact le_max_left ..)
  · rw [min_eq_right h]
    exact hTransfer'.trans (by gcongr; exact le_max_right ..)

/-- Internal (L9049–9078). Use weighted Schauder
3 on both placements and 4 after raising the weight on the undifferentiated second input.
Use `min ν (η + 1)` for the raised weight and absorb both right-derivative bounds. -/
theorem nlBlockNorm_bilinear_resonant_input_derivatives_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ α β γ η ν c : ℝ, -2 < η → η ≤ ν → -1 < ν → ν ≤ 0 → 0 < c →
      ∀ (Q : SchauderBilinear 𝔤 V), IsYEquivariant S Q →
      ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : SchauderCylinderField (OneFormVal 𝔤)}
          {p : OperatorKernel V} {P : OperatorKernel Y} {k m l : ℕ}
          {U W : SchauderCylinderField Y},
          0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          IsCovHeatKernel (schauderHiggsAct S) T B p → SchauderKernelChoice S T B p P →
          lowDyadicScale T ≤ d k → lowDyadicScale T ≤ d m → lowDyadicScale T ≤ d l →
          (∀ t ∈ Icc (0 : ℝ) T, t < c / (d l) ^ 2 → W t = 0) →
          lossFactor S C₀ ϰ T B < ⊤ →
          solBlockNorm (yAct S) B T α 0 (d m) U < ⊤ →
          solBlockNorm (yAct S) B T β η (d l) W < ⊤ →
          ∀ i : Fin 2,
            let L := d k
            let M := d m
            let N := d l
            let A := ENNReal.ofReal C * lossFactor S C₀ ϰ T B
            let X := solBlockNorm (yAct S) B T α 0 M U
            let Z := solBlockNorm (yAct S) B T β η N W
            nlBlockNorm (yAct S) B P χ T γ ν L
                (schauderProductInput S Q B i U W) +
              nlBlockNorm (yAct S) B P χ T γ ν L
                (schauderProductInput S Q.flip B i W U) ≤
              A * ENNReal.ofReal (L ^ (γ + ν - η) * M ^ (-α) * N ^ (-β) *
                (min L M + N)) * X * Z := by
  filter_upwards [productPair_schauderThree S, productPair_schauderFour S] with C₀ h₃ h₄
  filter_upwards [h₃, h₄] with ϰ h₃ h₄
  intro α β γ η ν c hη hην hν₁ hν hc Q hQ χ hχ
  have hη₀ := hην.trans hν
  have hFlip := isYEquivariant_flip hQ
  let η' := min ν (η + 1)
  have hRaise : η ≤ η' := le_min hην (by linarith)
  have hη'ν : η' ≤ ν := min_le_left ..
  have hη' : -1 < η' := lt_min hν₁ (by linarith)
  have hShift : η' - η ≤ 1 := by
    have := min_le_right ν (η + 1)
    linarith
  obtain ⟨Cᵣ, hCᵣ, hRight⟩ := h₃ α β γ 0 η ν le_rfl hη₀
    (by rwa [zero_add]) (by rwa [zero_add]) hν Q hQ χ hχ
  obtain ⟨Cₗ, _, hLeft⟩ := h₃ β α γ η 0 ν hη₀ le_rfl
    (by rwa [add_zero]) (by rwa [add_zero]) hν Q.flip hFlip χ hχ
  obtain ⟨Cₜ, _, hTransfer⟩ := h₄ β α γ η 0 η' ν c hRaise (hη'ν.trans hν) le_rfl
    (by rwa [add_zero]) (by rwa [add_zero]) (by rwa [add_zero]) hν hShift hc Q.flip hFlip χ hχ
  let C := max Cᵣ (max Cₗ Cₜ)
  have hC : 0 < C := hCᵣ.trans_le (le_max_left ..)
  refine ⟨2 * C, by positivity, ?_⟩
  intro T A₀ B p P k m l U W hT hT' hB hp hP hk _ _ hSupport _ hU hW i
  let L := d k
  let M := d m
  let N := d l
  let X := solBlockNorm (yAct S) B T α 0 M U
  let Z := solBlockNorm (yAct S) B T β η N W
  let Λ := lossFactor S C₀ ϰ T B
  let A := ENNReal.ofReal C * Λ
  let R := L ^ (γ + ν - η) * M ^ (-α) * N ^ (-β)
  let Fᵣ := schauderProductInput S Q B i U W
  let Fₗ := schauderProductInput S Q.flip B i W U
  have hL : 0 < L := by dsimp [L]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hExp : γ + (ν - η) = γ + ν - η := by ring
  have hRight' : nlBlockNorm (yAct S) B P χ T γ ν L Fᵣ ≤ A * ENNReal.ofReal (R * N) * X * Z := by
    have h := hRight hT hT' hB hp hP hk hU hW i
    change _ ≤ ENNReal.ofReal Cᵣ * Λ * ENNReal.ofReal (L ^ (γ + (ν - (0 + η))) * M ^ (-α) *
      N ^ (-β + 1)) * X * Z at h
    rw [zero_add, hExp, Real.rpow_add hN, Real.rpow_one, ← mul_assoc] at h
    exact h.trans (by dsimp only [A]; gcongr; exact le_max_left ..)
  have hLeft' : nlBlockNorm (yAct S) B P χ T γ ν L Fₗ ≤ A * ENNReal.ofReal (R * M) * X * Z := by
    have h := hLeft hT hT' hB hp hP hk hW hU i
    change _ ≤ ENNReal.ofReal Cₗ * Λ * ENNReal.ofReal (L ^ (γ + (ν - (η + 0))) * N ^ (-β) *
      M ^ (-α + 1)) * Z * X at h
    rw [add_zero, hExp, Real.rpow_add hM, Real.rpow_one,
      show L ^ (γ + ν - η) * N ^ (-β) * (M ^ (-α) * M) = R * M by dsimp [R]; ring] at h
    rw [mul_right_comm _ Z X] at h
    exact h.trans (by dsimp only [A]; gcongr; exact (le_max_left Cₗ Cₜ).trans (le_max_right ..))
  have hTransfer' : nlBlockNorm (yAct S) B P χ T γ ν L Fₗ ≤
      A * ENNReal.ofReal (R * max L N) * X * Z := by
    have h := hTransfer hT hT' hB hp hP hk hSupport hW hU i
    change _ ≤ ENNReal.ofReal Cₜ * Λ * ENNReal.ofReal (L ^ (γ + (ν - (η + 0))) * N ^ (-β) *
      M ^ (-α) * max L N) * Z * X at h
    rw [add_zero, hExp,
      show L ^ (γ + ν - η) * N ^ (-β) * M ^ (-α) = R by dsimp [R]; ring,
      mul_right_comm _ Z X] at h
    exact h.trans (by dsimp only [A]; gcongr; exact (le_max_right Cₗ Cₜ).trans (le_max_right ..))
  have hLeftMin : nlBlockNorm (yAct S) B P χ T γ ν L Fₗ ≤
      A * ENNReal.ofReal (R * min M (max L N)) * X * Z := by
    rcases le_total M (max L N) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have hMin : min M (max L N) ≤ min L M + N := by
    rcases le_total L M with h | h
    · rw [min_eq_left h]
      exact (min_le_right ..).trans (max_le (by linarith) (by linarith))
    · rw [min_eq_right h]
      exact (min_le_left ..).trans (le_add_of_nonneg_right hN.le)
  change nlBlockNorm (yAct S) B P χ T γ ν L Fᵣ + nlBlockNorm (yAct S) B P χ T γ ν L Fₗ ≤
    ENNReal.ofReal (2 * C) * Λ * ENNReal.ofReal (R * (min L M + N)) * X * Z
  calc
    _ ≤ A * ENNReal.ofReal (R * N) * X * Z +
        A * ENNReal.ofReal (R * min M (max L N)) * X * Z := add_le_add hRight' hLeftMin
    _ ≤ A * ENNReal.ofReal (R * (min L M + N)) * X * Z +
        A * ENNReal.ofReal (R * (min L M + N)) * X * Z := by
      gcongr
      · exact le_add_of_nonneg_left (le_min hL.le hM.le)
    _ = _ := by
      dsimp only [A]
      rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat]
      simp only [two_mul, add_mul]

/-- Internal (L9098–9112). Apply weighted Schauder 1 with both
input orders, use `covD_bilin_apply`, then take the minimum. -/
theorem nlBlockNorm_covD_bilinear_le_min (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ α β γ η ν : ℝ, -1 < η → η ≤ ν → ν ≤ 0 →
      ∀ (Q : SchauderBilinear 𝔤 V), IsYEquivariant S Q →
      ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : SchauderCylinderField (OneFormVal 𝔤)}
          {p : OperatorKernel V} {P : OperatorKernel Y} {k m l : ℕ}
          {U W : SchauderCylinderField Y},
          0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          IsCovHeatKernel (schauderHiggsAct S) T B p → SchauderKernelChoice S T B p P →
          lowDyadicScale T ≤ d k → lowDyadicScale T ≤ d m → lowDyadicScale T ≤ d l →
          lossFactor S C₀ ϰ T B < ⊤ →
          solBlockNorm (yAct S) B T α 0 (d m) U < ⊤ →
          solBlockNorm (yAct S) B T β η (d l) W < ⊤ →
          ∀ i : Fin 2,
            let L := d k
            let M := d m
            let N := d l
            let A := ENNReal.ofReal C * lossFactor S C₀ ϰ T B
            let X := solBlockNorm (yAct S) B T α 0 M U
            let Z := solBlockNorm (yAct S) B T β η N W
            nlBlockNorm (yAct S) B P χ T γ ν L
                (schauderSpatialInput (yAct S) B i (fun t x => Q (U t x) (W t x))) ≤
              A * ENNReal.ofReal (min L (max M N) *
                L ^ (γ + ν - η) * M ^ (-α) * N ^ (-β)) * X * Z := by
  filter_upwards [Section7Draft.weighted_covariant_schauder_one S] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  intro α β γ η ν hη hην hν Q hQ χ hχ
  have hη₂ : -2 < η := by linarith
  obtain ⟨C₁, hAnchor⟩ := hϰ γ η ν hη₂ (hην.trans hν) (hη₂.trans_le hην) hν χ hχ
  let q := Q.toContinuousBilinearMap
  let _ : SeminormedAddCommGroup (Y →L[ℝ] Y) := ContinuousLinearMap.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ (Y →L[ℝ] Y) := ContinuousLinearMap.toNormedSpace
  let D := 1 + ‖q‖
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one q.opNorm_nonneg
  have hDnorm : ENNReal.ofReal D = 1 + ‖q‖ₑ := by
    dsimp only [D]
    rw [ENNReal.ofReal_add zero_le_one q.opNorm_nonneg, ENNReal.ofReal_one, ofReal_norm]
  let C := max 1 C₁ * D
  have hC₁ : 0 < max 1 C₁ := zero_lt_one.trans_le (le_max_left ..)
  have hC : 0 < C := mul_pos hC₁ hD
  refine ⟨2 * C, by positivity, ?_⟩
  intro T A₀ B p P k m l U W hT hT' hB hp hP hk _ _ _ hU hW i
  let L := d k
  let M := d m
  let N := d l
  let X := solBlockNorm (yAct S) B T α 0 M U
  let Z := solBlockNorm (yAct S) B T β η N W
  let Λ := lossFactor S C₀ ϰ T B
  let A := ENNReal.ofReal C * Λ
  let R := L ^ (γ + ν - η) * M ^ (-α) * N ^ (-β)
  let U' := schauderSpatialInput (yAct S) B i U
  let W' := schauderSpatialInput (yAct S) B i W
  let F : SchauderCylinderField Y := fun t x => Q (U t x) (W t x)
  let Fᵣ := schauderProductInput S Q B i U W
  let Fₗ := schauderProductInput S Q.flip B i W U
  let F' := schauderSpatialInput (yAct S) B i F
  let nl (f : SchauderCylinderField Y) := nlBlockNorm (yAct S) B P χ T γ ν L f
  have hL : 0 < L := by dsimp [L]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hU₀ : schauderWeightedJointENorm T 0 U ≤ ENNReal.ofReal (M ^ (-α)) * X := by
    simpa [parabolicOrder, spaceTimeDerivativeWord] using productPair_jointWord_le
      (w := []) hM (by decide) hU
  have hW₀ : schauderWeightedJointENorm T η W ≤ ENNReal.ofReal (N ^ (-β)) * Z := by
    simpa [parabolicOrder, spaceTimeDerivativeWord] using productPair_jointWord_le
      (w := []) hN (by decide) hW
  have hU₁ : schauderWeightedJointENorm T 0 U' ≤ ENNReal.ofReal (M ^ (-α + 1)) * X := by
    simpa [U', parabolicOrder, spaceTimeDerivativeWord] using productPair_jointWord_le
      (w := [some i]) hM (show 1 ≤ 10 by decide) hU
  have hW₁ : schauderWeightedJointENorm T η W' ≤ ENNReal.ofReal (N ^ (-β + 1)) * Z := by
    simpa [W', parabolicOrder, spaceTimeDerivativeWord] using productPair_jointWord_le
      (w := [some i]) hN (show 1 ≤ 10 by decide) hW
  have hUreg := schauderSliceC1_of_solBlockNorm_lt_top S hB.2.1 hU
  have hWreg := schauderSliceC1_of_solBlockNorm_lt_top S hB.2.1 hW
  have hFreg : schauderSliceC1 T F := schauderSliceC1_bilinear Q hUreg hWreg
  have hInt : Integrable (Function.uncurry F') (schauderCylinder T) :=
    integrable_schauderSpatialInput_bilinear S Q hQ hT (by simpa only [zero_add] using hη₂)
      hUreg hWreg i
      (hU₀.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU))
      (hW₀.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW))
      (hU₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU))
      (hW₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW))
  have hAnchor' (f : SchauderCylinderField Y) :
      (ENNReal.ofReal (L ^ (-γ)) * nl f ≤ ENNReal.ofReal C₁ * Λ *
        schauderWeightedScale T L η ν * schauderWeightedJointENorm T η f) ∧
      (schauderSliceC1 T f →
        ∀ a : Fin 2, Integrable (Function.uncurry (schauderSpatialInput (yAct S) B a f))
          (schauderCylinder T) →
          ENNReal.ofReal (L ^ (-(γ + 1))) * nl (schauderSpatialInput (yAct S) B a f) ≤
            ENNReal.ofReal C₁ * Λ * schauderWeightedScale T L η ν *
              schauderWeightedJointENorm T η f) := by
    have h := hAnchor (j := k) (φ := f) hT hT' hB hp hk
    have hExp : -(γ + 1) = -γ - 1 := by ring
    rw [hExp]
    rcases hP with ⟨q', hq', rfl⟩ | ⟨p', hp', rfl⟩
    · exact ⟨(h.1 q' hq').1 (by linarith), (h.1 q' hq').2 (by linarith)⟩
    · exact ⟨(h.2 p' hp').1 (by linarith), (h.2 p' hp').2 (by linarith)⟩
  have hBilin (f g : SchauderCylinderField Y) :
      schauderWeightedJointENorm T η (fun t x => Q (f t x) (g t x)) ≤ ENNReal.ofReal D *
        (schauderWeightedJointENorm T 0 f * schauderWeightedJointENorm T η g) := by
    rw [hDnorm]
    simpa only [zero_add, q, LinearMap.toContinuousBilinearMap_apply] using
      weightedJointENorm_bilinear_le q (T := T) (η₁ := 0) (η₂ := η) f g
  have hScaled {a b e : ℝ} {f g H : SchauderCylinderField Y}
      (hb : 0 ≤ b) (he : 0 ≤ e)
      (hf : schauderWeightedJointENorm T 0 f ≤ ENNReal.ofReal b * X)
      (hg : schauderWeightedJointENorm T η g ≤ ENNReal.ofReal e * Z)
      (h : ENNReal.ofReal (L ^ (-a)) * nl H ≤ ENNReal.ofReal C₁ * Λ *
        schauderWeightedScale T L η ν *
          schauderWeightedJointENorm T η (fun t x => Q (f t x) (g t x))) :
      nl H ≤ A * ENNReal.ofReal (L ^ (a + (ν - η)) * b * e) * X * Z := by
    have hscale : lowDyadicScale T ≤ L := hk
    rw [productPair_scale hT hT' hscale hην] at h
    calc
      _ ≤ ENNReal.ofReal (L ^ a) *
          (ENNReal.ofReal C₁ * Λ * ENNReal.ofReal (L ^ (ν - η)) *
            schauderWeightedJointENorm T η (fun t x => Q (f t x) (g t x))) :=
        productPair_unscale hL h
      _ ≤ ENNReal.ofReal (L ^ a) *
          (ENNReal.ofReal (max 1 C₁) * Λ * ENNReal.ofReal (L ^ (ν - η)) *
            (ENNReal.ofReal D * ((ENNReal.ofReal b * X) * (ENNReal.ofReal e * Z)))) := by
        gcongr
        · exact le_max_right ..
        · exact (hBilin f g).trans (by gcongr)
      _ = _ := by
        dsimp only [A, C]
        rw [Real.rpow_add hL]
        simp (disch := positivity) only [ENNReal.ofReal_mul]
        ac_rfl
  have hExp : γ + (ν - η) = γ + ν - η := by ring
  have hDirect : nl F' ≤ A * ENNReal.ofReal (R * L) * X * Z := by
    have h := hScaled (by positivity) (by positivity) hU₀ hW₀ ((hAnchor' F).2 hFreg i hInt)
    rw [show γ + 1 + (ν - η) = γ + ν - η + 1 by ring, Real.rpow_add hL, Real.rpow_one,
      show L ^ (γ + ν - η) * L * M ^ (-α) * N ^ (-β) = R * L by dsimp [R]; ring] at h
    exact h
  have hRight : nl Fᵣ ≤ A * ENNReal.ofReal (R * N) * X * Z := by
    have h := hScaled (by positivity) (by positivity) hU₀ hW₁ (hAnchor' Fᵣ).1
    rwa [hExp, Real.rpow_add hN, Real.rpow_one, ← mul_assoc] at h
  have hLeft : nl Fₗ ≤ A * ENNReal.ofReal (R * M) * X * Z := by
    have h := hScaled (by positivity) (by positivity) hU₁ hW₀ (hAnchor' Fₗ).1
    rwa [hExp, Real.rpow_add hM, Real.rpow_one,
      show L ^ (γ + ν - η) * (M ^ (-α) * M) * N ^ (-β) = R * M by dsimp [R]; ring] at h
  -- The slices supply the product rule on the support of the cylinder measure.
  have hEq : Function.uncurry F' =ᵐ[schauderCylinder T] Function.uncurry (Fᵣ + Fₗ) := by
    have hMem : ∀ᵐ z ∂schauderCylinder T, z ∈ Ioc (0 : ℝ) T ×ˢ (univ : Set Torus2) := by
      rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ]
      exact ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)
    exact hMem.mono fun z hz =>
      covD_bilinear_eq_add_of_sliceC1 S Q hQ B U W hUreg hWreg i z.1 hz.1 z.2
  have hSplit : nl F' ≤ nl Fᵣ + nl Fₗ :=
    (nlBlockNorm_congr_ae_cylinder (yAct S) B P χ γ ν L hEq).le.trans
      (nlBlockNorm_add_le P χ γ ν L Fᵣ Fₗ)
  have hDouble (b : ℝ) :
      A * ENNReal.ofReal b * X * Z + A * ENNReal.ofReal b * X * Z =
        ENNReal.ofReal (2 * C) * Λ * ENNReal.ofReal b * X * Z := by
    dsimp only [A]
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat]
    simp only [two_mul, add_mul]
  change nl F' ≤ ENNReal.ofReal (2 * C) * Λ *
    ENNReal.ofReal (min L (max M N) * L ^ (γ + ν - η) * M ^ (-α) * N ^ (-β)) * X * Z
  rw [show min L (max M N) * L ^ (γ + ν - η) * M ^ (-α) * N ^ (-β) =
    R * min L (max M N) by dsimp [R]; ring, ← hDouble]
  rcases le_total L (max M N) with h | h
  · rw [min_eq_left h]
    exact hDirect.trans le_self_add
  · rw [min_eq_right h]
    apply hSplit.trans (add_le_add (hRight.trans ?_) (hLeft.trans ?_))
    · gcongr
      exact le_max_right ..
    · gcongr
      exact le_max_left ..

end YangMillsGlobal.Proofs

end
