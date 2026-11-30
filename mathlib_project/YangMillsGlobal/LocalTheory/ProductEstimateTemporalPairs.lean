/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.LocalTheory.ProductEstimateInputs

import YangMillsGlobal.Frozen.Section7.WeightedCovariantSchauderTwo

/-! # Temporal product bounds for a pair of blocks

Internal estimates from `Yang-Mills_Global.tex` §7.3 (L8941–8950 and L9150–9168).
Weighted Schauder 2 and the temporal product estimate bound the outer derivative
and the derivative on the second input. The latter uses both endpoint regularities
of the modified solution-block norm.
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

private theorem eventually_temporalPair_schauder (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), 1 ≤ rOf ϰ ∧
      ∀ γ a η ν : ℝ, -2 < a → a ≤ 0 → -2 < η → η ≤ ν → -2 < ν → ν ≤ 0 →
        ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
          ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : SchauderCylinderField (OneFormVal 𝔤)}
            {p : OperatorKernel V} {P : OperatorKernel Y} {k : ℕ},
            0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
            IsCovHeatKernel (schauderHiggsAct S) T B p → SchauderKernelChoice S T B p P →
            lowDyadicScale T ≤ d k →
            ∀ (m : SchauderInputDerivative) (f : SchauderCylinderField Y),
              schauderInputOrder m < 2 + a + η →
              Integrable (Function.uncurry f) (schauderCylinder T) →
              schauderDerivativeInputPremises (yAct S) B T f m →
              nlBlockNorm (yAct S) B P χ T γ ν (d k)
                  (schauderDifferentiatedInput (yAct S) B f m) ≤
                ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                  ENNReal.ofReal (d k ^ (γ + ν - η + schauderInputOrder m - a + 2 / rOf ϰ)) *
                  timeRegLrENorm T (a / 2) (ENNReal.ofReal (rOf ϰ))
                    (schauderWeightedField η f) := by
  filter_upwards [Section7Draft.weighted_covariant_schauder_two S] with C₀ hSchauder
  filter_upwards [hSchauder, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ϰ hSchauder hϰ
  have hr := one_le_rOf hϰ.1 hϰ.2.le
  let r := ENNReal.ofReal (rOf ϰ)
  have hr' : 1 ≤ r := by simpa [r] using ENNReal.ofReal_le_ofReal hr
  refine ⟨hr, ?_⟩
  intro γ a η ν ha ha₀ hη hην hν hν₀ χ hχ
  obtain ⟨C, hC⟩ := hSchauder γ a η ν ha ha₀ hη (hην.trans hν₀) hν hν₀ r hr' χ hχ
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro T A₀ B p P k hT hT₁ hB hp hP hk m f hm hf hd
  let L := d k
  let Λ := lossFactor S C₀ ϰ T B
  let R := timeRegLrENorm T (a / 2) r (schauderWeightedField η f)
  let G := nlBlockNorm (yAct S) B P χ T γ ν L (schauderDifferentiatedInput (yAct S) B f m)
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨hCurv, hFlat⟩ := hC (φ := f) hT hT₁ hB hp hk
  have hRaw : inputNormalization L γ m * G ≤
      ENNReal.ofReal C * Λ * schauderWeightedScale T L η ν * schauderTemporalScale L a r * R := by
    cases m with
    | none =>
      change 0 < 2 + a + η at hm
      rcases hP with ⟨q, hq, rfl⟩ | ⟨p', hp', rfl⟩
      · exact (hCurv q hq).1 hm hf
      · exact (hFlat p' hp').1 hm hf
    | some i =>
      change 1 < 2 + a + η at hm
      rcases hP with ⟨q, hq, rfl⟩ | ⟨p', hp', rfl⟩
      · exact (hCurv q hq).2 hm hd.1 hf i hd.2
      · exact (hFlat p' hp').2 hm hd.1 hf i hd.2
  have hFloor : 0 ≤ lowDyadicScale T := by
    obtain ⟨j, hj⟩ := exists_lowDyadicScale_eq_two_pow hT hT₁
    rw [hj]
    positivity
  have hWeight : schauderWeightedScale T L η ν = ENNReal.ofReal (L ^ (ν - η)) := by
    unfold schauderWeightedScale
    rw [max_eq_left (Real.rpow_le_rpow hFloor hk (sub_nonneg.mpr hην))]
  have hNorm : inputNormalization L γ m =
      ENNReal.ofReal (L ^ (-(γ + schauderInputOrder m))) := by
    cases m with
    | none => simp only [inputNormalization, schauderInputOrder, add_zero]
    | some i => rw [inputNormalization, schauderInputOrder, neg_add_rev, add_comm, sub_eq_add_neg]
  let D := ENNReal.ofReal (L ^ (γ + schauderInputOrder m))
  have hCancel : D * inputNormalization L γ m = 1 := by
    rw [hNorm, show D = _ from rfl, ← ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _),
      ← Real.rpow_add hL, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  have hScale : D * schauderWeightedScale T L η ν * schauderTemporalScale L a r =
      ENNReal.ofReal (L ^ (γ + ν - η + schauderInputOrder m - a + 2 / rOf ϰ)) := by
    rw [hWeight, schauderTemporalScale, ENNReal.toReal_ofReal (zero_le_one.trans hr)]
    dsimp only [D]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hL.le _) (Real.rpow_nonneg hL.le _)),
      ← Real.rpow_add hL, ← Real.rpow_add hL]
    congr 2
    ring
  calc
    G = D * (inputNormalization L γ m * G) := by rw [← mul_assoc, hCancel, one_mul]
    _ ≤ D * (ENNReal.ofReal C * Λ * schauderWeightedScale T L η ν *
        schauderTemporalScale L a r * R) := mul_le_mul_right hRaw _
    _ = ENNReal.ofReal C * Λ * (D * schauderWeightedScale T L η ν *
        schauderTemporalScale L a r) * R := by ac_rfl
    _ ≤ _ := by
      rw [hScale]
      gcongr
      exact le_max_left _ _

private theorem temporalPair_jointWord_lt_top (S : YMHSetting n 𝔤 V)
    {T α η M : ℝ} {B : SchauderCylinderField (OneFormVal 𝔤)} {U : SchauderCylinderField Y}
    (hM : 0 < M) (hU : solBlockNorm (yAct S) B T α η M U < ⊤)
    (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) :
    schauderWeightedJointENorm T η (spaceTimeDerivativeWord (yAct S) B T U w) < ⊤ :=
  (schauderWeightedJointENorm_word_le_weightedWordSup
    (isParabolicC10On_of_solBlockNorm_ne_top hU.ne) hw).trans_lt
    ((weightedWordSup_le_scaled_solBlockNorm (yAct S) B hM U w hw).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU))

private theorem temporalPair_mul_majorants {F G Λ X Z : ℝ≥0∞} {C₁ C₂ s t : ℝ}
    (hC₁ : 0 ≤ C₁) (hs : 0 ≤ s)
    (hF : F ≤ ENNReal.ofReal C₁ * Λ * ENNReal.ofReal s * G)
    (hG : G ≤ ENNReal.ofReal C₂ * ENNReal.ofReal t * X * Z) :
    F ≤ ENNReal.ofReal (C₁ * C₂) * Λ * ENNReal.ofReal (s * t) * X * Z := by
  refine hF.trans ((mul_le_mul_right hG _).trans_eq ?_)
  rw [ENNReal.ofReal_mul hC₁, ENNReal.ofReal_mul hs]
  ac_rfl

/-- Internal (L8941–8950). Apply weighted Schauder 2
at order one and `timeRegLrENorm_weighted_bilinear_word_le` for the empty word. -/
theorem nlBlockNorm_covD_bilinear_le_of_modSolBlockNorm (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ α β γ η ν c ε : ℝ, α < 0 → -1 < α - ε + η → η ≤ ν → ν ≤ 0 →
      -1 ≤ α - ε → -α + 2 * ε ≤ 2 → 0 < c → 0 < ε →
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
          modSolBlockNorm (yAct S) B ϰ T α (d m) U < ⊤ →
          solBlockNorm (yAct S) B T β η (d l) W < ⊤ →
          ∀ i : Fin 2,
            let L := d k
            let M := d m
            let N := d l
            let A := ENNReal.ofReal C * lossFactor S C₀ ϰ T B
            let X := modSolBlockNorm (yAct S) B ϰ T α M U
            let Z := solBlockNorm (yAct S) B T β η N W
            nlBlockNorm (yAct S) B P χ T γ ν L
                (schauderSpatialInput (yAct S) B i (fun t x => Q (U t x) (W t x))) ≤
              A * ENNReal.ofReal (L ^ (γ + ν - η + 1 - α + 2 / rOf ϰ + ε) *
                M ^ (-ε) * N ^ (-α - β + 2 * ε)) * X * Z := by
  filter_upwards [eventually_temporalPair_schauder S] with C₀ hSchauder
  filter_upwards [hSchauder] with ϰ hSchauder
  obtain ⟨hr, hSchauder⟩ := hSchauder
  intro α β γ η ν c ε hα hOrder hην hν ha hb hc hε Q hQ χ hχ
  have hη₂ : -2 < η := by linarith
  obtain ⟨C₁, hC₁, hSpace⟩ :=
    hSchauder γ (α - ε) η ν (by linarith) (by linarith) hη₂
      hην (hη₂.trans_le hην) hν χ hχ
  obtain ⟨C₂, hC₂, hTime⟩ :=
    timeRegLrENorm_weighted_bilinear_word_le S Q (α := α) (β := β) (η := η)
      (a := α - ε) (b := -α + 2 * ε) ⟨ha, by linarith⟩ (by linarith)
      (by linarith) hb (by linarith) hr hc
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  intro T A₀ B p P k m l U W hT hT₁ hB hp hP hk _ _ hSupport _ hU hW i
  dsimp only
  have hM : 0 < d m := by positivity
  have hN : 1 ≤ d l := one_le_pow₀ (by norm_num)
  have hUbase : solBlockNorm (yAct S) B T α 0 (d m) U < ⊤ :=
    lt_of_le_of_lt le_self_add hU
  have hU₀ := temporalPair_jointWord_lt_top S hM hUbase [] (by decide)
  have hW₀ := temporalPair_jointWord_lt_top S (zero_lt_one.trans_le hN) hW [] (by decide)
  have hU₁ := temporalPair_jointWord_lt_top S hM hUbase [some i] (by simp [parabolicOrder])
  have hW₁ := temporalPair_jointWord_lt_top S (zero_lt_one.trans_le hN) hW [some i]
    (by simp [parabolicOrder])
  have hUC := schauderSliceC1_of_solBlockNorm_lt_top S hB.2.1 hUbase
  have hWC := schauderSliceC1_of_solBlockNorm_lt_top S hB.2.1 hW
  have hInt : -2 < 0 + η := by linarith
  have hSpace := hSpace hT hT₁ hB hp hP hk (some i) (fun t x => Q (U t x) (W t x))
    (by change 1 < 2 + (α - ε) + η; linarith)
    (integrable_bilinear_of_weightedJointENorm_lt_top Q hT hInt hU₀ hW₀)
    ⟨schauderSliceC1_bilinear Q hUC hWC,
      integrable_schauderSpatialInput_bilinear S Q hQ hT hInt hUC hWC i hU₀ hW₀ hU₁ hW₁⟩
  have hTime := hTime [] (by decide) hT (by linarith) hM hN hSupport hU hW
  have hBound := temporalPair_mul_majorants hC₁.le (Real.rpow_nonneg (by positivity) _)
    hSpace hTime
  simpa only [schauderDifferentiatedInput, schauderInputOrder, spaceTimeDerivativeWord,
    show parabolicOrder [] = 0 from rfl, Nat.cast_zero, add_zero,
    show γ + ν - η + 1 - (α - ε) + 2 / rOf ϰ =
      γ + ν - η + 1 - α + 2 / rOf ϰ + ε by ring,
    show α - ε - α = -ε by ring, show -β + (-α + 2 * ε) = -α - β + 2 * ε by ring,
    mul_assoc] using hBound

/-- Internal (L9150–9168). Apply weighted
Schauder 2 at order zero and the weighted temporal product for one derivative. Take the
minimum of the estimates for the two endpoint regularities of the modified norm. -/
theorem nlBlockNorm_bilinear_covD_right_le_of_modSolBlockNorm (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ α β γ η ν c ε' : ℝ, -1 ≤ α → α < 0 → -1 < η → η ≤ ν → ν ≤ 0 →
      0 < c → 0 < ε' → ε' ≤ 1 →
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
          modSolBlockNorm (yAct S) B ϰ T α (d m) U < ⊤ →
          solBlockNorm (yAct S) B T β η (d l) W < ⊤ →
          ∀ i : Fin 2,
            let L := d k
            let M := d m
            let N := d l
            let A := ENNReal.ofReal C * lossFactor S C₀ ϰ T B
            let X := modSolBlockNorm (yAct S) B ϰ T α M U
            let Z := solBlockNorm (yAct S) B T β η N W
            nlBlockNorm (yAct S) B P χ T γ ν L (schauderProductInput S Q B i U W) ≤
              A * ENNReal.ofReal
                (min (L ^ (γ + ν - η + 1 + 2 / rOf ϰ) * M ^ (-1 - α) * N ^ (2 - β + ε'))
                  (L ^ (γ + ν - η - α + 2 / rOf ϰ) * N ^ (1 - α - β + ε'))) * X * Z := by
  filter_upwards [eventually_temporalPair_schauder S] with C₀ hSchauder
  filter_upwards [hSchauder] with ϰ hSchauder
  obtain ⟨hr, hSchauder⟩ := hSchauder
  intro α β γ η ν c ε' hα₁ hα hη hην hν hc hε' hε'₁ Q _ χ hχ
  have hη₂ : -2 < η := by linarith
  have endpoint (a : ℝ) (ha : a ∈ Icc (-1 : ℝ) α) :
      ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : SchauderCylinderField (OneFormVal 𝔤)}
          {p : OperatorKernel V} {P : OperatorKernel Y} {k m l : ℕ}
          {U W : SchauderCylinderField Y},
          0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          IsCovHeatKernel (schauderHiggsAct S) T B p → SchauderKernelChoice S T B p P →
          lowDyadicScale T ≤ d k →
          (∀ t ∈ Icc (0 : ℝ) T, t < c / (d l) ^ 2 → W t = 0) →
          modSolBlockNorm (yAct S) B ϰ T α (d m) U < ⊤ →
          solBlockNorm (yAct S) B T β η (d l) W < ⊤ →
          ∀ i : Fin 2,
            nlBlockNorm (yAct S) B P χ T γ ν (d k) (schauderProductInput S Q B i U W) ≤
              ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                ENNReal.ofReal (d k ^ (γ + ν - η - a + 2 / rOf ϰ) *
                  d m ^ (a - α) * d l ^ (1 - a - β + ε')) *
                modSolBlockNorm (yAct S) B ϰ T α (d m) U *
                solBlockNorm (yAct S) B T β η (d l) W := by
    have ha₀ := ha.2.trans_lt hα
    obtain ⟨C₁, hC₁, hSpace⟩ := hSchauder γ a η ν (by linarith [ha.1]) ha₀.le hη₂
      hην (hη₂.trans_le hην) hν χ hχ
    obtain ⟨C₂, hC₂, hTime⟩ :=
      timeRegLrENorm_weighted_bilinear_word_le S Q (α := α) (β := β) (η := η)
        (a := a) (b := -a + ε') ha ha₀ (by linarith) (by linarith [ha.1]) (by linarith) hr hc
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
    intro T A₀ B p P k m l U W hT hT₁ hB hp hP hk hSupport hU hW i
    have hM : 0 < d m := by positivity
    have hN : 1 ≤ d l := one_le_pow₀ (by norm_num)
    have hUbase : solBlockNorm (yAct S) B T α 0 (d m) U < ⊤ :=
      lt_of_le_of_lt le_self_add hU
    have hU₀ := temporalPair_jointWord_lt_top S hM hUbase [] (by decide)
    have hW₁ := temporalPair_jointWord_lt_top S (zero_lt_one.trans_le hN) hW [some i]
      (by simp [parabolicOrder])
    have hSpace := hSpace hT hT₁ hB hp hP hk none (schauderProductInput S Q B i U W)
      (by change 0 < 2 + a + η; linarith [ha.1])
      (integrable_bilinear_of_weightedJointENorm_lt_top Q hT (by linarith : -2 < 0 + η) hU₀ hW₁)
      trivial
    have hTime := hTime [some i] (by simp [parabolicOrder]) hT (by linarith) hM hN
      hSupport hU hW
    have hBound := temporalPair_mul_majorants hC₁.le (Real.rpow_nonneg (by positivity) _)
      hSpace hTime
    simpa only [schauderDifferentiatedInput, schauderInputOrder, spaceTimeDerivativeWord,
      show parabolicOrder [some i] = 1 from rfl, Nat.cast_one, add_zero,
      show -β + (-a + ε') + 1 = 1 - a - β + ε' by ring,
      mul_assoc] using hBound
  obtain ⟨C₁, hC₁, hLeft⟩ := endpoint (-1) ⟨le_rfl, hα₁⟩
  obtain ⟨C₂, _, hRight⟩ := endpoint α ⟨hα₁, le_rfl⟩
  refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left _ _), ?_⟩
  intro T A₀ B p P k m l U W hT hT₁ hB hp hP hk _ _ hSupport _ hU hW i
  dsimp only
  rw [ENNReal.ofReal_min, mul_min, min_mul, min_mul]
  apply le_min
  · refine (hLeft hT hT₁ hB hp hP hk hSupport hU hW i).trans ?_
    rw [show γ + ν - η - (-1) = γ + ν - η + 1 by ring,
      show 1 - (-1 : ℝ) - β + ε' = 2 - β + ε' by ring]
    gcongr
    exact le_max_left _ _
  · refine (hRight hT hT₁ hB hp hP hk hSupport hU hW i).trans ?_
    rw [sub_self α, Real.rpow_zero, mul_one]
    gcongr
    exact le_max_right _ _

end YangMillsGlobal.Proofs
