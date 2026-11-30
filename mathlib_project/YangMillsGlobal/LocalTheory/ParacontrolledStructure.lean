/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.IsYEquivariant
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.ModSolBlockNorm
public import YangMillsGlobal.Frozen.Local.ModSolNorm
public import YangMillsGlobal.Frozen.Local.SolNorm
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.Lambda1Of
public import YangMillsGlobal.Frozen.Params.Reg1Of
public import YangMillsGlobal.Frozen.Params.RoughDataWeightOf
public import YangMillsGlobal.Frozen.Params.ThetaOf
public import YangMillsGlobal.Frozen.Params.ThetaPrimeOf
public import YangMillsGlobal.Heat.BackwardKernelEquation

import YangMillsGlobal.Frozen.Section7.WeightedDyadicDuhamelBilinearCommutator
import YangMillsGlobal.Frozen.Section7.CovariantSchauderOne
import YangMillsGlobal.Frozen.Section7.WeightedDyadicDuhamelCovDCommutator
import YangMillsGlobal.Frozen.Section8.DuhamelApproximationNoF
import YangMillsGlobal.Frozen.Section8.TrichotomyTwo
import YangMillsGlobal.Frozen.Section8.TrichotomyThree
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.ParacontrolledMap
import YangMillsGlobal.LocalTheory.ProductEstimateInputs
import YangMillsGlobal.LocalTheory.SchauderAndParaproduct
import YangMillsGlobal.LocalTheory.SolutionNormSeries
import YangMillsGlobal.LocalTheory.WeightedSchauderAssembly
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Estimates for the structure of the paracontrolled term

The comparable-scale Duhamel comparison and two commutators in `Yang-Mills_Global.tex`
L10338–10371, and the noncomparable-scale comparator in L10373–10387 and L10411–10425.
These yield the localized and summed X-structure estimates in L10313–10328 and L10389–10425.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)

/-- Internal weighted L∞ on the positive-time cylinder as in A-020 (L10315–10327). -/
@[expose] noncomputable def weightedPointwiseENorm {E : Type*} [NormedAddCommGroup E]
    (T η : ℝ) (f : ℝ → Torus2 → E) : ℝ≥0∞ :=
  ⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ENNReal.ofReal (t ^ (-η / 2)) * ‖f t x‖ₑ

local notation "Pt" => weightedPointwiseENorm

private theorem xStructure_pointwise_at_le {E : Type*} [NormedAddCommGroup E]
    {T η : ℝ} (f : ℝ → Torus2 → E) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
    ENNReal.ofReal (t ^ (-η / 2)) * ‖f t x‖ₑ ≤ Pt T η f :=
  le_iSup₂_of_le t ht (le_iSup (fun y : Torus2 => ENNReal.ofReal (t ^ (-η / 2)) * ‖f t y‖ₑ) x)

private theorem xStructure_bilinearBound_pos {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : E →ₗ[ℝ] E →ₗ[ℝ] E) : 0 < schauderBilinearBound Q := by
  unfold schauderBilinearBound
  positivity

private theorem xStructure_ofReal_bilinearBound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : E →ₗ[ℝ] E →ₗ[ℝ] E) :
    ENNReal.ofReal (schauderBilinearBound Q) = 1 + ‖Q.toContinuousBilinearMap‖ₑ := by
  rw [schauderBilinearBound, ENNReal.ofReal_add zero_le_one (norm_nonneg _),
    ENNReal.ofReal_one, ofReal_norm]

private theorem xStructure_pointwise_bilinear_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : E →ₗ[ℝ] E →ₗ[ℝ] E) (T η : ℝ) (f g : ℝ → Torus2 → E) :
    Pt T η (fun t x => Q (f t x) (g t x)) ≤
      ENNReal.ofReal (schauderBilinearBound Q) * Pt T η f *
        (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖g t x‖ₑ) := by
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  have hQ : ‖Q (f t x) (g t x)‖ₑ ≤
      ENNReal.ofReal (schauderBilinearBound Q) * ‖f t x‖ₑ * ‖g t x‖ₑ := by
    simp only [← ofReal_norm,
      ← ENNReal.ofReal_mul (xStructure_bilinearBound_pos Q).le,
      ← ENNReal.ofReal_mul (mul_nonneg (xStructure_bilinearBound_pos Q).le (norm_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    exact (Q.toContinuousBilinearMap.le_opNorm₂ (f t x) (g t x)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by simp [schauderBilinearBound]) (norm_nonneg _)) (norm_nonneg _))
  calc
    _ ≤ ENNReal.ofReal (t ^ (-η / 2)) *
        (ENNReal.ofReal (schauderBilinearBound Q) * ‖f t x‖ₑ * ‖g t x‖ₑ) :=
      mul_le_mul_right hQ _
    _ = ENNReal.ofReal (schauderBilinearBound Q) *
        (ENNReal.ofReal (t ^ (-η / 2)) * ‖f t x‖ₑ) * ‖g t x‖ₑ := by ac_rfl
    _ ≤ _ := mul_le_mul' (mul_le_mul_right (xStructure_pointwise_at_le f ht x) _)
      (le_iSup₂_of_le t ht (le_iSup (fun y : Torus2 => ‖g t y‖ₑ) x))

private theorem xStructure_pointwise_zero {E : Type*} [NormedAddCommGroup E]
    {T η : ℝ} {f : ℝ → Torus2 → E} (hf : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, f t x = 0) :
    Pt T η f = 0 := by
  apply nonpos_iff_eq_zero.mp
  exact iSup₂_le fun t ht => iSup_le fun x => by simp [hf t ht x]

private theorem xStructure_duhamel_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (P : OperatorKernel E) (χ : ℝ → ℝ) (K : ℝ)
    {T : ℝ} {f : ℝ → Torus2 → E} (hf : ∀ s ∈ Ioc (0 : ℝ) T, f s = 0)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) : dyadicDuhamel P χ K f t = 0 := by
  have heq : dyadicDuhamel P χ K f t = dyadicDuhamel P χ K 0 t :=
    funext (dyadicDuhamel_congr_Ioo P χ K fun s hs => hf s ⟨hs.1, hs.2.le.trans ht.2⟩)
  rw [heq]
  ext x
  simp [dyadicDuhamel]

private theorem xStructure_heatOperator_le (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T η a M : ℝ} (hM : 0 < M)
    (W : ℝ → Torus2 → Y) :
    Pt T η (fun t x => derivWithin (fun s => W s x) (Ioc 0 T) t -
        covLap (yAct S) (B t) (W t) x) ≤
      3 * (ENNReal.ofReal (M ^ (1 + a)) * solBlockNorm (yAct S) B T (1 - a) η M W) := by
  let Z := ENNReal.ofReal (M ^ (1 + a)) * solBlockNorm (yAct S) B T (1 - a) η M W
  have hword (w : List (Option (Fin 2))) (hw : parabolicOrder w = 2) :
      Pt T η (spaceTimeDerivativeWord (yAct S) B T W w) ≤ Z := by
    have h := weightedWordSup_le_scaled_solBlockNorm (yAct S) B (T := T) (α := 1 - a) (η := η)
      hM W w (hw ▸ (by decide : 2 ≤ 10))
    rw [hw, Nat.cast_ofNat, show -(1 - a) + 2 = 1 + a by ring] at h
    exact h
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  have htime : ENNReal.ofReal (t ^ (-η / 2)) *
      ‖derivWithin (fun s => W s x) (Ioc 0 T) t‖ₑ ≤ Z :=
    (xStructure_pointwise_at_le _ ht x).trans (hword [none] rfl)
  have hspace (i : Fin 2) : ENNReal.ofReal (t ^ (-η / 2)) *
      ‖covD (yAct S) (B t) i (covD (yAct S) (B t) i (W t)) x‖ₑ ≤ Z :=
    (xStructure_pointwise_at_le _ ht x).trans (hword [some i, some i] rfl)
  change ENNReal.ofReal (t ^ (-η / 2)) * ‖derivWithin (fun s => W s x) (Ioc 0 T) t -
    ∑ i : Fin 2, covD (yAct S) (B t) i (covD (yAct S) (B t) i (W t)) x‖ₑ ≤ 3 * Z
  rw [Fin.sum_univ_two]
  rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
  have h := enorm_add_le (derivWithin (fun s => W s x) (Ioc 0 T) t)
    (-(covD (yAct S) (B t) 0 (covD (yAct S) (B t) 0 (W t)) x +
      covD (yAct S) (B t) 1 (covD (yAct S) (B t) 1 (W t)) x))
  rw [← sub_eq_add_neg, enorm_neg] at h
  apply (mul_le_mul_right h _).trans
  rw [mul_add]
  have hs := mul_le_mul_right (enorm_add_le
    (covD (yAct S) (B t) 0 (covD (yAct S) (B t) 0 (W t)) x)
    (covD (yAct S) (B t) 1 (covD (yAct S) (B t) 1 (W t)) x))
    (ENNReal.ofReal (t ^ (-η / 2)))
  rw [mul_add] at hs
  exact (add_le_add htime (hs.trans (add_le_add (hspace 0) (hspace 1)))).trans_eq
    (add_assoc Z Z Z).symm

private theorem xStructure_field_le (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T η a M : ℝ} (hM : 0 < M)
    (W : ℝ → Torus2 → Y) :
    Pt T η W ≤ ENNReal.ofReal (M ^ (-1 + a)) * solBlockNorm (yAct S) B T (1 - a) η M W := by
  have h := weightedWordSup_le_scaled_solBlockNorm (yAct S) B (α := 1 - a) (η := η)
    (T := T) hM W [] (by decide)
  simpa only [weightedWordSup, weightedPointwiseENorm, spaceTimeDerivativeWord,
    parabolicOrder, List.map_nil, List.sum_nil, Nat.cast_zero, add_zero,
    show -(1 - a) = -1 + a by ring] using h

/-- Internal (L10338–10371). Apply Duhamel comparison, the integral commutator after
sealing, and the derivative commutator. The three prefactors precede frequency absorption. -/
theorem xStructure_comparable_pieces (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧
      ∀ η : ℝ, -1 + reg1Of ϰ - kappaOf ϰ ≤ η → η ≤ 0 →
      ∀ Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y, IsYEquivariant S Q →
        ∃ C : ℝ, 0 < C ∧
          ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
            {q p' : OperatorKernel (OneFormVal 𝔤)} {p : OperatorKernel V} {j l k : ℕ}
            {W g : ℝ → Torus2 → Y},
            0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
            lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
            IsCovHeatKernelCurv S S.bracket T B q →
            IsCovHeatKernel (oneFormAct S.bracket) T B p' →
            IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
            lowDyadicScale T ≤ d j → lowDyadicScale T ≤ d l → lowDyadicScale T ≤ d k →
            ∀ i : Fin 2,
              let A := yAct S
              let M := d l
              let N := d k
              let K := d j
              let a := reg1Of ϰ
              let κ := kappaOf ϰ
              let w := roughDataWeightOf ϰ
              let δ := deltaLossOf ϰ
              let D := dyadicDuhamel (yKernel p' p) χ K
              let DF := dyadicDuhamel (yKernel q p) χ K
              let dg := fun s => covD A (B s) i (g s)
              let F := fun s y => Q (W s y) (dg s y)
              let R := ENNReal.ofReal C * solBlockNorm A B T (1 - a) η M W *
                modSolBlockNorm A B ϰ T (-κ) N g
              Pt T η (DF F - D F) ≤
                ENNReal.ofReal (T ^ (-(1 - w) / 2 - δ) * K ^ (-3 + w) *
                  M ^ (-1 + a) * N ^ (1 + κ)) * R ∧
              Pt T η (fun t x => D F t x - Q (W t x) (D dg t x)) ≤
                ENNReal.ofReal (T ^ (-δ) * (K ^ (-4 : ℝ) * M ^ (1 + a) +
                  K ^ (-3 : ℝ) * M ^ a) * N ^ (1 + κ)) * R ∧
              Pt T η (fun t x => Q (W t x)
                (D dg t x - covD A (B t) i (D g t) x)) ≤
                ENNReal.ofReal (T ^ (-(1 - w) / 2 - δ) * K ^ (-2 + w) *
                  M ^ (-1 + a) * N ^ κ) * R := by
  have hy := yAct_bracket_and_skew S
  filter_upwards [Section78Draft.duhamel_approximation_no_F S,
    Section7Draft.weighted_dyadicDuhamel_bilinear_commutator_le S,
    Section7Draft.weighted_dyadicDuhamel_covD_commutator_le S (yAct S) hy.1 hy.2]
    with C₀ hApprox hBilinear hDerivative
  filter_upwards [hApprox, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hApprox hϰ
  have ha : 0 ≤ reg1Of ϰ := pow_nonneg hϰ.1.le _
  have hκ₀ : 0 ≤ kappaOf ϰ := pow_nonneg hϰ.1.le _
  have hκ₁ : kappaOf ϰ ≤ 1 / 2 := by
    exact (pow_le_pow_left₀ hϰ.1.le hϰ.2.le 64).trans (by norm_num)
  intro χ hχ
  obtain ⟨U, hU, hApprox⟩ := hApprox χ hχ
  obtain ⟨C₅, hC₅, hDerivative⟩ := hDerivative ϰ (mul_nonneg (by norm_num) hκ₀)
    (by unfold roughDataWeightOf; linarith) χ hχ
  let T₀ := min U (1 / 128)
  refine ⟨T₀, lt_min hU (by norm_num), min_le_right _ _, ?_⟩
  intro η hηlow hη Q hQ
  have hη' : -2 < η := by linarith
  obtain ⟨C₄, hC₄, hBilinear⟩ := hBilinear ϰ η hη' hη Q hQ χ hχ
  obtain ⟨Cq, hApprox⟩ := hApprox η hη' hη
  let CQ := schauderBilinearBound Q
  let C := max (max Cq 1 * CQ) (max (3 * C₄) (C₅ * CQ))
  have hCQ : 0 < CQ := xStructure_bilinearBound_pos Q
  have hC : 0 < C := by
    exact (mul_pos (zero_lt_one.trans_le (le_max_right Cq 1)) hCQ).trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro T A₀ B q p' p j l k W g hT hT₀ hB hLoss hq hp' hp hj _ _ i A M N K a κ w δ D DF dg F R
  let Z := solBlockNorm A B T (1 - a) η M W
  let X := modSolBlockNorm A B ϰ T (-κ) N g
  change Pt T η (DF F - D F) ≤
      ENNReal.ofReal (T ^ (-(1 - w) / 2 - δ) * K ^ (-3 + w) *
        M ^ (-1 + a) * N ^ (1 + κ)) * R ∧
    Pt T η (fun t x => D F t x - Q (W t x) (D dg t x)) ≤
      ENNReal.ofReal (T ^ (-δ) * (K ^ (-4 : ℝ) * M ^ (1 + a) +
        K ^ (-3 : ℝ) * M ^ a) * N ^ (1 + κ)) * R ∧
    Pt T η (fun t x => Q (W t x) (D dg t x - covD A (B t) i (D g t) x)) ≤
      ENNReal.ofReal (T ^ (-(1 - w) / 2 - δ) * K ^ (-2 + w) *
        M ^ (-1 + a) * N ^ κ) * R
  have hTsmall : T ≤ 1 / 128 := hT₀.trans (min_le_right _ _)
  have hM : 0 < M := by dsimp only [M]; positivity
  have hN : 0 < N := by dsimp only [N]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  have hBase : solBlockNorm A B T (-κ) 0 N g ≤ X := le_self_add
  -- A zero block forces the corresponding cylinder field to vanish, even if the
  -- other block has infinite norm.
  by_cases hZero : Z = 0 ∨ X = 0
  · have hWg : (∀ t ∈ Ioc (0 : ℝ) T, W t = 0) ∨
        (∀ t ∈ Ioc (0 : ℝ) T, g t = 0 ∧ dg t = 0) := by
      rcases hZero with hZ | hX
      · exact Or.inl fun t ht => (eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B hM W hZ t ht).1
      · have hg := eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B hN g
          (nonpos_iff_eq_zero.mp (hBase.trans_eq hX))
        exact Or.inr fun t ht => ⟨(hg t ht).1, (hg t ht).2 i⟩
    have hF (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) : F t = 0 := by
      funext x
      rcases hWg with hW | hg
      · simp [F, hW t ht]
      · simp [F, (hg t ht).2]
    have hDF (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) : DF F t = 0 :=
      xStructure_duhamel_zero _ χ K hF ht
    have hD (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) : D F t = 0 :=
      xStructure_duhamel_zero _ χ K hF ht
    refine ⟨?_, ?_, ?_⟩
    · rw [xStructure_pointwise_zero fun t ht x => by
        change DF F t x - D F t x = 0
        simp [hDF t ht, hD t ht]]
      exact zero_le
    · rw [xStructure_pointwise_zero fun t ht x => by
        rcases hWg with hW | hg
        · simp [hD t ht, hW t ht]
        · have hDdg : D dg t = 0 :=
            xStructure_duhamel_zero _ χ K (fun s hs => (hg s hs).2) ht
          simp [hD t ht, hDdg]]
      exact zero_le
    · rw [xStructure_pointwise_zero fun t ht x => by
        rcases hWg with hW | hg
        · simp [hW t ht]
        · have hDdg : D dg t = 0 :=
            xStructure_duhamel_zero _ χ K (fun s hs => (hg s hs).2) ht
          have hDg : D g t = 0 := xStructure_duhamel_zero _ χ K (fun s hs => (hg s hs).1) ht
          simp [hDdg, hDg, covD, torusPartial]]
      exact zero_le
  by_cases hR : R = ⊤
  · have htop {b : ℝ} (hb : 0 < b) : ENNReal.ofReal b * R = ⊤ := by
      rw [hR, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hb)]
    have htp : ∀ b : ℝ, 0 < T ^ b := Real.rpow_pos_of_pos hT
    have hkp : ∀ b : ℝ, 0 < K ^ b := Real.rpow_pos_of_pos hK
    have hmp : ∀ b : ℝ, 0 < M ^ b := Real.rpow_pos_of_pos hM
    have hnp : ∀ b : ℝ, 0 < N ^ b := Real.rpow_pos_of_pos hN
    refine ⟨?_, ?_, ?_⟩
    · rw [htop (mul_pos (mul_pos (mul_pos (htp _) (hkp _)) (hmp _)) (hnp _))]
      exact le_top
    · rw [htop (mul_pos (mul_pos (htp _) (add_pos (mul_pos (hkp _) (hmp _))
        (mul_pos (hkp _) (hmp _)))) (hnp _))]
      exact le_top
    · rw [htop (mul_pos (mul_pos (mul_pos (htp _) (hkp _)) (hmp _)) (hnp _))]
      exact le_top
  have hZ : Z ≠ ⊤ := fun hz => hR (by
    change ENNReal.ofReal C * Z * X = ⊤
    rw [hz, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hC),
      ENNReal.top_mul (fun h => hZero (Or.inr h))])
  have hX : X ≠ ⊤ := fun hx => hR (by
    change ENNReal.ofReal C * Z * X = ⊤
    rw [hx, ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hC)
      (fun h => hZero (Or.inl h)))])
  have hWClass := isParabolicC10On_of_solBlockNorm_ne_top hZ
  have hgClass := isParabolicC10On_of_solBlockNorm_ne_top (ne_top_of_le_ne_top hX hBase)
  have hW : Pt T η W ≤ ENNReal.ofReal (M ^ (-1 + a)) * Z :=
    xStructure_field_le S (B := B) hM W
  have hFirst (b : Fin 2) : parabolicOrder [some b] ≤ 10 := by
    change 1 ≤ 10
    decide
  have hgWord (v : List (Option (Fin 2))) (hv : parabolicOrder v ≤ 10) :
      (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖spaceTimeDerivativeWord A B T g v t x‖ₑ) ≤
        ENNReal.ofReal (N ^ (κ + (parabolicOrder v : ℝ))) * X := by
    refine iSup₂_le fun t ht => iSup_le fun x => ?_
    simpa only [neg_neg] using
      enorm_word_le_modSolBlockNorm (act := A) (B := B) (α := -κ) (f := g) (ϰ := ϰ) hN hv ht x
  have hg : (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖g t x‖ₑ) ≤ ENNReal.ofReal (N ^ κ) * X := by
    simpa only [spaceTimeDerivativeWord, parabolicOrder, List.map_nil, List.sum_nil,
      Nat.cast_zero, add_zero] using hgWord [] (by decide)
  have hdg : (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖dg t x‖ₑ) ≤
      ENNReal.ofReal (N ^ (1 + κ)) * X := by
    have hv := hgWord [some i] (hFirst i)
    rw [show parabolicOrder [some i] = 1 from rfl, Nat.cast_one, add_comm κ 1] at hv
    exact hv
  have hdgFinite : (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖dg t x‖ₑ) < ⊤ :=
    hdg.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hX))
  have hCW : schauderWeightedJointENorm T η W ≤ ENNReal.ofReal (M ^ (-1 + a)) * Z :=
    (schauderWeightedJointENorm_word_le_weightedWordSup (η := η) (w := []) hWClass
      (by decide)).trans hW
  have hCg : schauderWeightedJointENorm T 0 dg ≤ ENNReal.ofReal (N ^ (1 + κ)) * X := by
    have hh := schauderWeightedJointENorm_word_le_weightedWordSup (η := 0)
      (w := [some i]) hgClass (hFirst i)
    exact hh.trans (by simpa only [weightedWordSup, spaceTimeDerivativeWord, neg_zero, zero_div,
      Real.rpow_zero, ENNReal.ofReal_one, one_mul] using hdg)
  have hCF : schauderWeightedJointENorm T η F ≤
      ENNReal.ofReal CQ * (ENNReal.ofReal (M ^ (-1 + a)) * Z *
        (ENNReal.ofReal (N ^ (1 + κ)) * X)) := by
    have hh := weightedJointENorm_bilinear_le Q.toContinuousBilinearMap (T := T)
      (η₁ := η) (η₂ := 0) W dg
    rw [add_zero] at hh
    change _ ≤ ENNReal.ofReal (schauderBilinearBound Q) * _
    rw [xStructure_ofReal_bilinearBound]
    exact hh.trans (mul_le_mul_right (mul_le_mul' hCW hCg) _)
  refine ⟨?_, ?_, ?_⟩
  · -- q4: only the one-form kernel changes.
    have h := hApprox (φ := F) hT (hT₀.trans (min_le_left _ _)) hB hLoss hq hp' hp hj
    refine h.trans ((mul_le_mul_right hCF _).trans ?_)
    have hCq : ENNReal.ofReal Cq * ENNReal.ofReal CQ ≤ ENNReal.ofReal C := by
      refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left Cq 1)) _).trans ?_
      rw [← ENNReal.ofReal_mul (zero_le_one.trans (le_max_right Cq 1))]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    change _ ≤ _ * (ENNReal.ofReal C * Z * X)
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ T ^ (-(1 - w) / 2 - δ) * K ^ (-3 + w) *
      M ^ (-1 + a)), ENNReal.ofReal_mul (by positivity : 0 ≤ T ^ (-(1 - w) / 2 - δ) *
      K ^ (-3 + w)), ENNReal.ofReal_mul (Real.rpow_nonneg hT.le (-(1 - w) / 2 - δ))]
    grw [← hCq]
    apply le_of_eq
    ac_rfl
  · -- p4: insert the heat operator and the two first spatial words of W.
    have hGrad (b : Fin 2) : Pt T η (fun t => covD A (B t) b (W t)) ≤
        ENNReal.ofReal (M ^ a) * Z := by
      have hh := weightedWordSup_le_scaled_solBlockNorm A B (T := T) (α := 1 - a) (η := η)
        hM W [some b] (hFirst b)
      rw [show parabolicOrder [some b] = 1 from rfl, Nat.cast_one,
        show -(1 - a) + 1 = a by ring] at hh
      exact hh
    have hGradSum : (∑ b : Fin 2, Pt T η (fun t => covD A (B t) b (W t))) ≤
        3 * (ENNReal.ofReal (M ^ a) * Z) := by
      rw [Fin.sum_univ_two, show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
      exact (add_le_add (hGrad 0) (hGrad 1)).trans le_self_add
    have hHeat : Pt T η (fun t x => derivWithin (fun s => W s x) (Ioc 0 T) t -
        covLap A (B t) (W t) x) ≤ 3 * (ENNReal.ofReal (M ^ (1 + a)) * Z) :=
      xStructure_heatOperator_le S hM W
    have h := hBilinear (G := W) (H := dg) (j := j) hT hTsmall hB.2.1 hp
      (hLoss.trans_lt ENNReal.ofReal_lt_top) hWClass (hgClass [some i] (hFirst i)).1
      hdgFinite p' hp'
    refine h.trans ((mul_le_mul' (mul_le_mul' (mul_le_mul_right hLoss _) (add_le_add
      (mul_le_mul_right hHeat _) (mul_le_mul_right hGradSum _))) hdg).trans ?_)
    have hC₄' : ENNReal.ofReal C₄ * 3 ≤ ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul hC₄.le, mul_comm]
      exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _))
    repeat' first
      | rw [ENNReal.ofReal_mul (by positivity)]
      | rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    change _ ≤ _ * (ENNReal.ofReal C * Z * X)
    grw [← hC₄']
    simp only [mul_add, add_mul]
    apply le_of_eq
    congr 1 <;> ac_rfl
  · -- p5: use the derivative commutator with its sign reversed under the norm.
    have hpY := isCovHeatKernel_yKernel S (differentiable_slice_of_isYMFlowOn S hB.2.1) hp' hp
    let G := fun t x => D dg t x - covD A (B t) i (D g t) x
    have hG : (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖G t x‖ₑ) ≤
        ENNReal.ofReal C₅ * ENNReal.ofReal (T ^ (-δ)) *
          ENNReal.ofReal (T ^ (-(1 - w) / 2)) * ENNReal.ofReal (K ^ (-2 + w)) *
          (ENNReal.ofReal (N ^ κ) * X) := by
      have h := hDerivative (G := g) i hT hTsmall hB.2.1 hpY hj hgClass hdgFinite
      rw [show -(2 - roughDataWeightOf ϰ) = -2 + roughDataWeightOf ϰ by ring] at h
      have hsign (t : ℝ) (x : Torus2) :
          ‖G t x‖ₑ = ‖covD A (B t) i (D g t) x - D dg t x‖ₑ := by
        change ‖D dg t x - covD A (B t) i (D g t) x‖ₑ = _
        rw [← neg_sub, enorm_neg]
      simp only [hsign]
      exact h.trans (mul_le_mul' (mul_le_mul_left (mul_le_mul_left
        (mul_le_mul_right hLoss _) _) _) hg)
    refine (xStructure_pointwise_bilinear_le Q T η W G).trans
      ((mul_le_mul' (mul_le_mul_right hW _) hG).trans ?_)
    have hC₅' : ENNReal.ofReal C₅ * ENNReal.ofReal CQ ≤ ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_mul hC₅.le]
      exact ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _))
    change _ ≤ _ * (ENNReal.ofReal C * Z * X)
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ T ^ (-(1 - w) / 2 - δ) * K ^ (-2 + w) *
      M ^ (-1 + a)), ENNReal.ofReal_mul (by positivity : 0 ≤ T ^ (-(1 - w) / 2 - δ) *
      K ^ (-2 + w)), ENNReal.ofReal_mul (Real.rpow_nonneg hT.le (-(1 - w) / 2 - δ)),
      show -(1 - w) / 2 - δ = -(1 - w) / 2 + -δ by ring, Real.rpow_add hT,
      ENNReal.ofReal_mul (Real.rpow_nonneg hT.le (-(1 - w) / 2))]
    grw [← hC₅']
    apply le_of_eq
    ac_rfl

/-- Internal (L10373–10387 and L10411–10425). Apply e3 with the identity and the
zeroth word of the solution-block norm. There is no low–high restriction in this step. -/
theorem xStructure_noncomparable_comparator (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧
      ∀ η : ℝ, -1 + reg1Of ϰ - kappaOf ϰ ≤ η → η ≤ 0 →
      ∀ Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y, IsYEquivariant S Q →
        ∃ C : ℝ, 0 < C ∧
          ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
            {p' : OperatorKernel (OneFormVal 𝔤)} {p : OperatorKernel V} {j l k : ℕ}
            {W g : ℝ → Torus2 → Y},
            0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
            lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
            IsCovHeatKernel (oneFormAct S.bracket) T B p' →
            IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
            lowDyadicScale T ≤ d j → lowDyadicScale T ≤ d l → lowDyadicScale T ≤ d k →
            (d j ≤ (d k) ^ (1 - thetaPrimeOf ϰ) ∨ d k ≤ (d j) ^ (1 - thetaPrimeOf ϰ)) →
            ∀ i : Fin 2,
              let A := yAct S
              Pt T η (fun t x =>
                Q (W t x) (covD A (B t) i (dyadicDuhamel (yKernel p' p) χ (d j) g t) x)) ≤
                  ENNReal.ofReal C * ENNReal.ofReal ((d l) ^ (-1 + reg1Of ϰ)) *
                    ENNReal.ofReal ((d j) ^ (-1 - 2 * thetaOf ϰ)) *
                    ENNReal.ofReal ((d k) ^ (-kappaOf ϰ)) *
                    solBlockNorm A B T (1 - reg1Of ϰ) η (d l) W *
                    modSolBlockNorm A B ϰ T (-kappaOf ϰ) (d k) g := by
  filter_upwards [Section78Draft.trichotomy_three S] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  intro χ hχ
  obtain ⟨U, hU, hThree⟩ := hϰ χ hχ
  obtain ⟨C₃, hC₃⟩ := hThree LinearMap.id (fun _ _ _ h => h)
  let T₀ := min U (1 / 128)
  refine ⟨T₀, lt_min hU (by norm_num), min_le_right _ _, ?_⟩
  intro η _ _ Q _
  let C := schauderBilinearBound Q * max C₃ 1
  have hMax : 0 < max C₃ 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨C, mul_pos (xStructure_bilinearBound_pos Q) hMax, ?_⟩
  intro T A₀ B p' p j l k W g hT hT₀ hB hLoss hp' hp hj _ hk hFar i A
  let G := fun t => covD A (B t) i (dyadicDuhamel (yKernel p' p) χ (d j) g t)
  have hG : (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖G t x‖ₑ) ≤
      ENNReal.ofReal (max C₃ 1) * ENNReal.ofReal ((d j) ^ (-1 - 2 * thetaOf ϰ)) *
        ENNReal.ofReal ((d k) ^ (-kappaOf ϰ)) * modSolBlockNorm A B ϰ T (-kappaOf ϰ) (d k) g := by
    have hbound := hC₃ (g := g) hT (hT₀.trans (min_le_left _ _)) hB hLoss hp' hp hj hk hFar i
    refine (show _ ≤ _ by simpa only [LinearMap.id_apply] using hbound).trans ?_
    gcongr
    exact le_max_left _ _
  have hW := xStructure_field_le S (B := B) (T := T) (η := η) (a := reg1Of ϰ)
    (M := d l) (by positivity) W
  refine (xStructure_pointwise_bilinear_le Q T η W G).trans ?_
  refine (mul_le_mul' (mul_le_mul_right hW _) hG).trans_eq ?_
  rw [show ENNReal.ofReal C = ENNReal.ofReal (schauderBilinearBound Q) *
    ENNReal.ofReal (max C₃ 1) from ENNReal.ofReal_mul (xStructure_bilinearBound_pos Q).le]
  ac_rfl

/-- Internal (L10340–10345). Reassemble the three comparable-scale differences pointwise. -/
theorem xStructure_three_piece_bound {E : Type*} [NormedAddCommGroup E]
    (T η : ℝ) (a b c e : ℝ → Torus2 → E) (R : ℝ≥0∞)
    (hq : Pt T η (a - b) ≤ R) (hp : Pt T η (b - c) ≤ R)
    (hd : Pt T η (c - e) ≤ R) :
    Pt T η (a - e) ≤ 3 * R := by
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  change ENNReal.ofReal (t ^ (-η / 2)) * ‖a t x - e t x‖ₑ ≤ 3 * R
  rw [show a t x - e t x = (a t x - b t x) + (b t x - c t x) + (c t x - e t x) by abel]
  have h := (enorm_add_le ((a t x - b t x) + (b t x - c t x)) (c t x - e t x)).trans
    (add_le_add_left (enorm_add_le (a t x - b t x) (b t x - c t x)) _)
  refine (mul_le_mul_right h _).trans ?_
  rw [mul_add, mul_add, show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num]
  simp only [add_mul, one_mul]
  exact add_le_add (add_le_add ((xStructure_pointwise_at_le (a - b) ht x).trans hq)
    ((xStructure_pointwise_at_le (b - c) ht x).trans hp))
    ((xStructure_pointwise_at_le (c - e) ht x).trans hd)

/-- Internal. Compare the cylinder's essential supremum with the pointwise supremum. -/
private theorem xStructure_essSup_le {T : ℝ} {f : ℝ → Torus2 → Y}
    (hf : ContinuousOn (Function.uncurry f) (Ioc (0 : ℝ) T ×ˢ univ)) :
    eLpNorm (Function.uncurry f) ⊤ ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) ≤
      Pt T 0 f := by
  rw [Measure.restrict_prod_eq_prod_univ,
    eLpNorm_exponent_top (hf.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ))]
  refine eLpNormEssSup_le_of_ae_enorm_bound
    ((ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun z hz => ?_)
  change ‖f z.1 z.2‖ₑ ≤ Pt T 0 f
  simpa only [neg_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one,
    one_mul] using xStructure_pointwise_at_le (η := 0) f hz.1 z.2

private theorem xStructure_sol_le_mod (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T α M : ℝ) (f : ℝ → Torus2 → Y) :
    solBlockNorm (yAct S) B T α 0 M f ≤ modSolBlockNorm (yAct S) B ϰ T α M f :=
  le_self_add

/-- Internal (L10399–10406). The unweighted Schauder comparator used in r2. -/
theorem xStructure_near_comparator (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∀ η : ℝ, ∀ Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y,
        ∃ C : ℝ, 0 < C ∧
          ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
            {p' : OperatorKernel (OneFormVal 𝔤)} {p : OperatorKernel V} {j l k : ℕ}
            {W g : ℝ → Torus2 → Y},
            0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
            lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
            IsCovHeatKernel (oneFormAct S.bracket) T B p' →
            IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
            lowDyadicScale T ≤ d j →
            ∀ i : Fin 2,
              Pt T η (fun t x => Q (W t x) (covD (yAct S) (B t) i
                (dyadicDuhamel (yKernel p' p) χ (d j) g t) x)) ≤
                  ENNReal.ofReal (C * T ^ (-deltaLossOf ϰ) * (d l) ^ (-1 + reg1Of ϰ) *
                    (d j) ^ (-1 : ℝ) * (d k) ^ kappaOf ϰ) *
                  solBlockNorm (yAct S) B T (1 - reg1Of ϰ) η (d l) W *
                  modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) (d k) g := by
  filter_upwards [Section7Draft.covariant_schauder_one S] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  intro χ hχ η Q
  obtain ⟨C₁, hC₁⟩ := hϰ 0 χ hχ
  let CQ := schauderBilinearBound Q
  let C₂ := max C₁ 1
  have hcq : 0 < CQ := xStructure_bilinearBound_pos Q
  have hc₂ : 0 < C₂ := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨CQ * C₂, mul_pos hcq hc₂, ?_⟩
  intro T A₀ B p' p j l k W g hT hTmax hB hLoss hp' hp hj i
  let A := yAct S
  let κ := kappaOf ϰ
  let δ := deltaLossOf ϰ
  let a := reg1Of ϰ
  let Z := solBlockNorm A B T (1 - a) η (d l) W
  let X := modSolBlockNorm A B ϰ T (-κ) (d k) g
  let G := dyadicDuhamel (yKernel p' p) χ (d j) g
  change Pt T η (fun t x => Q (W t x) (covD A (B t) i (G t) x)) ≤
    ENNReal.ofReal (CQ * C₂ * T ^ (-δ) * (d l) ^ (-1 + a) *
      (d j) ^ (-1 : ℝ) * (d k) ^ κ) * Z * X
  by_cases hZ : Z = 0
  · rw [xStructure_pointwise_zero (fun t ht x =>
      by rw [(eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B (by positivity) W hZ t ht).1]
         simp)]
    exact zero_le
  by_cases hX : X = ⊤
  · rw [hX, ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' hZ)]
    exact le_top
  have hgClass := isParabolicC10On_of_solBlockNorm_ne_top
    ((xStructure_sol_le_mod S B ϰ T (-κ) (d k) g).trans_lt (lt_top_iff_ne_top.mpr hX)).ne
  have hgPt : Pt T 0 g ≤ ENNReal.ofReal ((d k) ^ κ) * X := by
    refine iSup₂_le fun t ht => iSup_le fun x => ?_
    have hg := enorm_word_le_modSolBlockNorm (act := A) (B := B) (α := -κ) (ϰ := ϰ)
      (f := g) (w := []) (by positivity : 0 < d k) (by decide) ht x
    simpa only [spaceTimeDerivativeWord, parabolicOrder, List.map_nil, List.sum_nil,
      Nat.cast_zero, add_zero, neg_neg, neg_zero, zero_div, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul] using hg
  have hg := (xStructure_essSup_le (hgClass [] (by decide)).1).trans hgPt
  have hS := ((hC₁ (φ := g) hT hTmax hB hp hj).2 p' hp').1
  simp only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hS
  have hNL : nlBlockNorm A B (yKernel p' p) χ T 0 0 (d j) g ≤
      ENNReal.ofReal C₂ * ENNReal.ofReal (T ^ (-δ)) * (ENNReal.ofReal ((d k) ^ κ) * X) :=
    hS.trans (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hLoss) hg)
  have hWord := weightedWordSup_dyadicDuhamel_le_scaled_nlBlockNorm S B (yKernel p' p) χ
    (T := T) (α := 0) (η := 0) (K := d j) (by positivity) g [some i] (show 1 ≤ 10 by decide)
  have hG : (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖covD A (B t) i (G t) x‖ₑ) ≤
      ENNReal.ofReal ((d j) ^ (-1 : ℝ)) *
        (ENNReal.ofReal C₂ * ENNReal.ofReal (T ^ (-δ)) * (ENNReal.ofReal ((d k) ^ κ) * X)) := by
    refine le_trans ?_ (mul_le_mul_right hNL _)
    simpa only [weightedWordSup, spaceTimeDerivativeWord, neg_zero, zero_div, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul, zero_add, show parabolicOrder [some i] = 1 from rfl,
      Nat.cast_one, show -(2 : ℝ) + 1 = -1 by norm_num] using hWord
  refine (xStructure_pointwise_bilinear_le Q T η W _).trans
    ((mul_le_mul' (mul_le_mul_right
      (xStructure_field_le S (B := B) (a := a) (M := d l) (by positivity) W) _) hG).trans_eq ?_)
  dsimp only [CQ, Z]
  repeat' rw [ENNReal.ofReal_mul (by positivity)]
  ac_rfl

/-- Internal (L7933–7942, L10390–10398). Admissible block reconstruction. -/
@[expose] noncomputable def xStructureReconstruct {E : Type*} [NormedAddCommGroup E]
    (T : ℝ) (W : ℕ → ℝ → Torus2 → E) : ℝ → Torus2 → E :=
  fun t x => ∑' l : {l : ℕ // lowDyadicScale T ≤ d l}, W l t x

/-- Internal (L7861, L10390–10398). Admissible capped linear sum. -/
@[expose] noncomputable def xStructureLinearSum
    (T : ℝ) (J : ℕ) (g : ℕ → ℝ → Torus2 → Y) : ℝ → Torus2 → Y :=
  fun t x => ∑ k ∈ (Finset.range (J + 1)).filter (fun k => lowDyadicScale T ≤ d k), g k t x

/-- Internal (L7938–7949, L10390–10398). Capped low–high forcing. -/
@[expose] noncomputable def xStructureLowSource
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) (T θ : ℝ) (J : ℕ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (i : Fin 2) (W g : ℕ → ℝ → Torus2 → Y) : ℝ → Torus2 → Y :=
  fun t x => ∑ k ∈ (Finset.range (J + 1)).filter (fun k => lowDyadicScale T ≤ d k),
    ∑ l ∈ (Finset.range (k + 1)).filter
        (fun l => lowDyadicScale T ≤ d l ∧ d l ≤ (d k) ^ (1 - θ)),
      Q (W l t x) (covD (yAct S) (B t) i (g k t) x)

/-- Internal (L7861, L10390–10398). Extend a capped family by zero. -/
@[expose] noncomputable def xStructureCappedBlocks (g : ℕ → ℝ → Torus2 → Y) (J : ℕ) :
    ℕ → ℝ → Torus2 → Y := fun k => if k ≤ J then g k else 0

/-- Internal (L10390–10425). Index both inputs by admissible scales. -/
abbrev XStructureAdmissiblePairs (T : ℝ) :=
  {v : ℕ × ℕ // lowDyadicScale T ≤ d v.1 ∧ lowDyadicScale T ≤ d v.2}

/-- Internal (L10390–10398). The comparator series is genuine on the positive cylinder. -/
theorem xStructure_weighted_reconstruction_summable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {T α η : ℝ} (hT : 0 < T) (hTmax : T ≤ 1 / 128) (hα : 0 < α)
    (W : ℕ → ℝ → Torus2 → E) (hW : solNorm act B T α η W < ⊤)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
    Summable (fun l : {l : ℕ // lowDyadicScale T ≤ d l} => ‖W l t x‖) := by
  classical
  let L : Set ℕ := {l | lowDyadicScale T ≤ d l}
  have hr : Summable (fun l : L => (d l.val) ^ (-α)) := by
    obtain ⟨C, _, htail⟩ := sum_dyadic_tail_rpow_neg_le hα
    have hscale : 0 < lowDyadicScale T := by
      obtain ⟨j, hj⟩ := exists_lowDyadicScale_eq_two_pow hT hTmax
      rw [hj]
      positivity
    apply (summable_subtype_iff_indicator (s := L) (f := fun l => (d l) ^ (-α))).2
    refine summable_of_sum_range_le (c := C * (lowDyadicScale T) ^ (-α))
      (fun l => indicator_nonneg (fun _ _ => by positivity) l) fun k => ?_
    simpa only [← Finset.sum_filter, L, mem_ofPred_eq, Set.indicator_apply] using
      htail _ hscale k
  let Z := solNorm act B T α η W
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((hr.mul_left (t ^ (η / 2))).mul_right Z.toReal)
  intro l
  have hblock := (solNorm_le_iff (act := act) (B := B) α η W).1 le_rfl l.val l.property
  have hword := weightedWordSup_le_scaled_solBlockNorm act B (T := T) (α := α) (η := η)
    (by positivity : 0 < d l.val) (W l.val) [] (by decide)
  rw [show parabolicOrder [] = 0 from rfl, Nat.cast_zero, add_zero] at hword
  have hpt := enorm_spaceTimeDerivativeWord_le_weightedWordSup (act := act) (B := B)
    η (W l.val) [] ht x
  have hbound := hpt.trans (mul_le_mul_right (hword.trans (mul_le_mul_right hblock _)) _)
  have hfinite : ENNReal.ofReal (t ^ (η / 2)) * (ENNReal.ofReal ((d l.val) ^ (-α)) * Z) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW.ne)
  have hreal := ENNReal.toReal_mono hfinite hbound
  simpa only [spaceTimeDerivativeWord, toReal_enorm, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg ht.1.le _),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (d l.val) ^ (-α)), mul_assoc] using hreal

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem xStructure_bounded_finset_sum {ι : Type*} {T : ℝ} (s : Finset ι)
    (f : ι → ℝ → Torus2 → Y)
    (h : ∀ j ∈ s, ContinuousOn (Function.uncurry (f j)) (Ioc (0 : ℝ) T ×ˢ univ) ∧
      Pt T 0 (f j) < ⊤) :
    ContinuousOn (Function.uncurry (fun t x => ∑ j ∈ s, f j t x))
      (Ioc (0 : ℝ) T ×ˢ univ) ∧ Pt T 0 (fun t x => ∑ j ∈ s, f j t x) < ⊤ := by
  classical
  refine ⟨?_, ?_⟩
  · change ContinuousOn (fun z : ℝ × Torus2 => ∑ j ∈ s, f j z.1 z.2) _
    exact continuousOn_finsetSum _ fun j hj => (h j hj).1
  · apply lt_of_le_of_lt _ (ENNReal.sum_lt_top.mpr fun j hj => (h j hj).2)
    refine iSup₂_le fun t ht => iSup_le fun x => ?_
    simp only [neg_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    exact enorm_sum_le_of_le _ fun j _ => by
      simpa only [neg_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul] using
        xStructure_pointwise_at_le (η := 0) (f j) ht x

/-- Internal (L10390–10398, L10431–10439). Finite norms and the positive support cutoff of
each of the finitely many low blocks give bounded continuous forcing on the positive cylinder. -/
theorem xStructure_capped_sources_regular
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) {ϰ T η c : ℝ} (J : ℕ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (i : Fin 2) (W g : ℕ → ℝ → Torus2 → Y)
    (hc : 0 < c)
    (hsupp : ∀ l, lowDyadicScale T ≤ d l →
      ∀ t ∈ Ioc (0 : ℝ) T, t < c / (d l) ^ 2 → W l t = 0)
    (hW : solNorm (yAct S) B T (1 - reg1Of ϰ) η W < ⊤)
    (hg : modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) (xStructureCappedBlocks g J) < ⊤) :
    let bounded := fun (f : ℝ → Torus2 → Y) =>
      ContinuousOn (Function.uncurry f) (Ioc (0 : ℝ) T ×ˢ univ) ∧ Pt T 0 f < ⊤
    bounded (xStructureLinearSum T J g) ∧
      (∀ k ≤ J, lowDyadicScale T ≤ d k → bounded (g k)) ∧
      (∀ l k, lowDyadicScale T ≤ d l → lowDyadicScale T ≤ d k → k ≤ J →
        bounded (fun t x => Q (W l t x) (covD (yAct S) (B t) i (g k t) x))) ∧
      bounded (xStructureLowSource S B T (thetaOf ϰ) J Q i W g) := by
  classical
  let A := yAct S
  let α := 1 - reg1Of ϰ
  let β := -kappaOf ϰ
  intro bounded
  have hgblock (k : ℕ) (hk : k ≤ J) (hkT : lowDyadicScale T ≤ d k) :
      modSolBlockNorm A B ϰ T β (d k) (g k) < ⊤ := by
    have h := (modSolNorm_le_iff (act := A) (B := B) (T := T) ϰ β
      (xStructureCappedBlocks g J)).1 le_rfl k hkT
    rw [xStructureCappedBlocks, ite_eq_left hk] at h
    exact h.trans_lt hg
  have hgword (k : ℕ) (hk : k ≤ J) (hkT : lowDyadicScale T ≤ d k)
      (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) :
      bounded (spaceTimeDerivativeWord A B T (g k) w) := by
    have hnorm := (xStructure_sol_le_mod S B ϰ T β (d k) (g k)).trans_lt (hgblock k hk hkT)
    refine ⟨(isParabolicC10On_of_solBlockNorm_ne_top hnorm.ne w hw).1, ?_⟩
    refine (weightedWordSup_le_scaled_solBlockNorm A B (α := β) (by positivity : 0 < d k)
      (g k) w hw).trans_lt ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hnorm
  have hWl (l : ℕ) (hl : lowDyadicScale T ≤ d l) : bounded (W l) := by
    have hn := ((solNorm_le_iff (act := A) (B := B) α η W).1 le_rfl l hl).trans_lt hW
    refine ⟨(isParabolicC10On_of_solBlockNorm_ne_top hn.ne [] (by decide)).1, ?_⟩
    have hword := weightedWordSup_le_scaled_solBlockNorm A B (by positivity : 0 < d l)
      (W l) [] (by decide) (T := T) (α := α) (η := η)
    have hwfin := hword.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hn)
    rcases le_total η 0 with hη | hη
    · exact (weightedWordSup_le_of_cutoff (act := A) (B := B) (w := []) hc
        (by positivity : 0 < d l) hη (hsupp l hl)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hwfin)
    · refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := T ^ (η / 2))) hwfin)
      change Pt T 0 (W l) ≤ ENNReal.ofReal (T ^ (η / 2)) * weightedWordSup A B T η (W l) []
      refine iSup₂_le fun t ht => iSup_le fun x => ?_
      simp only [neg_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      exact (enorm_spaceTimeDerivativeWord_le_weightedWordSup
        (act := A) (B := B) η (W l) [] ht x).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow ht.1.le ht.2 (by positivity))) _)
  have hpairs (l k : ℕ) (hl : lowDyadicScale T ≤ d l) (hk : lowDyadicScale T ≤ d k) (hc' : k ≤ J) :
      bounded (fun t x => Q (W l t x) (covD A (B t) i (g k t) x)) := by
    obtain ⟨hWc, hWf⟩ := hWl l hl
    obtain ⟨hgc, hgf⟩ := hgword k hc' hk [some i] (show 1 ≤ 10 by decide)
    refine ⟨(Q.toContinuousBilinearMap.continuous.comp_continuousOn hWc).clm_apply hgc, ?_⟩
    refine (xStructure_pointwise_bilinear_le Q T 0 (W l) _).trans_lt ?_
    simp only [weightedPointwiseENorm, spaceTimeDerivativeWord, neg_zero, zero_div,
      Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hgf
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hWf) hgf
  have hsingle (k : ℕ) (hk : k ≤ J) (hkT : lowDyadicScale T ≤ d k) : bounded (g k) :=
    hgword k hk hkT [] (by decide)
  refine ⟨xStructure_bounded_finset_sum _ g (fun k hk => ?_), hsingle, hpairs, ?_⟩
  · exact hsingle k (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))
      (Finset.mem_filter.mp hk).2
  refine xStructure_bounded_finset_sum _ _ fun k hk => xStructure_bounded_finset_sum _ _ ?_
  intro l hl
  exact hpairs l k (Finset.mem_filter.mp hl).2.1 (Finset.mem_filter.mp hk).2
    (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))

/-- Internal (L10390–10425). The three source sectors in a single signed summand. -/
@[expose] noncomputable def xStructureSectorTerm
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (KF K0 : OperatorKernel Y) (χ : ℝ → ℝ) (θ : ℝ) (j J : ℕ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (i : Fin 2) (W g : ℕ → ℝ → Torus2 → Y)
    (l k : ℕ) (t : ℝ) (x : Torus2) : Y :=
  if k ≤ J then
    (if d l ≤ (d k) ^ (1 - θ) then
      dyadicDuhamel KF χ (d j) (fun s y =>
        Q (W l s y) (covD (yAct S) (B s) i (g k s) y)) t x else 0) -
    Q (W l t x) (covD (yAct S) (B t) i (dyadicDuhamel K0 χ (d j) (g k) t) x)
  else 0

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem xStructure_duhamel_finset_sum {ι : Type*}
    (K : OperatorKernel Y) (χ : ℝ → ℝ) (N t : ℝ) (x : Torus2)
    (s : Finset ι) (f : ι → ℝ → Torus2 → Y)
    (h : ∀ k ∈ s, IntegrableOn (fun z : ℝ × Torus2 =>
      dyadicKernel K χ N t x z.1 z.2 (f k z.1 z.2)) (Ioo 0 t ×ˢ univ)) :
    IntegrableOn (fun z : ℝ × Torus2 =>
      dyadicKernel K χ N t x z.1 z.2 (∑ k ∈ s, f k z.1 z.2)) (Ioo 0 t ×ˢ univ) ∧
    dyadicDuhamel K χ N (fun u y => ∑ k ∈ s, f k u y) t x =
      ∑ k ∈ s, dyadicDuhamel K χ N (f k) t x := by
  refine ⟨?_, ?_⟩
  · simp only [map_sum]
    exact integrable_finsetSum s h
  · simp only [dyadicDuhamel, map_sum]
    exact integral_finsetSum s h

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem xStructure_covD_finset_sum (A : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (B : Torus2 → OneFormVal 𝔤) {ι : Type*} (s : Finset ι) (f : ι → Torus2 → Y)
    (h : ∀ k ∈ s, Differentiable ℝ (fun ξ => f k (torusProj ξ))) (i : Fin 2) (x : Torus2) :
    covD A B i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, covD A B i (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [covD, torusPartial]
  | insert k s hk ih =>
      have hs : ∀ l ∈ s, Differentiable ℝ (fun ξ => f l (torusProj ξ)) :=
        fun l hl => h l (Finset.mem_insert_of_mem hl)
      have hd : Differentiable ℝ (fun ξ => ∑ l ∈ s, f l (torusProj ξ)) := by
        have heq : (fun ξ => ∑ l ∈ s, f l (torusProj ξ)) =
            ∑ l ∈ s, (fun ξ => f l (torusProj ξ)) :=
          funext fun ξ => (Finset.sum_apply ξ s (fun l q => f l (torusProj q))).symm
        rw [heq]
        exact Differentiable.sum hs
      simp only [Finset.sum_insert hk]
      rw [covD_add_of_differentiable A B (u := f k) (v := fun y => ∑ l ∈ s, f l y)
        (h k (Finset.mem_insert_self _ _)) hd i x, ih hs]

/-- Internal (L10390–10398). Expand the main difference into its signed admissible series. -/
theorem xStructure_expand_capped
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (KF K0 : OperatorKernel Y) (χ : ℝ → ℝ) {ϰ T : ℝ} {j J : ℕ}
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (i : Fin 2) (W g : ℕ → ℝ → Torus2 → Y)
    (hθ : 0 ≤ thetaOf ϰ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2)
    (hW : Summable (fun l : {l : ℕ // lowDyadicScale T ≤ d l} => ‖W l t x‖))
    (hrows : ∀ (v : XStructureAdmissiblePairs T), v.1.2 ≤ J →
      d v.1.1 ≤ (d v.1.2) ^ (1 - thetaOf ϰ) →
      IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel KF χ (d j) t x z.1 z.2
        (Q (W v.1.1 z.1 z.2) (covD (yAct S) (B z.1) i (g v.1.2 z.1) z.2)))
        (Ioo 0 t ×ˢ univ))
    (hlinearRows : ∀ k ≤ J, lowDyadicScale T ≤ d k → ∀ y : Torus2,
      IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K0 χ (d j) t y z.1 z.2 (g k z.1 z.2))
        (Ioo 0 t ×ˢ univ))
    (hC1 : ∀ k ≤ J, lowDyadicScale T ≤ d k →
      Differentiable ℝ (fun ξ : Fin 2 → ℝ => dyadicDuhamel K0 χ (d j) (g k) t (torusProj ξ))) :
    HasSum (fun v : XStructureAdmissiblePairs T =>
      xStructureSectorTerm S B KF K0 χ (thetaOf ϰ) j J Q i W g v.1.1 v.1.2 t x)
      (dyadicDuhamel KF χ (d j) (xStructureLowSource S B T (thetaOf ϰ) J Q i W g) t x -
        Q (xStructureReconstruct T W t x) (covD (yAct S) (B t) i
          (dyadicDuhamel K0 χ (d j) (xStructureLinearSum T J g) t) x)) := by
  classical
  let time : Ioc (0 : ℝ) T := ⟨t, ht⟩
  let L := {l : ℕ // lowDyadicScale T ≤ d l}
  let cap := (Finset.range (J + 1)).filter (fun k => lowDyadicScale T ≤ d k)
  let low (k : ℕ) := (Finset.range (k + 1)).filter
    (fun l => lowDyadicScale T ≤ d l ∧ d l ≤ (d k) ^ (1 - thetaOf ϰ))
  let f (l k : ℕ) := fun s y => Q (W l s y) (covD (yAct S) (B s) i (g k s) y)
  let D (k : ℕ) := dyadicDuhamel K0 χ (d j) (g k) time
  let u := xStructureReconstruct T W t x
  have hcap (k : ℕ) : k ∈ cap ↔ k ≤ J ∧ lowDyadicScale T ≤ d k := by
    simp [cap]
  have hlow (l : L) (k : ℕ) : l.val ∈ low k ↔ d l.val ≤ (d k) ^ (1 - thetaOf ϰ) := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2.2, fun h => ?_⟩
    have hd : d l.val ≤ d k := h.trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (sub_le_self _ hθ) |>.trans_eq
        (Real.rpow_one _))
    have hlk : l.val ≤ k := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hlk), l.property, h⟩
  have hD (y : Torus2) := (xStructure_duhamel_finset_sum K0 χ (d j) t y cap g
    (fun k hk => hlinearRows k (hcap k |>.mp hk).1 (hcap k |>.mp hk).2 y)).2
  have hCov : covD (yAct S) (B t) i
      (dyadicDuhamel K0 χ (d j) (xStructureLinearSum T J g) t) x =
      ∑ k ∈ cap, covD (yAct S) (B t) i (D k) x := by
    rw [show dyadicDuhamel K0 χ (d j) (xStructureLinearSum T J g) t =
      (fun y => ∑ k ∈ cap, D k y) from funext hD]
    exact xStructure_covD_finset_sum _ _ cap D
      (fun k hk => hC1 k (hcap k |>.mp hk).1 (hcap k |>.mp hk).2) i x
  have hF (k : ℕ) (hk : k ∈ cap) :=
    xStructure_duhamel_finset_sum KF χ (d j) t x (low k) (fun l => f l k) (by
      intro l hl
      obtain ⟨hlT, hsector⟩ := (Finset.mem_filter.mp hl).2
      exact hrows ⟨(l, k), hlT, (hcap k |>.mp hk).2⟩ (hcap k |>.mp hk).1 hsector)
  have hDF : dyadicDuhamel KF χ (d j) (xStructureLowSource S B T (thetaOf ϰ) J Q i W g) t x =
      ∑ k ∈ cap, ∑ l ∈ low k, dyadicDuhamel KF χ (d j) (f l k) t x := by
    refine (xStructure_duhamel_finset_sum KF χ (d j) t x cap
      (fun k s y => ∑ l ∈ low k, f l k s y) (fun k hk => (hF k hk).1)).2.trans ?_
    exact Finset.sum_congr rfl fun k hk => (hF k hk).2
  have hU : HasSum (fun l : L => W l.val t x) u := hW.of_norm_bounded (fun _ => le_rfl) |>.hasSum
  let term (l : L) (k : ℕ) :=
    (if d l.val ≤ (d k) ^ (1 - thetaOf ϰ) then dyadicDuhamel KF χ (d j) (f l.val k) t x else 0) -
      Q (W l.val t x) (covD (yAct S) (B t) i (D k) x)
  have hrow (k : ℕ) (hk : k ∈ cap) :
      HasSum (fun v : XStructureAdmissiblePairs T =>
          if v.val.2 = k then term ⟨v.val.1, v.property.1⟩ k else 0)
        ((∑ l ∈ low k, dyadicDuhamel KF χ (d j) (f l k) t x) -
          Q u (covD (yAct S) (B t) i (D k) x)) := by
    let e (l : L) : XStructureAdmissiblePairs T :=
      ⟨(l.val, k), l.property, (hcap k |>.mp hk).2⟩
    have he : Function.Injective e := fun l l' h => Subtype.ext (congrArg (fun v => v.val.1) h)
    apply (he.hasSum_iff (fun v hv => ite_eq_right (fun h =>
      hv ⟨⟨v.val.1, v.property.1⟩, Subtype.ext (Prod.ext rfl h.symm)⟩))).mp
    have hfinite : HasSum (fun l : L =>
        if d l.val ≤ (d k) ^ (1 - thetaOf ϰ) then
          dyadicDuhamel KF χ (d j) (f l.val k) t x else 0)
        (∑ l ∈ low k, dyadicDuhamel KF χ (d j) (f l k) t x) := by
      let s := (low k).subtype (fun l => lowDyadicScale T ≤ d l)
      have hmem (l : L) : l ∈ s ↔ d l.val ≤ (d k) ^ (1 - thetaOf ϰ) :=
        Finset.mem_subtype.trans (hlow l k)
      let u (l : L) := dyadicDuhamel KF χ (d j) (f l.val k) t x
      let w (l : L) := if d l.val ≤ (d k) ^ (1 - thetaOf ϰ) then u l else 0
      have h : HasSum w (∑ l ∈ s, w l) :=
        hasSum_sum_of_ne_finset_zero (fun l hl => ite_eq_right (fun hs => hl ((hmem l).mpr hs)))
      have hsum : (∑ l ∈ s, w l) = ∑ l ∈ low k, dyadicDuhamel KF χ (d j) (f l k) t x := by
        calc
          _ = ∑ l ∈ s, u l := Finset.sum_congr rfl (fun l hl => ite_eq_left ((hmem l).mp hl))
          _ = _ := Finset.sum_subtype_of_mem (s := low k) (p := fun l => lowDyadicScale T ≤ d l)
            (fun l => dyadicDuhamel KF χ (d j) (f l k) t x)
            (fun l hl => (Finset.mem_filter.mp hl).2.1)
      exact hsum ▸ h
    have hcomp := (Q.flip (covD (yAct S) (B t) i (D k) x)).toContinuousLinearMap.hasSum hU
    refine (hfinite.sub hcomp).congr_fun fun l => ?_
    simp only [Function.comp_apply, e, ite_true, LinearMap.coe_toContinuousLinearMap',
      LinearMap.flip_apply, term]
  change HasSum _ (dyadicDuhamel KF χ (d j) (xStructureLowSource S B T (thetaOf ϰ) J Q i W g) t x -
    Q u (covD (yAct S) (B t) i (dyadicDuhamel K0 χ (d j) (xStructureLinearSum T J g) t) x))
  rw [hDF, hCov, map_sum, ← Finset.sum_sub_distrib]
  refine (hasSum_sum hrow).congr_fun fun v => ?_
  by_cases hk : v.val.2 ≤ J
  · rw [Finset.sum_eq_single v.val.2]
    · simp [xStructureSectorTerm, hk, term, f, D, time]
    · exact fun k _ h => ite_eq_right (Ne.symm h)
    · exact fun h => False.elim (h ((hcap _).mpr ⟨hk, v.property.2⟩))
  · rw [xStructureSectorTerm, ite_eq_right hk]
    symm
    apply Finset.sum_eq_zero
    intro k hk'
    exact ite_eq_right (fun (e : v.val.2 = k) => hk (e.symm ▸ (hcap k |>.mp hk').1))

/-- Internal (L10390–10425). Transfer an extended nonnegative sector majorant through a genuine
sum. -/
theorem xStructure_tsum_weighted_le {E : Type*} [NormedAddCommGroup E] {T η : ℝ}
    {u : ℝ → Torus2 → E} {F : XStructureAdmissiblePairs T → ℝ → Torus2 → E}
    (a : XStructureAdmissiblePairs T → ℝ≥0∞)
    (hsum : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, HasSum (fun v => F v t x) (u t x))
    (hF : ∀ v, Pt T η (F v) ≤ a v) :
    Pt T η u ≤ ∑' v, a v := by
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  have hle := (hsum t ht x).enorm_le_of_bounded
    (CompleteLattice.summable.hasSum : HasSum (fun v => ‖F v t x‖ₑ) _) (fun _ => le_rfl)
  refine (mul_le_mul_right hle _).trans ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun v => (xStructure_pointwise_at_le (F v) ht x).trans (hF v)

/-- Internal (L10315–10319, L10390–10398). Either zero input norm kills the structure difference,
including when the other input norm is infinite. -/
theorem xStructure_capped_eq_zero_of_norm_eq_zero
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (KF K0 : OperatorKernel Y) (χ : ℝ → ℝ) {ϰ T η : ℝ} (j J : ℕ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (i : Fin 2) (W g : ℕ → ℝ → Torus2 → Y)
    (hzero : solNorm (yAct S) B T (1 - reg1Of ϰ) η W = 0 ∨
      modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) (xStructureCappedBlocks g J) = 0) :
    EqOn (Function.uncurry (fun t x =>
      dyadicDuhamel KF χ (d j) (xStructureLowSource S B T (thetaOf ϰ) J Q i W g) t x -
        Q (xStructureReconstruct T W t x) (covD (yAct S) (B t) i
          (dyadicDuhamel K0 χ (d j) (xStructureLinearSum T J g) t) x)))
      0 (Ioc (0 : ℝ) T ×ˢ univ) := by
  classical
  have hW (hz : solNorm (yAct S) B T (1 - reg1Of ϰ) η W = 0)
      (l : ℕ) (hl : lowDyadicScale T ≤ d l) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) :
      W l t = 0 := by
    have h := (solNorm_le_iff (act := yAct S) (B := B) (T := T) _ η W).mp hz.le l hl
    exact (eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B (by positivity) _ (le_antisymm h zero_le)
      t ht).1
  have hg (hz : modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) (xStructureCappedBlocks g J) = 0)
      (k : ℕ) (hk : k ≤ J) (hkt : lowDyadicScale T ≤ d k) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) :
      g k t = 0 ∧ covD (yAct S) (B t) i (g k t) = 0 := by
    have h := (modSolNorm_le_iff (act := yAct S) (B := B) (T := T) ϰ (-kappaOf ϰ)
      (xStructureCappedBlocks g J)).mp hz.le k hkt
    rw [xStructureCappedBlocks, ite_eq_left hk] at h
    have hb := (xStructure_sol_le_mod S B ϰ T (-kappaOf ϰ) (d k) (g k)).trans h
    obtain ⟨hval, hder⟩ := eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B (by positivity) (g k)
      (le_antisymm hb zero_le) t ht
    exact ⟨hval, hder i⟩
  have hF (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) :
      xStructureLowSource S B T (thetaOf ϰ) J Q i W g t = 0 := by
    ext x
    refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l hl => ?_
    rcases hzero with hz | hz
    · simp [hW hz l (Finset.mem_filter.mp hl).2.1 t ht]
    · have hh := hg hz k (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))
        (Finset.mem_filter.mp hk).2 t ht
      simp [hh.2]
  rintro ⟨t, x⟩ htx
  have ht : t ∈ Ioc (0 : ℝ) T := htx.1
  change dyadicDuhamel KF χ (d j) (xStructureLowSource S B T (thetaOf ϰ) J Q i W g) t x -
    Q (xStructureReconstruct T W t x) (covD (yAct S) (B t) i
      (dyadicDuhamel K0 χ (d j) (xStructureLinearSum T J g) t) x) = 0
  rw [xStructure_duhamel_zero KF χ (d j) hF ht]
  rcases hzero with hz | hz
  · have hU : xStructureReconstruct T W t x = 0 := by
      change (∑' l : {l : ℕ // lowDyadicScale T ≤ d l}, W l t x) = 0
      simp [fun l : {l : ℕ // lowDyadicScale T ≤ d l} => hW hz l l.property t ht]
    simp [hU]
  · have hG (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) T) : xStructureLinearSum T J g s = 0 := by
      ext y
      refine Finset.sum_eq_zero fun k hk => ?_
      have hh := hg hz k (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))
        (Finset.mem_filter.mp hk).2 s hs
      simp [hh.1]
    rw [xStructure_duhamel_zero K0 χ (d j) hG ht]
    simp [covD, torusPartial]

/-- Review addition R1 (L8383–8384, L10390–10398, L10435–10441). A bounded source that is
continuous on the positive cylinder has integrable Duhamel rows for both kernels at every
evaluation point, finite curvature-free and curved endpoint output norms, and C¹ slices of the
curvature-free output. This discharges `hrows`, `hlinearRows` and `hC1` of
`xStructure_expand_capped` and `hout` of `paracontrolled_para_regular` and
`paracontrolled_p1_continuous_of_rows`, via `Section7Draft.covariant_schauder_one` at `α = 0`. -/
theorem xStructure_duhamel_regular_of_bounded (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
        {q p' : OperatorKernel (OneFormVal 𝔤)} {p : OperatorKernel V} {j : ℕ}
        {f : ℝ → Torus2 → Y},
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
        IsCovHeatKernelCurv S S.bracket T B q →
        IsCovHeatKernel (oneFormAct S.bracket) T B p' →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        lowDyadicScale T ≤ d j →
        ContinuousOn (Function.uncurry f) (Ioc (0 : ℝ) T ×ˢ univ) → Pt T 0 f < ⊤ →
        (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
          IntegrableOn (fun z : ℝ × Torus2 =>
            dyadicKernel (yKernel q p) χ (d j) t x z.1 z.2 (f z.1 z.2)) (Ioo 0 t ×ˢ univ) ∧
          IntegrableOn (fun z : ℝ × Torus2 =>
            dyadicKernel (yKernel p' p) χ (d j) t x z.1 z.2 (f z.1 z.2)) (Ioo 0 t ×ˢ univ)) ∧
        solBlockNorm (yAct S) B T 2 0 (d j) (dyadicDuhamel (yKernel q p) χ (d j) f) < ⊤ ∧
        solBlockNorm (yAct S) B T 2 0 (d j) (dyadicDuhamel (yKernel p' p) χ (d j) f) < ⊤ ∧
        (∀ t ∈ Ioc (0 : ℝ) T, Differentiable ℝ
          (fun ξ : Fin 2 → ℝ => dyadicDuhamel (yKernel p' p) χ (d j) f t (torusProj ξ))) := by
  filter_upwards [Section7Draft.covariant_schauder_one S] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  intro χ hχ T A₀ B q p' p j f hT hTmax hB hLoss hq hp' hp hj hf hPt
  obtain ⟨C, hC⟩ := hϰ 0 χ hχ
  have hRHS : ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
      eLpNorm (Function.uncurry f) ⊤ ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (hLoss.trans_lt ENNReal.ofReal_lt_top)) ((xStructure_essSup_le hf).trans_lt hPt)
  obtain ⟨hNF, hN0⟩ := hC (φ := f) hT hTmax hB hp hj
  have hqfin := ((hNF q hq).1).trans_lt hRHS
  have hpfin := ((hN0 p' hp').1).trans_lt hRHS
  simp only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hqfin hpfin
  have hrq := integrableOn_of_nlBlockNorm_ne_top hqfin.ne
  have hrp := integrableOn_of_nlBlockNorm_ne_top hpfin.ne
  rw [nlBlockNorm_eq_of_integrableOn _ _ _ _ _ hrq, zero_add] at hqfin
  rw [nlBlockNorm_eq_of_integrableOn _ _ _ _ _ hrp, zero_add] at hpfin
  refine ⟨fun t ht x => ⟨hrq t ht x, hrp t ht x⟩, hqfin, hpfin, fun t ht => ?_⟩
  exact (schauderSliceC1_of_parabolic S B hB.2.1 _
    (isParabolicC10On_of_solBlockNorm_ne_top hpfin.ne) t ht).differentiable (by decide)

private theorem xStructure_pointwise_sub_le {E : Type*} [NormedAddCommGroup E]
    (T η : ℝ) (a e : ℝ → Torus2 → E) :
    Pt T η (a - e) ≤ Pt T η a + Pt T η e := by
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  change ENNReal.ofReal (t ^ (-η / 2)) * ‖a t x - e t x‖ₑ ≤ _
  have h : ‖a t x - e t x‖ₑ ≤ ‖a t x‖ₑ + ‖e t x‖ₑ := enorm_sub_le
  refine (mul_le_mul_right h _).trans ?_
  rw [mul_add]
  exact add_le_add (xStructure_pointwise_at_le a ht x) (xStructure_pointwise_at_le e ht x)

open scoped TensorProduct InnerProductSpace

local notation "Y₂" => Y ⊗[ℝ] Y

/-- Internal proof of the localized X-structure (L10313–10328, L10335–10388). -/
theorem paracontrolled_structure_localized_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧
      ∀ η : ℝ, -1 + reg1Of ϰ - kappaOf ϰ ≤ η → η ≤ 0 → ∀ c : ℝ, 0 < c →
      ∀ Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y, IsYEquivariant S Q →
        ∃ C : ℝ, 0 < C ∧
          ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
            {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
            {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {j l k : ℕ}
            {W g : ℝ → Torus2 → Y},
            0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
            lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
            IsCovHeatKernelCurv S S.bracket T B q →
            IsCovHeatKernel (oneFormAct S.bracket) T B p' →
            IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
            lowDyadicScale T ≤ d j → lowDyadicScale T ≤ d l → lowDyadicScale T ≤ d k →
            d l ≤ (d k) ^ (1 - thetaOf ϰ) →
            (∀ t ∈ Ioc (0 : ℝ) T, t < c / (d l) ^ 2 → W t = 0) →
            ∀ i : Fin 2,
              (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ENNReal.ofReal (t ^ (-η / 2)) *
                  ‖dyadicDuhamel (yKernel q p) χ (d j)
                      (fun s y => Q (W s y) (covD (yAct S) (B s) i (g s) y)) t x -
                    Q (W t x) (covD (yAct S) (B t) i
                      (dyadicDuhamel (yKernel p' p) χ (d j) g t) x)‖ₑ) ≤
                ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
                  ENNReal.ofReal ((d j) ^ (-1 - 2 * thetaOf ϰ)) *
                  ENNReal.ofReal ((d k) ^ (-kappaOf ϰ)) *
                  solBlockNorm (yAct S) B T (1 - reg1Of ϰ) η (d l) W *
                  modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) (d k) g := by
  filter_upwards [xStructure_comparable_pieces S, Section78Draft.trichotomy_two S,
    xStructure_noncomparable_comparator S] with C₀ hNear hForce hComp
  filter_upwards [hNear, hForce, hComp, xStructure_near_exponent_absorption,
    xStructure_far_exponent_absorption] with ϰ hNear hForce hComp hNearExp hFarExp
  intro χ hχ
  obtain ⟨Tn, hTn, _, hNear⟩ := hNear χ hχ
  obtain ⟨Tf, hTf, hForce⟩ := hForce χ hχ
  obtain ⟨Tc, hTc, _, hComp⟩ := hComp χ hχ
  obtain ⟨Cn, hCn, hNearExp⟩ := hNearExp
  obtain ⟨Cf, hCf, hFarExp⟩ := hFarExp
  let T₀ : ℝ := min (1 / 128) (min Tn (min Tf Tc))
  refine ⟨T₀, lt_min (by norm_num) (lt_min hTn (lt_min hTf hTc)), min_le_left _ _, ?_⟩
  intro η hη₁ hη₂ c hc Q hQ
  obtain ⟨Cpieces, hCpieces, hPieces⟩ := hNear η hη₁ hη₂ Q hQ
  obtain ⟨Cforce, hF⟩ := hForce η hη₁ hη₂ c hc Q hQ
  obtain ⟨Ccomp, hCcomp, hCmp⟩ := hComp η hη₁ hη₂ Q hQ
  let CL := 3 * (Cn * Cpieces)
  let CR := max Cforce 1 + (Ccomp * Cf)
  refine ⟨max CL CR, lt_of_lt_of_le (by positivity : 0 < CL) (le_max_left _ _), ?_⟩
  intro T A₀ B q p' p j l k W g hT hT₀ hB hLoss hq hp' hp hj hl hk hLow hSupp i
  let τ := (1 - lambda1Of ϰ) / 2
  let A := yAct S
  let D := dyadicDuhamel (yKernel p' p) χ (d j)
  let dg := fun s => covD A (B s) i (g s)
  let f := fun s y => Q (W s y) (dg s y)
  let a := dyadicDuhamel (yKernel q p) χ (d j) f
  let e := fun t x => Q (W t x) (covD A (B t) i (D g t) x)
  let P := ENNReal.ofReal (T ^ τ) * ENNReal.ofReal ((d j) ^ (-1 - 2 * thetaOf ϰ)) *
    ENNReal.ofReal ((d k) ^ (-kappaOf ϰ)) *
    solBlockNorm A B T (1 - reg1Of ϰ) η (d l) W *
    modSolBlockNorm A B ϰ T (-kappaOf ϰ) (d k) g
  change Pt T η (a - e) ≤ _
  have hTmax : T ≤ 1 / 128 := hT₀.trans (min_le_left _ _)
  have hu : T ≤ min Tn (min Tf Tc) := hT₀.trans (min_le_right _ _)
  have hTarget (C' : ℝ) (hC' : C' ≤ max CL CR) : ENNReal.ofReal C' * P ≤
      ENNReal.ofReal (max CL CR) * ENNReal.ofReal (T ^ τ) *
        ENNReal.ofReal ((d j) ^ (-1 - 2 * thetaOf ϰ)) *
        ENNReal.ofReal ((d k) ^ (-kappaOf ϰ)) *
        solBlockNorm A B T (1 - reg1Of ϰ) η (d l) W *
        modSolBlockNorm A B ϰ T (-kappaOf ϰ) (d k) g := by
    exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC') P).trans_eq (by dsimp only [P]; ac_rfl)
  by_cases hFar : d j ≤ (d k) ^ (1 - thetaPrimeOf ϰ) ∨ d k ≤ (d j) ^ (1 - thetaPrimeOf ϰ)
  · obtain ⟨hTime, hScale⟩ := hFarExp hT hTmax hl
    have hf := (hF (g := g) (W := W) hT (hu.trans ((min_le_right _ _).trans (min_le_left _ _)))
      hB hLoss hp hj hl hk hLow hFar hSupp i).1 q hq
    have he := hCmp (g := g) (W := W) hT
      (hu.trans ((min_le_right _ _).trans (min_le_right _ _))) hB hLoss hp' hp hj hl hk hFar i
    have hf' : Pt T η a ≤ ENNReal.ofReal (max Cforce 1) * P := by
      refine hf.trans ?_
      dsimp only [P]
      rw [mul_right_comm _ (modSolBlockNorm _ _ _ _ _ _ _) (solBlockNorm _ _ _ _ _ _ _)]
      simp only [← mul_assoc]
      gcongr
      exact le_max_left _ _
    have he' : Pt T η e ≤ ENNReal.ofReal (Ccomp * Cf) * P := by
      refine he.trans ?_
      have hscalele := ENNReal.ofReal_le_ofReal hScale
      rw [ENNReal.ofReal_mul hCf.le] at hscalele
      refine (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left
        (mul_le_mul_right hscalele _) _) _) _) _).trans_eq ?_
      dsimp only [P]
      rw [ENNReal.ofReal_mul hCcomp.le]
      ac_rfl
    refine (xStructure_pointwise_sub_le T η a e).trans ((add_le_add hf' he').trans ?_)
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact hTarget CR (le_max_right _ _)
  · have hNear := not_or.mp hFar
    obtain ⟨h₁, h₂, h₃⟩ := hNearExp hT hTmax hj hl hLow hNear
    obtain ⟨hq4, hp4, hp5⟩ := hPieces (W := W) (g := g) hT (hu.trans (min_le_left _ _))
      hB hLoss hq hp' hp hj hl hk i
    let b := D f
    let c' := fun t x => Q (W t x) (D dg t x)
    let R := ENNReal.ofReal (Cn * Cpieces) * P
    have hMajor :
        ENNReal.ofReal (Cn * T ^ τ * (d j) ^ (-1 - 2 * thetaOf ϰ) * (d k) ^ (-kappaOf ϰ)) *
          (ENNReal.ofReal Cpieces * solBlockNorm A B T (1 - reg1Of ϰ) η (d l) W *
            modSolBlockNorm A B ϰ T (-kappaOf ϰ) (d k) g) = R := by
      dsimp only [R, P]
      repeat' rw [ENNReal.ofReal_mul (by positivity)]
      ac_rfl
    have hq' : Pt T η (a - b) ≤ R :=
      hq4.trans ((mul_le_mul_left (ENNReal.ofReal_le_ofReal h₁) _).trans_eq hMajor)
    have hp'₁ : Pt T η (b - c') ≤ R :=
      hp4.trans ((mul_le_mul_left (ENNReal.ofReal_le_ofReal h₂) _).trans_eq hMajor)
    have hp'₂ : Pt T η (c' - e) ≤ R := by
      have hh : c' - e = fun t x => Q (W t x) (D dg t x - covD A (B t) i (D g t) x) := by
        ext t x
        exact (map_sub (Q (W t x)) _ _).symm
      rw [hh]
      exact hp5.trans ((mul_le_mul_left (ENNReal.ofReal_le_ofReal h₃) _).trans_eq hMajor)
    refine (xStructure_three_piece_bound T η a b c' e R hq' hp'₁ hp'₂).trans ?_
    rw [show 3 * R = ENNReal.ofReal CL * P by
      dsimp only [R, CL]
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat, mul_assoc]]
    exact hTarget CL (le_max_left _ _)

/-- Internal proof of the summed X-structure (L10313–10321, L10389–10425). -/
theorem paracontrolled_structure_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧
      ∀ η : ℝ, -1 + reg1Of ϰ - kappaOf ϰ ≤ η → η ≤ 0 → ∀ c : ℝ, 0 < c →
      ∀ Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y, IsYEquivariant S Q →
        ∃ C : ℝ, 0 < C ∧
          ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
            {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
            {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {j : ℕ}
            {W g : ℕ → ℝ → Torus2 → Y} (J : ℕ),
            0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
            lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
            IsCovHeatKernelCurv S S.bracket T B q →
            IsCovHeatKernel (oneFormAct S.bracket) T B p' →
            IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
            lowDyadicScale T ≤ d j →
            (∀ l, lowDyadicScale T ≤ d l →
              ∀ t ∈ Ioc (0 : ℝ) T, t < c / (d l) ^ 2 → W l t = 0) →
            ∀ i : Fin 2,
              let A := yAct S
              let θ := thetaOf ϰ
              let cap := (Finset.range (J + 1)).filter fun k => lowDyadicScale T ≤ d k
              let G := fun t x => ∑ k ∈ cap, g k t x
              let Wsum := fun t x => ∑' l : {l : ℕ // lowDyadicScale T ≤ d l}, W l t x
              let F := fun t x => ∑ k ∈ cap,
                ∑ l ∈ (Finset.range (k + 1)).filter (fun l =>
                    lowDyadicScale T ≤ d l ∧ d l ≤ (d k) ^ (1 - θ)),
                  Q (W l t x) (covD A (B t) i (g k t) x)
              (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ENNReal.ofReal (t ^ (-η / 2)) *
                  ‖dyadicDuhamel (yKernel q p) χ (d j) F t x -
                    Q (Wsum t x) (covD A (B t) i (dyadicDuhamel (yKernel p' p) χ (d j) G t) x)‖ₑ) ≤
                ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
                  ENNReal.ofReal ((d j) ^ (-1 - 2 * thetaOf ϰ)) *
                  solNorm A B T (1 - reg1Of ϰ) η W *
                  modSolNorm A B ϰ T (-kappaOf ϰ) (fun k => if k ≤ J then g k else 0) := by
  filter_upwards [paracontrolled_structure_localized_internal S, xStructure_near_comparator S,
    xStructure_noncomparable_comparator S, xStructure_duhamel_regular_of_bounded S]
    with C₀ hLocal hNear hFar hReg
  filter_upwards [hLocal, hNear, hFar, hReg, xStructure_sector_sums,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hLocal hNear hFar hReg hSeries hϰ
  have hθ : 0 ≤ thetaOf ϰ := pow_nonneg hϰ.1.le _
  have hα : 0 < 1 - reg1Of ϰ :=
    sub_pos.mpr (pow_lt_one₀ hϰ.1.le (hϰ.2.trans (by norm_num)) (by decide))
  intro χ hχ
  obtain ⟨Tl, hTl, _, hLocal⟩ := hLocal χ hχ
  obtain ⟨Tf, hTf, _, hFar⟩ := hFar χ hχ
  obtain ⟨Cs, hCs, hSeries⟩ := hSeries
  let T₀ : ℝ := min (1 / 128) (min Tl Tf)
  refine ⟨T₀, lt_min (by norm_num) (lt_min hTl hTf), min_le_left _ _, ?_⟩
  intro η hη₁ hη₂ c hc Q hQ
  obtain ⟨Cl, hCl, hLocal⟩ := hLocal η hη₁ hη₂ c hc Q hQ
  obtain ⟨Cn, hCn, hNear⟩ := hNear χ hχ η Q
  obtain ⟨Cf, hCf, hFar⟩ := hFar η hη₁ hη₂ Q hQ
  let C := max Cl (max Cn Cf)
  have hC : 0 < C := hCl.trans_le (le_max_left _ _)
  refine ⟨C * Cs, mul_pos hC hCs, ?_⟩
  intro T A₀ B q p' p j W g J hT hT₀ hB hLoss hq hp' hp hj hSupp i
  let A := yAct S
  let θ := thetaOf ϰ
  let κ := kappaOf ϰ
  let a := reg1Of ϰ
  let τ := (1 - lambda1Of ϰ) / 2
  let KF := yKernel q p
  let K0 := yKernel p' p
  let Z := solNorm A B T (1 - a) η W
  let X := modSolNorm A B ϰ T (-κ) (xStructureCappedBlocks g J)
  let u := fun t x =>
    dyadicDuhamel KF χ (d j) (xStructureLowSource S B T θ J Q i W g) t x -
      Q (xStructureReconstruct T W t x) (covD A (B t) i
        (dyadicDuhamel K0 χ (d j) (xStructureLinearSum T J g) t) x)
  change Pt T η u ≤ ENNReal.ofReal (C * Cs) * ENNReal.ofReal (T ^ τ) *
    ENNReal.ofReal ((d j) ^ (-1 - 2 * θ)) * Z * X
  by_cases hzero : Z = 0 ∨ X = 0
  · have heq := xStructure_capped_eq_zero_of_norm_eq_zero S B KF K0 χ j J Q i W g hzero
    have hu : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, u t x = 0 :=
      fun t ht x => heq (x := (t, x)) ⟨ht, mem_univ x⟩
    rw [xStructure_pointwise_zero hu]
    exact zero_le
  rw [not_or] at hzero
  have hcoef : ENNReal.ofReal (C * Cs) * ENNReal.ofReal (T ^ τ) *
      ENNReal.ofReal ((d j) ^ (-1 - 2 * θ)) ≠ 0 := by positivity
  by_cases hZ : Z = ⊤
  · rw [hZ, ENNReal.mul_top hcoef, ENNReal.top_mul hzero.2]
    exact le_top
  by_cases hX : X = ⊤
  · rw [hX, ENNReal.mul_top (mul_ne_zero hcoef hzero.1)]
    exact le_top
  have hZfin : Z < ⊤ := lt_top_iff_ne_top.mpr hZ
  have hXfin : X < ⊤ := lt_top_iff_ne_top.mpr hX
  have hTmax : T ≤ 1 / 128 := hT₀.trans (min_le_left _ _)
  have hTloc : T ≤ Tl := (hT₀.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hTfar : T ≤ Tf := (hT₀.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨_, hg, hpair, _⟩ := xStructure_capped_sources_regular S B J Q i W g hc hSupp hZfin hXfin
  have hgregular (k : ℕ) (hk : k ≤ J) (hkt : lowDyadicScale T ≤ d k) :=
    hReg χ hχ (f := g k) hT hTmax hB hLoss hq hp' hp hj (hg k hk hkt).1 (hg k hk hkt).2
  let F := fun (v : XStructureAdmissiblePairs T) =>
    xStructureSectorTerm S B KF K0 χ θ j J Q i W g v.val.1 v.val.2
  have hsum (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
      HasSum (fun v => F v t x) (u t x) := by
    refine xStructure_expand_capped S B KF K0 χ (ϰ := ϰ) Q i W g hθ ht x
      (xStructure_weighted_reconstruction_summable A hT hTmax hα W hZfin ht x) ?_ ?_ ?_
    · intro v hk _
      obtain ⟨hf, hpt⟩ := hpair v.val.1 v.val.2 v.property.1 v.property.2 hk
      exact (hReg χ hχ hT hTmax hB hLoss hq hp' hp hj hf hpt).1 t ht x |>.1
    · exact fun k hk hkt y => (hgregular k hk hkt).1 t ht y |>.2
    · exact fun k hk hkt => (hgregular k hk hkt).2.2.2 t ht
  let near (k : ℕ) := ¬ d j ≤ (d k) ^ (1 - thetaPrimeOf ϰ) ∧
    ¬ d k ≤ (d j) ^ (1 - thetaPrimeOf ϰ)
  let majorant (v : XStructureAdmissiblePairs T) :=
    if d v.val.1 ≤ (d v.val.2) ^ (1 - θ) then
      ENNReal.ofReal (T ^ τ * (d j) ^ (-1 - 2 * θ) * (d v.val.2) ^ (-κ))
    else if near v.val.2 then
      ENNReal.ofReal (T ^ (-deltaLossOf ϰ) * (d v.val.1) ^ (-1 + a) *
        (d j) ^ (-1 : ℝ) * (d v.val.2) ^ κ)
    else
      ENNReal.ofReal ((d v.val.1) ^ (-1 + a) * (d j) ^ (-1 - 2 * θ) * (d v.val.2) ^ (-κ))
  have hbound (v : XStructureAdmissiblePairs T) : Pt T η (F v) ≤
      ENNReal.ofReal C * majorant v * Z * X := by
    rcases v with ⟨⟨l, k⟩, hl, hkt⟩
    by_cases hk : k ≤ J
    · let z := solBlockNorm A B T (1 - a) η (d l) (W l)
      let x := modSolBlockNorm A B ϰ T (-κ) (d k) (g k)
      have hz : z ≤ Z := (solNorm_le_iff _ _ W).mp le_rfl l hl
      have hx : x ≤ X := by
        have h := (modSolNorm_le_iff (act := A) (B := B) (T := T) ϰ (-κ)
          (xStructureCappedBlocks g J)).mp le_rfl k hkt
        simpa only [xStructureCappedBlocks, ite_eq_left hk] using h
      have hmajor (D : ℝ) (hD : D ≤ C) :
          ENNReal.ofReal D * majorant ⟨(l, k), hl, hkt⟩ * z * x ≤
            ENNReal.ofReal C * majorant ⟨(l, k), hl, hkt⟩ * Z * X :=
        mul_le_mul' (mul_le_mul' (mul_le_mul_left (ENNReal.ofReal_le_ofReal hD) _) hz) hx
      by_cases hlow : d l ≤ (d k) ^ (1 - θ)
      · have hF : F ⟨(l, k), hl, hkt⟩ = fun t x =>
            dyadicDuhamel KF χ (d j)
              (fun s y => Q (W l s y) (covD A (B s) i (g k s) y)) t x -
              Q (W l t x) (covD A (B t) i (dyadicDuhamel K0 χ (d j) (g k) t) x) := by
          funext t x
          simp only [F, xStructureSectorTerm, ite_eq_left hk, ite_eq_left hlow, A]
        rw [hF]
        refine (hLocal (W := W l) (g := g k) hT hTloc hB hLoss hq hp' hp hj hl hkt hlow
          (hSupp l hl) i).trans ?_
        refine le_trans ?_ (hmajor Cl (le_max_left _ _))
        simp only [majorant, ite_eq_left hlow]
        dsimp only [z, x, A, θ, τ, κ]
        repeat' rw [ENNReal.ofReal_mul (by positivity)]
        apply le_of_eq
        ac_rfl
      · have hF : F ⟨(l, k), hl, hkt⟩ = fun t x =>
            -Q (W l t x) (covD A (B t) i (dyadicDuhamel K0 χ (d j) (g k) t) x) := by
          ext t x
          simp only [F, xStructureSectorTerm, ite_eq_left hk, ite_eq_right hlow, zero_sub, A]
        rw [hF, weightedPointwiseENorm]
        simp only [enorm_neg]
        by_cases hn : near k
        · refine (hNear (l := l) (k := k) (W := W l) (g := g k)
            hT hTmax hB hLoss hp' hp hj i).trans ?_
          refine le_trans ?_ (hmajor Cn ((le_max_left _ _).trans (le_max_right _ _)))
          simp only [majorant, ite_eq_right hlow, ite_eq_left hn]
          dsimp only [z, x, A, a, κ]
          repeat' rw [ENNReal.ofReal_mul (by positivity)]
          apply le_of_eq
          ac_rfl
        · have hf : d j ≤ (d k) ^ (1 - thetaPrimeOf ϰ) ∨
              d k ≤ (d j) ^ (1 - thetaPrimeOf ϰ) := Classical.not_not.mp (mt not_or.mp hn)
          refine (hFar (W := W l) (g := g k) hT hTfar hB hLoss hp' hp hj hl hkt hf i).trans ?_
          refine le_trans ?_ (hmajor Cf ((le_max_right _ _).trans (le_max_right _ _)))
          simp only [majorant, ite_eq_right hlow, ite_eq_right hn]
          dsimp only [z, x, A, a, θ, κ]
          repeat' rw [ENNReal.ofReal_mul (by positivity)]
          apply le_of_eq
          ac_rfl
    · rw [xStructure_pointwise_zero (f := F ⟨(l, k), hl, hkt⟩)
        (fun t _ x => by simp only [F, xStructureSectorTerm, ite_eq_right hk])]
      exact zero_le
  refine (xStructure_tsum_weighted_le _ hsum hbound).trans ?_
  simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  have hmaj : (∑' v, majorant v) ≤ ENNReal.ofReal (Cs * T ^ τ * (d j) ^ (-1 - 2 * θ)) :=
    hSeries hT hTmax hj
  refine (mul_le_mul_left (mul_le_mul_left (mul_le_mul_right hmaj _) _) _).trans_eq ?_
  repeat' rw [ENNReal.ofReal_mul (by positivity)]
  ac_rfl

end YangMillsGlobal.Proofs

end
