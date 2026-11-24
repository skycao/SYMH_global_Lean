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
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.Reg1Of
public import YangMillsGlobal.Frozen.Params.RoughDataWeightOf
public import YangMillsGlobal.Frozen.Params.ThetaOf
public import YangMillsGlobal.Frozen.Params.ThetaPrimeOf
public import YangMillsGlobal.Heat.BackwardKernelEquation

import YangMillsGlobal.Frozen.Section7.WeightedDyadicDuhamelBilinearCommutator
import YangMillsGlobal.Frozen.Section7.WeightedDyadicDuhamelCovDCommutator
import YangMillsGlobal.Frozen.Section8.DuhamelApproximationNoF
import YangMillsGlobal.Frozen.Section8.TrichotomyThree
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.ProductEstimateInputs
import YangMillsGlobal.LocalTheory.WeightedSchauderAssembly
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Estimates for the structure of the paracontrolled term

The comparable-scale Duhamel comparison and two commutators in `Yang-Mills_Global.tex`
L10338–10371, and the noncomparable-scale comparator in L10373–10387 and L10411–10425.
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

end YangMillsGlobal.Proofs

end
