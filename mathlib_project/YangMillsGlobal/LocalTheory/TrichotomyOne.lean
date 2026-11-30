/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.IsYRepRelated
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.ModSolBlockNorm
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.ThetaOf
public import YangMillsGlobal.Frozen.Params.ThetaPrimeOf
public import YangMillsGlobal.Frozen.Section5.HiggsAct

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Frozen.Section7.CovariantSchauderOne
import YangMillsGlobal.Frozen.Section7.CovariantSchauderTwo
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.ParacontrolledMap
import YangMillsGlobal.LocalTheory.ProductEstimateInputs
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.WeightedSpaces

/-!
# The first approximate trichotomy estimate

Internal proof of `local:eq-trichotomy-e1` in `Yang-Mills_Global.tex` L10129–10137,
using the spatial and temporal Schauder bounds of L10151–10175.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- Internal. `local:eq-trichotomy-e1` (TeX L10129–10137), in both Duhamel forms. As in
A-020 e3, the single-block estimate omits the unused auxiliary M and W_M.
The input g is a single modified-solution block, using the A-020 convention. -/
theorem trichotomy_one_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ χ ∈ dyadicCutoffClass, ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128),
        ∀ L : NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V,
          (∀ (γ : S.G) (u u' : NoiseSpace 𝔤 V), IsYRepRelated S γ u u' →
            IsYRepRelated S γ (L u) (L u')) →
          ∃ C : ℝ, 0 < C ∧
            ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
              {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {j k : ℕ}
              {g : ℝ → Torus2 → NoiseSpace 𝔤 V},
              0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
              lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
              IsCovHeatKernel (higgsAct S) T B p →
              lowDyadicScale T ≤ (2 : ℝ) ^ j → lowDyadicScale T ≤ (2 : ℝ) ^ k →
              ((2 : ℝ) ^ j ≤ ((2 : ℝ) ^ k) ^ (1 - thetaPrimeOf ϰ) ∨
                (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ j) ^ (1 - thetaPrimeOf ϰ)) →
              ∀ i : Fin 2,
                let F := fun s y => L (covD (yAct S) (B s) i (g s) y)
                let bound := ENNReal.ofReal C *
                  ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-1 - 2 * thetaOf ϰ)) *
                  ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-kappaOf ϰ)) *
                  modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) ((2 : ℝ) ^ k) g
                (∀ q, IsCovHeatKernelCurv S S.bracket T B q →
                  (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
                    ‖dyadicDuhamel (yKernel q p) χ ((2 : ℝ) ^ j) F t x‖ₑ) ≤ bound) ∧
                (∀ p', IsCovHeatKernel (oneFormAct S.bracket) T B p' →
                  (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
                    ‖dyadicDuhamel (yKernel p' p) χ ((2 : ℝ) ^ j) F t x‖ₑ) ≤ bound) := by
  filter_upwards [Section7Draft.covariant_schauder_one S,
    Section7Draft.covariant_schauder_two S] with C₀ hSchauderOne hSchauderTwo
  filter_upwards [hSchauderOne, hSchauderTwo, eventually_trichotomy_q0_closure,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hOne hTwo hClose hϰ
  change 0 < ϰ ∧ ϰ < 1 / 2 at hϰ
  let κ := kappaOf ϰ
  let β : ℝ := -1 + 2 * κ
  let r := ENNReal.ofReal (rOf ϰ)
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hκsmall : κ ≤ 1 / 4 := calc
    κ ≤ (1 / 2 : ℝ) ^ (64 : ℕ) := pow_le_pow_left₀ hϰ.1.le hϰ.2.le _
    _ ≤ 1 / 4 := by norm_num
  have hβ : β ∈ Icc (-1 : ℝ) (-κ) := ⟨by dsimp [β]; linarith, by dsimp [β]; linarith⟩
  have hβpos : (1 : ℝ) < 2 + β := by dsimp [β]; linarith
  have hrReal : 1 ≤ rOf ϰ := by
    rw [rOf, zpow_neg]
    exact (one_le_inv₀ (pow_pos hϰ.1 _)).2 (pow_le_one₀ hϰ.1.le (by linarith [hϰ.2]))
  have hr : 1 ≤ r := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hrReal
  have hRecip : 2 / r.toReal ≤ 2 * κ := by
    rw [show r.toReal = rOf ϰ from ENNReal.toReal_ofReal (zero_le_one.trans hrReal),
      rOf, zpow_neg, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hϰ.1.le (by linarith [hϰ.2]) (by decide)) (by norm_num)
  intro χ hχ
  refine ⟨1 / 128, by norm_num, ?_⟩
  intro L hL
  obtain ⟨C₁, hSpatial⟩ := hOne 0 χ hχ
  obtain ⟨C₂, hTemporal⟩ := hTwo (-2) β (by linarith [hβ.1])
    (hβ.2.trans (neg_nonpos.mpr hκ.le)) r hr χ hχ
  obtain ⟨CL, hCL, hLbound, hLift⟩ := parabolic_and_timeReg_linear_of_rep S L hL
  obtain ⟨D, hD, hScale⟩ := hClose
  let Cbase := max 1 (max C₁ C₂)
  have hBase : 0 < Cbase := zero_lt_one.trans_le (le_max_left _ _)
  have hC₁ : C₁ ≤ Cbase := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂ : C₂ ≤ Cbase := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Cbase * CL * D, by positivity, ?_⟩
  intro T A₀ B p j k g hT hT₀ hB hLoss hp hj hk hSeparated i F bound
  let K : ℝ := (2 : ℝ) ^ j
  let N : ℝ := (2 : ℝ) ^ k
  let X := modSolBlockNorm (yAct S) B ϰ T (-κ) N g
  let Λ := lossFactor S C₀ ϰ T B
  let R : ℝ := T ^ (-deltaLossOf ϰ)
  change Λ ≤ ENNReal.ofReal R at hLoss
  let G : ℝ → Torus2 → Y := fun s y => L (g s y)
  let DG : ℝ → Torus2 → Y := fun s => covD (yAct S) (B s) i (G s)
  have hK₁ : 1 ≤ K := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hN₁ : 1 ≤ N := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hK := zero_lt_one.trans_le hK₁
  have hN := zero_lt_one.trans_le hN₁
  -- The three positive coefficients preserve an infinite block norm on the right.
  by_cases hX : X = ⊤
  · have htop : bound = ⊤ := by
      change ENNReal.ofReal (Cbase * CL * D) * ENNReal.ofReal (K ^ (-1 - 2 * thetaOf ϰ)) *
        ENNReal.ofReal (N ^ (-κ)) * X = ⊤
      rw [hX, ENNReal.mul_top (by positivity)]
    simp only [htop, le_top, implies_true, and_self]
  have hXfinite : X < ⊤ := lt_top_iff_ne_top.mpr hX
  have hSol : solBlockNorm (yAct S) B T (-κ) 0 N g ≤ X := le_self_add
  have hg := isParabolicC10On_of_solBlockNorm_ne_top (hSol.trans_lt hXfinite).ne
  obtain ⟨hLiftParabolic, hTimeLift⟩ := hLift (T := T) B g
  obtain ⟨hG, hWord⟩ := hLiftParabolic hg
  have hi : parabolicOrder [some i] ≤ 10 := by change 1 ≤ 10; decide
  have hfield (f : SchauderCylinderField Y) : schauderWeightedField 0 f = f := by
    funext t x
    simp [schauderWeightedField]
  have hLiftWord (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) :
      schauderJointSup T (spaceTimeDerivativeWord (yAct S) B T G w) ≤
        ENNReal.ofReal CL * ENNReal.ofReal (N ^ (κ + (parabolicOrder w : ℝ))) * X := by
    have hjoint := schauderWeightedJointENorm_word_le_weightedWordSup (η := 0) hG hw
    have hnorm := weightedWordSup_le_scaled_solBlockNorm (yAct S) B
      (T := T) (α := -κ) (η := 0) hN g w hw
    simp only [schauderWeightedJointENorm, hfield, weightedWordSup, neg_zero, zero_div,
      Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hjoint
    simp only [weightedWordSup, neg_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one,
      one_mul, neg_neg] at hnorm
    refine hjoint.trans (le_trans (b := ENNReal.ofReal CL *
      (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖spaceTimeDerivativeWord (yAct S) B T g w t x‖ₑ))
      (iSup₂_le fun t ht => iSup_le fun x => ?_) ?_)
    · rw [hWord w hw t ht x]
      have hLword : ‖L (spaceTimeDerivativeWord (yAct S) B T g w t x)‖ₑ ≤
          ENNReal.ofReal CL * ‖spaceTimeDerivativeWord (yAct S) B T g w t x‖ₑ := by
        simpa only [ENNReal.ofReal_mul hCL.le, ofReal_norm] using
          ENNReal.ofReal_le_ofReal (hLbound (spaceTimeDerivativeWord (yAct S) B T g w t x))
      exact hLword.trans (mul_le_mul' le_rfl (le_iSup₂_of_le t ht (le_iSup_of_le x le_rfl)))
    · rw [mul_assoc]
      exact mul_le_mul' le_rfl (hnorm.trans (mul_le_mul' le_rfl hSol))
  have hGSup : schauderJointSup T G ≤ ENNReal.ofReal CL * ENNReal.ofReal (N ^ κ) * X := by
    simpa [spaceTimeDerivativeWord, parabolicOrder] using hLiftWord [] (by decide)
  have hDGSup : schauderJointSup T DG ≤
      ENNReal.ofReal CL * ENNReal.ofReal (N ^ (1 + κ)) * X := by
    simpa [DG, spaceTimeDerivativeWord, parabolicOrder, add_comm κ] using hLiftWord [some i] hi
  have hInt (f : ℝ → Torus2 → Y) (a : ℝ)
      (hf : schauderJointSup T f ≤ ENNReal.ofReal CL * ENNReal.ofReal a * X) :
      Integrable (Function.uncurry f) (schauderCylinder T) := by
    refine integrable_of_weightedJointENorm_lt_top (η := 0) hT (by norm_num) ?_
    simpa only [schauderWeightedJointENorm, hfield] using hf.trans_lt (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hXfinite)
  have hEq : ∀ t ∈ Ioc (0 : ℝ) T, F t = DG t := fun t ht =>
    funext (fun x => (hWord [some i] hi t ht x).symm)
  have hNil : ([] : List (Option (Fin 2))) ∈ spaceTimeWords (0 : Fin 11) :=
    (mem_spaceTimeWords_iff _ _).2 rfl
  have hgTime : timeRegLrENorm T (β / 2) r g ≤ ENNReal.ofReal (N ^ (β + κ)) * X := by
    simpa only [spaceTimeDerivativeWord, Fin.val_zero, Nat.cast_zero, add_zero, sub_neg_eq_add]
      using timeRegWord_le_modSolBlockNorm (yAct S) B (ϰ := ϰ) (T := T) hN hβ g 0 [] hNil
  have hGTime := (hTimeLift (a := β / 2) (by linarith [hβ.1]) (by linarith [hβ.2]) hr
    (hgTime.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hXfinite))).trans
      (mul_le_mul' le_rfl hgTime)
  have hOutput (P : OperatorKernel Y) (α : ℝ) :
      (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖dyadicDuhamel P χ K F t x‖ₑ) ≤
        ENNReal.ofReal (K ^ (-(α + 2))) * nlBlockNorm (yAct S) B P χ T α 0 K DG := by
    have hcongr : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
        dyadicDuhamel P χ K F t x = dyadicDuhamel P χ K DG t x := by
      intro t ht x
      exact dyadicDuhamel_congr_Ioo P χ K (fun s hs => hEq s ⟨hs.1, hs.2.le.trans ht.2⟩) x
    have hDuhamel := weightedWordSup_dyadicDuhamel_le_scaled_nlBlockNorm S B P χ
      (T := T) (α := α) (η := 0) hK DG [] (by decide)
    simp only [weightedWordSup, spaceTimeDerivativeWord, show parabolicOrder [] = 0 from rfl,
      Nat.cast_zero, add_zero, neg_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one,
      one_mul] at hDuhamel
    exact (iSup₂_le fun t ht => iSup_le fun x => by
      rw [hcongr t ht x]
      exact le_iSup₂_of_le t ht (le_iSup_of_le x le_rfl)).trans hDuhamel
  have hCloseBound (a : ℝ) (ha : a ≤ K⁻¹ * N ^ (3 * κ) * min (N / K) (K / N)) :
      ENNReal.ofReal (Cbase * CL) * ENNReal.ofReal (R * a) * X ≤ bound := by
    have hscale := hScale T hT (lowDyadicScale T) (isGreatest_lowDyadicScale hT hT₀)
      K N hj hk hSeparated 1 (by change 1 - 2 * κ ≤ 1; linarith)
    rw [Real.rpow_one] at hscale
    have hgain := (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ R)).trans
      (show R * (K⁻¹ * N ^ (3 * κ) * min (N / K) (K / N)) ≤
          D * K ^ (-1 - 2 * thetaOf ϰ) * N ^ (-κ) by
        rw [← mul_assoc, ← mul_assoc]
        exact hscale)
    refine (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hgain)) le_rfl).trans_eq ?_
    change _ = ENNReal.ofReal (Cbase * CL * D) *
      ENNReal.ofReal (K ^ (-1 - 2 * thetaOf ϰ)) * ENNReal.ofReal (N ^ (-κ)) * X
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ D * K ^ (-1 - 2 * thetaOf ϰ)),
      ENNReal.ofReal_mul hD.le, ENNReal.ofReal_mul (mul_nonneg hBase.le hCL.le)]
    ac_rfl
  have hKernel (P : OperatorKernel Y)
      (hSpa : nlBlockNorm (yAct S) B P χ T 0 0 K DG ≤
        ENNReal.ofReal C₁ * Λ * schauderJointSup T DG)
      (hTemp : ENNReal.ofReal (K ^ (1 : ℝ)) * nlBlockNorm (yAct S) B P χ T (-2) 0 K DG ≤
        ENNReal.ofReal C₂ * Λ * ENNReal.ofReal (K ^ (-β + 2 / r.toReal)) *
          timeRegLrENorm T (β / 2) r G) :
      (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖dyadicDuhamel P χ K F t x‖ₑ) ≤ bound := by
    rcases le_total (N / K) (K / N) with hmin | hmin
    · -- The joint supremum of the differentiated input gives the N / K factor.
      have hSpatialScale : K ^ (-2 : ℝ) * N ^ (1 + κ) ≤
          K⁻¹ * N ^ (3 * κ) * min (N / K) (K / N) := by
        rw [min_eq_left hmin]
        calc
          _ = K ^ (-2 : ℝ) * (N ^ κ * N) := by rw [Real.rpow_add hN, Real.rpow_one, mul_comm N]
          _ ≤ K ^ (-2 : ℝ) * (N ^ (3 * κ) * N) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith))
              hN.le) (by positivity)
          _ = _ := by
            rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.rpow_add hK, Real.rpow_neg_one,
              div_eq_mul_inv]
            ac_rfl
      have hpoint := hOutput P 0
      rw [zero_add] at hpoint
      refine hpoint.trans ((mul_le_mul' le_rfl (hSpa.trans (mul_le_mul'
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hC₁) hLoss) hDGSup))).trans ?_)
      refine le_trans ?_ (hCloseBound _ hSpatialScale)
      rw [ENNReal.ofReal_mul hBase.le,
        ENNReal.ofReal_mul (by positivity : 0 ≤ R),
        ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _)]
      exact le_of_eq (by ac_rfl)
    · -- The primitive norm of the undifferentiated input gives the K / N factor.
      have hTemporalScale : K ^ (-1 : ℝ) * K ^ (-β + 2 / r.toReal) * N ^ (β + κ) ≤
          K⁻¹ * N ^ (3 * κ) * min (N / K) (K / N) := by
        rw [min_eq_right hmin, ← Real.rpow_add hK, show β + κ = 3 * κ + -1 by dsimp [β]; ring,
          Real.rpow_add hN, Real.rpow_neg_one]
        calc
          _ ≤ K ^ (0 : ℝ) * (N ^ (3 * κ) * N⁻¹) := mul_le_mul_of_nonneg_right (by
            apply Real.rpow_le_rpow_of_exponent_le hK₁
            dsimp [β]
            linarith) (by positivity)
          _ = (K⁻¹ * K) * (N ^ (3 * κ) * N⁻¹) := by
            rw [inv_mul_cancel₀ hK.ne', Real.rpow_zero]
          _ = _ := by rw [div_eq_mul_inv]; ac_rfl
      have hpoint := hOutput P (-2)
      simp only [neg_add_cancel, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hpoint
      have hnormalized := mul_le_mul_right hTemp (ENNReal.ofReal (K ^ (-1 : ℝ)))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _), ← Real.rpow_add hK,
        show (-1 : ℝ) + 1 = 0 by norm_num, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
        at hnormalized
      refine hpoint.trans (hnormalized.trans ((mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul'
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hC₂) hLoss) le_rfl) hGTime)).trans ?_))
      refine le_trans ?_ (hCloseBound _ hTemporalScale)
      rw [ENNReal.ofReal_mul hBase.le,
        ENNReal.ofReal_mul (by positivity : 0 ≤ R),
        ENNReal.ofReal_mul (by positivity : 0 ≤ K ^ (-1 : ℝ) * K ^ (-β + 2 / r.toReal)),
        ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _)]
      exact le_of_eq (by ac_rfl)
  have hspa := hSpatial (φ := DG) hT hT₀ hB hp hj
  have htemp := hTemporal (φ := G) hT hT₀ hB hp hj
  have hC1 := schauderSliceC1_of_parabolic S B hB.2.1 G hG
  have hGInt := hInt G _ hGSup
  have hDGInt := hInt DG _ hDGSup
  constructor
  · intro q hq
    exact hKernel (yKernel q p)
      (by simpa using (hspa.1 q hq).1)
      (by simpa only [neg_neg, show (2 : ℝ) - 1 = 1 by norm_num] using
        (htemp.1 q hq).2 hβpos hC1 hGInt i hDGInt)
  · intro p' hp'
    exact hKernel (yKernel p' p)
      (by simpa using (hspa.2 p' hp').1)
      (by simpa only [neg_neg, show (2 : ℝ) - 1 = 1 by norm_num] using
        (htemp.2 p' hp').2 hβpos hC1 hGInt i hDGInt)

end YangMillsGlobal.Proofs

end
