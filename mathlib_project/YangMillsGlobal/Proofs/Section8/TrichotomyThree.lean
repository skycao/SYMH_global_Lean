/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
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
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ThetaOf
public import YangMillsGlobal.Frozen.Params.ThetaPrimeOf
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Heat.BackwardKernelEquation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.DuhamelCommutator
import YangMillsGlobal.LocalTheory.ParacontrolledMap
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.WeightedSchauderAssembly
import YangMillsGlobal.LocalTheory.WeightedSpaces

/-!
# Provider for the frozen anchor `trichotomy_three_v1`

Exports `YangMillsGlobal.Proofs.Section8.trichotomy_three`.
The sealed anchor uses this provider.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs.Section8

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- Internal, TeX L10178–10200. Use the curvature-free gradient commutator
and joint estimate when N is below K, and the unweighted temporal estimate otherwise. -/
theorem eventually_trichotomy_three_r1 (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∀ L : Y →ₗ[ℝ] Y,
        (∀ (γ : S.G) (u u' : Y), IsYRepRelated S γ u u' →
          IsYRepRelated S γ (L u) (L u')) →
        ∃ C : ℝ, 0 < C ∧
          ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
            {p' : OperatorKernel (OneFormVal 𝔤)} {p : OperatorKernel V} {j k : ℕ}
            {g : ℝ → Torus2 → Y},
            0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
            lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
            IsCovHeatKernel (oneFormAct S.bracket) T B p' →
            IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
            lowDyadicScale T ≤ (2 : ℝ) ^ j → lowDyadicScale T ≤ (2 : ℝ) ^ k →
            ∀ i : Fin 2,
              let K : ℝ := (2 : ℝ) ^ j
              let N : ℝ := (2 : ℝ) ^ k
              (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
                  ‖covD (yAct S) (B t) i
                    (dyadicDuhamel (yKernel p' p) χ K (fun s y => L (g s y)) t) x‖ₑ) ≤
                ENNReal.ofReal C *
                  ENNReal.ofReal (T ^ (-deltaLossOf ϰ) * K⁻¹ * N ^ (3 * kappaOf ϰ) *
                    (min (N / K) (K / N)) ^ (1 - 2 * kappaOf ϰ)) *
                  modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) N g := by
  filter_upwards [schauderBothKernels_endpoint S,
    eventually_section7_dyadic_unweighted_analytic_inputs S] with C₀ hEndpoint hTemporal
  filter_upwards [hEndpoint.2, hTemporal, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]
    with ϰ hEndpointϰ hTemporalϰ hϰ
  change 0 < ϰ ∧ ϰ < 1 / 2 at hϰ
  let κ := kappaOf ϰ
  let d : ℝ := 1 - 2 * κ
  let r := ENNReal.ofReal (rOf ϰ)
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hκ' : κ ≤ 1 / 4 := by
    have h := pow_le_pow_left₀ hϰ.1.le hϰ.2.le 64
    calc
      κ ≤ (1 / 2 : ℝ) ^ (64 : ℕ) := h
      _ ≤ 1 / 4 := by norm_num
  have hd : 0 < d := by dsimp [d]; linarith
  have hd₁ : d ≤ 1 := by dsimp [d]; linarith
  have hrReal : 1 ≤ rOf ϰ := by
    rw [rOf, zpow_neg]
    change 1 ≤ (ϰ ^ (128 : ℕ))⁻¹
    exact (one_le_inv₀ (pow_pos hϰ.1 _)).2
      (pow_le_one₀ hϰ.1.le (hϰ.2.le.trans (by norm_num)))
  have hr : 1 ≤ r := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hrReal
  have hRecip : 2 / r.toReal ≤ 2 * κ := by
    rw [show r.toReal = rOf ϰ from ENNReal.toReal_ofReal (zero_le_one.trans hrReal),
      rOf, zpow_neg, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num)) (by decide)) (by norm_num)
  intro χ hχ L hL
  obtain ⟨CL, hCL, hLbound, hLift⟩ := parabolic_and_timeReg_linear_of_rep S L hL
  obtain ⟨Ce, hCe, hEnd⟩ := hEndpointϰ 0 χ hχ
  obtain ⟨Ct, hCt, hTemp⟩ := hTemporalϰ (-d) (by linarith) (neg_nonpos.mpr hd.le) r hr χ hχ
  obtain ⟨Cc, hCc, hComm⟩ := exists_weighted_dyadicDuhamel_covD_commutator_le
    S (yAct S) (yAct_bracket_and_skew S).1 (yAct_bracket_and_skew S).2 χ hχ
  let F := (128 : ℝ) ^ (d / 2)
  have hF : 0 < F := by dsimp [F]; positivity
  let C := (Cc * F + Ce + Ct) * CL
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro T A₀ B p' p j k g hT hT₀ hB hLoss hp' hp hj hk i K N
  let P := yKernel p' p
  let G : ℝ → Torus2 → Y := fun t x => L (g t x)
  let DG : ℝ → Torus2 → Y := fun t => covD (yAct S) (B t) i (G t)
  let X := modSolBlockNorm (yAct S) B ϰ T (-κ) N g
  let Λ := lossFactor S C₀ ϰ T B
  let R := ENNReal.ofReal (T ^ (-deltaLossOf ϰ))
  let U := K⁻¹ * N ^ (3 * κ) * (min (N / K) (K / N)) ^ d
  have hK₁ : 1 ≤ K := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hN₁ : 1 ≤ N := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hK : 0 < K := zero_lt_one.trans_le hK₁
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hU : 0 < U := by dsimp only [U]; positivity
  rw [show T ^ (-deltaLossOf ϰ) * K⁻¹ * N ^ (3 * κ) * (min (N / K) (K / N)) ^ d =
    T ^ (-deltaLossOf ϰ) * U by dsimp only [U]; ac_rfl]
  change (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
      ‖covD (yAct S) (B t) i (dyadicDuhamel P χ K G t) x‖ₑ) ≤
    ENNReal.ofReal C * ENNReal.ofReal (T ^ (-deltaLossOf ϰ) * U) * X
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]
  change _ ≤ ENNReal.ofReal C * (R * ENNReal.ofReal U) * X
  by_cases hX : X = ⊤
  · rw [hX, ENNReal.mul_top (by positivity)]
    exact le_top
  have hSol : solBlockNorm (yAct S) B T (-κ) 0 N g ≤ X := le_self_add
  by_cases hXzero : X = 0
  · have hgzero := eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B hN g
      (nonpos_iff_eq_zero.mp (hSol.trans_eq hXzero))
    rw [hXzero, mul_zero]
    refine iSup₂_le fun t ht => iSup_le fun x => ?_
    have hduh : dyadicDuhamel P χ K G t = 0 := by
      funext y
      unfold dyadicDuhamel
      rw [setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) (g := fun _ => 0)]
      · simp
      · intro z hz
        have hs : z.1 ∈ Ioc (0 : ℝ) T := ⟨hz.1.1, hz.1.2.le.trans ht.2⟩
        simp [G, (hgzero z.1 hs).1]
    rw [hduh]
    simp [covD, torusPartial]
  have hg : IsParabolicC10On (yAct S) B T g := by
    by_contra hn
    have h := hSol
    rw [solBlockNorm, ite_eq_right hn] at h
    exact hX (top_unique h)
  obtain ⟨hLiftParabolic, hTimeLift⟩ := hLift (T := T) B g
  obtain ⟨hG, hWord⟩ := hLiftParabolic hg
  have hLiftWord (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) :
      (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
        ‖spaceTimeDerivativeWord (yAct S) B T G w t x‖ₑ) ≤
        ENNReal.ofReal CL * ENNReal.ofReal (N ^ (κ + (parabolicOrder w : ℝ))) * X := by
    have hgword := weightedWordSup_le_scaled_solBlockNorm (yAct S) B
      (T := T) (α := -κ) (η := 0) hN g w hw
    simp only [weightedWordSup, neg_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one,
      one_mul, neg_neg] at hgword
    rw [mul_assoc]
    refine (iSup₂_le fun t ht => iSup_le fun x => ?_).trans
      (mul_le_mul' le_rfl (hgword.trans (mul_le_mul' le_rfl hSol)))
    rw [hWord w hw t ht x]
    refine (show ‖L _‖ₑ ≤ ENNReal.ofReal CL * ‖spaceTimeDerivativeWord (yAct S) B T g w t x‖ₑ
      by simpa only [ENNReal.ofReal_mul hCL.le, ofReal_norm] using
        ENNReal.ofReal_le_ofReal (hLbound (spaceTimeDerivativeWord (yAct S) B T g w t x))).trans ?_
    exact mul_le_mul' le_rfl (le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le x le_rfl)))
  have hi : parabolicOrder [some i] ≤ 10 := by change 1 ≤ 10; decide
  have hGsup : (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖G t x‖ₑ) ≤
      ENNReal.ofReal CL * ENNReal.ofReal (N ^ κ) * X := by
    simpa [spaceTimeDerivativeWord, parabolicOrder] using hLiftWord [] (by decide)
  have hDGsup : (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖DG t x‖ₑ) ≤
      ENNReal.ofReal CL * ENNReal.ofReal (N ^ (1 + κ)) * X := by
    simpa [DG, spaceTimeDerivativeWord, parabolicOrder, add_comm κ] using
      hLiftWord [some i] hi
  have hFinite (a : ℝ) : ENNReal.ofReal CL * ENNReal.ofReal a * X < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      (lt_top_iff_ne_top.mpr hX)
  have hGfinite := hGsup.trans_lt (hFinite _)
  have hDGfinite := hDGsup.trans_lt (hFinite _)
  have hAe (f : ℝ → Torus2 → Y) (c : ℝ≥0∞)
      (hf : (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖f t x‖ₑ) ≤ c) :
      ∀ᵐ z ∂schauderCylinder T, ‖Function.uncurry f z‖ₑ ≤ c := by
    have ht : ∀ᵐ z ∂schauderCylinder T, z.1 ∈ Ioc (0 : ℝ) T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    refine ht.mono fun z hz => ?_
    change ‖f z.1 z.2‖ₑ ≤ c
    exact (le_iSup_of_le z.1 (le_iSup_of_le hz
      (le_iSup (fun x : Torus2 => ‖f z.1 x‖ₑ) z.2))).trans hf
  have hMeas (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) :
      AEStronglyMeasurable (Function.uncurry (spaceTimeDerivativeWord (yAct S) B T G w))
        (schauderCylinder T) := by
    rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
    exact (hG w hw).1.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
  have hDuhamel (f : ℝ → Torus2 → Y) (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) :
      (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
          ‖spaceTimeDerivativeWord (yAct S) B T (dyadicDuhamel P χ K f) w t x‖ₑ) ≤
        ENNReal.ofReal (K ^ (-(2 : ℝ) + (parabolicOrder w : ℝ))) *
          nlBlockNorm (yAct S) B P χ T 0 0 K f := by
    simpa only [weightedWordSup, neg_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one,
      one_mul, zero_add] using
      weightedWordSup_dyadicDuhamel_le_scaled_nlBlockNorm S B P χ (T := T) (α := 0) (η := 0)
        hK f w hw
  have hΛ : Λ < ⊤ := hLoss.trans_lt ENNReal.ofReal_lt_top
  by_cases hNK : N ≤ K
  · -- Use the commutator and the order-zero bound on the differentiated input.
    have hpY := isCovHeatKernel_yKernel S (differentiable_slice_of_isYMFlowOn S hB.2.1) hp' hp
    have hcomm := hComm (j := j) i hEndpoint.1 (show 0 ≤ roughDataWeightOf ϰ by
      unfold roughDataWeightOf; positivity) (show roughDataWeightOf ϰ ≤ 1 by
      change 2 * κ ≤ 1; linarith) hT hT₀ hB.2.1 hpY hΛ hj hG hGfinite hDGfinite
    change (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
        ‖covD (yAct S) (B t) i (dyadicDuhamel P χ K G t) x - dyadicDuhamel P χ K DG t x‖ₑ) ≤
      ENNReal.ofReal Cc * Λ * ENNReal.ofReal (T ^ (-d / 2)) *
        ENNReal.ofReal (K ^ (-(2 - 2 * κ))) * (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x, ‖G t x‖ₑ) at hcomm
    have hJoint : schauderJointSup T DG ≤ ENNReal.ofReal CL * ENNReal.ofReal (N ^ (1 + κ)) * X := by
      have hmeasDG : AEStronglyMeasurable (Function.uncurry DG) (schauderCylinder T) :=
        hMeas [some i] hi
      rw [schauderJointSup, eLpNorm_exponent_top hmeasDG]
      exact eLpNormEssSup_le_of_ae_enorm_bound (hAe DG _ hDGsup)
    have hend := ((hEnd hT hT₀ hB hp hj).2 p' hp' DG).1
    simp only [schauderScaledBlockNorm, neg_zero, sub_zero, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul] at hend
    have hFloor := rpow_neg_le_of_isGreatest_lowScale_le hT (isGreatest_lowDyadicScale hT hT₀)
      hd.le hk
    have hTime : T ^ (-d / 2) ≤ F * N := by
      calc
        _ ≤ F * N ^ d := by
          change N ^ (-d) ≤ (128 * T) ^ (d / 2) at hFloor
          rw [Real.rpow_neg hN.le, Real.mul_rpow (by norm_num : 0 ≤ (128 : ℝ)) hT.le] at hFloor
          rw [neg_div, Real.rpow_neg hT.le, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hT _)]
          exact ((inv_le_iff_one_le_mul₀' (Real.rpow_pos_of_pos hN _)).1 hFloor).trans_eq (by
            dsimp only [F]; ac_rfl)
        _ ≤ F * N := by
          nth_rw 2 [← Real.rpow_one N]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ hd₁) hF.le
    have hUeq : U = K ^ (-(2 - 2 * κ)) * N ^ (1 + κ) := by
      have hmin : N / K ≤ K / N :=
        ((div_le_one hK).2 hNK).trans ((one_le_div hN).2 hNK)
      dsimp only [U]
      rw [min_eq_left hmin, Real.div_rpow hN.le hK.le, div_eq_mul_inv, ← Real.rpow_neg hK.le,
        ← Real.rpow_neg_one K]
      calc
        _ = (K ^ (-1 : ℝ) * K ^ (-d)) * (N ^ (3 * κ) * N ^ d) := by ac_rfl
        _ = _ := by rw [← Real.rpow_add hK, ← Real.rpow_add hN]; congr 2 <;> dsimp [d] <;> ring
    have hKpow : K ^ (-(2 : ℝ)) ≤ K ^ (-(2 - 2 * κ)) :=
      Real.rpow_le_rpow_of_exponent_le hK₁ (by linarith)
    have hCommBound := mul_le_mul' (mul_le_mul' (mul_le_mul'
      (mul_le_mul' (a := ENNReal.ofReal Cc) le_rfl hLoss) (ENNReal.ofReal_le_ofReal hTime))
      (le_rfl (a := ENNReal.ofReal (K ^ (-(2 - 2 * κ)))))) hGsup
    have hEndBound := mul_le_mul' (mul_le_mul' (a := ENNReal.ofReal Ce) le_rfl hLoss) hJoint
    have hCC : 0 ≤ Cc * F * CL := by positivity
    have hEC : 0 ≤ Ce * CL := by positivity
    have hDu := hDuhamel DG [] (by decide)
    simp only [spaceTimeDerivativeWord, show parabolicOrder [] = 0 from rfl,
      Nat.cast_zero, add_zero] at hDu
    have hSum : (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
        ‖covD (yAct S) (B t) i (dyadicDuhamel P χ K G t) x‖ₑ) ≤
        ENNReal.ofReal Cc * Λ * ENNReal.ofReal (T ^ (-d / 2)) *
          ENNReal.ofReal (K ^ (-(2 - 2 * κ))) *
          (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖G t x‖ₑ) +
        ENNReal.ofReal (K ^ (-(2 : ℝ))) * nlBlockNorm (yAct S) B P χ T 0 0 K DG := by
      refine iSup₂_le fun t ht => iSup_le fun x => ?_
      have htri := enorm_add_le
        (covD (yAct S) (B t) i (dyadicDuhamel P χ K G t) x - dyadicDuhamel P χ K DG t x)
        (dyadicDuhamel P χ K DG t x)
      rw [sub_add_cancel] at htri
      exact htri.trans (add_le_add
        ((le_iSup_of_le t (le_iSup_of_le ht (le_iSup (fun y : Torus2 =>
          ‖covD (yAct S) (B t) i (dyadicDuhamel P χ K G t) y -
            dyadicDuhamel P χ K DG t y‖ₑ) x))).trans hcomm)
        ((le_iSup_of_le t (le_iSup_of_le ht
          (le_iSup (fun y : Torus2 => ‖dyadicDuhamel P χ K DG t y‖ₑ) x))).trans hDu))
    have hCommScale :
        ENNReal.ofReal Cc * R * ENNReal.ofReal (F * N) *
            ENNReal.ofReal (K ^ (-(2 - 2 * κ))) *
            (ENNReal.ofReal CL * ENNReal.ofReal (N ^ κ) * X) =
          ENNReal.ofReal (Cc * F * CL) * (R * ENNReal.ofReal U) * X := by
      rw [hUeq, ENNReal.ofReal_mul hF.le, ENNReal.ofReal_mul (mul_nonneg hCc.le hF.le),
        ENNReal.ofReal_mul hCc.le, ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _),
        Real.rpow_add hN, Real.rpow_one, ENNReal.ofReal_mul hN.le]
      ac_rfl
    exact hSum.trans (by
      have hdu' := mul_le_mul' (ENNReal.ofReal_le_ofReal hKpow) (hend.trans hEndBound)
      have h := add_le_add hCommBound hdu'
      rw [hCommScale] at h
      have hEndScale : ENNReal.ofReal (K ^ (-(2 - 2 * κ))) *
            (ENNReal.ofReal Ce * R * (ENNReal.ofReal CL * ENNReal.ofReal (N ^ (1 + κ)) * X)) =
          ENNReal.ofReal (Ce * CL) * (R * ENNReal.ofReal U) * X := by
        rw [hUeq, ENNReal.ofReal_mul hCe.le, ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _)]
        ac_rfl
      rw [hEndScale, ← add_mul, ← add_mul, ← ENNReal.ofReal_add hCC hEC] at h
      dsimp only [C]
      rw [add_mul, add_mul]
      exact h.trans (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_right (show 0 ≤ Ct * CL by positivity))) le_rfl) le_rfl))
  · -- At the smaller output scale, use the negative temporal regularity of the input.
    have hKN : K ≤ N := le_of_not_ge hNK
    have hInt : Integrable (Function.uncurry G) (schauderCylinder T) := by
      apply (integrable_const (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖G t x‖ₑ).toReal).mono'
        (hMeas [] (by decide))
      exact (hAe G _ le_rfl).mono fun z hz => by
        rw [← ofReal_norm] at hz
        exact (ENNReal.ofReal_le_iff_le_toReal hGfinite.ne).1 hz
    have ha : -d ∈ Icc (-1 : ℝ) (-κ) := by
      refine ⟨by linarith, ?_⟩
      dsimp [d]
      linarith
    have hNil : ([] : List (Option (Fin 2))) ∈ spaceTimeWords (0 : Fin 11) :=
      (mem_spaceTimeWords_iff _ _).2 rfl
    have hgTime : timeRegLrENorm T (-d / 2) r g ≤ ENNReal.ofReal (N ^ (-d + κ)) * X := by
      simpa only [spaceTimeDerivativeWord, Fin.val_zero, Nat.cast_zero, add_zero, sub_neg_eq_add]
        using timeRegWord_le_modSolBlockNorm (yAct S) B (ϰ := ϰ) (T := T) hN ha g 0 [] hNil
    have hGTime := (hTimeLift (a := -d / 2) (by linarith [ha.1]) (by linarith) hr
      (hgTime.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hX)))).trans
        (mul_le_mul' le_rfl hgTime)
    have hTemporalBlock := hTemp (K := P) hT hT₀ hB hp hj (Or.inr ⟨p', hp', rfl⟩) none G
      (show (0 : ℝ) < 2 + -d by linarith) hInt trivial
    simp only [inputNormalization, schauderDifferentiatedInput, neg_zero,
      Real.rpow_zero, ENNReal.ofReal_one, one_mul, schauderTemporalScale, neg_neg]
      at hTemporalBlock
    have hDu := hDuhamel G [some i] hi
    simp only [spaceTimeDerivativeWord, show parabolicOrder [some i] = 1 from rfl, Nat.cast_one,
      show -(2 : ℝ) + 1 = -1 by norm_num] at hDu
    have hScale : K ^ (-1 : ℝ) * K ^ (d + 2 / r.toReal) * N ^ (-d + κ) ≤ U := by
      have hmin : K / N ≤ N / K :=
        ((div_le_one hN).2 hKN).trans ((one_le_div hK).2 hKN)
      have hGain : K ^ (2 / r.toReal) ≤ N ^ (2 * κ) :=
        (Real.rpow_le_rpow_of_exponent_le hK₁ hRecip).trans
          (Real.rpow_le_rpow hK.le hKN (by positivity))
      dsimp only [U]
      rw [min_eq_right hmin, Real.div_rpow hK.le hN.le, div_eq_mul_inv (K ^ d) (N ^ d),
        ← Real.rpow_neg hN.le, ← Real.rpow_neg_one K, Real.rpow_add hK]
      calc
        _ = K ^ (-1 : ℝ) * K ^ d * N ^ (-d + κ) * K ^ (2 / r.toReal) := by ac_rfl
        _ ≤ K ^ (-1 : ℝ) * K ^ d * N ^ (-d + κ) * N ^ (2 * κ) :=
          mul_le_mul_of_nonneg_left hGain (by positivity)
        _ = K ^ (-1 : ℝ) * K ^ d * (N ^ (3 * κ) * N ^ (-d)) := by
          rw [mul_assoc (K ^ (-1 : ℝ) * K ^ d), ← Real.rpow_add hN, ← Real.rpow_add hN]
          rw [show -d + κ + 2 * κ = 3 * κ + -d by ring]
        _ = _ := by ac_rfl
    calc
      _ ≤ ENNReal.ofReal (K ^ (-1 : ℝ)) *
          (ENNReal.ofReal Ct * R * ENNReal.ofReal (K ^ (d + 2 / r.toReal)) *
            (ENNReal.ofReal CL * (ENNReal.ofReal (N ^ (-d + κ)) * X))) :=
        hDu.trans (mul_le_mul' le_rfl (hTemporalBlock.trans (mul_le_mul'
          (mul_le_mul' (mul_le_mul' le_rfl hLoss) le_rfl) hGTime)))
      _ = ENNReal.ofReal (Ct * CL) *
          (R * ENNReal.ofReal (K ^ (-1 : ℝ) * K ^ (d + 2 / r.toReal) * N ^ (-d + κ))) * X := by
        rw [ENNReal.ofReal_mul (zero_le_one.trans hCt), ENNReal.ofReal_mul (by positivity :
          0 ≤ K ^ (-1 : ℝ) * K ^ (d + 2 / r.toReal)), ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _)]
        ac_rfl
      _ ≤ _ := by
        have hCtC : Ct * CL ≤ C := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (show 0 ≤ Cc * F + Ce by positivity)) hCL.le
        exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hCtC)
          (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hScale))) le_rfl

/-- TeX L10137–10140 and L10178–10200. Apply r1 and the separated-scale exponent closure. -/
theorem trichotomy_three (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass, ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ L : NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V,
        (∀ (γ : S.G) (u u' : NoiseSpace 𝔤 V), IsYRepRelated S γ u u' →
          IsYRepRelated S γ (L u) (L u')) →
        ∃ C : ℝ,
          ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
            {p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
            {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {j k : ℕ}
            {g : ℝ → Torus2 → NoiseSpace 𝔤 V},
            0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
            lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
            IsCovHeatKernel (oneFormAct S.bracket) T B p' →
            IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
            lowDyadicScale T ≤ (2 : ℝ) ^ j → lowDyadicScale T ≤ (2 : ℝ) ^ k →
            ((2 : ℝ) ^ j ≤ ((2 : ℝ) ^ k) ^ (1 - thetaPrimeOf ϰ) ∨
              (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ j) ^ (1 - thetaPrimeOf ϰ)) →
            ∀ i : Fin 2,
              (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
                  ‖covD (yAct S) (B t) i
                    (dyadicDuhamel (yKernel p' p) χ ((2 : ℝ) ^ j) (fun s y => L (g s y)) t) x‖ₑ) ≤
                ENNReal.ofReal C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-1 - 2 * thetaOf ϰ)) *
                  ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-kappaOf ϰ)) *
                  modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) ((2 : ℝ) ^ k) g :=
  by
    filter_upwards [eventually_trichotomy_three_r1 S] with C₀ hC₀
    filter_upwards [hC₀, eventually_trichotomy_q0_closure] with ϰ hϰ hclose
    intro χ hχ
    refine ⟨1 / 128, by norm_num, ?_⟩
    intro L hL
    obtain ⟨C, hC, h⟩ := hϰ χ hχ L hL
    obtain ⟨D, hDpos, hD⟩ := hclose
    refine ⟨C * D, ?_⟩
    intro T A₀ B p' p j k g hT hT₀ hB hLoss hp' hp hj hk hKN i
    have hb := h (g := g) hT hT₀ hB hLoss hp' hp hj hk i
    have hscale := hD T hT (lowDyadicScale T) (isGreatest_lowDyadicScale hT hT₀)
      ((2 : ℝ) ^ j) ((2 : ℝ) ^ k) hj hk hKN (1 - 2 * kappaOf ϰ) le_rfl
    let U : ℝ := ((2 : ℝ) ^ j) ^ (-1 - 2 * thetaOf ϰ)
    let V' : ℝ := ((2 : ℝ) ^ k) ^ (-kappaOf ϰ)
    have hU : 0 ≤ U := Real.rpow_nonneg (pow_nonneg (by norm_num) _) _
    have hCD : 0 ≤ C * D := mul_nonneg hC.le hDpos.le
    have hfactor := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hscale hC.le)
    change ENNReal.ofReal (_ * _) ≤ ENNReal.ofReal (C * (D * U * V')) at hfactor
    rw [ENNReal.ofReal_mul hC.le,
      show C * (D * U * V') = (C * D) * U * V' by ac_rfl,
      ENNReal.ofReal_mul (mul_nonneg hCD hU), ENNReal.ofReal_mul hCD] at hfactor
    exact hb.trans (mul_le_mul' hfactor le_rfl)

end YangMillsGlobal.Proofs.Section8

end
