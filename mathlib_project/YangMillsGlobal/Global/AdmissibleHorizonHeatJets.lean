/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Initial.CovHolderNormCurv
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNormCurv
public import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
public import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
public import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
import YangMillsGlobal.Frozen.Heat.IsPropagationFrom
import YangMillsGlobal.Global.Admissibility
import YangMillsGlobal.Heat.CurvatureMidpointRestart
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.FlatHeat.Strichartz
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.GlobalSmooth
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison
import YangMillsGlobal.YMFlow.RoughBackgroundLinearJetBounds
import YangMillsGlobal.YMFlow.RoughBackgroundRemainderRunningHessian

/-! # Curvature heat jet estimates for the admissible restart horizon -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The full-window curvature heat Hessian factor is controlled by the order-two
curvature Gronwall loss used in the admissible horizon proof (TeX L13404–13411). -/
theorem curvatureHeatHessianFactor_le_gronwallPertLoss_toReal
    (S : YMHSetting n 𝔤 V) {T C₀ : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hT : 0 < T) (hB : IsYMFlowOn S (Icc 0 T) B)
    (hC₀ : 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀) :
    curvatureHeatHessianFactor S S.bracket B 0 T ≤
      (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2 *
        (gronwallPertLoss S C₀ T B 2).toReal := by
  have hfin := gronwallPertLoss_ne_top_of_isYMFlowOn (C₀ := C₀) S hT hB
  have hpoly := ofReal_weightedCurvatureGradientHessian01L1_le_curvNorm S hT hB
  have hexp := ofReal_exp_curvature01ActionL1_le_gronwallFactor S hT hB hC₀
  unfold gronwallPertLoss at hfin ⊢
  unfold curvatureHeatHessianFactor curvatureHessianWindowControl
  set c := ‖S.bracket.toContinuousBilinearMap‖
  set M := max 1 (2 * c)
  set a := curvature01ActionL1 S S.bracket B 0 T
  set g := weightedCurvatureGradient01L1 S S.bracket B 0 T
  set h := weightedCurvatureHessian01L1 S S.bracket B 0 T
  set Cn := curvNorm S B (fun t => curvature S (B t)) 0 T 2
  set Gr := gronwallFactor C₀ (fun t => curvature S (B t)) 0 T
  have hc : 0 ≤ 2 * c := by positivity
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : 2 * c ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hg0 : 0 ≤ g :=
    intervalIntegral.integral_nonneg hT.le fun r _ => mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg hc (Real.iSup_nonneg fun _ => norm_nonneg _))
  have hh0 : 0 ≤ h :=
    intervalIntegral.integral_nonneg hT.le fun r hr => mul_nonneg (sub_nonneg.2 hr.1)
      (mul_nonneg hc (Real.iSup_nonneg fun _ => norm_nonneg _))
  have hbase : ENNReal.ofReal (1 + g + h) ≤ ENNReal.ofReal M * (1 + Cn) := by
    calc
      ENNReal.ofReal (1 + g + h) = ENNReal.ofReal (1 + (g + h)) := by rw [add_assoc]
      _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (g + h) := ENNReal.ofReal_add_le
      _ ≤ ENNReal.ofReal M * 1 + ENNReal.ofReal M * Cn := by
        refine add_le_add ?_ ?_
        · simpa using ENNReal.ofReal_le_ofReal hM1
        · exact hpoly.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hM2) _)
      _ = ENNReal.ofReal M * (1 + Cn) := (mul_add _ _ _).symm
  have hsq : ENNReal.ofReal ((1 + g + h) ^ 2) ≤ ENNReal.ofReal (M ^ 2) * (1 + Cn) ^ 2 := by
    rw [ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_pow hM0, ← mul_pow]
    gcongr
  have hwindow : 1 + (g ^ 2 + h) ≤ (1 + g + h) ^ 2 := by
    nlinarith only [hg0, hh0, mul_nonneg hg0 hh0, sq_nonneg h]
  have hmain : ENNReal.ofReal (Real.exp (54 * a) * (1 + (g ^ 2 + h))) ≤
      ENNReal.ofReal (M ^ 2) * (Gr * (1 + Cn) ^ 2) :=
    calc
      _ ≤ ENNReal.ofReal (Real.exp (54 * a) * (1 + g + h) ^ 2) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hwindow (Real.exp_nonneg _))
      _ = ENNReal.ofReal (Real.exp (54 * a)) * ENNReal.ofReal ((1 + g + h) ^ 2) :=
        ENNReal.ofReal_mul (Real.exp_nonneg _)
      _ ≤ Gr * (ENNReal.ofReal (M ^ 2) * (1 + Cn) ^ 2) := mul_le_mul' hexp hsq
      _ = _ := by ring
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hmain
  rw [ENNReal.toReal_ofReal', ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hM0 2)] at hreal
  exact (le_max_left _ _).trans hreal

/-- The same-horizon order-two heat jet norm is controlled by one order-two
Gronwall loss times the first-order covariant Hölder norm (TeX L13404–13411). -/
theorem exists_covariantHeatJetOrderTwoNormCurv_le_gronwallPertLoss_mul_covHolderNormCurv :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {u₀ : TestDual (OneFormVal 𝔤)} {C₀ : ℝ}, 0 < κ → κ < 1 / 2 → 0 < T → T ≤ 1 →
      IsYMFlowOn S (Icc 0 T) B → u₀ ∈ negHolderSpace (-κ) →
      108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
      covariantHeatJetOrderTwoNormCurv S κ (-κ) T B u₀ ≤
        ENNReal.ofReal (C * (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2 *
          (gronwallPertLoss S C₀ T B 2).toReal *
          (covHolderNormCurv S S.bracket κ (-κ) T B u₀).toReal) := by
  obtain ⟨CH, hCH, hHess⟩ :=
    exists_weighted_covariantHessian_le_fullSlab_of_isCovHeatPropagationCurv
      (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨1 + 8 * CH, by linarith, ?_⟩
  intro S κ T B u₀ C₀ hκ hκ' hT hT₁ hB hu₀ hC₀
  obtain ⟨⟨v, hv⟩, huniq⟩ :=
    existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc S hκ hκ' hT hT₁ hB hu₀
  set N := covHolderNormOf (fun s i => covDOneForm S.bracket (B s) i) (-κ) T v
  have hCurv : covHolderNormCurv S S.bracket κ (-κ) T B u₀ = N := by
    unfold covHolderNormCurv
    refine le_antisymm (iInf_le_of_le v (iInf_le_of_le hv le_rfl)) ?_
    exact le_iInf fun w => le_iInf fun hw =>
      (covHolderNormOf_congr_Ioc _ (-κ) T (huniq v w hv hw)).le
  have hNfin : N ≠ ⊤ :=
    covHolderNormOf_covDOneForm_ne_top_of_isCovHeatPropagationCurv S hT hT₁ hB hv
  set M := max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)
  set L := (gronwallPertLoss S C₀ T B 2).toReal
  have hC₀nn : 0 ≤ C₀ :=
    (show (0 : ℝ) ≤ 108 * ‖S.bracket.toContinuousBilinearMap‖ by positivity).trans hC₀
  have hL1 : 1 ≤ L := by
    have h := (one_le_gronwallFactor hC₀nn (fun s => curvature S (B s)) 0 T).trans
      (gronwallFactor_le_gronwallPertLoss S C₀ T B 2)
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono (gronwallPertLoss_ne_top_of_isYMFlowOn S (C₀ := C₀) hT hB) h
  have hF : curvatureHeatHessianFactor S S.bracket B 0 T ≤ M ^ 2 * L :=
    curvatureHeatHessianFactor_le_gronwallPertLoss_toReal S hT hB hC₀
  have hN0 : 0 ≤ N.toReal := ENNReal.toReal_nonneg
  have hM1 : 1 ≤ M := le_max_left _ _
  have hML : 1 ≤ M ^ 2 * L :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) hL1
  have hML0 : 0 ≤ M ^ 2 * L := zero_le_one.trans hML
  have h2 : (2 : ℝ) ^ (κ / 2) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one _
  let R := CH * 2 * (M ^ 2 * L) * N.toReal
  have hR0 : 0 ≤ R := mul_nonneg (mul_nonneg (by linarith) hML0) hN0
  have hJet : ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ (1 + κ / 2) * ‖covariantHessianOneForm S.bracket (B t) (v t) x‖ ≤ R := by
    intro t ht x
    have hk : 0 ≤ CH * (2 : ℝ) ^ (κ / 2) :=
      mul_nonneg hCH.le (Real.rpow_nonneg (by norm_num) _)
    exact (hHess S hκ.le hT hT₁ hB hv t ht x).trans
      (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hF hk).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCH.le) hML0)) hN0)
  have hFirst : N.toReal ≤ (1 + 8 * CH) * M ^ 2 * L * N.toReal := by
    have hProd : 1 ≤ (1 + 8 * CH) * (M ^ 2 * L) :=
      one_le_mul_of_one_le_of_one_le (by linarith) hML
    calc
      N.toReal = 1 * N.toReal := (one_mul _).symm
      _ ≤ (1 + 8 * CH) * (M ^ 2 * L) * N.toReal := mul_le_mul_of_nonneg_right hProd hN0
      _ = _ := by ring
  have hSecond : 4 * R ≤ (1 + 8 * CH) * M ^ 2 * L * N.toReal := by
    calc
      4 * R = 8 * CH * (M ^ 2 * L * N.toReal) := by dsimp only [R]; ring
      _ ≤ (1 + 8 * CH) * (M ^ 2 * L * N.toReal) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hML0 hN0)
      _ = _ := by ring
  rw [covariantHeatJetOrderTwoNormCurv_eq_of_isCovHeatPropagationCurv
    S hκ hκ' hT hT₁ hB hu₀ hv, hCurv]
  unfold covariantHeatJetOrderTwoNormOf
  refine max_le ((ENNReal.ofReal_toReal hNfin).ge.trans (ENNReal.ofReal_le_ofReal hFirst)) ?_
  refine iSup₂_le fun t ht => ?_
  rw [neg_neg, show (κ + 2) / 2 = 1 + κ / 2 by ring]
  simp only [Fin.sum_univ_two, mul_add]
  have hComponent (i j : Fin 2) : ENNReal.ofReal (min (t ^ (1 + κ / 2)) 1) *
      (⨆ x, ‖covDOneForm S.bracket (B t) i
        (covDOneForm S.bracket (B t) j (v t)) x‖ₑ) ≤ ENNReal.ofReal R :=
    weighted_enorm_iSup_le ht.1 fun x =>
      (mul_le_mul_of_nonneg_left
        (norm_covDOneForm_covDOneForm_le_norm_covariantHessianOneForm S (B t) (v t) x i j)
        (Real.rpow_nonneg ht.1.le _)).trans (hJet t ht x)
  have hFour : ENNReal.ofReal R + ENNReal.ofReal R + (ENNReal.ofReal R + ENNReal.ofReal R) =
      ENNReal.ofReal (4 * R) := by
    rw [← ENNReal.ofReal_add hR0 hR0,
      ← ENNReal.ofReal_add (add_nonneg hR0 hR0) (add_nonneg hR0 hR0)]
    congr 1
    ring
  exact (add_le_add (add_le_add (hComponent 0 0) (hComponent 0 1))
    (add_le_add (hComponent 1 0) (hComponent 1 1))).trans
      (hFour.le.trans (ENNReal.ofReal_le_ofReal hSecond))

/-- Restrict a propagation to a shorter positive-time horizon, retaining its
initial trace and the original generator. -/
theorem isPropagationFrom_of_horizon_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ → (Torus2 → E) → Torus2 → E} {κ T₁ T₂ : ℝ} {v₀ : TestDual E}
    {v : ℝ → Torus2 → E} (hT : T₁ ≤ T₂) (hv : IsPropagationFrom L κ T₂ v₀ v) :
    IsPropagationFrom L κ T₁ v₀ v := by
  have hIoc : Ioc (0 : ℝ) T₁ ⊆ Ioc 0 T₂ := Ioc_subset_Ioc_right hT
  have hIcc : Icc (0 : ℝ) T₁ ⊆ Icc 0 T₂ := Icc_subset_Icc_right hT
  obtain ⟨⟨hSmooth, hEq⟩, ⟨w, ⟨hSpace, hCont⟩, hw₀, hRep⟩, C, hBound⟩ := hv
  exact ⟨⟨hSmooth.mono (prod_mono hIoc Subset.rfl),
      fun r hr => hEq r (interior_mono hIoc hr)⟩,
    ⟨w, ⟨fun r hr => hSpace r (hIcc hr),
      fun r hr => (hCont r (hIcc hr)).mono_left (nhdsWithin_mono _ hIcc)⟩,
      hw₀, fun r hr => hRep r (hIoc hr)⟩,
    C, fun r hr => hBound r (hIoc hr)⟩

/-- The weighted covariant Hölder quantity decreases on a shorter horizon. -/
theorem covHolderNormOf_le_of_horizon_le {E : Type*} [NormedAddCommGroup E]
    (D : ℝ → Fin 2 → (Torus2 → E) → Torus2 → E) (α : ℝ) {T₁ T₂ : ℝ}
    (hT : T₁ ≤ T₂) (v : ℝ → Torus2 → E) :
    covHolderNormOf D α T₁ v ≤ covHolderNormOf D α T₂ v := by
  unfold covHolderNormOf
  refine max_le_max ?_ ?_ <;> refine iSup₂_le fun r hr => ?_
  all_goals exact le_iSup_of_le r (le_iSup_of_le (Ioc_subset_Ioc_right hT hr) le_rfl)

/-- The curvature covariant Hölder norm decreases on restriction to a shorter
time horizon, using the same background and initial distribution. -/
theorem covHolderNormCurv_le_of_horizon_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {κ α T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (u₀ : TestDual (OneFormVal E)) :
    covHolderNormCurv S act κ α T₁ B u₀ ≤ covHolderNormCurv S act κ α T₂ B u₀ := by
  unfold covHolderNormCurv
  refine le_iInf fun v => le_iInf fun hv => ?_
  have hv₁ : IsCovHeatPropagationCurv S act κ T₁ B u₀ v :=
    isPropagationFrom_of_horizon_le hT hv
  refine le_trans ?_ (covHolderNormOf_le_of_horizon_le
    (fun s i => covDOneForm act (B s) i) α hT v)
  exact iInf_le_of_le v (iInf_le_of_le hv₁ le_rfl)

/-- The shorter-horizon jet still has one Gronwall loss on the short horizon
when the datum is controlled in the covariant norm on the longer smooth horizon. -/
theorem exists_covariantHeatJetOrderTwoNormCurv_le_gronwallPertLoss_of_horizon_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T₁ T₂ : ℝ}
      {B : ℝ → Torus2 → OneFormVal 𝔤} {u₀ : TestDual (OneFormVal 𝔤)} {C₀ : ℝ},
      0 < κ → κ < 1 / 2 → 0 < T₁ → T₁ ≤ T₂ → T₂ ≤ 1 →
      IsYMFlowOn S (Icc 0 T₂) B → u₀ ∈ negHolderSpace (-κ) →
      108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
      covariantHeatJetOrderTwoNormCurv S κ (-κ) T₁ B u₀ ≤
        ENNReal.ofReal (C * (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2 *
          (gronwallPertLoss S C₀ T₁ B 2).toReal *
          (covHolderNormCurv S S.bracket κ (-κ) T₂ B u₀).toReal) := by
  obtain ⟨C, hC, hJet⟩ :=
    exists_covariantHeatJetOrderTwoNormCurv_le_gronwallPertLoss_mul_covHolderNormCurv
      (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S κ T₁ T₂ B u₀ C₀ hκ hκ' hT₁ hT hT₂ hB hu₀ hC₀
  have hSubset : Icc (0 : ℝ) T₁ ⊆ Icc 0 T₂ := Icc_subset_Icc_right hT
  have hShort : IsYMFlowOn S (Icc 0 T₁) B :=
    ⟨hB.1.mono (prod_mono hSubset Subset.rfl), fun r hr => hB.2 r (interior_mono hSubset hr)⟩
  have hT₂pos : 0 < T₂ := hT₁.trans_le hT
  obtain ⟨v, hv⟩ := (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc
    S hκ hκ' hT₂pos hT₂ hB hu₀).1
  have hBound : covHolderNormCurv S S.bracket κ (-κ) T₂ B u₀ ≤
      covHolderNormOf (fun s i => covDOneForm S.bracket (B s) i) (-κ) T₂ v := by
    unfold covHolderNormCurv
    exact iInf_le_of_le v (iInf_le_of_le hv le_rfl)
  have hFin : covHolderNormCurv S S.bracket κ (-κ) T₂ B u₀ ≠ ⊤ :=
    ne_top_of_le_ne_top (covHolderNormOf_covDOneForm_ne_top_of_isCovHeatPropagationCurv
      S hT₂pos hT₂ hB hv) hBound
  have hNorm := ENNReal.toReal_mono hFin (covHolderNormCurv_le_of_horizon_le
    S S.bracket (κ := κ) (α := -κ) hT B u₀)
  refine (hJet S hκ hκ' hT₁ (hT.trans hT₂) hShort hu₀ hC₀).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hNorm ?_))
  exact mul_nonneg (mul_nonneg hC.le (sq_nonneg _)) ENNReal.toReal_nonneg

private theorem isCovHeatPropagationCurv_of_eqOn_Ioc {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {κ T : ℝ}
    {B B' : ℝ → Torus2 → OneFormVal 𝔤} (hBB' : EqOn B B' (Ioc 0 T))
    {u₀ : TestDual (OneFormVal E)} {u : ℝ → Torus2 → OneFormVal E}
    (hu : IsCovHeatPropagationCurv S act κ T B u₀ u) :
    IsCovHeatPropagationCurv S act κ T B' u₀ u := by
  obtain ⟨⟨hSmooth, hEq⟩, hRest⟩ := hu
  refine ⟨⟨hSmooth, fun t ht x => ?_⟩, hRest⟩
  have h : HasDerivAt (fun r => u r x) (covLapCurv S act (B t) (u t) x) t := hEq t ht x
  rw [hBB' (interior_subset ht)] at h
  exact h

omit [FiniteDimensional ℝ 𝔤] in
private theorem covHolderNormOf_covDOneForm_of_eqOn_Ioc {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (α : ℝ) {T : ℝ}
    {B B' : ℝ → Torus2 → OneFormVal 𝔤} (hBB' : EqOn B B' (Ioc 0 T))
    (u : ℝ → Torus2 → OneFormVal E) :
    covHolderNormOf (fun s i => covDOneForm act (B s) i) α T u =
      covHolderNormOf (fun s i => covDOneForm act (B' s) i) α T u := by
  unfold covHolderNormOf
  congr 1
  refine iSup_congr fun s => iSup_congr fun hs => ?_
  simp only [hBB' hs]

/-- The curvature covariant Hölder norm depends only on the background on `(0, T]`. -/
theorem covHolderNormCurv_congr_of_eqOn_Ioc {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {κ α T : ℝ}
    {B B' : ℝ → Torus2 → OneFormVal 𝔤} (hBB' : EqOn B B' (Ioc 0 T))
    (u₀ : TestDual (OneFormVal E)) :
    covHolderNormCurv S act κ α T B u₀ = covHolderNormCurv S act κ α T B' u₀ := by
  have hmono (B₁ B₂ : ℝ → Torus2 → OneFormVal 𝔤) (h : EqOn B₁ B₂ (Ioc 0 T)) :
      covHolderNormCurv S act κ α T B₂ u₀ ≤ covHolderNormCurv S act κ α T B₁ u₀ := by
    unfold covHolderNormCurv
    refine le_iInf fun u => le_iInf fun hu => ?_
    rw [covHolderNormOf_covDOneForm_of_eqOn_Ioc act α h u]
    exact iInf_le_of_le u
      (iInf_le_of_le (isCovHeatPropagationCurv_of_eqOn_Ioc S act h hu) le_rfl)
  exact le_antisymm (hmono B' B hBB'.symm) (hmono B B' hBB')

/-- The global curvature covariant Hölder norm is its value at the unique smooth
Yang–Mills flow on the horizon `(T^{(1)} ∧ T^{(2)})(A, 0)`. -/
theorem globalCovHolderNormCurv_eq_covHolderNormCurv_of_isSmoothYMFlowFrom {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {κ α ε₀ δ r γ₀ : ℝ}
    {A : Torus2 → OneFormVal 𝔤} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsSmoothYMFlowFrom S A B) (u₀ : TestDual (OneFormVal E)) :
    globalCovHolderNormCurv S act κ α ε₀ δ r γ₀ A u₀ =
      covHolderNormCurv S act κ α
        (min (timeScale1 S ε₀ δ r γ₀ A 0) (timeScale2 S ε₀ A)).toReal B u₀ := by
  unfold globalCovHolderNormCurv
  refine le_antisymm (iInf_le_of_le B (iInf_le_of_le hB le_rfl)) ?_
  refine le_iInf fun B' => le_iInf fun hB' => ?_
  exact (covHolderNormCurv_congr_of_eqOn_Ioc S act
    (fun t ht => isSmoothYMFlowFrom_unique_on_Ici S B B' hB hB' t (mem_Ici.2 ht.1.le)) u₀).le

/-- The short-horizon heat jet bound in the global covariant norm uses a single
order-two Gronwall loss on the short horizon (TeX L13404–13411). -/
theorem exists_covariantHeatJetOrderTwoNormCurv_le_gronwallPertLoss_mul_globalCovHolderNormCurv :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ ε₀ δ r γ₀ T : ℝ}
      {A : Torus2 → OneFormVal 𝔤} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {u₀ : TestDual (OneFormVal 𝔤)} {C₀ : ℝ},
      0 < κ → κ < 1 / 2 → ε₀ ≤ 1 → 0 < T →
      T ≤ (min (timeScale1 S ε₀ δ r γ₀ A 0) (timeScale2 S ε₀ A)).toReal →
      IsSmoothYMFlowFrom S A B → u₀ ∈ negHolderSpace (-κ) →
      108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
      covariantHeatJetOrderTwoNormCurv S κ (-κ) T B u₀ ≤
        ENNReal.ofReal (C * (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2 *
          (gronwallPertLoss S C₀ T B 2).toReal *
          (globalCovHolderNormCurv S S.bracket κ (-κ) ε₀ δ r γ₀ A u₀).toReal) := by
  obtain ⟨C, hC, hJet⟩ :=
    exists_covariantHeatJetOrderTwoNormCurv_le_gronwallPertLoss_of_horizon_le
      (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S κ ε₀ δ r γ₀ T A B u₀ C₀ hκ hκ' hε₀ hT hTH hB hu₀ hC₀
  let H := (min (timeScale1 S ε₀ δ r γ₀ A 0) (timeScale2 S ε₀ A)).toReal
  have hH : H ≤ 1 := by
    have hUpper : H ≤ (ENNReal.ofReal ε₀).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((min_le_left _ _).trans (AdmissibleRestart.timeScale1_le_ofReal_eps S ε₀ δ r γ₀ A 0))
    rw [ENNReal.toReal_ofReal'] at hUpper
    exact hUpper.trans (max_le hε₀ zero_le_one)
  have hBH : IsYMFlowOn S (Icc 0 H) B :=
    ⟨hB.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun t ht => hB.1.2 t (interior_mono Icc_subset_Ici_self ht)⟩
  rw [globalCovHolderNormCurv_eq_covHolderNormCurv_of_isSmoothYMFlowFrom S S.bracket hB]
  exact hJet S hκ hκ' hT hTH hH hBH hu₀ hC₀

/-- Adding a Higgs field only lowers `T^{(1)}`: the Higgs entry of the minimum is `⊤` at
`Φ = 0`, and the other entries do not depend on `Φ` (TeX L13404–13411). -/
theorem timeScale1_le_timeScale1_zero (S : YMHSetting n 𝔤 V) (ε₀ δ r γ₀ : ℝ)
    (A : Torus2 → OneFormVal 𝔤) (Φ : Torus2 → V) :
    timeScale1 S ε₀ δ r γ₀ A Φ ≤ timeScale1 S ε₀ δ r γ₀ A 0 := by
  unfold timeScale1
  refine min_le_min le_rfl (min_le_min ?_ le_rfl)
  have h0 : eLpNorm (0 : Torus2 → V) (ENNReal.ofReal r) volume = 0 := eLpNorm_zero
  rw [ite_eq_left h0]
  exact le_top

/-- The real value of the restart horizon `T^{(L)}(A, Φ)` (TeX L13387) is at most
the real value of `(T^{(1)} ∧ T^{(2)})(A, 0)`. -/
theorem restartHorizon_toReal_le_timeScale_zero (S : YMHSetting n 𝔤 V)
    (ε₀ δ r γ₀ L : ℝ) (A : Torus2 → OneFormVal 𝔤) (Φ : Torus2 → V) :
    (min (min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A))
        (ENNReal.ofReal L⁻¹)).toReal ≤
      (min (timeScale1 S ε₀ δ r γ₀ A 0) (timeScale2 S ε₀ A)).toReal :=
  ENNReal.toReal_mono (AdmissibleRestart.min_timeScale_ne_top S ε₀ δ r γ₀ A 0)
    ((min_le_left _ _).trans
      (min_le_min (timeScale1_le_timeScale1_zero S ε₀ δ r γ₀ A Φ) le_rfl))

-- The existing public name itself is longer than 100 characters.
set_option linter.style.longLine.maxLineLength 115 in
/-- The order-two heat jet on the admissible restart horizon `T^{(L)}` is controlled by one
Gronwall loss on `[0, T]` times the global covariant Hölder norm of `(A, 0)`. -/
theorem exists_covariantHeatJetOrderTwoNormCurv_le_gronwallPertLoss_mul_globalCovHolderNormCurv_of_restartHorizon :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ ε₀ δ r γ₀ L T : ℝ}
      {A : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {u₀ : TestDual (OneFormVal 𝔤)} {C₀ : ℝ},
      0 < κ → κ < 1 / 2 → ε₀ ≤ 1 → 0 < T →
      T ≤ (min (min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A))
        (ENNReal.ofReal L⁻¹)).toReal →
      IsSmoothYMFlowFrom S A B → u₀ ∈ negHolderSpace (-κ) →
      108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
      covariantHeatJetOrderTwoNormCurv S κ (-κ) T B u₀ ≤
        ENNReal.ofReal (C * (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2 *
          (gronwallPertLoss S C₀ T B 2).toReal *
          (globalCovHolderNormCurv S S.bracket κ (-κ) ε₀ δ r γ₀ A u₀).toReal) := by
  obtain ⟨C, hC, hJet⟩ :=
    exists_covariantHeatJetOrderTwoNormCurv_le_gronwallPertLoss_mul_globalCovHolderNormCurv
      (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S κ ε₀ δ r γ₀ L T A Φ B u₀ C₀ hκ hκ' hε₀ hT hTL hB hu₀ hC₀
  exact hJet S hκ hκ' hε₀ hT
    (hTL.trans (restartHorizon_toReal_le_timeScale_zero S ε₀ δ r γ₀ L A Φ)) hB hu₀ hC₀

/-- For nonnegative `C₀`, the Gronwall loss increases with the time horizon. -/
theorem gronwallPertLoss_mono_horizon (S : YMHSetting n 𝔤 V) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (k : ℕ) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    gronwallPertLoss S C₀ T₁ B k ≤ gronwallPertLoss S C₀ T₂ B k := by
  let F (t : ℝ) := curvature S (B t)
  have hG : gronwallFactor C₀ F 0 T₁ ≤ gronwallFactor C₀ F 0 T₂ :=
    gronwallFactor_mono_interval hC₀ F le_rfl hT
  have hF : curvNorm S B F 0 T₁ 2 ≤ curvNorm S B F 0 T₂ 2 :=
    curvNorm_mono_interval S B F le_rfl hT 2
  exact mul_le_mul' hG (pow_le_pow_left' (add_le_add le_rfl hF) k)

/-- On a smooth closed slab the order-two Gronwall loss is finite, so the
comparison of two horizons also holds for its real values. -/
theorem gronwallPertLoss_toReal_mono_horizon (S : YMHSetting n 𝔤 V) {C₀ T₁ T₂ : ℝ}
    (hC₀ : 0 ≤ C₀) {B : ℝ → Torus2 → OneFormVal 𝔤} (hT₂ : 0 < T₂)
    (hB : IsYMFlowOn S (Icc 0 T₂) B) (hT : T₁ ≤ T₂) :
    (gronwallPertLoss S C₀ T₁ B 2).toReal ≤ (gronwallPertLoss S C₀ T₂ B 2).toReal :=
  ENNReal.toReal_mono (gronwallPertLoss_ne_top_of_isYMFlowOn (C₀ := C₀) S hT₂ hB)
    (gronwallPertLoss_mono_horizon S hC₀ B 2 hT)

/-- Small time-profile norms absorb the real Gronwall factor into the restart power. -/
theorem exists_gronwall_arithmetic_le_rpow_neg (C₀ C₁ C₂ α : ℝ)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂) (hα : 0 < α) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε H x y : ℝ, 0 ≤ ε → ε ≤ ε₁ → 0 < H → H ≤ 1 →
      0 ≤ x → 0 ≤ y →
      x ≤ C₁ * Real.sqrt ε * |Real.log H| →
      y ≤ C₂ * (x + x ^ 6) →
      Real.exp (C₀ * x) * (1 + y) ^ 2 ≤ H ^ (-α) := by
  let M := max 1 C₂
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMC : C₂ ≤ M := le_max_right _ _
  let K := C₀ + 12 * M
  have hK : 0 ≤ K := by dsimp only [K]; linarith
  have hKC : 0 ≤ K * C₁ := mul_nonneg hK hC₁
  have hD : 0 < 1 + K * C₁ := by linarith
  refine ⟨(α / (1 + K * C₁)) ^ 2, pow_pos (div_pos hα hD) 2, ?_⟩
  intro ε H x y hε hε1 hH hH1 hx hy hxb hyb
  -- sqrt ε ≤ α / (1 + K C₁)
  have hs : Real.sqrt ε ≤ α / (1 + K * C₁) := by
    calc Real.sqrt ε ≤ Real.sqrt ((α / (1 + K * C₁)) ^ 2) := Real.sqrt_le_sqrt hε1
      _ = α / (1 + K * C₁) := Real.sqrt_sq (div_pos hα hD).le
  -- 1 + y ≤ (1 + M x)^6
  have ht : 0 ≤ M * x := mul_nonneg (by linarith) hx
  have hy6 : 1 + y ≤ (1 + M * x) ^ 6 := by
    have h1 : y ≤ M * (x + x ^ 6) :=
      hyb.trans (mul_le_mul_of_nonneg_right hMC (by positivity))
    have hMM : M ≤ M ^ 6 := by
      calc M = M * 1 := by ring
        _ ≤ M * M ^ 5 := mul_le_mul_of_nonneg_left (one_le_pow₀ hM1) (by linarith)
        _ = M ^ 6 := by ring
    have h3 : M * x ^ 6 ≤ (M * x) ^ 6 := by
      calc M * x ^ 6 ≤ M ^ 6 * x ^ 6 :=
            mul_le_mul_of_nonneg_right hMM (by positivity)
        _ = (M * x) ^ 6 := by ring
    have h2 : M * (x + x ^ 6) = M * x + M * x ^ 6 := by ring
    have expand : (1 + M * x) ^ 6 = 1 + 6 * (M * x) + 15 * (M * x) ^ 2
        + 20 * (M * x) ^ 3 + 15 * (M * x) ^ 4 + 6 * (M * x) ^ 5 + (M * x) ^ 6 := by ring
    rw [expand]
    linarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5]
  -- (1+y)^2 ≤ exp (12 (M x))
  have h4 : 1 + M * x ≤ Real.exp (M * x) := by
    linarith [Real.add_one_le_exp (M * x)]
  have h5 : (1 + y) ^ 2 ≤ Real.exp (12 * (M * x)) := by
    calc (1 + y) ^ 2 ≤ ((1 + M * x) ^ 6) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hy6 2
      _ ≤ (Real.exp (M * x) ^ 6) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg (by linarith) 6)
            (pow_le_pow_left₀ (by linarith) h4 6) 2
      _ = Real.exp (12 * (M * x)) := by
          rw [← pow_mul, ← Real.exp_nat_mul]; norm_num
  have h6 : Real.exp (C₀ * x) * (1 + y) ^ 2 ≤ Real.exp (K * x) := by
    calc Real.exp (C₀ * x) * (1 + y) ^ 2
        ≤ Real.exp (C₀ * x) * Real.exp (12 * (M * x)) :=
          mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
      _ = Real.exp (K * x) := by
          rw [← Real.exp_add]
          dsimp only [K]
          congr 1
          ring
  -- K x ≤ α * (-log H)
  have hlog : Real.log H ≤ 0 := Real.log_nonpos hH.le hH1
  have habs : |Real.log H| = -Real.log H := abs_of_nonpos hlog
  have hL : 0 ≤ -Real.log H := by linarith
  have hq : K * C₁ * Real.sqrt ε ≤ α := by
    calc K * C₁ * Real.sqrt ε ≤ K * C₁ * (α / (1 + K * C₁)) :=
          mul_le_mul_of_nonneg_left hs hKC
      _ = (K * C₁ / (1 + K * C₁)) * α := by ring
      _ ≤ 1 * α :=
          mul_le_mul_of_nonneg_right ((div_le_one₀ hD).2 (by linarith)) hα.le
      _ = α := one_mul α
  have hKx : K * x ≤ α * (-Real.log H) := by
    rw [habs] at hxb
    calc K * x ≤ K * (C₁ * Real.sqrt ε * -Real.log H) :=
          mul_le_mul_of_nonneg_left hxb hK
      _ = (K * C₁ * Real.sqrt ε) * -Real.log H := by ring
      _ ≤ α * -Real.log H := mul_le_mul_of_nonneg_right hq hL
  have hrpow : H ^ (-α) = Real.exp (α * (-Real.log H)) := by
    rw [Real.rpow_def_of_pos hH]
    congr 1
    ring
  rw [hrpow]
  exact h6.trans (Real.exp_le_exp.2 hKx)

/-- Up to and including the crossing time `T^{(2)}(A)`, twice the accumulated dissipation of
the smooth Yang–Mills flow from `A` stays below the threshold of `main:eq-time-step-2`
(TeX L13324–13329, `e:T2_decrease_consequence`; factor two as in R-030). The endpoint
`t = T^{(2)}` follows by a left limit, using continuity of the energy. -/
theorem IsSmoothYMFlowFrom.two_mul_dissipation_le_of_le_timeScale2 (S : YMHSetting n 𝔤 V)
    {ε₀ : ℝ} {A : Torus2 → OneFormVal 𝔤} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsSmoothYMFlowFrom S A B) {t : ℝ} (ht0 : 0 < t)
    (ht : t ≤ (timeScale2 S ε₀ A).toReal) :
    2 * ∫⁻ s in Icc (0 : ℝ) t, ∫⁻ x, ‖covDivCurvature S (B s) x‖ₑ ^ 2 ≤
      ENNReal.ofReal (ε₀ * t⁻¹ * Real.log t⁻¹) := by
  let Q : ℝ → ℝ≥0∞ := fun s =>
    2 * ∫⁻ r in Icc (0 : ℝ) s, ∫⁻ x, ‖covDivCurvature S (B r) x‖ₑ ^ 2
  let f : ℝ → ℝ := fun s => ε₀ * s⁻¹ * Real.log s⁻¹
  let E : ℝ → ℝ := fun s => ∫ x, ‖curvature S (B s) x 0 1‖ ^ 2
  have hBt : IsYMFlowOn S (Icc 0 t) B :=
    ⟨hB.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun s hs => hB.1.2 s (interior_mono Icc_subset_Ici_self hs)⟩
  obtain ⟨hcf, _⟩ := IsYMFlowOn.continuous_energy_densities S ht0 hBt
  have hslice (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      Continuous (fun x => ‖curvature S (B s) x 0 1‖ ^ 2) :=
    hcf.comp ((continuous_const (y := (⟨s, hs⟩ : Icc (0 : ℝ) t))).prodMk continuous_id)
  have hid (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      ENNReal.ofReal (E s) + Q s = ENNReal.ofReal (E 0) := by
    have h := IsSmoothYMFlowFrom.energy_identity S hB hs.1
    rw [← hB.2, eLpNorm_twoFormNorm_curvature_sq S (hslice s hs),
      eLpNorm_twoFormNorm_curvature_sq S (hslice 0 ⟨le_rfl, ht0.le⟩)] at h
    exact h
  have hEc : ContinuousOn E (Icc (0 : ℝ) t) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun s : Icc (0 : ℝ) t => ∫ x, ‖curvature S (B s) x 0 1‖ ^ 2)
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (s := univ)
      (f := fun (s : Icc (0 : ℝ) t) x => ‖curvature S (B s) x 0 1‖ ^ 2) hcf isCompact_univ
  have hlt (s : ℝ) (hs : s ∈ Ioo 0 t) : Q s < ENNReal.ofReal (f s) := by
    refine not_le.mp fun hle => ?_
    have hT2 : timeScale2 S ε₀ A ≤ ENNReal.ofReal s := by
      unfold timeScale2
      exact iInf_le_of_le B (iInf_le_of_le hB (iInf₂_le s ⟨hs.1, hle⟩))
    have hts : ENNReal.ofReal t ≤ ENNReal.ofReal s :=
      ((ENNReal.ofReal_le_ofReal ht).trans ENNReal.ofReal_toReal_le).trans hT2
    exact lt_irrefl _ (((ENNReal.ofReal_lt_ofReal_iff ht0).2 hs.2).trans_le hts)
  have hreal (s : ℝ) (hs : s ∈ Ioo 0 t) : E 0 - E s ≤ f s := by
    have hQs := hlt s hs
    have hf0 : 0 < f s := ENNReal.ofReal_pos.1 (zero_le.trans_lt hQs)
    have hEs : 0 ≤ E s := integral_nonneg fun x => sq_nonneg _
    have h : ENNReal.ofReal (E 0) ≤ ENNReal.ofReal (E s + f s) := by
      rw [← hid s (Ioo_subset_Icc_self hs), ENNReal.ofReal_add hEs hf0.le]
      exact add_le_add le_rfl hQs.le
    have := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hEs hf0.le)).1 h
    linarith
  have hmem : Icc (0 : ℝ) t ∈ 𝓝[<] t :=
    mem_of_superset (Ioo_mem_nhdsLT ht0) Ioo_subset_Icc_self
  have hEt : Tendsto E (𝓝[<] t) (𝓝 (E t)) :=
    (hEc t ⟨ht0.le, le_rfl⟩).tendsto.mono_left (nhdsWithin_le_of_mem hmem)
  have hinv : ContinuousAt (fun s : ℝ => s⁻¹) t := continuousAt_id.inv₀ ht0.ne'
  have hfc : ContinuousAt f t :=
    (continuousAt_const.mul hinv).mul (hinv.log (inv_ne_zero ht0.ne'))
  have hev : ∀ᶠ s in 𝓝[<] t, E 0 - E s ≤ f s := by
    filter_upwards [Ioo_mem_nhdsLT ht0] with s hs
    exact hreal s hs
  have hlim : E 0 - E t ≤ f t :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hEt)
      (hfc.tendsto.mono_left nhdsWithin_le_nhds) hev
  have hne : ENNReal.ofReal (E t) ≠ ⊤ := ENNReal.ofReal_ne_top
  change Q t ≤ ENNReal.ofReal (f t)
  refine (ENNReal.add_le_add_iff_left hne).1 ?_
  calc ENNReal.ofReal (E t) + Q t = ENNReal.ofReal (E 0) := hid t ⟨ht0.le, le_rfl⟩
    _ ≤ ENNReal.ofReal (E t + f t) := ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ENNReal.ofReal (E t) + ENNReal.ofReal (f t) := ENNReal.ofReal_add_le

/-- The `|log t|` form used at TeX L13326–13328 (`e:T2_decrease_consequence`), for
`0 < t ≤ T^{(2)}(A)`. -/
theorem IsSmoothYMFlowFrom.two_mul_dissipation_le_abs_log_of_le_timeScale2
    (S : YMHSetting n 𝔤 V) {ε₀ : ℝ} {A : Torus2 → OneFormVal 𝔤}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsSmoothYMFlowFrom S A B) (hε₀ : 0 ≤ ε₀)
    {t : ℝ} (ht0 : 0 < t) (ht : t ≤ (timeScale2 S ε₀ A).toReal) :
    2 * ∫⁻ s in Icc (0 : ℝ) t, ∫⁻ x, ‖covDivCurvature S (B s) x‖ₑ ^ 2 ≤
      ENNReal.ofReal (ε₀ * t⁻¹ * |Real.log t|) := by
  refine (IsSmoothYMFlowFrom.two_mul_dissipation_le_of_le_timeScale2 S hB ht0 ht).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.log_inv]
  exact mul_le_mul_of_nonneg_left (neg_le_abs _) (mul_nonneg hε₀ (inv_nonneg.2 ht0.le))

/-- Energy-drop form of `e:T2_decrease_consequence`: ‖F_A‖² ≤ ‖F_{B(t)}‖² + ε₀ t⁻¹ |log t|. -/
theorem IsSmoothYMFlowFrom.energy_le_add_abs_log_of_le_timeScale2
    (S : YMHSetting n 𝔤 V) {ε₀ : ℝ} {A : Torus2 → OneFormVal 𝔤}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsSmoothYMFlowFrom S A B) (hε₀ : 0 ≤ ε₀)
    {t : ℝ} (ht0 : 0 < t) (ht : t ≤ (timeScale2 S ε₀ A).toReal) :
    eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume ^ 2 ≤
      eLpNorm (fun x => twoFormNorm (curvature S (B t) x)) 2 volume ^ 2 +
        ENNReal.ofReal (ε₀ * t⁻¹ * |Real.log t|) := by
  rw [← IsSmoothYMFlowFrom.energy_identity S hB ht0.le]
  exact add_le_add le_rfl
    (IsSmoothYMFlowFrom.two_mul_dissipation_le_abs_log_of_le_timeScale2 S hB hε₀ ht0 ht)

/-- The curvature contribution to `timeScale1` bounds the rescaled initial curvature
size on every smaller horizon. This is the initial-data term of the admissible restart
estimate (TeX L13304–13329). -/
theorem mul_curvatureL2_le_two_mul_abs_log_of_le_timeScale1
    (S : YMHSetting n 𝔤 V) {ε₀ : ℝ} (δ r γ₀ : ℝ)
    {A : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V} {H : ℝ}
    (hε₀ : 0 < ε₀) (hεhalf : ε₀ ≤ 1 / 2) (hH : 0 < H)
    (hHT : H ≤ (timeScale1 S ε₀ δ r γ₀ A Φ).toReal) :
    H * (eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume).toReal ≤
      2 * ε₀ * |Real.log H| := by
  let E := eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume
  let D := E.toReal
  change H * D ≤ 2 * ε₀ * |Real.log H|
  have hHε : H ≤ ε₀ := hHT.trans <| by
    simpa only [ENNReal.toReal_ofReal hε₀.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (AdmissibleRestart.timeScale1_le_ofReal_eps S ε₀ δ r γ₀ A Φ)
  have hHhalf : H ≤ 1 / 2 := hHε.trans hεhalf
  have hlogH : Real.log H ≤ 0 := Real.log_nonpos hH.le (by linarith)
  rw [abs_of_nonpos hlogH]
  rcases (show 0 ≤ D from ENNReal.toReal_nonneg).eq_or_lt with hzero | hD
  · rw [← hzero, mul_zero]
    exact mul_nonneg (by positivity) (neg_nonneg.mpr hlogH)
  have hE : E ≠ 0 := fun he => hD.ne' (by simp [D, he])
  have htime : timeScale1 S ε₀ δ r γ₀ A Φ ≤
      ENNReal.ofReal (ε₀ * D⁻¹ * Real.log (max D 2)) := by
    unfold timeScale1
    refine (min_le_left _ _).trans ?_
    change (if E = 0 then ⊤ else _) ≤ _
    rw [ite_eq_right hE]
  have hlogmax : 0 ≤ Real.log (max D 2) :=
    Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))
  have hHD : H * D ≤ ε₀ * Real.log (max D 2) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top htime
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) hlogmax)] at h
    calc
      H * D ≤ (ε₀ * D⁻¹ * Real.log (max D 2)) * D :=
        mul_le_mul_of_nonneg_right (hHT.trans h) hD.le
      _ = ε₀ * Real.log (max D 2) := by field_simp
  have hlog : Real.log (max D 2) ≤ 2 * -Real.log H := by
    rcases le_total D 2 with hsmall | hlarge
    · rw [max_eq_right hsmall]
      have h := Real.log_le_log hH hHhalf
      rw [one_div, Real.log_inv] at h
      linarith
    · rw [max_eq_left hlarge] at hHD ⊢
      have hs : 0 < Real.sqrt D := Real.sqrt_pos.2 hD
      have hsD : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD.le
      have hlogD : Real.log D ≤ 2 * Real.sqrt D := by
        calc
          Real.log D = 2 * Real.log (Real.sqrt D) := by
            conv_lhs => rw [← hsD, Real.log_pow]
            norm_num
          _ ≤ 2 * Real.sqrt D := by linarith [Real.log_le_sub_one_of_pos hs]
      have hmul : H * Real.sqrt D ≤ 2 * ε₀ := by
        apply le_of_mul_le_mul_right _ hs
        calc
          H * Real.sqrt D * Real.sqrt D = H * D := by rw [mul_assoc, ← pow_two, hsD]
          _ ≤ ε₀ * Real.log D := hHD
          _ ≤ 2 * ε₀ * Real.sqrt D := by
            nlinarith only [mul_le_mul_of_nonneg_left hlogD hε₀.le]
      have hsH : Real.sqrt D ≤ H⁻¹ := by
        rw [← one_div, le_div_iff₀ hH, mul_comm]
        exact hmul.trans (by linarith)
      have hDH : D ≤ (H⁻¹) ^ 2 := by
        rw [← hsD]
        exact pow_le_pow_left₀ hs.le hsH 2
      simpa only [Real.log_pow, Real.log_inv, Nat.cast_ofNat] using Real.log_le_log hD hDH
  exact hHD.trans (by nlinarith only [mul_le_mul_of_nonneg_left hlog hε₀.le])

/-- With a smooth-flow witness, time one is in the first-crossing set of `timeScale2`. -/
theorem timeScale2_le_one_of_isSmoothYMFlowFrom (S : YMHSetting n 𝔤 V) (ε₀ : ℝ)
    {A : Torus2 → OneFormVal 𝔤} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsSmoothYMFlowFrom S A B) : timeScale2 S ε₀ A ≤ 1 := by
  unfold timeScale2
  refine iInf_le_of_le B (iInf_le_of_le hB ?_)
  refine (iInf₂_le (1 : ℝ) ⟨one_pos, ?_⟩).trans_eq ENNReal.ofReal_one
  rw [inv_one, Real.log_one, mul_zero, ENNReal.ofReal_zero]
  exact zero_le

/-- The ordinary flat heat flow on the initial curvature norm dominates the smooth
Yang–Mills curvature. The continuous majorant formulation is convenient at time zero
(TeX L3163–3167 and L3485). -/
theorem IsSmoothYMFlowFrom.norm_curvature_le_flatHeatEvolution
    (S : YMHSetting n 𝔤 V) {A : Torus2 → OneFormVal 𝔤}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsSmoothYMFlowFrom S A B)
    {M : C(Torus2, ℝ)} (hM : ∀ y, ‖curvature S A y 0 1‖ ≤ M y)
    {t : ℝ} (ht : 0 ≤ t) (x : Torus2) :
    ‖curvature S (B t) x 0 1‖ ≤ flatHeatEvolution (Real.toNNReal t) M x := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa only [hB.2, Real.toNNReal_zero, flatHeatEvolution_zero, ContinuousLinearMap.id_apply]
      using hM x
  let F (r : ℝ) (y : Torus2) := curvature S (B r) y 0 1
  have hBt : IsYMFlowOn S (Icc 0 t) B :=
    ⟨hB.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun r hr => hB.1.2 r (interior_mono Icc_subset_Ici_self hr)⟩
  have hF : IsClassicalSolOn (fun r => covLap S.bracket (B r)) (Icc 0 t) F :=
    ⟨Proofs.contDiffOn_curvature_torusLift S ht (m := (⊤ : ℕ∞)) hBt.1 0 1,
      fun r hr y => hBt.hasDerivAt_curvature hr y⟩
  obtain ⟨U, _, hU, hClass⟩ := Proofs.kernel_bundle_classical ht.le hF
  have hBs (r : ℝ) (hr : r ∈ Ioo 0 t) : ContDiff ℝ 1 (B r ∘ torusProj) :=
    (contDiff_torusLift_slice hBt.1 (Ioo_subset_Icc_self hr)).of_le (by simp)
  have hc := Proofs.norm_le_flatHeatEvolution_of_isClassicalSolOn_covLap
    S.bracket S.inner_bracket_left ht.le hBs hClass x
  rw [congrFun (hU t ⟨ht.le, le_rfl⟩) x, sub_zero] at hc
  refine hc.trans (Proofs.pointwise_flatHeat_mono _ (fun y => ?_) x)
  change ‖U 0 y‖ ≤ M y
  rw [congrFun (hU 0 ⟨le_rfl, ht.le⟩) y]
  simpa only [F, hB.2] using hM y

/-- The energy drop of flat heat applied to the initial curvature magnitude is bounded
by the Yang–Mills dissipation threshold. The same continuous magnitude is used at time zero
and as input to the flat evolution (TeX L3485 and L13326–13329). -/
theorem IsSmoothYMFlowFrom.exists_flatHeat_curvature_magnitude_energy_le_add_abs_log
    (S : YMHSetting n 𝔤 V) {ε₀ : ℝ} {A : Torus2 → OneFormVal 𝔤}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsSmoothYMFlowFrom S A B) (hε₀ : 0 ≤ ε₀) :
    ∃ M : C(Torus2, ℝ), (∀ x, M x = twoFormNorm (curvature S A x)) ∧
      ∀ t : ℝ, 0 < t → t ≤ (timeScale2 S ε₀ A).toReal →
        eLpNorm M 2 volume ^ 2 ≤
          eLpNorm (flatHeatEvolution (Real.toNNReal t) M) 2 volume ^ 2 +
            ENNReal.ofReal (ε₀ * t⁻¹ * |Real.log t|) := by
  have hCont (t : ℝ) (ht : 0 ≤ t) : Continuous (fun x => ‖curvature S (B t) x 0 1‖) := by
    have hSlab : Icc 0 (t + 1) ⊆ Ici 0 := Icc_subset_Ici_self
    have hSmooth := hB.1.1.mono (prod_mono hSlab Subset.rfl)
    have hF := Proofs.contDiffOn_curvature_torusLift S (by linarith : 0 < t + 1)
      (m := (⊤ : ℕ∞)) hSmooth 0 1
    have hmem : t ∈ Icc (0 : ℝ) (t + 1) := ⟨ht, by linarith⟩
    exact (continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice (f := fun r x => curvature S (B r) x 0 1) hF hmem).continuous).norm
  let M : C(Torus2, ℝ) := ⟨fun x => ‖curvature S A x 0 1‖, by
    simpa only [hB.2] using hCont 0 le_rfl⟩
  have hM (x : Torus2) : M x = twoFormNorm (curvature S A x) :=
    (twoFormNorm_curvature_eq_norm S A x).symm
  refine ⟨M, hM, ?_⟩
  intro t ht htime
  have hinitial : (⇑M : Torus2 → ℝ) = fun x => twoFormNorm (curvature S A x) := funext hM
  have hnorm : eLpNorm (fun x => twoFormNorm (curvature S (B t) x)) 2 volume ≤
      eLpNorm (flatHeatEvolution (Real.toNNReal t) M) 2 volume := by
    simp_rw [twoFormNorm_curvature_eq_norm]
    refine eLpNorm_mono_real (hCont t ht.le).aestronglyMeasurable fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hB.norm_curvature_le_flatHeatEvolution S (fun _ => le_rfl) ht.le x
  rw [hinitial]
  exact (hB.energy_le_add_abs_log_of_le_timeScale2 S hε₀ ht htime).trans
    (add_le_add_left (pow_le_pow_left₀ zero_le hnorm 2) _)

/-- For continuous real data on the torus, the squared `L²` norm is the integral of the square. -/
private theorem eLpNorm_sq_eq_ofReal_integral_sq (f : C(Torus2, ℝ)) :
    eLpNorm f 2 volume ^ 2 = ENNReal.ofReal (∫ x, f x ^ 2) := by
  have hint : Integrable (fun x => f x ^ 2) volume :=
    (f.continuous.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure Torus2))
    (f := (f : Torus2 → ℝ)) (p := 2) two_ne_zero
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at hp
  rw [hp f.continuous.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  have hx : f x ^ 2 = ‖f x‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  rw [hx, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Real form: `(‖f‖_{L²}).toReal ^ 2 = ∫ f²` for continuous real data. -/
private theorem toReal_eLpNorm_two_sq_eq_integral_sq (f : C(Torus2, ℝ)) :
    (eLpNorm f 2 volume).toReal ^ 2 = ∫ x, f x ^ 2 := by
  rw [← ENNReal.toReal_pow, eLpNorm_sq_eq_ofReal_integral_sq,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

/-- On a smooth closed slab, `t ↦ sup_x |F_{B(t)}(x)|` is continuous. -/
theorem IsYMFlowOn.continuousOn_iSup_norm_curvature (S : YMHSetting n 𝔤 V) {H : ℝ}
    (hH : 0 < H) {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 H) B) :
    ContinuousOn (fun t => ⨆ x : Torus2, ‖curvature S (B t) x 0 1‖) (Icc 0 H) := by
  obtain ⟨hcf, _⟩ := IsYMFlowOn.continuous_energy_densities S hH hB
  have hG : Continuous (fun q : Icc (0 : ℝ) H × Torus2 => ‖curvature S (B q.1) q.2 0 1‖) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm] using
      Real.continuous_sqrt.comp hcf
  let G : C(Icc (0 : ℝ) H × Torus2, ℝ) := ⟨_, hG⟩
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun t : Icc (0 : ℝ) H => ⨆ x : Torus2, ‖curvature S (B t) x 0 1‖)
  refine G.curry.continuous.norm.congr fun t => ?_
  simp only [ContinuousMap.norm_eq_iSup_norm, ContinuousMap.curry_apply,
    ContinuousMap.coe_mk, G, norm_norm]

/-- The temporal `L²_t L^∞_x` integrand of the curvature is interval integrable on a smooth slab. -/
theorem IsYMFlowOn.intervalIntegrable_sq_iSup_norm_curvature (S : YMHSetting n 𝔤 V) {H : ℝ}
    (hH : 0 < H) {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 H) B) :
    IntervalIntegrable (fun t => (⨆ x : Torus2, ‖curvature S (B t) x 0 1‖) ^ 2) volume 0 H :=
  ((IsYMFlowOn.continuousOn_iSup_norm_curvature S hH hB).pow 2).intervalIntegrable_of_Icc hH.le

private theorem mul_le_of_flatHeat_energy_decrease {H ε₀ K L D E EH I J : ℝ}
    (hH : 0 < H) (hε₀ : 0 < ε₀) (hεhalf : ε₀ ≤ 1 / 2) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hD : 0 ≤ D) (hIJ : I ≤ J) (hJ : J ≤ K * (H * E + 104 * L * (E - EH)))
    (hE : E ≤ EH + ε₀ * H⁻¹ * L) (hED : E = D ^ 2) (hHD : H * D ≤ 2 * ε₀ * L) :
    H * I ≤ K * (106 * ε₀ * L ^ 2) := by
  have hdrop : H * (E - EH) ≤ ε₀ * L :=
    calc H * (E - EH) ≤ H * (ε₀ * H⁻¹ * L) := mul_le_mul_of_nonneg_left (by linarith) hH.le
      _ = ε₀ * L * (H * H⁻¹) := by ring
      _ = ε₀ * L := by rw [mul_inv_cancel₀ hH.ne', mul_one]
  have hinit : H * (H * E) ≤ 2 * ε₀ * L ^ 2 :=
    calc H * (H * E) = (H * D) ^ 2 := by rw [hED]; ring
      _ ≤ (2 * ε₀ * L) ^ 2 := pow_le_pow_left₀ (mul_nonneg hH.le hD) hHD 2
      _ = 2 * ε₀ * L ^ 2 * (2 * ε₀) := by ring
      _ ≤ 2 * ε₀ * L ^ 2 * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * ε₀ * L ^ 2 := mul_one _
  calc H * I ≤ H * J := mul_le_mul_of_nonneg_left hIJ hH.le
    _ ≤ H * (K * (H * E + 104 * L * (E - EH))) := mul_le_mul_of_nonneg_left hJ hH.le
    _ = K * (H * (H * E) + 104 * L * (H * (E - EH))) := by ring
    _ ≤ K * (2 * ε₀ * L ^ 2 + 104 * L * (ε₀ * L)) := by gcongr
    _ = K * (106 * ε₀ * L ^ 2) := by ring

/-- Squared curvature smallness on a positive horizon bounded by both restart time scales
(TeX lines 13304–13329, `e:tau_smallness`). -/
theorem IsSmoothYMFlowFrom.mul_integral_sq_iSup_norm_curvature_le_abs_log_sq
    (S : YMHSetting n 𝔤 V) {ε₀ : ℝ} (δ r γ₀ : ℝ)
    {A : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsSmoothYMFlowFrom S A B) (hε₀ : 0 < ε₀) (hεhalf : ε₀ ≤ 1 / 2) {H : ℝ} (hH : 0 < H)
    (hH₁ : H ≤ (timeScale1 S ε₀ δ r γ₀ A Φ).toReal) (hH₂ : H ≤ (timeScale2 S ε₀ A).toReal) :
    H * ∫ t in (0 : ℝ)..H, (⨆ x : Torus2, ‖curvature S (B t) x 0 1‖) ^ 2 ≤
      3 / (2 * Real.pi) ^ 2 * (106 * ε₀ * |Real.log H| ^ 2) := by
  have hHε : H ≤ ε₀ := hH₁.trans <| by
    simpa only [ENNReal.toReal_ofReal hε₀.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (AdmissibleRestart.timeScale1_le_ofReal_eps S ε₀ δ r γ₀ A Φ)
  have hBH : IsYMFlowOn S (Icc 0 H) B :=
    ⟨hB.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun s hs => hB.1.2 s (interior_mono Icc_subset_Ici_self hs)⟩
  obtain ⟨M, hM, hdrop⟩ :=
    hB.exists_flatHeat_curvature_magnitude_energy_le_add_abs_log S hε₀.le
  have hMle (y : Torus2) : ‖curvature S A y 0 1‖ ≤ M y := by
    rw [hM y, twoFormNorm_curvature_eq_norm]
  have hpt : ∀ t ∈ Icc (0 : ℝ) H, (⨆ x : Torus2, ‖curvature S (B t) x 0 1‖) ^ 2 ≤
      ‖flatHeatEvolution (Real.toNNReal t) M‖ ^ 2 := fun t ht =>
    pow_le_pow_left₀ (Real.iSup_nonneg fun _ => norm_nonneg _) (ciSup_le fun x =>
      (hB.norm_curvature_le_flatHeatEvolution S hMle ht.1 x).trans ((Real.le_norm_self _).trans
        ((flatHeatEvolution (Real.toNNReal t) M).norm_coe_le_norm x))) 2
  have hIJ : (∫ t in (0 : ℝ)..H, (⨆ x : Torus2, ‖curvature S (B t) x 0 1‖) ^ 2) ≤
      ∫ t in (0 : ℝ)..H, ‖flatHeatEvolution (Real.toNNReal t) M‖ ^ 2 :=
    intervalIntegral.integral_mono_on hH.le
      (IsYMFlowOn.intervalIntegrable_sq_iSup_norm_curvature S hH hBH)
      ((((continuous_flatHeatEvolution M).comp
        continuous_real_toNNReal).norm.pow 2).intervalIntegrable
        0 H) hpt
  have hE : (∫ x, M x ^ 2) ≤
      (∫ x, flatHeatEvolution (Real.toNNReal H) M x ^ 2) + ε₀ * H⁻¹ * |Real.log H| := by
    have h := hdrop H hH hH₂
    rw [eLpNorm_sq_eq_ofReal_integral_sq, eLpNorm_sq_eq_ofReal_integral_sq,
      ← ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _) (by positivity)] at h
    exact (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity))).1 h
  have hED : (∫ x, M x ^ 2) =
      (eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume).toReal ^ 2 := by
    rw [← toReal_eLpNorm_two_sq_eq_integral_sq M,
      show (⇑M : Torus2 → ℝ) = fun x => twoFormNorm (curvature S A x) from funext hM]
  exact mul_le_of_flatHeat_energy_decrease hH hε₀ hεhalf (by positivity) (abs_nonneg _)
    ENNReal.toReal_nonneg hIJ
    (integral_sq_norm_flatHeatEvolution_le_of_energy_decrease M hH (hHε.trans hεhalf)) hE hED
    (mul_curvatureL2_le_two_mul_abs_log_of_le_timeScale1 S δ r γ₀ hε₀ hεhalf hH hH₁)

/-- Curvature smallness with the horizon bounded by the minimum of the two time scales. -/
theorem IsSmoothYMFlowFrom.mul_integral_sq_iSup_norm_curvature_le_of_le_min_timeScale
    (S : YMHSetting n 𝔤 V) {ε₀ : ℝ} (δ r γ₀ : ℝ)
    {A : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsSmoothYMFlowFrom S A B) (hε₀ : 0 < ε₀) (hεhalf : ε₀ ≤ 1 / 2) {H : ℝ} (hH : 0 < H)
    (hHT : H ≤ (min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A)).toReal) :
    H * ∫ t in (0 : ℝ)..H, (⨆ x : Torus2, ‖curvature S (B t) x 0 1‖) ^ 2 ≤
      3 / (2 * Real.pi) ^ 2 * (106 * ε₀ * |Real.log H| ^ 2) :=
  hB.mul_integral_sq_iSup_norm_curvature_le_abs_log_sq S δ r γ₀ hε₀ hεhalf hH
    (hHT.trans (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (AdmissibleRestart.timeScale1_le_ofReal_eps S ε₀ δ r γ₀ A Φ)) (min_le_left _ _)))
    (hHT.trans (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
      (timeScale2_le_one_of_isSmoothYMFlowFrom S ε₀ hB)) (min_le_right _ _)))

/-- Cauchy–Schwarz for two nonnegative continuous functions on the restart interval. -/
private theorem intervalIntegral_mul_le_sqrt_sq_restart {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hf₀ : ∀ r ∈ Icc 0 T, 0 ≤ f r) (hg₀ : ∀ r ∈ Icc 0 T, 0 ≤ g r) :
    (∫ r in 0..T, f r * g r) ≤
      Real.sqrt (∫ r in 0..T, f r ^ 2) * Real.sqrt (∫ r in 0..T, g r ^ 2) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  have haef : 0 ≤ᵐ[μ] f := ae_restrict_of_forall_mem measurableSet_Ioc fun r hr =>
    hf₀ r (Ioc_subset_Icc_self hr)
  have haeg : 0 ≤ᵐ[μ] g := ae_restrict_of_forall_mem measurableSet_Ioc fun r hr =>
    hg₀ r (Ioc_subset_Icc_self hr)
  have hMem (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 T)) : MemLp w 2 μ :=
    (memLp_two_iff_integrable_sq ((hw.mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc)).2 ((hw.pow 2).intervalIntegrable_of_Icc hT).1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two haef haeg
    (by simpa using hMem f hf) (by simpa using hMem g hg)
  simpa only [μ, intervalIntegral.integral_of_le hT, Real.sqrt_eq_rpow, Real.rpow_two] using h

/-- Internal bridge: on a smooth closed slab, the order-zero frozen curvature norm
`𝓕_{[0,H],0}(F_B)` is at most twice `(H ∫₀^H ‖F_B(t)‖²_{L^∞} dt)^{1/2}` (the first `≲` of
TeX L13329–13333: weight `t^{1/2} ≤ H^{1/2}` on the `L²` term, Hölder with `1` on the `L¹`
term). -/
theorem curvNorm_curvature_zero_le_two_mul_sqrt_mul_integral_sq_iSup_norm
    (S : YMHSetting n 𝔤 V) {H : ℝ} (hH : 0 < H) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 H) B) :
    curvNorm S B (fun t => curvature S (B t)) 0 H 0 ≤
      2 * ENNReal.ofReal (Real.sqrt (H * ∫ t in (0 : ℝ)..H,
        (⨆ x : Torus2, ‖curvature S (B t) x 0 1‖) ^ 2)) := by
  let M (t : ℝ) := ⨆ x : Torus2, ‖curvature S (B t) x 0 1‖
  let J := ∫ t in (0 : ℝ)..H, M t ^ 2
  have hMc : ContinuousOn M (Icc 0 H) := IsYMFlowOn.continuousOn_iSup_norm_curvature S hH hB
  have hM₀ (t : ℝ) : 0 ≤ M t := Real.iSup_nonneg fun _ => norm_nonneg _
  have hle : ∀ t ∈ Icc (0 : ℝ) H, ∀ x, ‖curvature S (B t) x 0 1‖ ≤ M t :=
    (curvatureJet_norm_le_iSup_of_isYMFlowOn S hH hB).1
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg hH.le fun t _ => sq_nonneg _
  have hsup (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
      (⨆ x : Torus2, ENNReal.ofReal (twoFormNorm
        (twoFormDerivativeWord S B (fun s => curvature S (B s)) [] t x))) ≤
        ENNReal.ofReal (M t) :=
    iSup_le fun x => by
      change ENNReal.ofReal (twoFormNorm (curvature S (B t) x)) ≤ _
      rw [twoFormNorm_curvature_eq_norm]
      exact ENNReal.ofReal_le_ofReal (hle t ht x)
  have hlint (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 H))
      (hf₀ : ∀ t ∈ Icc (0 : ℝ) H, 0 ≤ f t) :
      ∫⁻ t in Icc 0 H, ENNReal.ofReal (f t) =
        ENNReal.ofReal (∫ t in (0 : ℝ)..H, f t) := by
    rw [intervalIntegral.integral_of_le hH.le, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Icc
        (ae_restrict_of_forall_mem measurableSet_Icc hf₀)]
  have hP2 : ∀ t ∈ Icc (0 : ℝ) H,
      weightedTwoFormSup S B (fun s => curvature S (B s)) [] (1 / 2) 0 t ^ (2 : ℝ) ≤
        ENNReal.ofReal (H * M t ^ 2) := by
    intro t ht
    have h1 : weightedTwoFormSup S B (fun s => curvature S (B s)) [] (1 / 2) 0 t ≤
        ENNReal.ofReal (Real.sqrt H * M t) := by
      unfold weightedTwoFormSup
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg H), sub_zero, ← Real.sqrt_eq_rpow]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ht.2)) (hsup t ht)
    calc _ ≤ ENNReal.ofReal (Real.sqrt H * M t) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow h1 (by norm_num)
      _ = ENNReal.ofReal (H * M t ^ 2) := by
          rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg H) (hM₀ t)),
            mul_pow, Real.sq_sqrt hH.le]
  have hI2 : (∫⁻ t in Icc 0 H,
      weightedTwoFormSup S B (fun s => curvature S (B s)) [] (1 / 2) 0 t ^ (2 : ℝ)) ≤
        ENNReal.ofReal (H * J) :=
    calc _ ≤ ∫⁻ t in Icc 0 H, ENNReal.ofReal (H * M t ^ 2) :=
          setLIntegral_mono' measurableSet_Icc hP2
      _ = ENNReal.ofReal (∫ t in (0 : ℝ)..H, H * M t ^ 2) :=
          hlint (fun t => H * M t ^ 2) (continuousOn_const.mul (hMc.pow 2))
            fun t _ => mul_nonneg hH.le (sq_nonneg _)
      _ = ENNReal.ofReal (H * J) := by rw [intervalIntegral.integral_const_mul]
  have hP0 : ∀ t ∈ Icc (0 : ℝ) H,
      weightedTwoFormSup S B (fun s => curvature S (B s)) [] 0 0 t ≤ ENNReal.ofReal (M t) := by
    intro t ht
    unfold weightedTwoFormSup
    rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    exact hsup t ht
  have hI0 : (∫⁻ t in Icc 0 H, weightedTwoFormSup S B (fun s => curvature S (B s)) [] 0 0 t) ≤
      ENNReal.ofReal (∫ t in (0 : ℝ)..H, M t) :=
    (setLIntegral_mono' measurableSet_Icc hP0).trans_eq (hlint M hMc fun t _ => hM₀ t)
  have hCS : (∫ t in (0 : ℝ)..H, M t) ≤ Real.sqrt (H * J) := by
    have h := intervalIntegral_mul_le_sqrt_sq_restart hH.le hMc
      (g := fun _ => (1 : ℝ)) continuousOn_const (fun t _ => hM₀ t) (fun _ _ => zero_le_one)
    simp only [mul_one, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    rw [Real.sqrt_mul hH.le, mul_comm (Real.sqrt H)]
    exact h
  simp only [curvNorm, Finset.sum_range_one, covariantDerivativeWords,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_zero,
    zero_add, zero_div]
  calc _ ≤ ENNReal.ofReal (H * J) ^ (1 / 2 : ℝ) + ENNReal.ofReal (∫ t in (0 : ℝ)..H, M t) :=
        add_le_add (ENNReal.rpow_le_rpow hI2 (by norm_num)) hI0
    _ ≤ ENNReal.ofReal (Real.sqrt (H * J)) + ENNReal.ofReal (Real.sqrt (H * J)) := by
        refine add_le_add (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hCS)
        rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hH.le hJ) (by norm_num)]
    _ = _ := (two_mul _).symm

private theorem IsSmoothYMFlowFrom.sqrt_mul_integral_sq_iSup_norm_curvature_le_of_le_min_timeScale
    (S : YMHSetting n 𝔤 V) {ε₀ : ℝ} (δ r γ₀ : ℝ)
    {A : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsSmoothYMFlowFrom S A B) (hε₀ : 0 < ε₀) (hεhalf : ε₀ ≤ 1 / 2) {H : ℝ} (hH : 0 < H)
    (hHT : H ≤ (min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A)).toReal) :
    Real.sqrt (H * ∫ t in (0 : ℝ)..H, (⨆ x : Torus2, ‖curvature S (B t) x 0 1‖) ^ 2) ≤
      3 * Real.sqrt ε₀ * |Real.log H| := by
  have hsmall :=
    hB.mul_integral_sq_iSup_norm_curvature_le_of_le_min_timeScale S δ r γ₀ hε₀ hεhalf hH hHT
  have hπ : 3 / (2 * Real.pi) ^ 2 ≤ 1 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hSq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) Real.pi_gt_three.le 2
    nlinarith only [hSq]
  have hX : 0 ≤ ε₀ * |Real.log H| ^ 2 := mul_nonneg hε₀.le (sq_nonneg _)
  have hK : 3 / (2 * Real.pi) ^ 2 * (106 * ε₀ * |Real.log H| ^ 2) ≤
      (3 * Real.sqrt ε₀ * |Real.log H|) ^ 2 :=
    calc _ ≤ 1 / 12 * (106 * ε₀ * |Real.log H| ^ 2) :=
          mul_le_mul_of_nonneg_right hπ (by positivity)
      _ = 106 / 12 * (ε₀ * |Real.log H| ^ 2) := by ring
      _ ≤ 9 * (ε₀ * |Real.log H| ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) hX
      _ = (3 * Real.sqrt ε₀ * |Real.log H|) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hε₀.le]; ring
  exact (Real.sqrt_le_sqrt (hsmall.trans hK)).trans_eq
    (Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (abs_nonneg _)))

/-- Order-zero curvature smallness on a positive horizon bounded by both restart time scales:
`𝓕_{H,0}(F_B) ≤ 6 √ε₀ |log H|` (TeX L13329–13333, from `e:tau_smallness`). -/
theorem IsSmoothYMFlowFrom.curvNorm_curvature_zero_le_of_le_min_timeScale
    (S : YMHSetting n 𝔤 V) {ε₀ : ℝ} (δ r γ₀ : ℝ)
    {A : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsSmoothYMFlowFrom S A B) (hε₀ : 0 < ε₀) (hεhalf : ε₀ ≤ 1 / 2) {H : ℝ} (hH : 0 < H)
    (hHT : H ≤ (min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A)).toReal) :
    curvNorm S B (fun t => curvature S (B t)) 0 H 0 ≤
      ENNReal.ofReal (6 * Real.sqrt ε₀ * |Real.log H|) := by
  have hBH : IsYMFlowOn S (Icc 0 H) B :=
    ⟨hB.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun s hs => hB.1.2 s (interior_mono Icc_subset_Ici_self hs)⟩
  have hroot :=
    hB.sqrt_mul_integral_sq_iSup_norm_curvature_le_of_le_min_timeScale
      S δ r γ₀ hε₀ hεhalf hH hHT
  refine (curvNorm_curvature_zero_le_two_mul_sqrt_mul_integral_sq_iSup_norm S hH hBH).trans ?_
  rw [show (6 : ℝ) * Real.sqrt ε₀ * |Real.log H| = 2 * (3 * Real.sqrt ε₀ * |Real.log H|) by ring,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hroot) 2

/-- The same order-zero bound on any positive horizon below the admissible restart horizon
`T^{(L)}(A, Φ)` (TeX L13387). -/
theorem IsSmoothYMFlowFrom.curvNorm_curvature_zero_le_of_le_restartHorizon
    (S : YMHSetting n 𝔤 V) {ε₀ : ℝ} (δ r γ₀ L : ℝ)
    {A : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsSmoothYMFlowFrom S A B) (hε₀ : 0 < ε₀) (hεhalf : ε₀ ≤ 1 / 2) {H : ℝ} (hH : 0 < H)
    (hHL : H ≤ (min (min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A))
      (ENNReal.ofReal L⁻¹)).toReal) :
    curvNorm S B (fun t => curvature S (B t)) 0 H 0 ≤
      ENNReal.ofReal (6 * Real.sqrt ε₀ * |Real.log H|) :=
  hB.curvNorm_curvature_zero_le_of_le_min_timeScale S δ r γ₀ hε₀ hεhalf hH
    (hHL.trans (ENNReal.toReal_mono (AdmissibleRestart.min_timeScale_ne_top S ε₀ δ r γ₀ A Φ)
      (min_le_left _ _)))

/-- For the smooth flow, a sufficiently small restart parameter absorbs the
order-two curvature loss into the inverse horizon power (TeX L13329–13335 and L13400–13402). -/
theorem IsSmoothYMFlowFrom.exists_gronwallPertLoss_toReal_le_rpow_neg
    (S : YMHSetting n 𝔤 V) {C₀ α : ℝ} (hC₀ : 0 ≤ C₀) (hα : 0 < α) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ {ε₀ δ r γ₀ : ℝ}
      {A : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsSmoothYMFlowFrom S A B → 0 < ε₀ → ε₀ ≤ ε₁ → ε₀ ≤ 1 / 2 →
      ∀ {H : ℝ}, 0 < H →
        H ≤ (min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A)).toReal →
        (gronwallPertLoss S C₀ H B 2).toReal ≤ H ^ (-α) := by
  obtain ⟨C₂, hC₂, hHigher⟩ := exists_curvNorm_curvature_le_factorial S 2
  obtain ⟨ε₁, hε₁, hArithmetic⟩ := exists_gronwall_arithmetic_le_rpow_neg
    C₀ 6 C₂ α hC₀ (by norm_num) hC₂.le hα
  refine ⟨ε₁, hε₁, ?_⟩
  intro ε₀ δ r γ₀ A Φ B hB hε₀ hε hεhalf H hH hHT
  have hH₁ : H ≤ 1 := by
    have hScales : min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A) ≤ 1 :=
      (min_le_right _ _).trans (timeScale2_le_one_of_isSmoothYMFlowFrom S ε₀ hB)
    simpa only [ENNReal.toReal_one] using hHT.trans (ENNReal.toReal_mono ENNReal.one_ne_top hScales)
  have hWindow : IsYMFlowOn S (Icc 0 H) B :=
    ⟨hB.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun s hs => hB.1.2 s (interior_mono Icc_subset_Ici_self hs)⟩
  have hPositive : IsYMFlowOn S (Ioc 0 H) B :=
    ⟨hWindow.1.mono (prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun s hs => hWindow.2 s (interior_mono Ioc_subset_Icc_self hs)⟩
  let G := fun t => curvature S (B t)
  let X := curvNorm S B G 0 H 0
  let Y := curvNorm S B G 0 H 2
  let x := X.toReal
  let y := Y.toReal
  have hY : Y ≠ ⊤ := curvNorm_ne_top_of_isYMFlowOn S hH hWindow
  have hX : X ≠ ⊤ := ne_top_of_le_ne_top hY
    (curvNorm_mono_k S B G 0 H (by norm_num : (0 : ℕ) ≤ 2))
  have hx : x ≤ 6 * Real.sqrt ε₀ * |Real.log H| := by
    have h := hB.curvNorm_curvature_zero_le_of_le_min_timeScale S δ r γ₀ hε₀ hεhalf hH hHT
    have hn : 0 ≤ (6 : ℝ) * Real.sqrt ε₀ * |Real.log H| := by positivity
    simpa only [x, X, G, ENNReal.toReal_ofReal hn] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hy : y ≤ C₂ * (x + x ^ 6) := by
    have h := hHigher hH hH₁ hPositive
    change Y ≤ ENNReal.ofReal C₂ * (X + X ^ 6) at h
    have hPow : X ^ (6 : ℕ) ≠ ⊤ := ENNReal.pow_ne_top hX
    have hFin : ENNReal.ofReal C₂ * (X + X ^ 6) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hX, hPow⟩)
    simpa only [x, y, ENNReal.toReal_mul, ENNReal.toReal_add hX hPow,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hC₂.le] using ENNReal.toReal_mono hFin h
  have hL1 : twoFormL1LinfNorm G 0 H ≤ X := twoFormL1LinfNorm_le_curvNorm S B G 0 H 0
  have hGr : (gronwallFactor C₀ G 0 H).toReal ≤ Real.exp (C₀ * x) := by
    rw [toReal_gronwallFactor C₀ (ne_top_of_le_ne_top hX hL1)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hX hL1) hC₀)
  change (gronwallFactor C₀ G 0 H * (1 + Y) ^ 2).toReal ≤ _
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_add ENNReal.one_ne_top hY,
    ENNReal.toReal_one]
  exact (mul_le_mul_of_nonneg_right hGr (sq_nonneg (1 + y))).trans
    (hArithmetic ε₀ H x y hε₀.le hε hH hH₁ ENNReal.toReal_nonneg ENNReal.toReal_nonneg hx hy)

/-- The same smooth-flow Gronwall bound below the admissible restart horizon. -/
theorem IsSmoothYMFlowFrom.exists_gronwallPertLoss_toReal_le_rpow_neg_of_le_restartHorizon
    (S : YMHSetting n 𝔤 V) {C₀ α : ℝ} (hC₀ : 0 ≤ C₀) (hα : 0 < α) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ {ε₀ δ r γ₀ L : ℝ}
      {A : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsSmoothYMFlowFrom S A B → 0 < ε₀ → ε₀ ≤ ε₁ → ε₀ ≤ 1 / 2 →
      ∀ {H : ℝ}, 0 < H →
        H ≤ (min (min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A))
          (ENNReal.ofReal L⁻¹)).toReal →
        (gronwallPertLoss S C₀ H B 2).toReal ≤ H ^ (-α) := by
  obtain ⟨ε₁, hε₁, hLoss⟩ := IsSmoothYMFlowFrom.exists_gronwallPertLoss_toReal_le_rpow_neg S hC₀ hα
  refine ⟨ε₁, hε₁, ?_⟩
  intro ε₀ δ r γ₀ L A Φ B hB hε₀ hε hεhalf H hH hHL
  exact hLoss hB hε₀ hε hεhalf hH
    (hHL.trans (ENNReal.toReal_mono (AdmissibleRestart.min_timeScale_ne_top S ε₀ δ r γ₀ A Φ)
      (min_le_left _ _)))

-- This proof calls the long-named heat jet estimate above.
set_option linter.style.longLine.maxLineLength 109 in
/-- Choose a uniform coefficient for the rough-flow parameter `K = C * T ^ (-(2 * a))`.
The power bound is also used in the curvature-norm transfer (TeX L13400–13421). -/
theorem exists_restartHorizon_smallness_with_power_bound
    (S : YMHSetting n 𝔤 V) {κ a c₀ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (ha : 0 < a) (he : 0 < (1 - κ) / 2 - 3 * a) (hc₀ : 0 < c₀) :
    ∃ C ε₁ : ℝ, 1 ≤ C ∧ 0 < ε₁ ∧ ∀ {ε₀ δ r γ₀ L T : ℝ}
      {A : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {u₀ : TestDual (OneFormVal 𝔤)},
      IsSmoothYMFlowFrom S A B → u₀ ∈ negHolderSpace (-κ) →
      0 < ε₀ → ε₀ ≤ ε₁ → 1 ≤ L → 0 < T →
      T ≤ (min (min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A))
        (ENNReal.ofReal L⁻¹)).toReal →
      globalCovHolderNormCurv S S.bracket κ (-κ) ε₀ δ r γ₀ A u₀ ≤ ENNReal.ofReal (L ^ a) →
      let K := C * T ^ (-(2 * a))
      T ≤ 1 ∧ IsYMFlowOn S (Icc 0 T) B ∧
      1 ≤ K ∧ covariantHeatJetOrderTwoNormCurv S κ (-κ) T B u₀ ≤ ENNReal.ofReal K ∧
      (gronwallPertLoss S (108 * ‖S.bracket.toContinuousBilinearMap‖) T B 2).toReal *
        T ^ ((1 - κ) / 2) * K ≤ c₀ := by
  obtain ⟨Cj, hCj, hJet⟩ :=
    exists_covariantHeatJetOrderTwoNormCurv_le_gronwallPertLoss_mul_globalCovHolderNormCurv_of_restartHorizon
      (n := n) (𝔤 := 𝔤) (V := V)
  have hC₀ : 0 ≤ 108 * ‖S.bracket.toContinuousBilinearMap‖ := by positivity
  obtain ⟨ε₁, hε₁, hLoss⟩ :=
    IsSmoothYMFlowFrom.exists_gronwallPertLoss_toReal_le_rpow_neg_of_le_restartHorizon
      S hC₀ ha
  have hMb : 0 < max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖) :=
    zero_lt_one.trans_le (le_max_left _ _)
  let C' := Cj * (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2
  have hC'0 : 0 < C' := mul_pos hCj (pow_pos hMb 2)
  let C := max 1 C'
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC : 0 < C := zero_lt_one.trans_le hC1
  have hε₂ : 0 < (c₀ / C) ^ ((1 - κ) / 2 - 3 * a)⁻¹ :=
    Real.rpow_pos_of_pos (div_pos hc₀ hC) _
  refine ⟨C, min ε₁ (min (1 / 2) ((c₀ / C) ^ ((1 - κ) / 2 - 3 * a)⁻¹)),
    hC1, lt_min hε₁ (lt_min one_half_pos hε₂), ?_⟩
  intro ε₀ δ r γ₀ L T A Φ B u₀ hB hu₀ hε₀ hε hL hT hTH hAdm
  have hεG : ε₀ ≤ ε₁ := hε.trans (min_le_left _ _)
  have hεhalf : ε₀ ≤ 1 / 2 := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεc : ε₀ ≤ (c₀ / C) ^ ((1 - κ) / 2 - 3 * a)⁻¹ :=
    hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hTε : T ≤ ε₀ :=
    hTH.trans (AdmissibleRestart.restartHorizon_le_eps S δ r γ₀ L hε₀.le A Φ)
  have hT1 : T ≤ 1 := hTε.trans (hεhalf.trans (by norm_num))
  have hTL : T ≤ L⁻¹ :=
    hTH.trans (AdmissibleRestart.toReal_min_ofReal_inv_le_inv _ hL0.le)
  have hM := hLoss hB hε₀ hεG hεhalf hT hTH
  have hM0 : 0 ≤ (gronwallPertLoss S (108 * ‖S.bracket.toContinuousBilinearMap‖) T B 2).toReal :=
    ENNReal.toReal_nonneg
  have hWin : IsYMFlowOn S (Icc 0 T) B :=
    ⟨hB.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun s hs => hB.1.2 s (interior_mono Icc_subset_Ici_self hs)⟩
  have hρ := ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hL0.le _) hAdm
  have hJ := hJet S hκ hκ' (hεhalf.trans (by norm_num)) hT hTH hB hu₀ le_rfl
  have hReal := AdmissibleRestart.le_mul_rpow_neg_two_mul (T := T) (L := L) (α := a)
    hT hTL ha.le hC'0.le hM0 hM hρ le_rfl
  refine ⟨hT1, hWin,
    hC1.trans (le_mul_of_one_le_right hC.le
      (AdmissibleRestart.one_le_rpow_neg_two_mul hT hT1 ha.le)),
    hJ.trans (ENNReal.ofReal_le_ofReal (hReal.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hT.le _)))),
    AdmissibleRestart.mul_rpow_mul_le_of_le hT hC hc₀ he hM (hTε.trans hεc)⟩

/-- Choose the rough-flow parameter uniformly on the admissible horizon and discharge the
order-two jet bound and small product required by
`YMHSetting.exists_rough_yangMills_on_admissible_horizon` (TeX L13400–13411). -/
theorem exists_restartHorizon_smallness_of_admissible
    (S : YMHSetting n 𝔤 V) {κ a c₀ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (ha : 0 < a) (he : 0 < (1 - κ) / 2 - 3 * a) (hc₀ : 0 < c₀) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ {ε₀ δ r γ₀ L T : ℝ}
      {A : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {u₀ : TestDual (OneFormVal 𝔤)},
      IsSmoothYMFlowFrom S A B → u₀ ∈ negHolderSpace (-κ) →
      0 < ε₀ → ε₀ ≤ ε₁ → 1 ≤ L → 0 < T →
      T ≤ (min (min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A))
        (ENNReal.ofReal L⁻¹)).toReal →
      globalCovHolderNormCurv S S.bracket κ (-κ) ε₀ δ r γ₀ A u₀ ≤ ENNReal.ofReal (L ^ a) →
      T ≤ 1 ∧ IsYMFlowOn S (Icc 0 T) B ∧
      ∃ K : ℝ, 1 ≤ K ∧
        covariantHeatJetOrderTwoNormCurv S κ (-κ) T B u₀ ≤ ENNReal.ofReal K ∧
        (gronwallPertLoss S (108 * ‖S.bracket.toContinuousBilinearMap‖) T B 2).toReal *
          T ^ ((1 - κ) / 2) * K ≤ c₀ := by
  obtain ⟨C, ε₁, _hC, hε₁, hSmall⟩ :=
    exists_restartHorizon_smallness_with_power_bound S hκ hκ' ha he hc₀
  refine ⟨ε₁, hε₁, ?_⟩
  intro ε₀ δ r γ₀ L T A Φ B u₀ hB hu₀ hε₀ hε hL hT hTH hAdm
  obtain ⟨hT₁, hSlab, hK, hJet, hProd⟩ := hSmall hB hu₀ hε₀ hε hL hT hTH hAdm
  exact ⟨hT₁, hSlab, C * T ^ (-(2 * a)), hK, hJet, hProd⟩

/-- The smooth weighted curvature term in the restart loss, estimated separately
for use when transferring the bound to a rough flow (TeX L13335–13355). -/
theorem IsSmoothYMFlowFrom.exists_weightedCurvatureNorm_le_of_le_min_timeScale
    (S : YMHSetting n 𝔤 V) {w : ℝ} (hw : 0 < w) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε₀ δ r γ₀ : ℝ}
      {A : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsSmoothYMFlowFrom S A B → 0 < ε₀ → ε₀ ≤ 1 / 2 →
      ∀ {H : ℝ}, 0 < H →
        H ≤ (min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A)).toReal →
        let u := 6 * Real.sqrt ε₀ * |Real.log H|
        ENNReal.ofReal (H ^ ((1 - w) / 2)) *
          curvNorm S B
            (fun t x i j => (t ^ (-(1 - w) / 2)) • curvature S (B t) x i j) 0 H 1 ≤
          ENNReal.ofReal (C * (1 + u) * u) := by
  obtain ⟨C, hC, hWeighted⟩ := exists_rpow_mul_curvNorm_weighted_curvature_one_le S
  let C₂ := (1 + (Real.sqrt w)⁻¹) * C
  have hC₂ : 0 < C₂ := by dsimp only [C₂]; positivity
  refine ⟨C₂, hC₂, ?_⟩
  intro ε₀ δ r γ₀ A Φ B hB hε₀ hεhalf H hH hHT
  have hH₁ : H ≤ 1 := by
    have hScales : min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A) ≤ 1 :=
      (min_le_right _ _).trans (timeScale2_le_one_of_isSmoothYMFlowFrom S ε₀ hB)
    simpa only [ENNReal.toReal_one] using hHT.trans (ENNReal.toReal_mono ENNReal.one_ne_top hScales)
  have hWindow : IsYMFlowOn S (Icc 0 H) B :=
    ⟨hB.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun s hs => hB.1.2 s (interior_mono Icc_subset_Ici_self hs)⟩
  have hPositive : IsYMFlowOn S (Ioc 0 H) B :=
    ⟨hWindow.1.mono (prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun s hs => hWindow.2 s (interior_mono Ioc_subset_Icc_self hs)⟩
  let G := fun t => curvature S (B t)
  let X := curvNorm S B G 0 H 0
  let u := 6 * Real.sqrt ε₀ * |Real.log H|
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hx : X ≤ ENNReal.ofReal u :=
    hB.curvNorm_curvature_zero_le_of_le_min_timeScale S δ r γ₀ hε₀ hεhalf hH hHT
  let f (t : ℝ) := ⨆ x : Torus2, ‖G t x 0 1‖
  have hf (t : ℝ) : 0 ≤ f t := Real.iSup_nonneg fun _ => norm_nonneg _
  have hRoot : ENNReal.ofReal (Real.sqrt H) *
        (∫⁻ t in Ioc 0 H, ENNReal.ofReal (f t) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal u := by
    have hIntegrable : IntervalIntegrable (fun t => f t ^ 2) volume 0 H :=
      IsYMFlowOn.intervalIntegrable_sq_iSup_norm_curvature S hH hWindow
    have hConv := ofReal_sqrt_integral_eq_lintegral_rpow_half hIntegrable.1
      (ae_of_all _ fun t => sq_nonneg (f t))
    simp_rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (hf _)]
    rw [← hConv, ← intervalIntegral.integral_of_le hH.le,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg H), ← Real.sqrt_mul hH.le]
    apply ENNReal.ofReal_le_ofReal
    have h := hB.sqrt_mul_integral_sq_iSup_norm_curvature_le_of_le_min_timeScale
      S δ r γ₀ hε₀ hεhalf hH hHT
    exact h.trans (by
      dsimp only [u]
      gcongr
      norm_num)
  have hWt : ENNReal.ofReal (H ^ ((1 - w) / 2)) *
          curvNorm S B (fun t x i j => (t ^ (-(1 - w) / 2)) • G t x i j) 0 H 1 ≤
      ENNReal.ofReal (C₂ * (1 + u) * u) := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C₂ * (1 + u)), ENNReal.ofReal_mul hC₂.le,
      ENNReal.ofReal_add zero_le_one hu, ENNReal.ofReal_one]
    refine (hWeighted hw hH hH₁ hPositive).trans ?_
    change ENNReal.ofReal C₂ * (1 + X) * ENNReal.ofReal (Real.sqrt H) *
          (∫⁻ t in Ioc 0 H, ENNReal.ofReal (f t) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ _
    rw [mul_assoc (ENNReal.ofReal C₂ * (1 + X))]
    exact mul_le_mul' (mul_le_mul_right (add_le_add_right hx 1) _) hRoot
  exact hWt

/-- A fixed polynomial in the logarithmic curvature bound can be absorbed with the
Gronwall exponential into an arbitrarily small negative power of the horizon. -/
private theorem exists_weighted_loss_arithmetic_le_rpow_neg {C₀ C₁ C₂ α : ℝ} {m : ℕ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hα : 0 < α) (hm : 0 < m) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ {ε H : ℝ}, ε ≤ ε₁ → 0 < H → H ≤ 1 →
      let u := 6 * Real.sqrt ε * |Real.log H|
      Real.exp (C₀ * u) * (1 + C₁ * (u + u ^ m) + C₂ * (1 + u) * u) ^ (100 : ℕ) ≤ H ^ (-α) := by
  let M := max 1 (max C₁ C₂)
  have hM₁ : 1 ≤ M := le_max_left _ _
  have hM : 0 ≤ M := zero_le_one.trans hM₁
  have hCM₁ : C₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hCM₂ : C₂ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  let K := C₀ + (100 : ℝ) * (↑(m + 3) : ℝ) * M
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hD : 0 < 1 + 6 * K := by positivity
  refine ⟨(α / (1 + 6 * K)) ^ 2, pow_pos (div_pos hα hD) 2, ?_⟩
  intro ε H hε hH hH₁
  let u := 6 * Real.sqrt ε * |Real.log H|
  let a := M * u
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have ha : 0 ≤ a := mul_nonneg hM hu
  let y := C₁ * (u + u ^ m)
  let z := C₂ * (1 + u) * u
  have hy : 0 ≤ y := by dsimp only [y]; positivity
  have hz : 0 ≤ z := by dsimp only [z]; positivity
  have hMulPow (C : ℝ) (hC : C ≤ M) (k : ℕ) (hk : 0 < k) :
      C * u ^ k ≤ a ^ k := by
    have hMk : M ≤ M ^ k := by
      simpa only [pow_one] using pow_le_pow_right₀ hM₁ (show 1 ≤ k from hk)
    calc
      _ ≤ M ^ k * u ^ k := mul_le_mul_of_nonneg_right (hC.trans hMk) (pow_nonneg hu _)
      _ = _ := (mul_pow M u k).symm
  have hY : 1 + y ≤ (1 + a) * (1 + a) ^ m := by
    have hyu : y ≤ a + a ^ m := by
      dsimp only [y]
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hCM₁ hu) (hMulPow C₁ hCM₁ m hm)
    have hP : 1 + a ^ m ≤ (1 + a) ^ m := by
      simpa only [one_pow] using pow_add_pow_le (n := m) (zero_le_one : (0 : ℝ) ≤ 1) ha hm.ne'
    calc
      _ ≤ 1 + (a + a ^ m) := add_le_add_right hyu _
      _ ≤ (1 + a) * (1 + a ^ m) := by nlinarith only [mul_nonneg ha (pow_nonneg ha m)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)
  have hZ : 1 + z ≤ (1 + a) ^ 2 := by
    have hzu := mul_le_mul_of_nonneg_right hCM₂ hu
    have hz2 := hMulPow C₂ hCM₂ 2 (by norm_num)
    change C₂ * u ≤ a at hzu
    dsimp only [z]
    nlinarith only [hzu, hz2, ha]
  have hPolynomial : 1 + y + z ≤ (1 + a) ^ (m + 3) := by
    calc
      _ ≤ (1 + y) * (1 + z) := by nlinarith only [mul_nonneg hy hz]
      _ ≤ ((1 + a) * (1 + a) ^ m) * (1 + a) ^ 2 := by
        exact mul_le_mul hY hZ (by positivity) (by positivity)
      _ = _ := by rw [← pow_succ', ← pow_add]
  have hExponential : (1 + y + z) ^ (100 : ℕ) ≤
      Real.exp ((100 : ℝ) * (↑(m + 3) : ℝ) * a) := by
    have hBase : 1 + a ≤ Real.exp a := by simpa only [add_comm] using Real.add_one_le_exp a
    have hBase₀ : 0 ≤ 1 + a := add_nonneg zero_le_one ha
    calc
      _ ≤ ((1 + a) ^ (m + 3)) ^ (100 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hPolynomial _
      _ ≤ (Real.exp a ^ (m + 3)) ^ (100 : ℕ) :=
        pow_le_pow_left₀ (pow_nonneg hBase₀ _) (pow_le_pow_left₀ hBase₀ hBase _) _
      _ = Real.exp ((↑((m + 3) * 100 : ℕ) : ℝ) * a) := by
        rw [Real.exp_nat_mul a, pow_mul]
      _ = _ := by rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (↑(m + 3) : ℝ) 100]
  have hs : Real.sqrt ε ≤ α / (1 + 6 * K) :=
    (Real.sqrt_le_sqrt hε).trans_eq (Real.sqrt_sq (div_pos hα hD).le)
  have hsmall : 6 * K * Real.sqrt ε ≤ α := by
    calc
      _ ≤ (6 * K) * (α / (1 + 6 * K)) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (6 * K / (1 + 6 * K)) * α := by ring
      _ ≤ 1 * α := mul_le_mul_of_nonneg_right
        ((div_le_one₀ hD).2 (le_add_of_nonneg_left zero_le_one)) hα.le
      _ = _ := one_mul _
  have hlog : Real.log H ≤ 0 := Real.log_nonpos hH.le hH₁
  have hKlog : K * u ≤ (-α) * Real.log H := by
    dsimp only [u]
    rw [abs_of_nonpos hlog]
    calc
      _ = (6 * K * Real.sqrt ε) * (-Real.log H) := by ring
      _ ≤ α * (-Real.log H) := mul_le_mul_of_nonneg_right hsmall (neg_nonneg.mpr hlog)
      _ = _ := by ring
  change Real.exp (C₀ * u) * (1 + y + z) ^ (100 : ℕ) ≤ H ^ (-α)
  calc
    _ ≤ Real.exp (C₀ * u) * Real.exp ((100 : ℝ) * (↑(m + 3) : ℝ) * a) :=
      mul_le_mul_of_nonneg_left hExponential (Real.exp_pos _).le
    _ = Real.exp (K * u) := by rw [← Real.exp_add]; congr 1; dsimp only [a, K]; ring
    _ ≤ H ^ (-α) := by
      rw [Real.rpow_def_of_pos hH, mul_comm (Real.log H)]
      exact Real.exp_le_exp.mpr hKlog

/-- The logarithmic order-zero and weighted order-one curvature estimates imply
the prescribed inverse power of the horizon for the frozen loss factor. The
factorial bound only needs smoothness at positive times. -/
theorem exists_lossFactor_le_rpow_neg_of_curvature_bounds_internal
    (S : YMHSetting n 𝔤 V) {C₀ ϰ α C₂ : ℝ} (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂)
    (hα : 0 < α) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ {ε H : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      ε ≤ ε₁ → 0 < H → H ≤ 1 → IsYMFlowOn S (Ioc 0 H) B →
      let u := 6 * Real.sqrt ε * |Real.log H|
      let w := roughDataWeightOf ϰ
      curvNorm S B (fun t => curvature S (B t)) 0 H 0 ≤ ENNReal.ofReal u →
      ENNReal.ofReal (H ^ ((1 - w) / 2)) *
        curvNorm S B (fun t x i j => t ^ (-(1 - w) / 2) • curvature S (B t) x i j) 0 H 1 ≤
        ENNReal.ofReal (C₂ * (1 + u) * u) →
        lossFactor S C₀ ϰ H B ≤ ENNReal.ofReal (H ^ (-α)) := by
  obtain ⟨C₁, hC₁, hHigher⟩ := exists_curvNorm_curvature_le_factorial S 100
  let m := (100 + 1 : ℕ).factorial
  obtain ⟨ε₁, hε₁, hArithmetic⟩ := exists_weighted_loss_arithmetic_le_rpow_neg
    hC₀ hC₁.le hC₂ hα (Nat.factorial_pos (100 + 1))
  refine ⟨ε₁, hε₁, ?_⟩
  intro ε H B hε hH hH₁ hPositive u _w hx hWt
  let G := fun t => curvature S (B t)
  have hu : 0 ≤ u := by positivity
  have hAll : curvNorm S B G 0 H 100 ≤ ENNReal.ofReal (C₁ * (u + u ^ m)) := by
    rw [ENNReal.ofReal_mul hC₁.le, ENNReal.ofReal_add hu (pow_nonneg hu _), ENNReal.ofReal_pow hu]
    refine (hHigher hH hH₁ hPositive).trans ?_
    exact mul_le_mul_right (add_le_add hx (pow_le_pow_left' hx m)) _
  have hL1 : twoFormL1LinfNorm G 0 H ≤ ENNReal.ofReal u :=
    (twoFormL1LinfNorm_le_curvNorm S B G 0 H 0).trans hx
  have hGr : gronwallFactor C₀ G 0 H ≤ ENNReal.ofReal (Real.exp (C₀ * u)) := by
    rw [gronwallFactor, ennrealExpMul_of_ne_top C₀ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL1)]
    have hL1Real : (twoFormL1LinfNorm G 0 H).toReal ≤ u := by
      simpa only [ENNReal.toReal_ofReal hu] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hL1
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL1Real hC₀))
  have hPoly₁ : 0 ≤ C₁ * (u + u ^ m) := mul_nonneg hC₁.le (add_nonneg hu (pow_nonneg hu _))
  have hPoly₂ : 0 ≤ C₂ * (1 + u) * u := by positivity
  unfold lossFactor
  refine (mul_le_mul' hGr
    (pow_le_pow_left' (add_le_add (add_le_add_right hAll 1) hWt) 100)).trans ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hPoly₁,
    ← ENNReal.ofReal_add (add_nonneg zero_le_one hPoly₁) hPoly₂,
    ← ENNReal.ofReal_pow (add_nonneg (add_nonneg zero_le_one hPoly₁) hPoly₂),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (hArithmetic hε hH hH₁)

/-- The frozen loss factor for a smooth background is bounded by any prescribed inverse
horizon power after shrinking the restart parameter (TeX L13335–13358). -/
theorem IsSmoothYMFlowFrom.exists_lossFactor_le_rpow_neg
    (S : YMHSetting n 𝔤 V) {C₀ ϰ α : ℝ} (hC₀ : 0 ≤ C₀) (hϰ : 0 < ϰ) (hα : 0 < α) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ {ε₀ δ r γ₀ : ℝ}
      {A : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsSmoothYMFlowFrom S A B → 0 < ε₀ → ε₀ ≤ ε₁ → ε₀ ≤ 1 / 2 →
      ∀ {H : ℝ}, 0 < H →
        H ≤ (min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A)).toReal →
        lossFactor S C₀ ϰ H B ≤ ENNReal.ofReal (H ^ (-α)) := by
  let w := roughDataWeightOf ϰ
  have hw : 0 < w := by dsimp only [w, roughDataWeightOf, kappaOf]; positivity
  obtain ⟨C₂, hC₂, hWeighted⟩ :=
    IsSmoothYMFlowFrom.exists_weightedCurvatureNorm_le_of_le_min_timeScale S hw
  obtain ⟨ε₁, hε₁, hLoss⟩ := exists_lossFactor_le_rpow_neg_of_curvature_bounds_internal
    S (ϰ := ϰ) hC₀ hC₂.le hα
  refine ⟨ε₁, hε₁, ?_⟩
  intro ε₀ δ r γ₀ A Φ B hB hε₀ hε hεhalf H hH hHT
  have hScales : min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A) ≤ 1 :=
    (min_le_right _ _).trans (timeScale2_le_one_of_isSmoothYMFlowFrom S ε₀ hB)
  have hH₁ : H ≤ 1 := by
    simpa only [ENNReal.toReal_one] using hHT.trans (ENNReal.toReal_mono ENNReal.one_ne_top hScales)
  have hSubset : Ioc (0 : ℝ) H ⊆ Ici 0 := Ioc_subset_Icc_self.trans Icc_subset_Ici_self
  have hPositive : IsYMFlowOn S (Ioc 0 H) B :=
    ⟨hB.1.1.mono (prod_mono hSubset Subset.rfl),
      fun s hs => hB.1.2 s (interior_mono hSubset hs)⟩
  exact hLoss hε hH hH₁ hPositive
    (hB.curvNorm_curvature_zero_le_of_le_min_timeScale S δ r γ₀ hε₀ hεhalf hH hHT)
    (hWeighted hB hε₀ hεhalf hH hHT)

/-- The same weighted loss bound below the admissible restart horizon (TeX L13385–13387). -/
theorem IsSmoothYMFlowFrom.exists_lossFactor_le_rpow_neg_of_le_restartHorizon
    (S : YMHSetting n 𝔤 V) {C₀ ϰ α : ℝ} (hC₀ : 0 ≤ C₀) (hϰ : 0 < ϰ) (hα : 0 < α) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ {ε₀ δ r γ₀ L : ℝ}
      {A : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsSmoothYMFlowFrom S A B → 0 < ε₀ → ε₀ ≤ ε₁ → ε₀ ≤ 1 / 2 →
      ∀ {H : ℝ}, 0 < H →
        H ≤ (min (min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A))
          (ENNReal.ofReal L⁻¹)).toReal →
        lossFactor S C₀ ϰ H B ≤ ENNReal.ofReal (H ^ (-α)) := by
  obtain ⟨ε₁, hε₁, hLoss⟩ := IsSmoothYMFlowFrom.exists_lossFactor_le_rpow_neg S hC₀ hϰ hα
  refine ⟨ε₁, hε₁, ?_⟩
  intro ε₀ δ r γ₀ L A Φ B hB hε₀ hε hεhalf H hH hHL
  exact hLoss hB hε₀ hε hεhalf hH
    (hHL.trans (ENNReal.toReal_mono (AdmissibleRestart.min_timeScale_ne_top S ε₀ δ r γ₀ A Φ)
      (min_le_left _ _)))

end YangMillsGlobal

end
