/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.DeterministicSmallness
public import YangMillsGlobal.Frozen.Section5.IsDeterministicBackground
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit
public import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Deterministic.RestartJetComparison
import YangMillsGlobal.Deterministic.SystemNormTransfer
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvaturePotentialWordLeibniz
import YangMillsGlobal.Heat.CurvaturePropagationKernelPairing
import YangMillsGlobal.Heat.HigherCurvatureKernelComparison
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.Heat.RoughStartScalarRestart
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantSmoothing
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Inputs for the deterministic restart comparison

The order-two curved heat jet estimate with its Gaussian coefficient chosen before the
regularity exponent, the connection restart amplitude and cutoff, and the smallness
condition for deterministic system existence (TeX L7180–7228).
-/

public section

namespace YangMillsGlobal.Proofs

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem restart_propagation_enorm_le (S : YMHSetting n 𝔤 V)
    {κ T C₀ s : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    (hC₀ : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : OperatorKernel (OneFormVal 𝔤)} (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (f : C(Torus2, OneFormVal 𝔤)) {v : ℝ → Torus2 → OneFormVal 𝔤}
    (hv : IsCovHeatPropagationCurv S S.bracket κ T B (torusContinuousTestDual f) v)
    (hs : 0 < s) (hsT : s ≤ T) (x : Torus2) :
    ‖v s x‖ₑ ≤ ENNReal.ofReal ‖f‖ * gronwallFactor C₀ (fun r => curvature S (B r)) 0 s := by
  obtain ⟨K, _, hK⟩ := exists_tendsto_isCovHeatKernelCurv_sourceSlice S hB hq hs hsT x
  let D := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
    ∫ r in (0 : ℝ)..s, ⨆ y : Torus2, ‖curvature S (B r) y 0 1‖)
  have hD : 0 < D := Real.exp_pos _
  let p (y : Torus2) := torusHeatKernel s (x - y)
  have hp : Continuous p := (continuous_torusHeatKernel hs).comp
    (continuous_const.sub continuous_id)
  have hPoint (y : Torus2) : ‖K y (f y)‖ ≤ (‖f‖ * D) * p y := calc
    _ ≤ ‖K y‖ * ‖f y‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (D * p y) * ‖f‖ := mul_le_mul
      (norm_le_of_tendsto_isCovHeatKernelCurv_sourceSlice S hB hq hs hsT (hK y))
      (f.norm_coe_le_norm y) (norm_nonneg _) (mul_nonneg hD.le (torusHeatKernel_pos hs _).le)
    _ = _ := by ac_rfl
  have hNorm : ‖v s x‖ ≤ ‖f‖ * D := calc
    _ = ‖∫ y, K y (f y)‖ := congrArg norm
      (IsCovHeatPropagationCurv.apply_eq_integral_sourceSlice hB hq hκ hκ₂
        (isRepresentedBy_torusContinuousTestDual f) f.continuous hv hs hsT hK)
    _ ≤ ∫ y, (‖f‖ * D) * p y := norm_integral_le_of_norm_le
      ((hp.const_mul (‖f‖ * D)).integrable_of_hasCompactSupport (.of_compactSpace _))
      (ae_of_all _ hPoint)
    _ = _ := by
      dsimp only [p]
      have heven (y : Torus2) : torusHeatKernel s (x - y) = torusHeatKernel s (y - x) := by
        rw [← neg_sub y x, torusHeatKernel_neg hs]
      simp_rw [heven]
      rw [integral_const_mul, integral_sub_right_eq_self (μ := volume) (torusHeatKernel s) x,
        integral_torusHeatKernel hs, mul_one]
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal hNorm).trans ?_
  rw [ENNReal.ofReal_mul (norm_nonneg f)]
  exact mul_le_mul' le_rfl ((ofReal_exp_curvature01_le_gronwallFactor S B
    (by positivity) hs.le).trans (gronwallFactor_mono_const hC₀ _ _ _))

private theorem restart_covariantDerivativeWord_eq_integral (S : YMHSetting n 𝔤 V)
    {κ T s t : ℝ} {B v : ℝ → Torus2 → OneFormVal 𝔤} {u₀ : TestDual (OneFormVal 𝔤)}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hv : IsCovHeatPropagationCurv S S.bracket κ T B u₀ v)
    {q : OperatorKernel (OneFormVal 𝔤)} (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (w : List (Fin 2)) (x : Torus2) :
    covariantDerivativeWord (oneFormAct S.bracket) (B t) (v t) w x =
      ∫ y, covariantDerivativeKernelWord (oneFormAct S.bracket) (B t) (q s y t) w x (v s y) := by
  let act := oneFormAct S.bracket
  have hSlab : Icc s T ⊆ Ioc 0 T := fun _ hr => ⟨hs.trans_le hr.1, hr.2⟩
  have hv' : IsPropagationFrom (fun r => covLapCurv S S.bracket (B r)) κ T u₀ v := hv
  have hvSlab : IsClassicalSolOn (fun r => covLapCurv S S.bracket (B r)) (Icc s T) v :=
    ⟨hv'.1.1.mono (prod_mono_left hSlab), fun r hr => hv'.1.2 r (interior_mono hSlab hr)⟩
  have hRep : (fun z => ∫ y, q s y t z (v s y)) = v t :=
    funext (integral_covHeatKernelCurv_apply_classical_eq S S.bracket S.inner_bracket_left
      hq le_rfl hs hst ht (hB.1.mono (prod_mono_left hSlab)) hvSlab)
  have hA := contDiff_torusLift_slice (f := B) hB.1 ⟨hs.trans hst, ht⟩
  have hvs := contDiff_torusLift_slice (f := v) hv'.1.1 ⟨hs, hst.le.trans ht⟩
  have hqLift : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      q s (torusProj p.1) t (torusProj p.2)) :=
    hq.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
      (fun _ => ⟨hs, hst, ht⟩)
  have hF := hqLift.clm_apply (hvs.comp contDiff_fst)
  rw [← hRep, covariantDerivativeWord_integral_of_joint_contDiff act hA
    (F := fun y z => q s y t z (v s y)) hF w x]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  obtain ⟨ξ, rfl⟩ := torusProj_surjective y
  exact (covariantDerivativeKernelWord_apply_of_contDiff act hA
    (hqLift.comp (contDiff_const.prodMk contDiff_id)) w x (v s (torusProj ξ))).symm

private theorem restart_mixedKernelRow_terminal
    (act : 𝔤 →ₗ[ℝ] OneFormVal 𝔤 →ₗ[ℝ] OneFormVal 𝔤)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (q : OperatorKernel (OneFormVal 𝔤))
    (T s t : ℝ) (y : Torus2) (w : List (Fin 2)) (x : Torus2) :
    mixedKernelRow act B q T (w.map some) [] 0 s y t x =
      covariantDerivativeKernelWord act (B t) (q s y t) w x := by
  change spaceTimeDerivativeWord (kernelTerminalAction act) B T (q s y) (w.map some) t x = _
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simp only [List.map_cons, spaceTimeDerivativeWord, covariantDerivativeKernelWord]
    rw [funext ih]
    rfl

private theorem restart_weighted_gaussian_mass_le {c κ t : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (ht : 0 < t) (ht₁ : t ≤ 1) {j : ℕ} (hj : j ≤ 2) (x : Torus2) :
    ENNReal.ofReal (t ^ ((κ + (j : ℝ)) / 2)) *
      (∫⁻ y : Torus2, ENNReal.ofReal ((t / 2) ^ (-((j : ℝ) + 2) / 2) *
        Real.exp (-(c * dist x y ^ 2 / (t / 2))))) ≤
      ENNReal.ofReal (2 * (32 * Real.pi / (16 * c))) := by
  let d := t / 2
  let η (y : Torus2) := Real.exp (-(c * dist x y ^ 2 / d))
  have hd : 0 < d := half_pos ht
  have hη : Continuous η := Real.continuous_exp.comp
    (((continuous_const.dist continuous_id).pow 2).const_mul c |>.div_const d |>.neg)
  have hMass : (∫⁻ y, ENNReal.ofReal (η y)) ≤
      ENNReal.ofReal (32 * Real.pi * (d / (16 * c))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hη.integrable_of_hasCompactSupport (.of_compactSpace _))
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    have hEq (y : Torus2) : η y = Real.exp (-dist x y ^ 2 / (16 * (d / (16 * c)))) := by
      dsimp only [η]
      congr 1
      field_simp
    simpa only [hEq] using integral_exp_neg_dist_sq_le (div_pos hd (by positivity : 0 < 16 * c)) x
  let e := (j : ℝ) / 2
  let Q := 32 * Real.pi / (16 * c)
  have hTime : t ^ ((κ + (j : ℝ)) / 2) * (d ^ (-((j : ℝ) + 2) / 2) *
      (32 * Real.pi * (d / (16 * c)))) ≤ 2 * Q := calc
    _ = (2 : ℝ) ^ e * t ^ (κ / 2) * Q := by
      have hSplit : t ^ e = (2 : ℝ) ^ e * d ^ e := by
        rw [← Real.mul_rpow (by norm_num) hd.le, show 2 * d = t by dsimp only [d]; ring]
      rw [show (κ + (j : ℝ)) / 2 = κ / 2 + e by dsimp only [e]; ring,
        Real.rpow_add ht, hSplit, show -((j : ℝ) + 2) / 2 = -(e + 1) by dsimp only [e]; ring]
      calc
        _ = (2 : ℝ) ^ e * t ^ (κ / 2) * Q * (d ^ e * d ^ (-(e + 1)) * d) := by
          dsimp only [Q]
          ring
        _ = _ := by
          rw [← Real.rpow_add hd, show e + -(e + 1) = -1 by ring, Real.rpow_neg_one,
            inv_mul_cancel₀ hd.ne', mul_one]
    _ ≤ (2 * 1) * Q := by
      have he : e ≤ 1 := by
        dsimp only [e]
        exact (div_le_one (by norm_num)).2 (by exact_mod_cast hj)
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) zero_le_two)
        (by dsimp only [Q]; positivity)
      · simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he
      · exact Real.rpow_le_one ht.le ht₁ (by positivity)
    _ = _ := by rw [mul_one]
  change ENNReal.ofReal (t ^ ((κ + (j : ℝ)) / 2)) *
      (∫⁻ y, ENNReal.ofReal (d ^ (-((j : ℝ) + 2) / 2) * η y)) ≤ ENNReal.ofReal (2 * Q)
  simp only [ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]
  rw [lintegral_const_mul'' _ (hη.measurable.ennreal_ofReal.aemeasurable)]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hMass)).trans ?_
  simpa only [ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _),
    ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)] using ENNReal.ofReal_le_ofReal hTime

private theorem restart_covD_oneForm_eq
    (act : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤) {A u : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) (i : Fin 2) :
    covD (oneFormAct act) A i u = covDOneForm act A i u := by
  funext x
  exact PiLp.ext fun l => covariantDerivativeWord_oneFormAct_apply act hA hu [i] x l

/-- Internal, TeX L7210–7216. Fix the Gaussian coefficient before choosing the
regularity exponent for the order-two restart estimate. -/
theorem eventually_covariantHeatJetOrderTwoNormCurv_le_uniform_in_kappa
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ κ : ℝ, 0 < κ → κ < 1 / 2 →
      ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ}, 0 < T → T ≤ 1 →
        ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
        ∀ f : C(Torus2, OneFormVal 𝔤),
          covariantHeatJetOrderTwoNormCurv S κ (-κ) T B (torusContinuousTestDual f) ≤
            ENNReal.ofReal (K * ‖f‖) * gronwallPertLoss S C₀ T B 2 := by
  filter_upwards [exists_isCovHeatKernelCurv_terminalWord_gaussian S,
    eventually_ge_atTop (2 * ‖S.bracket.toContinuousBilinearMap‖)] with C₀ hGaussian hC₀
  intro κ hκ hκ'
  obtain ⟨hC₀n, c, hc, hGaussian⟩ := hGaussian
  choose C hC hRow using hGaussian
  let D := ∑ j ∈ Finset.range 3, C j
  have hCD {j : ℕ} (hj : j ≤ 2) : C j ≤ D :=
    Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_range.mpr (by omega))
  have hD := (hC 0).trans_le (hCD (by omega : 0 ≤ 2))
  let Q := 2 * (32 * Real.pi / (16 * c))
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  refine ⟨4 * (D * Q), by positivity, ?_⟩
  intro T hT hT₁ B hB f
  have hBpos : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (prod_mono_left Ioc_subset_Icc_self),
      fun t ht => hB.2 t (interior_mono Ioc_subset_Icc_self ht)⟩
  obtain ⟨q, hq⟩ := (existsUnique_isCovHeatKernelCurv_of_liftedEvolution S hT hBpos).1
  obtain ⟨v, hv⟩ := (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc S hκ hκ' hT hT₁ hB
    (torusContinuousTestDual_mem_negHolderSpace (neg_neg_of_pos hκ) f)).1
  let F (r : ℝ) := curvature S (B r)
  let L := gronwallPertLoss S C₀ T B 2
  let R := ENNReal.ofReal (D * Q * ‖f‖) * L
  -- Use the flat-kernel mass before the midpoint and the differentiated Gaussian after it.
  have hWord (t : ℝ) (ht : t ∈ Ioc 0 T) (w : List (Fin 2)) (hw : w.length ≤ 2)
      (x : Torus2) :
      ENNReal.ofReal (t ^ ((κ + (w.length : ℝ)) / 2)) *
        ‖covariantDerivativeWord (oneFormAct S.bracket) (B t) (v t) w x‖ₑ ≤ R := by
    let j := w.length
    let s := t / 2
    have hs : 0 < s := half_pos ht.1
    have hst : s < t := half_lt_self ht.1
    have hsT := hst.le.trans ht.2
    have hd : t - s = s := by dsimp only [s]; ring
    have hLag : t - s ≤ 1 := by linarith [ht.2.trans hT₁]
    let P := (1 + curvNorm S B F 0 T j) ^ j
    let M := ENNReal.ofReal (C j) * gronwallFactor C₀ F s t * P *
      (ENNReal.ofReal ‖f‖ * gronwallFactor C₀ F 0 s)
    let g (y : Torus2) := s ^ (-((j : ℝ) + 2) / 2) * Real.exp (-(c * dist x y ^ 2 / s))
    let W := ENNReal.ofReal (t ^ ((κ + (j : ℝ)) / 2))
    let k (y : Torus2) := covariantDerivativeKernelWord (oneFormAct S.bracket) (B t) (q s y t) w x
    have hg : Continuous g := (Real.continuous_exp.comp
      (((continuous_const.dist continuous_id).pow 2).const_mul c |>.div_const s |>.neg)).const_mul _
    have hMaj (y : Torus2) : ‖k y (v s y)‖ₑ ≤ M * ENNReal.ofReal (g y) := by
      have h := hRow j hBpos hq hs hst ht.2 hLag w rfl y x
      rw [restart_mixedKernelRow_terminal] at h
      simp only [mixedLagGaussianBound, max_eq_left (Nat.zero_le j), Nat.add_zero, Nat.cast_zero,
        neg_zero, zero_div, Real.rpow_zero, one_mul, hd] at h
      have hOp : ‖k y (v s y)‖ₑ ≤ ‖k y‖ₑ * ‖v s y‖ₑ := by
        simpa only [← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg (k y))] using
          ENNReal.ofReal_le_ofReal ((k y).le_opNorm (v s y))
      refine (hOp.trans (mul_le_mul' h
        (restart_propagation_enorm_le S hκ (by linarith) hC₀ hB hq f hv hs hsT y))).trans_eq ?_
      change (ENNReal.ofReal (C j) * gronwallFactor C₀ F s t * P * ENNReal.ofReal (g y)) *
        (ENNReal.ofReal ‖f‖ * gronwallFactor C₀ F 0 s) = M * ENNReal.ofReal (g y)
      dsimp only [M]
      ac_rfl
    have hP : P ≤ (1 + curvNorm S B F 0 T 2) ^ 2 :=
      (pow_le_pow_left' (add_le_add_right (curvNorm_mono_k S B F 0 T hw) 1) j).trans
        (pow_le_pow_right₀ le_self_add hw)
    rw [restart_covariantDerivativeWord_eq_integral S hBpos hv hq hs hst ht.2 w x]
    change W * ‖∫ y, k y (v s y)‖ₑ ≤ R
    calc
      _ ≤ W * ∫⁻ y, M * ENNReal.ofReal (g y) :=
        mul_le_mul' le_rfl ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono hMaj))
      _ = M * (W * ∫⁻ y, ENNReal.ofReal (g y)) := by
        rw [lintegral_const_mul'' _ (hg.measurable.ennreal_ofReal.aemeasurable), mul_left_comm]
      _ ≤ M * ENNReal.ofReal Q := mul_le_mul' le_rfl
        (restart_weighted_gaussian_mass_le hc hκ ht.1 (ht.2.trans hT₁) hw x)
      -- Combine the adjacent intervals before extending to the full horizon.
      _ = (ENNReal.ofReal (C j) * ENNReal.ofReal Q * ENNReal.ofReal ‖f‖) *
          (gronwallFactor C₀ F 0 t * P) := by
        rw [← gronwallFactor_mul_split C₀ F hs.le hst.le]
        dsimp only [M]
        ac_rfl
      _ ≤ R := by
        dsimp only [R, L, gronwallPertLoss]
        rw [ENNReal.ofReal_mul (mul_nonneg hD.le hQ.le), ENNReal.ofReal_mul hD.le]
        exact mul_le_mul' (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (hCD hw)) le_rfl)
          le_rfl) (mul_le_mul' (gronwallFactor_mono_interval hC₀n F le_rfl ht.2) hP)
  have hSup (t : ℝ) (ht : t ∈ Ioc 0 T) (w : List (Fin 2)) (hw : w.length ≤ 2) :
      ENNReal.ofReal (min (t ^ ((κ + (w.length : ℝ)) / 2)) 1) *
        (⨆ x, ‖covariantDerivativeWord (oneFormAct S.bracket) (B t) (v t) w x‖ₑ) ≤ R := by
    rw [ENNReal.mul_iSup]
    exact iSup_le fun x =>
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_left _ _)) le_rfl).trans (hWord t ht w hw x)
  have hSingle (t : ℝ) (ht : t ∈ Ioc 0 T) (i : Fin 2) :
      covariantDerivativeWord (oneFormAct S.bracket) (B t) (v t) [i] =
        covDOneForm S.bracket (B t) i (v t) :=
    restart_covD_oneForm_eq S.bracket (contDiff_torusLift_slice (f := B) hBpos.1 ht)
      (contDiff_torusLift_slice (f := v) hv.1.1 ht) i
  have hDouble (t : ℝ) (ht : t ∈ Ioc 0 T) (i j : Fin 2) :
      covariantDerivativeWord (oneFormAct S.bracket) (B t) (v t) [i, j] =
        covDOneForm S.bracket (B t) i (covDOneForm S.bracket (B t) j (v t)) := by
    have hA := contDiff_torusLift_slice (f := B) hBpos.1 ht
    have hu := contDiff_torusLift_slice (f := v) hv.1.1 ht
    have hDu := contDiff_covD_comp_torusProj (oneFormAct S.bracket) hA
      (m := (⊤ : ℕ∞)) (by simpa using hu) j
    change covD (oneFormAct S.bracket) (B t) i (covD (oneFormAct S.bracket) (B t) j (v t)) = _
    exact (restart_covD_oneForm_eq S.bracket hA hDu i).trans
      (congrArg (covDOneForm S.bracket (B t) i) (hSingle t ht j))
  have hBudget : R + R + (R + R) = ENNReal.ofReal (4 * (D * Q) * ‖f‖) * L := by
    dsimp only [R]
    rw [show 4 * (D * Q) * ‖f‖ = 4 * (D * Q * ‖f‖) by ring,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
    ring
  have hR : R ≤ R + R + (R + R) := le_add_right (le_add_right le_rfl)
  have hRR : R + R ≤ R + R + (R + R) := le_add_right le_rfl
  have hUse : covariantHeatJetOrderTwoNormCurv S κ (-κ) T B (torusContinuousTestDual f) ≤
      covariantHeatJetOrderTwoNormOf S (-κ) T B v := by
    unfold covariantHeatJetOrderTwoNormCurv
    exact iInf_le_of_le v (iInf_le_of_le hv le_rfl)
  refine hUse.trans ?_
  rw [← hBudget]
  unfold covariantHeatJetOrderTwoNormOf covHolderNormOf
  refine max_le (max_le ?_ ?_) ?_
  · refine iSup₂_le fun t ht => ?_
    refine le_trans ?_ hR
    simpa only [List.length_nil, Nat.cast_zero, add_zero, neg_neg, covariantDerivativeWord]
      using hSup t ht [] (by decide)
  · refine iSup₂_le fun t ht => ?_
    rw [neg_neg, Fin.sum_univ_two, mul_add]
    have h (i : Fin 2) : ENNReal.ofReal (min (t ^ ((κ + 1) / 2)) 1) *
        (⨆ x, ‖covDOneForm S.bracket (B t) i (v t) x‖ₑ) ≤ R := by
      simpa only [List.length_cons, List.length_nil, Nat.zero_add, Nat.cast_one, hSingle t ht i]
        using hSup t ht [i] (by simp)
    exact (add_le_add (h 0) (h 1)).trans hRR
  · refine iSup₂_le fun t ht => ?_
    simp only [neg_neg, Fin.sum_univ_two, mul_add]
    have h (i j : Fin 2) : ENNReal.ofReal (min (t ^ ((κ + 2) / 2)) 1) *
        (⨆ x, ‖covDOneForm S.bracket (B t) i (covDOneForm S.bracket (B t) j (v t)) x‖ₑ) ≤ R := by
      simpa [hDouble t ht i j] using hSup t ht [i, j] (by simp)
    exact add_le_add (add_le_add (h 0 0) (h 0 1)) (add_le_add (h 1 0) (h 1 1))

private theorem restartComparison_parameter_range :
    ∀ᶠ γ₀ : ℝ in 𝓝[>] (2 : ℝ), ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      let δ := deltaLossOf ϰ
      0 < κ ∧ κ < 1 / 2 ∧
      1 / 2 - 2 / r - 2 / γ₀ ≤ 1 / 2 - κ - 4 * a ∧
      0 < (1 - κ) / 2 - δ ∧
      0 < (1 - κ) / 2 - δ + (1 / 2 - 2 / r - 2 / γ₀ - 2 * δ) ∧
      0 < 1 / 2 - 1 / r - 1 / γ₀ - δ ∧
      0 < (1 - κ) / 2 - 2 * a - δ := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (2 : ℝ) < 3)] with γ₀ hγ
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with a ha
  have hγpos : 0 < γ₀ := by linarith [hγ.1]
  have hγupper : 2 / γ₀ < 1 := (div_lt_iff₀ hγpos).2 (by linarith [hγ.1])
  have hγlower : (2 : ℝ) / 3 < 2 / γ₀ := (lt_div_iff₀ hγpos).2 (by linarith [hγ.2])
  have hsmalllim : Tendsto (fun x : ℝ => x ^ 64 + 2 * x ^ 128 + 4 * x ^ 256)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let f (x : ℝ) := x ^ 64 + 2 * x ^ 128 + 4 * x ^ 256
    have hf : Continuous f := by unfold f; fun_prop
    have hf₀ : ContinuousWithinAt f (Ioi 0) 0 := hf.continuousAt.continuousWithinAt
    simpa [ContinuousWithinAt, f] using hf₀
  filter_upwards [self_mem_nhdsWithin,
    hsmalllim.eventually_lt_const
      (lt_min (show 0 < (1 - 2 / γ₀) / 2 by linarith) (by norm_num : (0 : ℝ) < 1 / 8))]
    with ϰ hϰ hsmall
  change 0 < ϰ at hϰ
  have hr : 1 / rOf ϰ = ϰ ^ (128 : ℕ) := by
    simp only [rOf, one_div, zpow_neg, inv_inv]
    rfl
  have hr' : 2 / rOf ϰ = 2 * (1 / rOf ϰ) := by ring
  dsimp only
  rw [hr', hr]
  unfold kappaOf deltaLossOf
  obtain ⟨hsmall₁, hsmall₂⟩ := lt_min_iff.mp hsmall
  have hκ₀ : 0 ≤ ϰ ^ 64 := pow_nonneg hϰ.le _
  have hr₀ : 0 ≤ ϰ ^ 128 := pow_nonneg hϰ.le _
  have hδ₀ : 0 ≤ ϰ ^ 256 := pow_nonneg hϰ.le _
  have hγdiv : 2 / γ₀ = 2 * (1 / γ₀) := by ring
  refine ⟨pow_pos hϰ _, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [ha.2]

/-- Internal, TeX L7210–7213. The spatial supremum at any positive restart time
is bounded by the deterministic continuity norm. -/
theorem exists_continuousMap_connection_restart_le (S : YMHSetting n 𝔤 V) {T t : ℝ}
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V} {H₀ : TestDual V}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hSol : IsDeterministicSystemSol S T B C H H₀)
    (ht : t ∈ Ioc 0 T) :
    ∃ f : C(Torus2, OneFormVal 𝔤), (⇑f = C t) ∧
      ‖f‖ₑ ≤ deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C := by
  have hC := hSol.2.1.1
  have hc := continuous_torusLift_slab (f := C) hC.continuousOn
  let f : C(Torus2, OneFormVal 𝔤) :=
    ⟨C t, hc.comp ((continuous_const (y := (⟨t, ht⟩ : Ioc 0 T))).prodMk continuous_id)⟩
  refine ⟨f, rfl, ?_⟩
  rw [ContinuousMap.enorm_eq_iSup_enorm]
  refine iSup_le fun x => ?_
  let act := oneFormAct S.bracket
  let p (j : Fin 3) (s : ℝ) (y : Torus2) :=
    ENNReal.ofReal (s ^ ((((j : ℕ) : ℝ) + 0) / 2) *
      deterministicForceJetSize act (B s) (C s) y j)
  have hp := (deterministicContinuityNorm_compare_pointwise_jets act
    hSol.1 (a := 0) hB.1 hC).1
  have hAt : p 0 t x ≤ deterministicContinuityNorm act B T 0 C :=
    (le_iSup_of_le (0 : Fin 3) (le_iSup_of_le t
      (le_iSup_of_le ht (le_iSup (p 0 t) x)))).trans hp
  simpa [f, p, deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord,
    ofReal_norm] using hAt

/-- Internal, TeX L7210–7216. Use the connection estimate of the deterministic
system to bound the order-two restart datum by an amplitude at least one
that satisfies the short-horizon smallness test. -/
theorem eventually_exists_deterministicConnection_restart_amplitude (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] (2 : ℝ),
    ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      let δ := deltaLossOf ϰ
      let β := 1 / 2 - 2 / r - 2 / γ₀ - 2 * δ
      ∀ {Kdet c : ℝ}, 0 < Kdet → 0 < c →
        ∃ D : ℝ, 0 < D ∧ ∃ T₀ ∈ Ioc (0 : ℝ) 1,
          ∀ {T : ℝ}, 0 < T → T ≤ T₀ →
          ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
            {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V} {H : ℝ → Torus2 → V},
            IsDeterministicBackground S κ (2 * T) B₀ B →
            gronwallPertLoss S C₀ (2 * T) B 100 ≤ ENNReal.ofReal (T ^ (-δ)) →
            eLpNorm h₀ (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (T ^ (-1 / γ₀)) →
            covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀ ≤ ENNReal.ofReal (T ^ (-2 * a)) →
            IsDeterministicSystemSol S T B C H H₀ →
            (let A := eLpNorm h₀ (ENNReal.ofReal r) volume
             let R := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
             deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C ≤
               ENNReal.ofReal Kdet * gronwallPertLoss S C₀ T B 10 *
                 (ENNReal.ofReal (T ^ (1 / 2 - 2 / r)) * A ^ 2 +
                   ENNReal.ofReal (T ^ (1 / 2 - κ)) * R ^ 2)) →
            let K := max 1 (D * T ^ β)
            1 ≤ K ∧ T ^ (-δ) * T ^ ((1 - κ) / 2) * K ≤ c ∧
            ∀ t ∈ Ioc 0 T, ∃ f : C(Torus2, OneFormVal 𝔤), (⇑f = C t) ∧
              ‖f‖ ≤ 2 * Kdet * T ^ (1 / 2 - 2 / r - 2 / γ₀ - δ) ∧
              covariantHeatJetOrderTwoNormCurv S κ (-κ) T (fun s => B (t + s))
                (torusContinuousTestDual f) ≤ ENNReal.ofReal K := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_covariantHeatJetOrderTwoNormCurv_le_uniform_in_kappa S] with C₀ hC₀ hJet
  filter_upwards [restartComparison_parameter_range] with γ₀ hγ
  filter_upwards [hγ] with a ha
  filter_upwards [ha] with ϰ hϰ
  dsimp only
  let κ := kappaOf ϰ
  let r := rOf ϰ
  let δ := deltaLossOf ϰ
  let β := 1 / 2 - 2 / r - 2 / γ₀ - 2 * δ
  obtain ⟨hκ, hκ', hExp, hE₁, hE₂, _, _⟩ := hϰ
  obtain ⟨Kjet, hKjet, hJet⟩ := hJet κ hκ hκ'
  intro Kdet c hKdet hc
  let D := Kjet * (2 * Kdet)
  have hD : 0 < D := by dsimp only [D]; positivity
  obtain ⟨T₀, hT₀, hT₀₁, hcut⟩ := exists_connectionRestart_cutoff (β := β) hD.le hc hE₁ hE₂
  refine ⟨D, hD, T₀, ⟨hT₀, hT₀₁⟩, ?_⟩
  intro T hT hTT₀ B₀ B C H₀ Hrough₀ h₀ H hB hLoss hA hR hSol hN
  have hT₁ := hTT₀.trans hT₀₁
  have hT₂ : T ≤ 2 * T := by linarith
  obtain ⟨hK, hsmall⟩ := hcut T ⟨hT, hTT₀⟩
  refine ⟨hK, hsmall, ?_⟩
  intro t ht
  have hBpos := hB.1.2.1
  obtain ⟨f, hf, hfN⟩ := exists_continuousMap_connection_restart_le S
    (hBpos.mono (Ioc_subset_Ioc_right hT₂)) hSol ht
  let A := T ^ (-1 / γ₀)
  let R := T ^ (-2 * a)
  let M := T ^ (-δ)
  let L := M * (T ^ (1 / 2 - 2 / r) * A ^ 2 + T ^ (1 / 2 - κ) * R ^ 2)
  have hA₀ : 0 ≤ A := Real.rpow_nonneg hT.le _
  have hR₀ : 0 ≤ R := Real.rpow_nonneg hT.le _
  have hM₀ : 0 ≤ M := Real.rpow_nonneg hT.le _
  have hL₀ : 0 ≤ L := by dsimp only [L]; positivity
  have hM : gronwallPertLoss S C₀ T B 10 ≤ ENNReal.ofReal M :=
    (gronwallPertLoss_mono_horizon S hC₀ B 10 hT₂).trans
      ((gronwallPertLoss_mono_k S C₀ (2 * T) B (by decide : 10 ≤ 100)).trans hLoss)
  have hfL : ‖f‖ ≤ Kdet * L := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hKdet.le hL₀), ofReal_norm]
    refine (hfN.trans hN).trans ?_
    have hBound := mul_le_mul' (mul_le_mul' (le_refl (ENNReal.ofReal Kdet)) hM)
      (add_le_add (mul_le_mul' (le_refl (ENNReal.ofReal (T ^ (1 / 2 - 2 / r))))
        (pow_le_pow_left' hA 2))
        (mul_le_mul' (le_refl (ENNReal.ofReal (T ^ (1 / 2 - κ)))) (pow_le_pow_left' hR 2)))
    refine hBound.trans_eq ?_
    dsimp only [L, A, R]
    rw [ENNReal.ofReal_mul hKdet.le, ENNReal.ofReal_mul hM₀,
      ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hT.le _) (sq_nonneg A))
        (mul_nonneg (Real.rpow_nonneg hT.le _) (sq_nonneg R)),
      ENNReal.ofReal_mul (Real.rpow_nonneg hT.le (1 / 2 - 2 / r)),
      ENNReal.ofReal_mul (Real.rpow_nonneg hT.le (1 / 2 - κ)),
      ENNReal.ofReal_pow hA₀, ENNReal.ofReal_pow hR₀, mul_assoc]
  have hA' : A ≤ T ^ (-(1 / γ₀)) := by
    change T ^ (-1 / γ₀) ≤ _
    rw [neg_div]
  have hL := connectionRestart_size_le hT hT₁ hA₀ hR₀ hL₀ hA' le_rfl hM₀ le_rfl hExp
    (le_refl L)
  have hSize : ‖f‖ ≤ 2 * Kdet * T ^ (1 / 2 - 2 / r - 2 / γ₀ - δ) :=
    (hfL.trans (mul_le_mul_of_nonneg_left hL hKdet.le)).trans_eq (by ring)
  have hShift : IsYMFlowOn S (Icc 0 T) (fun s => B (t + s)) :=
    (hBpos.comp_const_add t).mono fun s hs =>
      show t + s ∈ Ioc 0 (2 * T) from ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hShiftLoss : gronwallPertLoss S C₀ T (fun s => B (t + s)) 2 ≤ ENNReal.ofReal M :=
    (gronwallPertLoss_restart_le S hC₀ ht.1.le hT (by linarith [ht.2]) B 2).trans
      ((gronwallPertLoss_mono_k S C₀ (2 * T) B (by decide : 2 ≤ 100)).trans hLoss)
  refine ⟨f, hf, hSize, (hJet hT hT₁ hShift f).trans ?_⟩
  calc
    _ ≤ ENNReal.ofReal (Kjet * (2 * Kdet * T ^ (1 / 2 - 2 / r - 2 / γ₀ - δ))) *
        ENNReal.ofReal M :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hSize hKjet.le)) hShiftLoss
    _ = ENNReal.ofReal (D * T ^ β) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      dsimp only [D, M, β]
      congr 1
      rw [show Kjet * (2 * Kdet * T ^ (1 / 2 - 2 / r - 2 / γ₀ - δ)) * T ^ (-δ) =
          Kjet * (2 * Kdet) * (T ^ (1 / 2 - 2 / r - 2 / γ₀ - δ) * T ^ (-δ)) by ring,
        ← Real.rpow_add hT]
      congr 2
      ring
    _ ≤ ENNReal.ofReal (max 1 (D * T ^ β)) := ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- Internal, TeX L7183–7210. The initial-size bounds imply the smallness
condition for deterministic system existence on the restricted horizon. -/
theorem eventually_exists_deterministicSmallness_restart_cutoff (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] (2 : ℝ),
    ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      let δ := deltaLossOf ϰ
      ∀ c₁ ∈ Ioc (0 : ℝ) 1, ∃ T₀ ∈ Ioc (0 : ℝ) 1,
        ∀ {T : ℝ}, 0 < T → T ≤ T₀ →
        ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
          IsDeterministicBackground S κ (2 * T) B₀ B →
          gronwallPertLoss S C₀ (2 * T) B 100 ≤ ENNReal.ofReal (T ^ (-δ)) →
          IsHiggsDataSplit r H₀ h₀ Hrough₀ →
          eLpNorm h₀ (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (T ^ (-1 / γ₀)) →
          covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀ ≤ ENNReal.ofReal (T ^ (-2 * a)) →
          IsDeterministicBackground S κ T B₀ B ∧
            deterministicSmallness S C₀ κ r T B h₀ Hrough₀ ≤ ENNReal.ofReal c₁ := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with C₀ hC₀
  filter_upwards [restartComparison_parameter_range] with γ₀ hγ
  filter_upwards [hγ] with a ha
  filter_upwards [ha] with ϰ hϰ
  dsimp only
  let κ := kappaOf ϰ
  let r := rOf ϰ
  let δ := deltaLossOf ϰ
  let eA := 1 / 2 - 1 / r - 1 / γ₀ - δ
  let eR := (1 - κ) / 2 - 2 * a - δ
  obtain ⟨_, _, _, _, _, hEA, hER⟩ := hϰ
  intro c₁ hc₁
  let z := c₁ / 2
  let T₀ := min 1 (min (z ^ eA⁻¹) (z ^ eR⁻¹))
  have hz : 0 < z := half_pos hc₁.1
  refine ⟨T₀, ⟨lt_min zero_lt_one (lt_min (Real.rpow_pos_of_pos hz _)
    (Real.rpow_pos_of_pos hz _)), min_le_left _ _⟩, ?_⟩
  intro T hT hTT₀ B₀ B H₀ Hrough₀ h₀ hB hLoss _ hA hR
  have hT₂ : T ≤ 2 * T := by linarith
  refine ⟨isDeterministicBackground_mono_horizon hB hT hT₂, ?_⟩
  have hM : gronwallPertLoss S C₀ T B 10 ≤ ENNReal.ofReal (T ^ (-δ)) :=
    (gronwallPertLoss_mono_horizon S hC₀ B 10 hT₂).trans
      ((gronwallPertLoss_mono_k S C₀ (2 * T) B (by decide : 10 ≤ 100)).trans hLoss)
  have hPower {p : ℝ} (hp : 0 < p) (hle : T₀ ≤ z ^ p⁻¹) : T ^ p ≤ z :=
    (Real.le_rpow_inv_iff_of_pos hT.le hz.le hp).mp (hTT₀.trans hle)
  have hAz := hPower hEA ((min_le_right _ _).trans (min_le_left _ _))
  have hRz := hPower hER ((min_le_right _ _).trans (min_le_right _ _))
  have hMul (p q : ℝ) :
      ENNReal.ofReal (T ^ p) * ENNReal.ofReal (T ^ q) = ENNReal.ofReal (T ^ (p + q)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le p), ← Real.rpow_add hT]
  unfold deterministicSmallness
  calc
    _ ≤ ENNReal.ofReal (T ^ (-δ)) *
        (ENNReal.ofReal (T ^ (1 / 2 - 1 / r)) * ENNReal.ofReal (T ^ (-1 / γ₀)) +
          ENNReal.ofReal (T ^ ((1 - κ) / 2)) * ENNReal.ofReal (T ^ (-2 * a))) :=
      mul_le_mul' hM (add_le_add (mul_le_mul' le_rfl hA) (mul_le_mul' le_rfl hR))
    _ = ENNReal.ofReal (T ^ eA + T ^ eR) := by
      simp only [mul_add, hMul,
        show -δ + (1 / 2 - 1 / r + -1 / γ₀) = eA by dsimp only [eA]; ring,
        show -δ + ((1 - κ) / 2 + -2 * a) = eR by dsimp only [eR]; ring,
        ENNReal.ofReal_add (Real.rpow_nonneg hT.le eA) (Real.rpow_nonneg hT.le eR)]
    _ ≤ ENNReal.ofReal c₁ := ENNReal.ofReal_le_ofReal (by dsimp only [z] at hAz hRz; linarith)

end YangMillsGlobal.Proofs

end
