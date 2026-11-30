/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Stochastic.CylindricalKernelDyadicSmoothing
public import YangMillsGlobal.Stochastic.CylindricalTimeLocalization

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Maps.OpenQuotient
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.CurvatureMidpointRestart
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.KernelSpaceTimeWords
import YangMillsGlobal.Heat.ParametrixGaussianConvolution
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.CylindricalKernelLollipopBase
import YangMillsGlobal.Stochastic.CylindricalLagBandCoefficientBounds
import YangMillsGlobal.Stochastic.CylindricalSlabClosure
import YangMillsGlobal.Stochastic.CylindricalTimeIntegralVersion
import YangMillsGlobal.Stochastic.RefinedFluctuations
import YangMillsGlobal.Stochastic.SharpDerivativeBandRows
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlatHeat.Fourier
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Terminal derivative estimate for the regulated curvature lag band -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal. For the rough initial class, integrability of the curvature supremum and its
time-weighted square gives a finite order-zero curvature norm. The factorial estimate gives
finiteness at order two and hence of the loss in the terminal kernel Gaussian. -/
theorem IsInitialClassFlow.gronwallPertLoss_ne_top
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1) (C₀ : ℝ) (k : ℕ) :
    gronwallPertLoss S C₀ T B k ≠ ⊤ := by
  let F := fun t => curvature S (B t)
  let m (t : ℝ) := ⨆ x : Torus2, ‖curvature S (B t) x 0 1‖
  obtain ⟨hM, hWeighted, -⟩ := hI.curvatureLoss_le_fullInterval hκ
  obtain ⟨c, hc⟩ := hI.2.1
  have hSup (t : ℝ) (ht : t ∈ Ioc 0 T) :
      (⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (F t x))) = ENNReal.ofReal (m t) := by
    have hb : BddAbove (range fun x : Torus2 => ‖curvature S (B t) x 0 1‖) := by
      refine ⟨c / t ^ ((1 + κ) / 2), ?_⟩
      rintro _ ⟨x, rfl⟩
      apply (le_div_iff₀ (Real.rpow_pos_of_pos ht.1 _)).2
      rw [mul_comm]
      simpa only [twoFormNorm_curvature_eq_norm] using hc t ht x
    simp only [F, twoFormNorm_curvature_eq_norm]
    exact le_antisymm (iSup_le fun x => ENNReal.ofReal_le_ofReal (le_ciSup hb x))
      (ofReal_iSup_le_iSup_ofReal _)
  have hW (a t : ℝ) (ht : t ∈ Ioc 0 T) :
      weightedTwoFormSup S B F [] a 0 t = ENNReal.ofReal (t ^ a) * ENNReal.ofReal (m t) := by
    simpa only [weightedTwoFormSup, sub_zero, F, twoFormNorm_twoFormDerivativeWord_curvature,
      covariantDerivativeWord, twoFormNorm_curvature_eq_norm] using
      congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (t ^ a) * z) (hSup t ht)
  have hL₁ : twoFormL1LinfNorm F 0 T ≠ ⊤ := by
    have hEq : (∫⁻ t in Ioc 0 T, ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (F t x))) =
        ENNReal.ofReal (∫ t in Ioc 0 T, m t) := by
      rw [ofReal_integral_eq_lintegral_ofReal hM.1
        (ae_of_all _ fun t => Real.iSup_nonneg fun _ => norm_nonneg _)]
      exact setLIntegral_congr_fun measurableSet_Ioc hSup
    rw [twoFormL1LinfNorm_eq_Ioc, hEq]
    exact ENNReal.ofReal_ne_top
  have hL₂ : (∫⁻ t in Ioc 0 T, weightedTwoFormSup S B F [] (1 / 2) 0 t ^ (2 : ℝ)) ≠ ⊤ := by
    have hEq : (∫⁻ t in Ioc 0 T, weightedTwoFormSup S B F [] (1 / 2) 0 t ^ (2 : ℝ)) =
        ENNReal.ofReal (∫ t in Ioc 0 T, t * (m t) ^ 2) := by
      have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hI.1.1.le).1 hWeighted
      rw [ofReal_integral_eq_lintegral_ofReal hi
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => mul_nonneg ht.1.le (sq_nonneg _))]
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [hW _ t ht, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
        ENNReal.ofReal_rpow_of_nonneg
          (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.iSup_nonneg fun _ => norm_nonneg _))
          (by norm_num),
        Real.rpow_two, mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt ht.1.le]
    rw [hEq]
    exact ENNReal.ofReal_ne_top
  have hL₁' : (∫⁻ t in Ioc 0 T, weightedTwoFormSup S B F [] 0 0 t) ≠ ⊤ := by
    have hEq : (∫⁻ t in Ioc 0 T, weightedTwoFormSup S B F [] 0 0 t) =
        twoFormL1LinfNorm F 0 T := by
      rw [twoFormL1LinfNorm_eq_Ioc]
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [hW 0 t ht, Real.rpow_zero, ENNReal.ofReal_one, one_mul, hSup t ht]
    exact hEq.symm ▸ hL₁
  have hZero : curvNorm S B F 0 T 0 ≠ ⊤ := by
    rw [curvNorm_eq_Ioc]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, zero_div,
      covariantDerivativeWords, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg (by norm_num) hL₂, hL₁'⟩
  obtain ⟨C, -, hHigher⟩ := exists_curvNorm_curvature_le_factorial S 2
  have hTwo : curvNorm S B F 0 T 2 ≠ ⊤ :=
    ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.2 ⟨hZero, ENNReal.pow_ne_top hZero⟩))
      (hHigher hI.1.1 hT hI.1.2.1)
  have hG : gronwallFactor C₀ F 0 T ≠ ⊤ := by
    rw [gronwallFactor, ennrealExpMul_of_ne_top C₀ hL₁]
    exact ENNReal.ofReal_ne_top
  exact ENNReal.mul_ne_top hG (ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨by simp, hTwo⟩))

/-- Internal (TeX L11564–11572). The actual terminal derivative on a rough initial
background costs `N²` and has a flat heat majorant on the exact lag band. The loss only
uses the finite curvature norm through order two. The constants are uniform over the
mollifier class and the smoothing scale `ε`. -/
theorem exists_norm_deriv_terminal_lagLocalizedCurvature_le_heat (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧
        ∀ {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket T B q →
        let M := gronwallPertLoss S C₀ T B 2
        M ≠ ⊤ ∧ ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass →
          ∀ {ε N s t : ℝ}, 0 < ε → 0 < N → 0 < s → t ∈ Ioo 0 T →
          ∀ x y : Torus2,
            ‖deriv (fun v => lagLocalizedCovariantHeatKernel q ρ χ ε N v x s y) t‖ ≤
              C * M.toReal * N ^ 2 * (Icc (1 / 16 : ℝ) 16).indicator
                (fun _ => torusHeatKernel (A * (t - s)) (x - y)) (N ^ 2 * (t - s)) := by
  filter_upwards [Proofs.exists_isCovHeatKernelCurv_terminalSpaceTimeWord_gaussian S] with C₀ h
  obtain ⟨hC₀, c, hc, hEst⟩ := h
  choose K hK hWord using hEst
  refine ⟨hC₀, ?_⟩
  intro χ hχ hχ01 hSupp
  obtain ⟨D, hD, hCutoff⟩ := exists_abs_deriv_lagBandCoefficient_le hχ hχ01
  let A := max (1 : ℝ) (2 * c)⁻¹
  have hA₁ : 1 ≤ A := le_max_left _ _
  have hA : 0 < A := zero_lt_one.trans_le hA₁
  have hcA : 1 ≤ 2 * c * A := calc
    1 = (2 * c) * (2 * c)⁻¹ := (mul_inv_cancel₀ (by positivity : 0 < 2 * c).ne').symm
    _ ≤ 2 * c * A := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  let L := 4 * Real.pi * A
  let C := (16 * K 2 + D * K 0) * L
  have hL : 0 < L := by dsimp only [L]; positivity
  have hC : 0 < C := mul_pos
    (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (hK 2)) (mul_nonneg hD (hK 0).le)) hL
  refine ⟨A, C, hA₁, hC, ?_⟩
  intro κ T A₀ B hI hκ hT q hq M
  have hM : M ≠ ⊤ := hI.gronwallPertLoss_ne_top hκ hT C₀ 2
  refine ⟨hM, ?_⟩
  intro ρ hρ ε N s t hε hN hs ht x y
  let u := t - s
  by_cases hband : N ^ 2 * u ∈ Icc (1 / 16 : ℝ) 16
  · have hu : 0 < u := by
      by_contra h
      exact (by norm_num : ¬ (1 / 16 : ℝ) ≤ 0)
        (hband.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_gt h)))
    have hst : s < t := sub_pos.1 hu
    have hlu : u ≤ 1 := by dsimp only [u]; linarith only [ht.2, hs, hT]
    have hInv : u⁻¹ ≤ 16 * N ^ 2 := by
      rw [← one_div, div_le_iff₀ hu]
      have hlow := hband.1
      nlinarith only [hlow]
    let F := fun v => curvature S (B v)
    let H := torusHeatKernel (A * u) (x - y)
    let g := Real.exp (-(c * ‖x - y‖ ^ 2 / u))
    have hHeat : u⁻¹ * g ≤ L * H := lagGaussian_le_scaled_torusHeatKernel hA hu hcA _
    have hLoss (j : ℕ) (hj : j ≤ 2) :
        gronwallFactor C₀ F s t * (1 + curvNorm S B F 0 T j) ^ j ≤ M := by
      change _ ≤ gronwallFactor C₀ F 0 T * (1 + curvNorm S B F 0 T 2) ^ 2
      have hOne : (1 : ℝ≥0∞) ≤ 1 + curvNorm S B F 0 T 2 := le_self_add
      exact mul_le_mul' (gronwallFactor_mono_interval hC₀ F hs.le ht.2.le)
        ((pow_le_pow_left' (add_le_add le_rfl (curvNorm_mono_k S B F 0 T hj)) j).trans
          (pow_le_pow_right₀ hOne hj))
    have hRaw (j : ℕ) (hj : j ≤ 2) (w : List (Option (Fin 2))) (hw : parabolicOrder w = j) :
        ‖Proofs.mixedKernelRow (oneFormAct S.bracket) B q T w [] 0 s y t x‖ ≤
          K j * M.toReal * (u ^ (-((j : ℝ) + 2) / 2) * g) := by
      have h := hWord j hI.1.2.1 hq hs hst ht.2.le hlu w hw y x
      simp only [Proofs.mixedLagGaussianBound, max_zero, Nat.add_zero, Nat.cast_zero, neg_zero,
        zero_div, Real.rpow_zero, one_mul, dist_eq_norm] at h
      let G := u ^ (-((j : ℝ) + 2) / 2) * g
      have hG : 0 ≤ G := mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _)
      have hCo : ENNReal.ofReal (K j * M.toReal * G) =
          ENNReal.ofReal (K j) * M * ENNReal.ofReal G := by
        rw [ENNReal.ofReal_mul (mul_nonneg (hK j).le ENNReal.toReal_nonneg),
          ENNReal.ofReal_mul (hK j).le, ENNReal.ofReal_toReal hM]
      apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
        (mul_nonneg (hK j).le ENNReal.toReal_nonneg) hG)).1
      rw [ofReal_norm, hCo]
      refine h.trans ?_
      simpa only [mul_assoc] using
        (mul_le_mul' (mul_le_mul' (le_refl (ENNReal.ofReal (K j))) (hLoss j hj))
          (le_refl (ENNReal.ofReal G)))
    have h₀ : ‖q s y t x‖ ≤ K 0 * M.toReal * (L * H) := by
      have hBase : ‖q s y t x‖ ≤ K 0 * M.toReal * (u⁻¹ * g) := by
        have h := hRaw 0 (by norm_num) [] rfl
        rw [show (-(((0 : ℕ) : ℝ) + 2) / 2) = -1 by norm_num, Real.rpow_neg_one] at h
        exact h
      exact hBase.trans (mul_le_mul_of_nonneg_left hHeat
        (mul_nonneg (hK 0).le ENNReal.toReal_nonneg))
    let a := (s + t) / 2
    let b := (t + T) / 2
    have hsa : s < a := by dsimp only [a]; linarith only [hst]
    have hat : a < t := by dsimp only [a]; linarith only [hst]
    have htb : t < b := by dsimp only [b]; linarith only [ht.2]
    have hbT : b ≤ T := by dsimp only [b]; linarith only [ht.2]
    have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
        (Icc a T ×ˢ univ) :=
      hI.1.2.1.1.mono fun _ hp => ⟨⟨(hs.trans hsa).trans_le hp.1.1, hp.1.2⟩, hp.2⟩
    have hGen : deriv (fun v => q s y v x) t =
        Proofs.mixedKernelRow (oneFormAct S.bracket) B q T [none] [] 0 s y t x := by
      apply ContinuousLinearMap.ext
      intro v
      exact (deriv_apply_terminal_isCovHeatKernelCurv_eq_covLapCurv
        hI.1.2.1 hq hs hst ht.2 x y v).trans
        (Proofs.mixedKernelRow_terminalTime_apply_covLapCurv S S.bracket S.inner_bracket_left
          hs hsa hat htb hbT hBa hq y x v).symm
    have h₂ : ‖deriv (fun v => q s y v x) t‖ ≤ K 2 * M.toReal * (16 * N ^ 2 * (L * H)) := by
      have h := hRaw 2 le_rfl [none] rfl
      rw [show (-(((2 : ℕ) : ℝ) + 2) / 2) = -(2 : ℝ) by norm_num,
        Real.rpow_neg hu.le, Real.rpow_two, pow_two, mul_inv, mul_assoc u⁻¹ u⁻¹ g] at h
      rw [hGen]
      exact h.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hInv hHeat (mul_nonneg (inv_nonneg.2 hu.le) (Real.exp_nonneg _))
          (by positivity))
        (mul_nonneg (hK 2).le ENNReal.toReal_nonneg))
    have hχu := hχ01 (N ^ 2 * u) (mul_nonneg (sq_nonneg _) hu.le)
    have hρu := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) hu.le
    have hw₀ : |rhoEps ρ ε u * χ (N ^ 2 * u)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg hρu.1 hχu.1)]
      simpa only [mul_one] using (mul_le_mul hρu.2 hχu.2 hχu.1
        (zero_le_one : (0 : ℝ) ≤ 1))
    have hw₁ := hCutoff hρ hε hN hu.le hband
    rw [(hasDerivAt_terminal_lagLocalizedCurvature hq hρ hχ ε N hs hst ht.2 x y).deriv,
      indicator_of_mem hband]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ 1 * (K 2 * M.toReal * (16 * N ^ 2 * (L * H))) +
          (D * N ^ 2) * (K 0 * M.toReal * (L * H)) :=
        add_le_add (mul_le_mul hw₀ h₂ (norm_nonneg _) zero_le_one)
          (mul_le_mul hw₁ h₀ (norm_nonneg _) (mul_nonneg hD (sq_nonneg _)))
      _ = _ := by dsimp only [C, H]; ring
  · rw [indicator_of_notMem hband, mul_zero]
    have hOpen : IsOpen ((fun v : ℝ => N ^ 2 * (v - s)) ⁻¹' (Icc (1 / 16 : ℝ) 16)ᶜ) :=
      isClosed_Icc.isOpen_compl.preimage (continuous_const.mul (continuous_id.sub continuous_const))
    have hz : (fun v => lagLocalizedCovariantHeatKernel q ρ χ ε N v x s y) =ᶠ[𝓝 t]
        fun _ => (0 : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) := by
      filter_upwards [hOpen.mem_nhds hband] with v hv
      exact lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem q hSupp ρ ε N v x s y hv
    rw [hz.deriv_eq, deriv_const, norm_zero]


/-- The terminal-time derivative of a positive-gap fundamental solution
is continuous in its terminal spatial point. -/
theorem continuous_deriv_terminal_fundamentalSol
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {T : ℝ}
    {L : ℝ → (Torus2 → E) → Torus2 → E}
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hq : IsFundamentalSolOn L T q) {s t : ℝ}
    (hs : 0 < s) (hst : s < t) (ht : t < T) (y : Torus2) :
    Continuous (fun x => deriv (fun r => q s y r x) t) := by
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  let K (p : ℝ × (Fin 2 → ℝ)) := q s (torusProj η) p.1 (torusProj p.2)
  let U := Ioo s T ×ˢ (univ : Set (Fin 2 → ℝ))
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hK : ContDiffOn ℝ (⊤ : ℕ∞) K U :=
    hq.1.comp (contDiff_const.prodMk (contDiff_const.prodMk
      (contDiff_fst.prodMk contDiff_snd))).contDiffOn
      (fun _ hp => ⟨hs, hp.1.1, hp.1.2.le⟩)
  let e : ℝ × (Fin 2 → ℝ) := (1, 0)
  have hd := (hK.fderiv_of_isOpen hU (m := (0 : ℕ∞)) (by simp)).continuousOn
  have hD := (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) e).continuous
    |>.comp_continuousOn hd
  apply continuous_of_continuous_comp_torusProj
  refine continuousOn_univ.mp ((hD.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨⟨hst, ht⟩, mem_univ _⟩)).congr ?_)
  intro ξ _
  have hK' := (hK.contDiffAt (hU.mem_nhds (show (t, ξ) ∈ U from
    ⟨⟨hst, ht⟩, mem_univ _⟩))).differentiableAt (by simp)
  have hline : HasDerivAt (fun r : ℝ => (r, ξ)) e t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t ξ)
  exact (hK'.hasFDerivAt.comp_hasDerivAt t hline).deriv

/-- Adjoint testing of a heat-dominated kernel adds the flat smoothing lag. -/
theorem norm_integral_adjoint_torusHeatSmoothingTest_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {r u M : ℝ} (hr : 0 < r) (hu : 0 < u) (x₀ y : Torus2) (v : E)
    {D : Torus2 → E →L[ℝ] E} (hD : Continuous D)
    (h : ∀ x, ‖D x‖ ≤ M * torusHeatKernel u (x - y)) :
    ‖∫ x, (D x).adjoint (torusHeatSmoothingTest hr x₀ v x)‖ ≤
      M * ‖v‖ * torusHeatKernel (r + u) (x₀ - y) := by
  have hf := ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).continuous.comp
    hD).clm_apply (torusHeatSmoothingTest hr x₀ v).continuous
  have hp : Continuous (fun x => torusHeatKernel r (x - x₀) * torusHeatKernel u (x - y)) :=
    ((continuous_torusHeatKernel hr).comp (continuous_id.sub continuous_const)).mul
      ((continuous_torusHeatKernel hu).comp (continuous_id.sub continuous_const))
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ x, (M * ‖v‖) * (torusHeatKernel r (x - x₀) * torusHeatKernel u (x - y)) := by
      apply integral_mono (hf.norm.integrable_of_hasCompactSupport (.of_compactSpace _))
        ((hp.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _))
      intro x
      calc
        ‖(D x).adjoint (torusHeatSmoothingTest hr x₀ v x)‖
            ≤ ‖(D x).adjoint‖ * ‖torusHeatSmoothingTest hr x₀ v x‖ :=
          (D x).adjoint.le_opNorm _
        _ ≤ (M * torusHeatKernel u (x - y)) * ‖torusHeatSmoothingTest hr x₀ v x‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map]
          exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)
        _ = _ := by
          rw [torusHeatSmoothingTest_apply, norm_smul, Real.norm_eq_abs,
            abs_of_pos (torusHeatKernel_pos hr _), ← neg_sub x x₀, torusHeatKernel_neg hr]
          ring
    _ = _ := by
      rw [integral_const_mul, integral_torusHeatKernel_mul_sub_sub hr hu]

/-- Internal (TeX L11564–11572). The adjoint of the actual regulated terminal derivative
tested against a flat heat component has a flat majorant at lag `r + A (t-s)`. The spatial
integral exists, and retains the same lag support and the finite rough-initial loss. -/
theorem exists_norm_tested_terminal_lagLocalizedCurvature_deriv_le_heat (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧
        ∀ {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket T B q →
        let M := gronwallPertLoss S C₀ T B 2
        M ≠ ⊤ ∧ ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass →
          ∀ {ε N s t r : ℝ}, 0 < ε → 0 < N → 0 < s → t ∈ Ioo 0 T →
          ∀ (hr : 0 < r) (x₀ y : Torus2) (v : OneFormVal 𝔤),
            let R := fun x =>
              (deriv (fun b => lagLocalizedCovariantHeatKernel q ρ χ ε N b x s y) t).adjoint
                (torusHeatSmoothingTest hr x₀ v x)
            Integrable R ∧ ‖∫ x, R x‖ ≤
              C * M.toReal * N ^ 2 * ‖v‖ * (Icc (1 / 16 : ℝ) 16).indicator
                (fun _ => torusHeatKernel (r + A * (t - s)) (x₀ - y)) (N ^ 2 * (t - s)) := by
  filter_upwards [exists_norm_deriv_terminal_lagLocalizedCurvature_le_heat S] with C₀ h
  obtain ⟨hC₀, h⟩ := h
  refine ⟨hC₀, ?_⟩
  intro χ hχ hχ01 hSupp
  obtain ⟨A, C, hA, hC, hK⟩ := h hχ hχ01 hSupp
  refine ⟨A, C, hA, hC, ?_⟩
  intro κ T A₀ B hI hκ hT q hq M
  obtain ⟨hM, hD⟩ := hK hI hκ hT hq
  refine ⟨hM, ?_⟩
  intro ρ hρ ε N s t r hε hN hs ht hr x₀ y v R
  let D (x : Torus2) := deriv (fun b => lagLocalizedCovariantHeatKernel q ρ χ ε N b x s y) t
  let : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ _
  by_cases hband : N ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
  · have hu : 0 < t - s := by
      by_contra hn
      exact (by norm_num : ¬ (1 / 16 : ℝ) ≤ 0)
        (hband.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_gt hn)))
    have hst := sub_pos.1 hu
    have hFund := (show IsFundamentalSolOn _ _ q from hq)
    have hDiff := continuous_deriv_terminal_fundamentalSol hFund hs hst ht.2 y
    have hQ : Continuous (fun x : Torus2 => q s y t x) :=
      (Proofs.continuous_fundamentalSol_spatial_pair_lp hFund hs hst ht.2.le).comp
          ((continuous_const (y := y)).prodMk continuous_id)
    let u := t - s
    let w := rhoEps ρ ε u * χ (N ^ 2 * u)
    let dw := deriv (rhoEps ρ ε) u * χ (N ^ 2 * u) +
      rhoEps ρ ε u * (deriv χ (N ^ 2 * u) * N ^ 2)
    have hDc : Continuous D := by
      refine (((continuous_const (y := w)).smul hDiff).add
        ((continuous_const (y := dw)).smul hQ)).congr ?_
      intro x
      exact (hasDerivAt_terminal_lagLocalizedCurvature hq hρ hχ ε N hs hst ht.2 x y).deriv.symm
    have hR : Continuous R :=
      ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp hDc).clm_apply
        (torusHeatSmoothingTest hr x₀ v).continuous
    refine ⟨hR.integrable_of_hasCompactSupport (.of_compactSpace _), ?_⟩
    rw [indicator_of_mem hband]
    exact norm_integral_adjoint_torusHeatSmoothingTest_le hr
      (mul_pos (zero_lt_one.trans_le hA) hu) x₀ y v hDc
      (fun x => by simpa only [D, indicator_of_mem hband] using hD hρ hε hN hs ht x y)
  · have hz (x : Torus2) : D x = 0 := by
      have hx := hD hρ hε hN hs ht x y
      simpa only [D, indicator_of_notMem hband, mul_zero, norm_le_zero_iff] using hx
    have hR : R = 0 := by
      funext x
      change (D x).adjoint (torusHeatSmoothingTest hr x₀ v x) = 0
      rw [hz]
      simp
    simp only [hR, integrable_zero, Pi.zero_apply, integral_zero, norm_zero,
      indicator_of_notMem hband, mul_zero, le_refl, and_self]

private theorem exists_torusHeatKernel_le_div_of_lt_lag :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {d τ : ℝ}, 0 < d → d ≤ 1 → d < τ →
      ∀ z : Torus2, torusHeatKernel τ z ≤ D / d := by
  obtain ⟨D, hD, hBound⟩ := exists_torusHeatKernel_le_div_of_le_one
  refine ⟨D, hD, ?_⟩
  intro d τ hd hd₁ hdτ z
  have hGap := sub_pos.2 hdτ
  have hP : Continuous (fun y : Torus2 => torusHeatKernel (τ - d) (z - y)) :=
    (continuous_torusHeatKernel hGap).comp (continuous_const.sub continuous_id)
  calc torusHeatKernel τ z
      = ∫ y, torusHeatKernel d y * torusHeatKernel (τ - d) (z - y) := by
        rw [integral_torusHeatKernel_mul_sub hd hGap, show d + (τ - d) = τ by ring]
    _ ≤ ∫ y, (D / d) * torusHeatKernel (τ - d) (z - y) := by
      apply integral_mono
        (((continuous_torusHeatKernel hd).mul hP).integrable_of_hasCompactSupport
          (.of_compactSpace _))
        ((hP.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _))
      intro y
      exact mul_le_mul_of_nonneg_right (hBound hd hd₁ y) (torusHeatKernel_pos hGap _).le
    _ = D / d := by
      have hSym (y : Torus2) :
          torusHeatKernel (τ - d) (z - y) = torusHeatKernel (τ - d) (y - z) := by
        rw [← neg_sub y z, torusHeatKernel_neg hGap]
      simp_rw [integral_const_mul, hSym]
      rw [integral_sub_right_eq_self (fun y : Torus2 => torusHeatKernel (τ - d) y) z,
        integral_torusHeatKernel hGap, mul_one]

private theorem mem_terminalBand_time_of_scaled_mem {N s t : ℝ}
    (hN : 0 < N) (h : N ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16) :
    s ∈ Icc (t - 16 * (N ^ 2)⁻¹) (t - (N ^ 2)⁻¹ / 16) := by
  have hN₂ : 0 < N ^ 2 := pow_pos hN 2
  have hMul : (N ^ 2 * (t - s)) * (N ^ 2)⁻¹ = t - s := by
    rw [mul_comm (N ^ 2) (t - s), mul_inv_cancel_right₀ hN₂.ne']
  have hlo : (N ^ 2)⁻¹ / 16 ≤ t - s := by
    calc (N ^ 2)⁻¹ / 16 = (1 / 16 : ℝ) * (N ^ 2)⁻¹ := by ring
      _ ≤ (N ^ 2 * (t - s)) * (N ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right h.1 (inv_nonneg.2 hN₂.le)
      _ = _ := hMul
  have hhi := mul_le_mul_of_nonneg_right h.2 (inv_nonneg.2 hN₂.le)
  rw [hMul] at hhi
  exact ⟨by linarith only [hhi], by linarith only [hlo]⟩

private theorem lintegral_enorm_sq_le_heat_diagonal
    {E : Type*} [NormedAddCommGroup E] {F : Torus2 → E} {τ K : ℝ}
    (hτ : 0 < τ) (x : Torus2) (h : ∀ y, ‖F y‖ ≤ K * torusHeatKernel τ (x - y)) :
    (∫⁻ y, ‖F y‖ₑ ^ (2 : ℕ)) ≤ ENNReal.ofReal (K ^ 2 * torusHeatKernel (2 * τ) 0) := by
  have hP : Continuous (fun y => torusHeatKernel τ (x - y)) :=
    (continuous_torusHeatKernel hτ).comp (continuous_const.sub continuous_id)
  calc (∫⁻ y, ‖F y‖ₑ ^ (2 : ℕ))
      ≤ ∫⁻ y, ENNReal.ofReal ((K * torusHeatKernel τ (x - y)) ^ 2) := by
        refine lintegral_mono fun y => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (h y) 2)
    _ = ENNReal.ofReal (∫ y, (K * torusHeatKernel τ (x - y)) ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal
        (((hP.const_mul K).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
        (ae_of_all _ fun _ => sq_nonneg _)).symm
    _ = _ := by
      simp_rw [mul_pow]
      rw [integral_const_mul, Proofs.integral_torusHeatKernel_sub_sq hτ]

/-- Squaring a flat-tested heat majorant and integrating over its lag band
gives the smoothing gain, uniformly in the heat broadening constant. -/
theorem exists_const_lintegral_enorm_sq_terminalBand_le_of_heat :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type*} [NormedAddCommGroup E]
      {b : ℝ≥0} {A F N r : ℝ}, (b : ℝ) ≤ 1 → 1 ≤ A → 0 < N → 0 < r → r ≤ 1 →
      ∀ (x₀ : Torus2) (H : ℝ × Torus2 → E),
      (∀ s ∈ Ioc (0 : ℝ) (b : ℝ), ∀ y : Torus2,
        ‖H (s, y)‖ ≤ F * (Icc (1 / 16 : ℝ) 16).indicator
          (fun _ => torusHeatKernel (r + A * (b - s)) (x₀ - y)) (N ^ 2 * (b - s))) →
      (∫⁻ z, ‖cylindricalTimeWindow b H z‖ₑ ^ (2 : ℕ)) ≤
        ENNReal.ofReal (C * F ^ 2 * min 1 (N ^ 2 * r)⁻¹) := by
  obtain ⟨D, hD, hDiag⟩ := exists_torusHeatKernel_le_div_of_lt_lag
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  refine ⟨256 * D, by positivity, ?_⟩
  intro E _ b A F N r hb₁ hA hN hr hr₁ x₀ H hH
  let R := cylindricalTimeWindow b H
  change (∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ)) ≤ _
  let scale := min (1 : ℝ) (N ^ 2 * r)⁻¹
  let E := F ^ 2 * (16 * D * N ^ 2 * scale)
  let lo := (b : ℝ) - 16 * (N ^ 2)⁻¹
  let hi := (b : ℝ) - (N ^ 2)⁻¹ / 16
  have hN₂ : 0 < N ^ 2 := pow_pos hN 2
  have hE : 0 ≤ E := by
    dsimp only [E, scale]
    positivity
  have hSlice (s : ℝ) : (∫⁻ y, ‖R (s, y)‖ₑ ^ (2 : ℕ)) ≤
      (Icc lo hi).indicator (fun _ => ENNReal.ofReal E) s := by
    by_cases hs : s ∈ Ioc (0 : ℝ) b
    · have hRow (y : Torus2) : R (s, y) = H (s, y) := by
        exact indicator_of_mem (show (s, y) ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) from hs) _
      let u := (b : ℝ) - s
      by_cases hband : N ^ 2 * u ∈ Icc (1 / 16 : ℝ) 16
      · rw [indicator_of_mem (mem_terminalBand_time_of_scaled_mem hN hband)]
        have hu : 0 < u := by
          by_contra hn
          exact (by norm_num : ¬ (1 / 16 : ℝ) ≤ 0)
            (hband.1.trans (mul_nonpos_of_nonneg_of_nonpos hN₂.le (le_of_not_gt hn)))
        have hu₁ : u ≤ 1 := by dsimp only [u]; linarith only [hs.1, hb₁]
        have hAu : u ≤ A * u := by simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right hA hu.le)
        let τ := r + A * u
        let d := max r u
        have hτ : 0 < τ := by dsimp only [τ]; positivity
        have hd : 0 < d := hr.trans_le (le_max_left _ _)
        have hd₁ : d ≤ 1 := max_le hr₁ hu₁
        have hdτ : d < 2 * τ := max_lt_iff.mpr
          ⟨by dsimp only [τ]; linarith only [hr, hu, hAu],
           by dsimp only [τ]; linarith only [hr, hu, hAu]⟩
        have hInv : u⁻¹ ≤ 16 * N ^ 2 := by
          rw [← one_div, div_le_iff₀ hu]
          have hl := hband.1
          nlinarith only [hl]
        have hScale : 16 * N ^ 2 * (N ^ 2 * r)⁻¹ = 16 * r⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_assoc 16, mul_inv_cancel₀ hN₂.ne', mul_one]
        have hInvd : d⁻¹ ≤ (16 * N ^ 2) * scale := by
          dsimp only [scale]
          rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 16 * N ^ 2), mul_one, hScale]
          exact le_min ((inv_anti₀ hu (le_max_right r u)).trans hInv)
            ((inv_anti₀ hr (le_max_left r u)).trans
              (le_mul_of_one_le_left (inv_nonneg.2 hr.le) (by norm_num)))
        have hPoint (y : Torus2) : ‖R (s, y)‖ ≤ F * torusHeatKernel τ (x₀ - y) := by
          rw [hRow]
          simpa only [τ, u, indicator_of_mem hband] using
            hH s hs y
        refine (lintegral_enorm_sq_le_heat_diagonal hτ x₀ hPoint).trans ?_
        apply ENNReal.ofReal_le_ofReal
        refine mul_le_mul_of_nonneg_left ((hDiag hd hd₁ hdτ 0).trans ?_) (sq_nonneg _)
        rw [div_eq_mul_inv]
        calc D * d⁻¹ ≤ D * ((16 * N ^ 2) * scale) := mul_le_mul_of_nonneg_left hInvd hD₀.le
          _ = _ := by ring
      · have hz (y : Torus2) : R (s, y) = 0 := by
          rw [hRow]
          simpa only [u, indicator_of_notMem hband, mul_zero, norm_le_zero_iff] using
            hH s hs y
        simp only [hz, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero]
        exact zero_le
    · have hz (y : Torus2) : R (s, y) = 0 :=
        indicator_of_notMem
          (show (s, y) ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) from hs) _
      simp only [hz, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero]
      exact zero_le
  rw [Measure.volume_eq_prod]
  refine (lintegral_prod_le (fun z : ℝ × Torus2 => ‖R z‖ₑ ^ (2 : ℕ))).trans ?_
  refine (lintegral_mono hSlice).trans ?_
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, mul_comm]
  have hWidth₀ : 0 ≤ hi - lo := by
    dsimp only [hi, lo]
    linarith only [inv_nonneg.2 hN₂.le]
  have hWidth : hi - lo ≤ 16 * (N ^ 2)⁻¹ := by
    dsimp only [hi, lo]
    linarith only [inv_nonneg.2 hN₂.le]
  rw [← ENNReal.ofReal_mul hWidth₀]
  apply ENNReal.ofReal_le_ofReal
  calc (hi - lo) * E ≤ (16 * (N ^ 2)⁻¹) * E := mul_le_mul_of_nonneg_right hWidth hE
    _ = _ := by
      dsimp only [E, scale]
      field_simp [hN.ne']
      ring

/-- Internal (TeX L11564–11572). The actual flat-tested terminal derivative row on
`(0,b]` has squared time-space mass of order `N⁴ min(1, (N² r)⁻¹)`. The positive lag
cutoff and its time-width gain are both retained. -/
theorem exists_lintegral_enorm_sq_tested_terminal_lagLocalizedCurvature_deriv_le
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∃ C : ℝ, 0 < C ∧
        ∀ {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket T B q →
        let M := gronwallPertLoss S C₀ T B 2
        M ≠ ⊤ ∧ ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass →
          ∀ {ε N r : ℝ} {b : ℝ≥0}, 0 < ε → 0 < N → (b : ℝ) ∈ Ioo 0 T →
          ∀ (hr : 0 < r), r ≤ 1 → ∀ (x₀ : Torus2) (v : OneFormVal 𝔤),
            let R := cylindricalTimeWindow b (fun z => ∫ x : Torus2,
              (deriv (fun t => lagLocalizedCovariantHeatKernel q ρ χ ε N t x z.1 z.2)
                (b : ℝ)).adjoint (torusHeatSmoothingTest hr x₀ v x))
            (∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ)) ≤
              ENNReal.ofReal (C * M.toReal ^ 2 * N ^ 4 * ‖v‖ ^ 2 * min 1 (N ^ 2 * r)⁻¹) := by
  obtain ⟨D, hD, hMass⟩ := exists_const_lintegral_enorm_sq_terminalBand_le_of_heat
  filter_upwards [exists_norm_tested_terminal_lagLocalizedCurvature_deriv_le_heat S] with C₀ h
  obtain ⟨hC₀, h⟩ := h
  refine ⟨hC₀, ?_⟩
  intro χ hχ hχ01 hSupp
  obtain ⟨A, C, hA, hC, hCore⟩ := h hχ hχ01 hSupp
  refine ⟨D * C ^ 2, by positivity, ?_⟩
  intro κ T a₀ B hI hκ hT q hq M
  obtain ⟨hM, hTest⟩ := hCore hI hκ hT hq
  refine ⟨hM, ?_⟩
  intro ρ hρ ε N r b hε hN hb hr hr₁ x₀ v R
  let F := C * M.toReal * N ^ 2 * ‖v‖
  refine (hMass (b := b) (F := F) (hb.2.le.trans hT) hA hN hr hr₁ x₀
    (fun z => ∫ x : Torus2,
      (deriv (fun t => lagLocalizedCovariantHeatKernel q ρ χ ε N t x z.1 z.2)
        (b : ℝ)).adjoint (torusHeatSmoothingTest hr x₀ v x))
    (fun s hs y => (hTest hρ hε hN hs.1 hb hr x₀ y v).2)).trans_eq ?_
  congr 1
  dsimp only [F]
  ring


/-- The terminal derivative vanishes wherever the lag lies outside the closed band. -/
theorem deriv_terminal_lagLocalized_eq_zero_of_not_mem
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) {χ : ℝ → ℝ}
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ρ : ℝ → ℝ) (ε N s t : ℝ) (x y : Torus2) (h : N ^ 2 * (t - s) ∉ Icc (1 / 16 : ℝ) 16) :
    deriv (fun v => lagLocalizedCovariantHeatKernel q ρ χ ε N v x s y) t = 0 := by
  have hOpen : IsOpen ((fun v : ℝ => N ^ 2 * (v - s)) ⁻¹' (Icc (1 / 16 : ℝ) 16)ᶜ) :=
    isClosed_Icc.isOpen_compl.preimage (continuous_const.mul (continuous_id.sub continuous_const))
  have hz : (fun v => lagLocalizedCovariantHeatKernel q ρ χ ε N v x s y) =ᶠ[𝓝 t]
      fun _ => (0 : E →L[ℝ] E) := by
    filter_upwards [hOpen.mem_nhds h] with v hv
    exact lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem q hSupp ρ ε N v x s y hv
  rw [hz.deriv_eq, deriv_const]

private theorem differentiableAt_terminal_fundamentalSol
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hq : IsFundamentalSolOn L T q)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < T) (x y : Torus2) :
    DifferentiableAt ℝ (fun r => q s y r x) t := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  let g (r : ℝ) : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) := (s, η, r, ξ)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_const.prodMk (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  have h := hq.1.comp (s := Ioo s T) hg.contDiffOn (fun r hr => ⟨hs, hr.1, hr.2.le⟩)
  exact (h.differentiableOn (by simp)).differentiableAt (Ioo_mem_nhds hst ht)

private theorem continuousOn_rawAndDeriv_terminal_fundamentalSol
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : ℝ → (Torus2 → E) → Torus2 → E} {T : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hq : IsFundamentalSolOn A T q) :
    let U : Set (ℝ × Torus2 × ℝ × Torus2) :=
      {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 < T}
    ContinuousOn (fun p => q p.1 p.2.1 p.2.2.1 p.2.2.2) U ∧
    ContinuousOn (fun p => deriv (fun t => q p.1 p.2.1 t p.2.2.2) p.2.2.1) U := by
  intro U
  let X := Fin 2 → ℝ
  let L (p : ℝ × X × ℝ × X) := q p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2)
  let π : (ℝ × X × ℝ × X) → (ℝ × Torus2 × ℝ × Torus2) :=
    Prod.map id (Prod.map torusProj (Prod.map id torusProj))
  have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap
    (torusProj_isOpenQuotientMap.prodMap
      (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap))
  have hTime : Continuous (fun p : ℝ × X × ℝ × X => p.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hU : IsOpen (π ⁻¹' U) := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst hTime).inter (isOpen_lt hTime continuous_const))
  have hL : ContDiffOn ℝ (⊤ : ℕ∞) L (π ⁻¹' U) :=
    hq.1.mono fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.le⟩
  have hDesc {f : (ℝ × Torus2 × ℝ × Torus2) → (E →L[ℝ] E)}
      (hf : ContinuousOn (f ∘ π) (π ⁻¹' U)) : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hπ.restrictPreimage U).continuous_comp_iff.1
      (continuousOn_iff_continuous_domRestrict.mp hf)
  refine ⟨hDesc hL.continuousOn, hDesc ?_⟩
  let e : ℝ × X × ℝ × X := (0, 0, 1, 0)
  have hd := (hL.fderiv_of_isOpen hU (m := (0 : ℕ∞)) (by simp)).continuousOn
  refine ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) e).continuous
    |>.comp_continuousOn hd).congr ?_
  intro p hp
  have hline : HasDerivAt (fun t : ℝ => (p.1, p.2.1, t, p.2.2.2)) e p.2.2.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)))
  exact ((hL.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt p.2.2.1 hline |>.deriv

private theorem continuousOn_deriv_terminal_lagLocalizedKernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hq : IsFundamentalSolOn L T q) {ρ χ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) (ε N : ℝ) :
    ContinuousOn (fun p : ℝ × Torus2 × ℝ × Torus2 =>
      deriv (fun t => lagLocalizedCovariantHeatKernel q ρ χ ε N t p.2.2.2 p.1 p.2.1) p.2.2.1)
      {p | 0 < p.1 ∧ p.2.2.1 < T} := by
  let P := ℝ × Torus2 × ℝ × Torus2
  let u (p : P) := p.2.2.1 - p.1
  let A : Set P := {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 < T}
  let Z : Set P := {p | N ^ 2 * u p ∉ Icc (1 / 16 : ℝ) 16}
  let D (p : P) :=
    deriv (fun t => lagLocalizedCovariantHeatKernel q ρ χ ε N t p.2.2.2 p.1 p.2.1) p.2.2.1
  have hTime : Continuous (fun p : P => p.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hu : Continuous u := hTime.sub continuous_fst
  have hA : IsOpen A := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst hTime).inter (isOpen_lt hTime continuous_const))
  have hZ : IsOpen Z := isClosed_Icc.isOpen_compl.preimage (continuous_const.mul hu)
  have hρc : ContDiff ℝ (⊤ : ℕ∞) (rhoEps ρ ε) :=
    hρ.1.comp (contDiff_const.mul contDiff_id)
  have huN : Continuous (fun p => N ^ 2 * u p) := continuous_const.mul hu
  have hχu := hχ.continuous.comp huN
  have hρu := hρc.continuous.comp hu
  have hDρ := (contDiff_infty_iff_deriv.1 hρc).2.continuous.comp hu
  have hDχ := (contDiff_infty_iff_deriv.1 hχ).2.continuous.comp huN
  obtain ⟨hQ, hQ'⟩ := continuousOn_rawAndDeriv_terminal_fundamentalSol hq
  have hw : Continuous (fun p => rhoEps ρ ε (u p) * χ (N ^ 2 * u p)) := hρu.mul hχu
  have hdw : Continuous (fun p => deriv (rhoEps ρ ε) (u p) * χ (N ^ 2 * u p) +
      rhoEps ρ ε (u p) * (deriv χ (N ^ 2 * u p) * N ^ 2)) :=
    (hDρ.mul hχu).add (hρu.mul (hDχ.mul (continuous_const (y := N ^ 2))))
  have hDA : ContinuousOn D A := by
    refine ((hw.continuousOn.smul hQ').add (hdw.continuousOn.smul hQ)).congr ?_
    intro p hp
    exact (hasDerivAt_terminal_lagLocalizedCovariantHeatKernel q hρ hχ ε N p.2.2.2 p.2.1
      (differentiableAt_terminal_fundamentalSol hq hp.1 hp.2.1 hp.2.2
        p.2.2.2 p.2.1).hasDerivAt).deriv
  have hDZ : ContinuousOn D Z := continuousOn_const.congr fun p hp =>
    deriv_terminal_lagLocalized_eq_zero_of_not_mem q hSupp ρ ε N p.1 p.2.2.1 p.2.2.2 p.2.1 hp
  change ContinuousOn D _
  refine (hDA.union_of_isOpen hDZ hA hZ).mono fun p hp => ?_
  by_cases h : p.1 < p.2.2.1
  · exact Or.inl ⟨hp.1, h, hp.2⟩
  · right
    intro hp'
    exact (by norm_num : ¬ (1 / 16 : ℝ) ≤ 0)
      (hp'.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (sub_nonpos.2 (le_of_not_gt h))))

private theorem stronglyMeasurable_cylindricalTimeWindow_integral
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [SecondCountableTopology Y] {H : ℝ≥0} {F : (ℝ × Torus2) × Torus2 → Y}
    (hF : ContinuousOn F ((Prod.fst ∘ Prod.fst) ⁻¹' Ioc (0 : ℝ) (H : ℝ))) :
    StronglyMeasurable (cylindricalTimeWindow H (fun z => ∫ x, F (z, x))) := by
  classical
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let U : Set ((ℝ × Torus2) × Torus2) := (Prod.fst ∘ Prod.fst) ⁻¹' Ioc (0 : ℝ) (H : ℝ)
  have hU : MeasurableSet U := measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst)
  have hG : Measurable (U.indicator F) := hF.measurable_piecewise continuousOn_const hU
  have hEq : cylindricalTimeWindow H (fun z => ∫ x, F (z, x)) =
      fun z => ∫ x, U.indicator F (z, x) := by
    funext z
    by_cases hz : z.1 ∈ Ioc (0 : ℝ) (H : ℝ)
    · rw [cylindricalTimeWindow, indicator_of_mem
        (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ) from hz)]
      apply integral_congr_ae
      exact ae_of_all _ fun x => (indicator_of_mem (show (z, x) ∈ U from hz) _).symm
    · rw [cylindricalTimeWindow, indicator_of_notMem
        (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ) from hz)]
      rw [← integral_zero Torus2 Y]
      apply integral_congr_ae
      exact ae_of_all _ fun x => (indicator_of_notMem (show (z, x) ∉ U from hz) _).symm
  rw [hEq]
  exact hG.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Torus2))

private theorem continuousOn_uncurried_terminalDerivative
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hq : IsFundamentalSolOn L T q) {ρ χ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) (ε N : ℝ)
    (b H : ℝ≥0) (hb : (b : ℝ) < T) :
    ContinuousOn (fun p : (ℝ × Torus2) × Torus2 =>
      deriv (fun t => lagLocalizedCovariantHeatKernel q ρ χ ε N t p.2 p.1.1 p.1.2) (b : ℝ))
      ((Prod.fst ∘ Prod.fst) ⁻¹' Ioc (0 : ℝ) (H : ℝ)) := by
  let U : Set ((ℝ × Torus2) × Torus2) := (Prod.fst ∘ Prod.fst) ⁻¹' Ioc (0 : ℝ) (H : ℝ)
  let W : Set (ℝ × Torus2 × ℝ × Torus2) := {p | 0 < p.1 ∧ p.2.2.1 < T}
  let J (p : (ℝ × Torus2) × Torus2) := (p.1.1, p.1.2, (b : ℝ), p.2)
  have hJ : Continuous J := (continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
  have hJU : ContinuousOn J U := hJ.continuousOn
  have hMap : MapsTo J U W := fun _ hp => ⟨hp.1, hb⟩
  have hD := continuousOn_deriv_terminal_lagLocalizedKernel hq hρ hχ hSupp ε N
  have hComp := hD.comp hJU hMap
  exact hComp

private theorem stronglyMeasurable_windowed_adjoint_integral
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [SecondCountableTopology Y] {H : ℝ≥0} {F : (ℝ × Torus2) × Torus2 → Y →L[ℝ] Y}
    (hF : ContinuousOn F ((Prod.fst ∘ Prod.fst) ⁻¹' Ioc (0 : ℝ) (H : ℝ)))
    (φ : C(Torus2, Y)) :
    StronglyMeasurable (cylindricalTimeWindow H (fun z => ∫ x, (F (z, x)).adjoint (φ x))) := by
  exact stronglyMeasurable_cylindricalTimeWindow_integral (H := H)
    (((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_continuousOn hF).clm_apply
      (φ.continuous.comp continuous_snd).continuousOn)

/-- A tested terminal derivative with finite squared mass on a fixed noise
horizon gives a row in the cylindrical closure with the same norm bound. -/
theorem exists_closed_tested_terminal_deriv_of_lintegral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hq : IsFundamentalSolOn L T q) {ρ χ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) (ε N : ℝ)
    (b H : ℝ≥0) (hb : (b : ℝ) < T) (φ : C(Torus2, E)) {U : ℝ} (hU : 0 ≤ U) :
    let R := cylindricalTimeWindow H (fun z => ∫ x : Torus2,
      (deriv (fun t => lagLocalizedCovariantHeatKernel q ρ χ ε N t x z.1 z.2)
        (b : ℝ)).adjoint (φ x))
    (∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ)) ≤ ENNReal.ofReal U →
      ∃ G : cylindricalIntervalClosure E,
        (G : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume] R ∧ ‖G‖ ^ 2 ≤ U := by
  intro R hSq
  let μ : Measure (ℝ × Torus2) := volume
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hR : AEStronglyMeasurable R μ :=
    (stronglyMeasurable_windowed_adjoint_integral
      (continuousOn_uncurried_terminalDerivative hq hρ hχ hSupp ε N b H hb) φ).aestronglyMeasurable
  have hExp : (∫⁻ z, ‖R z‖ₑ ^ (2 : ℝ)) = ∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ) :=
    lintegral_congr fun z => by exact_mod_cast ENNReal.rpow_natCast ‖R z‖ₑ 2
  have hRnorm : eLpNorm R 2 μ = (∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hR,
      ENNReal.toReal_ofNat, hExp]
  have hLp : MemLp R 2 μ := by
    change eLpNorm R 2 μ < ∞
    rw [hRnorm]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSq)
  have hSupport (z : ℝ × Torus2) (hz : z.1 ∉ Ioc (0 : ℝ) (H : ℝ)) : R z = 0 :=
    indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ) from hz) _
  let G : cylindricalIntervalClosure E :=
    ⟨hLp.toLp R, mem_cylindricalIntervalClosure_of_memLp_slab (H : ℝ) hLp hSupport⟩
  refine ⟨G, hLp.coeFn_toLp, ?_⟩
  change ‖hLp.toLp R‖ ^ 2 ≤ U
  apply (ENNReal.ofReal_le_ofReal_iff hU).1
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.enorm_def,
    eLpNorm_congr_ae hLp.coeFn_toLp, hRnorm, ← ENNReal.rpow_mul_natCast,
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
  exact hSq

/-- Internal (TeX L11564–11572). The actual flat-tested terminal derivative row belongs
to the original cylindrical closure, on every fixed noise horizon extending its terminal
time. Its squared closure norm has the deterministic lag-band bound. -/
theorem exists_closed_tested_terminal_lagLocalizedCurvature_deriv (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∃ C : ℝ, 0 < C ∧
        ∀ {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket T B q →
        let M := gronwallPertLoss S C₀ T B 2
        M ≠ ⊤ ∧ ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass →
          ∀ {ε N r : ℝ} {b H : ℝ≥0}, 0 < ε → 0 < N → (b : ℝ) ∈ Ioo 0 T → b ≤ H →
          ∀ (hr : 0 < r), r ≤ 1 → ∀ (x₀ : Torus2) (v : OneFormVal 𝔤),
            let R := cylindricalTimeWindow H (fun z => ∫ x : Torus2,
              (deriv (fun t => lagLocalizedCovariantHeatKernel q ρ χ ε N t x z.1 z.2)
                (b : ℝ)).adjoint (torusHeatSmoothingTest hr x₀ v x))
            ∃ G : cylindricalIntervalClosure (OneFormVal 𝔤),
              (G : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume] R ∧
              ‖G‖ ^ 2 ≤ C * M.toReal ^ 2 * N ^ 4 * ‖v‖ ^ 2 * min 1 (N ^ 2 * r)⁻¹ := by
  filter_upwards [exists_lintegral_enorm_sq_tested_terminal_lagLocalizedCurvature_deriv_le S]
    with C₀ h
  obtain ⟨hC₀, h⟩ := h
  refine ⟨hC₀, ?_⟩
  intro χ hχ hχ01 hSupp
  obtain ⟨C, hC, hMass⟩ := h hχ hχ01 hSupp
  refine ⟨C, hC, ?_⟩
  intro κ T A₀ B hI hκ hT q hq M
  obtain ⟨hM, hBound⟩ := hMass hI hκ hT hq
  refine ⟨hM, ?_⟩
  intro ρ hρ ε N r b H hε hN hb hH hr hr₁ x₀ v R
  let F (z : ℝ × Torus2) := ∫ x : Torus2,
    (deriv (fun t => lagLocalizedCovariantHeatKernel q ρ χ ε N t x z.1 z.2)
      (b : ℝ)).adjoint (torusHeatSmoothingTest hr x₀ v x)
  have hWindow : R = cylindricalTimeWindow b F := by
    funext z
    change cylindricalTimeWindow H F z = cylindricalTimeWindow b F z
    unfold cylindricalTimeWindow
    by_cases hz : z.1 ∈ Ioc (0 : ℝ) (b : ℝ)
    · have hzH : z.1 ∈ Ioc (0 : ℝ) (H : ℝ) := ⟨hz.1, hz.2.trans (NNReal.coe_le_coe.2 hH)⟩
      simp only [indicator_of_mem
        (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) from hz),
        indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ) from hzH)]
    rw [indicator_of_notMem
      (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) from hz)]
    by_cases hzH : z.1 ∈ Ioc (0 : ℝ) (H : ℝ)
    · have hzb : (b : ℝ) < z.1 := lt_of_not_ge fun h => hz ⟨hzH.1, h⟩
      rw [indicator_of_mem
        (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ) from hzH)]
      have hOut : N ^ 2 * ((b : ℝ) - z.1) ∉ Icc (1 / 16 : ℝ) 16 := fun h =>
        (by norm_num : ¬ (1 / 16 : ℝ) ≤ 0)
          (h.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.2 hzb.le)))
      have hZero (x : Torus2) :=
        deriv_terminal_lagLocalized_eq_zero_of_not_mem q hSupp ρ ε N z.1 b x z.2 hOut
      simp only [F, hZero, map_zero, zero_apply, integral_zero]
    · exact indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ) from hzH) _
  let U := C * M.toReal ^ 2 * N ^ 4 * ‖v‖ ^ 2 * min 1 (N ^ 2 * r)⁻¹
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hSq : (∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ)) ≤ ENNReal.ofReal U := by
    rw [hWindow]
    exact hBound hρ hε hN hb hr hr₁ x₀ v
  exact exists_closed_tested_terminal_deriv_of_lintegral
    (show IsFundamentalSolOn _ _ q from hq) hρ hχ hSupp ε N b H hb.2
    (torusHeatSmoothingTest hr x₀ v) hU hSq

/-- Internal. On the fixed original noise horizon, each tested lag band is differentiable
at positive interior terminal times. Its derivative is the spatial test of the actual
kernel derivative. The zero extension covers the diagonal in the original source time. -/
theorem hasDerivAt_tested_terminal_lagLocalizedKernel
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
    (hq : IsFundamentalSolOn L T q) {ρ χ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) (ε N : ℝ)
    (H : ℝ≥0) (φ : C(Torus2, Y)) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (z : ℝ × Torus2) :
    HasDerivAt (fun τ => cylindricalTimeWindow H (fun w => ∫ x : Torus2,
      (lagLocalizedCovariantHeatKernel q ρ χ ε N τ x w.1 w.2).adjoint (φ x)) z)
      (cylindricalTimeWindow H (fun w => ∫ x : Torus2,
        (deriv (fun τ => lagLocalizedCovariantHeatKernel q ρ χ ε N τ x w.1 w.2) t).adjoint
          (φ x)) z) t := by
  let : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  let J (τ : ℝ) (x : Torus2) := lagLocalizedCovariantHeatKernel q ρ χ ε N τ x z.1 z.2
  let F (τ : ℝ) (x : Torus2) := (J τ x).adjoint (φ x)
  let D (τ : ℝ) (x : Torus2) := (deriv (fun v => J v x) τ).adjoint (φ x)
  by_cases hz : z.1 ∈ Ioc (0 : ℝ) (H : ℝ)
  · simp only [cylindricalTimeWindow, indicator_of_mem
      (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ) from hz)]
    change HasDerivAt (fun τ => ∫ x, F τ x) (∫ x, D t x) t
    let lo := t / 2
    let hi := (t + T) / 2
    have hlo₀ : 0 < lo := half_pos ht.1
    have hlo : lo < t := half_lt_self ht.1
    have hhi : t < hi := by dsimp only [hi]; linarith only [ht.2]
    have hhiT : hi < T := by dsimp only [hi]; linarith only [ht.2]
    have hτ (r : ℝ) (hr : r ∈ Icc lo hi) : r ∈ Ioo 0 T :=
      ⟨hlo₀.trans_le hr.1, hr.2.trans_lt hhiT⟩
    let f (p : ℝ × Torus2) := (z.1, z.2, p.1, p.2)
    have hf : Continuous f := continuous_const.prodMk
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
    let U : Set (ℝ × Torus2) := Icc lo hi ×ˢ univ
    let W : Set (ℝ × Torus2 × ℝ × Torus2) := {p | 0 < p.1 ∧ p.2.2.1 < T}
    have hfU : ContinuousOn f U := hf.continuousOn
    have hMap : MapsTo f U W := fun _ hp => ⟨hz.1, (hτ _ hp.1).2⟩
    have hQ := continuousOn_deriv_terminal_lagLocalizedKernel hq hρ hχ hSupp ε N
    have hComp := hQ.comp hfU hMap
    have hQ' : ContinuousOn (fun p : ℝ × Torus2 => deriv (fun v => J v p.2) p.1)
        (Icc lo hi ×ˢ univ) := hComp
    have hD : ContinuousOn (fun p : ℝ × Torus2 => D p.1 p.2) (Icc lo hi ×ˢ univ) :=
      ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_continuousOn hQ').clm_apply
        (φ.continuous.comp continuous_snd).continuousOn
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hD
    have htI : t ∈ Icc lo hi := ⟨hlo.le, hhi.le⟩
    have hDt : Continuous (D t) := hD.comp_continuous
      ((continuous_const (y := t)).prodMk continuous_id) (fun _ => ⟨htI, mem_univ _⟩)
    have hOff (r : ℝ) (hr : r ≤ z.1) : N ^ 2 * (r - z.1) ∉ Icc (1 / 16 : ℝ) 16 := fun h =>
      (by norm_num : ¬ (1 / 16 : ℝ) ≤ 0)
        (h.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.2 hr)))
    have hF (r : ℝ) (hr : r ∈ Icc lo hi) : Continuous (F r) := by
      have hJ : Continuous (J r) := by
        by_cases hn : z.1 < r
        · have hQ : Continuous (fun x : Torus2 => q z.1 z.2 r x) :=
            (Proofs.continuous_fundamentalSol_spatial_pair_lp
              hq hz.1 hn (hτ r hr).2.le).comp
                ((continuous_const (y := z.2)).prodMk continuous_id)
          simp only [J, lagLocalizedCovariantHeatKernel]
          exact (continuous_const (y := rhoEps ρ ε (r - z.1) * χ (N ^ 2 * (r - z.1)))).smul hQ
        · exact (continuous_const (y := (0 : Y →L[ℝ] Y))).congr fun x =>
            (lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem q hSupp ρ ε N r x z.1 z.2
              (hOff r (le_of_not_gt hn))).symm
      exact ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp hJ).clm_apply φ.continuous
    have hDiff (x : Torus2) (r : ℝ) (hr : r ∈ Icc lo hi) :
        HasDerivAt (fun v => F v x) (D r x) r := by
      have hJ : DifferentiableAt ℝ (fun v => J v x) r := by
        by_cases hn : z.1 < r
        · have hRaw := differentiableAt_terminal_fundamentalSol hq hz.1 hn (hτ r hr).2 x z.2
          exact (hasDerivAt_terminal_lagLocalizedCovariantHeatKernel q hρ hχ ε N x z.2
            hRaw.hasDerivAt).differentiableAt
        · have hOpen : IsOpen ((fun v : ℝ => N ^ 2 * (v - z.1)) ⁻¹' (Icc (1 / 16 : ℝ) 16)ᶜ) :=
            isClosed_Icc.isOpen_compl.preimage
              (continuous_const.mul (continuous_id.sub continuous_const))
          have heq : (fun v => J v x) =ᶠ[𝓝 r] fun _ => (0 : Y →L[ℝ] Y) := by
            filter_upwards [hOpen.mem_nhds (hOff r (le_of_not_gt hn))] with v hv
            exact lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem q hSupp ρ ε N v x z.1 z.2 hv
          exact (differentiableAt_const _).congr_of_eventuallyEq heq
      let L : (Y →L[ℝ] Y) →L[ℝ] Y := (ContinuousLinearMap.apply ℝ Y (φ x)).comp
        (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
      exact L.hasFDerivAt.comp_hasDerivAt r hJ.hasDerivAt
    have hLocal : ∀ᶠ r in 𝓝 t, r ∈ Icc lo hi := Icc_mem_nhds hlo hhi
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Icc_mem_nhds hlo hhi)
      (hLocal.mono fun r hr => (hF r hr).aestronglyMeasurable)
      ((hF t htI).integrable_of_hasCompactSupport (.of_compactSpace _))
      hDt.aestronglyMeasurable (ae_of_all _ fun x r hr => hC (r, x) ⟨hr, mem_univ _⟩)
      (integrable_const C) (ae_of_all _ hDiff)).2
  · simp only [cylindricalTimeWindow, indicator_of_notMem
      (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ) from hz)]
    exact hasDerivAt_const t _

/-- Terminal differentiation of the tested curvature kernel on the fixed noise horizon. -/
theorem hasDerivAt_tested_terminal_lagLocalizedCurvature
    {S : YMHSetting n 𝔤 V} {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {ρ χ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) (ε N : ℝ)
    (H : ℝ≥0) (φ : C(Torus2, OneFormVal 𝔤)) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (z : ℝ × Torus2) :
    HasDerivAt (fun τ => cylindricalTimeWindow H (fun w => ∫ x : Torus2,
      (lagLocalizedCovariantHeatKernel q ρ χ ε N τ x w.1 w.2).adjoint (φ x)) z)
      (cylindricalTimeWindow H (fun w => ∫ x : Torus2,
        (deriv (fun τ => lagLocalizedCovariantHeatKernel q ρ χ ε N τ x w.1 w.2) t).adjoint
          (φ x)) z) t :=
  hasDerivAt_tested_terminal_lagLocalizedKernel (show IsFundamentalSolOn _ _ q from hq)
    hρ hχ hSupp ε N H φ ht z

/-- A uniformly bounded pointwise derivative on a finite-volume slab lifts to the
ambient quadratic mean, for the exact pointwise representatives. -/
theorem hasDerivAt_lp_of_finiteMeasure_representatives
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t C : ℝ} (ht : t ∈ Ioo 0 T) (hC : 0 ≤ C)
    {A : Set X} (hA : MeasurableSet A) (hμ : μ A ≠ ∞)
    {F : ℝ → Lp E 2 μ} {G : Lp E 2 μ} {R D : ℝ → X → E}
    (hF : ∀ u ∈ Ioo 0 T, F u =ᵐ[μ] R u) (hG : G =ᵐ[μ] D t)
    (hD : ∀ u ∈ Ioo 0 T, ∀ z, HasDerivAt (fun s => R s z) (D u z) u)
    (hBound : ∀ u ∈ Ioo 0 T, ∀ z, ‖D u z‖ ≤ C)
    (hZero : ∀ u ∈ Ioo 0 T, ∀ z ∉ A, R u z = 0 ∧ D u z = 0) :
    HasDerivAt F G t := by
  let l := 𝓝[≠] t
  have hIn : ∀ᶠ u in l, u ∈ Ioo 0 T :=
    nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht)
  have hNe : ∀ᶠ u in l, u ≠ t := by
    filter_upwards [self_mem_nhdsWithin (s := ({t} : Set ℝ)ᶜ) (a := t)] with u hu
    exact hu
  let Q (u : ℝ) (z : X) := slope (fun s => R s z) t u - D t z
  let g (u : ℝ) (z : X) := ‖Q u z‖ₑ ^ (2 : ℕ)
  let M := A.indicator (fun _ => ENNReal.ofReal ((2 * C) ^ 2))
  have hM : (∫⁻ z, M z ∂μ) ≠ ∞ := by
    change (∫⁻ z, A.indicator (fun _ => ENNReal.ofReal ((2 * C) ^ 2)) z ∂μ) ≠ ∞
    rw [lintegral_indicator_const hA]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ
  have hExact (u : ℝ) (hu : u ∈ Ioo 0 T) :
      (fun z => (slope F t u) z - G z) =ᵐ[μ] Q u := by
    have hSlope : (slope F t u : Lp E 2 μ) = (u - t)⁻¹ • (F u - F t) := slope_def_module F t u
    rw [hSlope]
    filter_upwards [Lp.coeFn_smul (u - t)⁻¹ (F u - F t), Lp.coeFn_sub (F u) (F t),
      hF u hu, hF t ht, hG] with z hsmul hsub hu ht htz
    change ((u - t)⁻¹ • (F u - F t) : Lp E 2 μ) z - G z =
      slope (fun s => R s z) t u - D t z
    rw [hsmul]
    change (u - t)⁻¹ • (F u - F t) z - G z = _
    rw [hsub]
    change (u - t)⁻¹ • ((F u) z - (F t) z) - G z = _
    rw [hu, ht, htz, slope_def_module]
  have hQ (u : ℝ) (hu : u ∈ Ioo 0 T) : AEStronglyMeasurable (Q u) μ :=
    ((Lp.aestronglyMeasurable (slope F t u)).sub (Lp.aestronglyMeasurable G)).congr
      (hExact u hu)
  have hSlope (u : ℝ) (hu : u ∈ Ioo 0 T) (hut : u ≠ t) (z : X) :
      ‖slope (fun s => R s z) t u‖ ≤ C := by
    have h := (convex_Ioo (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hD s hs z).hasDerivWithinAt) (fun s hs => hBound s hs z) ht hu
    rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv]
    calc
      _ ≤ |u - t|⁻¹ * (C * |u - t|) :=
        mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using h) (by positivity)
      _ = C := by
        rw [mul_comm C, ← mul_assoc, inv_mul_cancel₀
          (abs_ne_zero.mpr (sub_ne_zero.mpr hut)), one_mul]
  have hlim : Tendsto (fun u => ∫⁻ z, g u z ∂μ) l (𝓝 0) := by
    rw [← lintegral_zero (α := X) (μ := μ)]
    apply tendsto_lintegral_filter_of_dominated_convergence' M ?_ ?_ hM ?_
    · filter_upwards [hIn] with u hu
      exact (hQ u hu).enorm.pow_const _
    · filter_upwards [hIn, hNe] with u hu hut
      refine ae_of_all _ fun z => ?_
      by_cases hz : z ∈ A
      · rw [show M z = ENNReal.ofReal ((2 * C) ^ 2) from indicator_of_mem hz _,
          ENNReal.ofReal_pow (by positivity)]
        refine pow_le_pow_left' (b := ENNReal.ofReal (2 * C)) ?_ 2
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        exact (norm_sub_le _ _).trans (by linarith [hSlope u hu hut z, hBound t ht z])
      · have hMzero : M z = 0 := indicator_of_notMem hz _
        have hQzero : Q u z = 0 := by
          simp only [Q, slope_def_module, (hZero u hu z hz).1, (hZero t ht z hz).1,
            (hZero t ht z hz).2, sub_self, smul_zero]
        simp only [g, hQzero, hMzero, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), le_refl]
    · refine ae_of_all _ fun z => ?_
      have hSlopeLim := (hD t ht z).tendsto_slope
      have hQlim : Tendsto (fun u => Q u z) l (𝓝 0) := by
        simpa only [Q, sub_self] using hSlopeLim.sub (tendsto_const_nhds (x := D t z))
      have hp (s : ℝ≥0∞) : s ^ (2 : ℝ) = s ^ (2 : ℕ) := by
        exact_mod_cast ENNReal.rpow_natCast s 2
      simpa only [g, hp, Function.comp_def, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto _).comp hQlim.enorm
  rw [hasDerivAt_iff_tendsto_slope, Lp.tendsto_Lp_iff_tendsto_eLpNorm' (slope F t) G]
  have hNorm : (fun u => eLpNorm (⇑(slope F t u) - ⇑G) 2 μ) =ᶠ[l]
      (fun u => (∫⁻ z, g u z ∂μ) ^ (1 / 2 : ℝ)) := by
    filter_upwards [hIn] with u hu
    change eLpNorm (fun z => (slope F t u) z - G z) 2 μ = _
    rw [eLpNorm_congr_ae (hExact u hu),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (hQ u hu),
      ENNReal.toReal_ofNat]
    congr 1
    exact lintegral_congr fun z => by exact_mod_cast ENNReal.rpow_natCast ‖Q u z‖ₑ 2
  have hRoot : Tendsto (fun u => (∫⁻ z, g u z ∂μ) ^ (1 / 2 : ℝ)) l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
      (((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hlim)
  exact hRoot.congr' hNorm.symm

/-- A flat heat test at a fixed positive smoothing time bounds the broad heat
row uniformly over all source-terminal lags in the actual band. -/
theorem exists_uniform_broad_heat_band_majorant {r N A : ℝ} (hr : 0 < r) (hA : 1 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, ∀ z : Torus2,
      (Icc (1 / 16 : ℝ) 16).indicator (fun _ => torusHeatKernel (r + A * u) z) (N ^ 2 * u)
        ≤ K := by
  obtain ⟨C, hC, hK⟩ := exists_torusHeatKernel_le_div_of_lt_lag
  let d := min 1 (r / 2)
  have hd : 0 < d := lt_min zero_lt_one (half_pos hr)
  have hdr : d < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hk : 0 ≤ C / d := div_nonneg (zero_le_one.trans hC) hd.le
  refine ⟨C / d, hk, ?_⟩
  intro u z
  by_cases hu : N ^ 2 * u ∈ Icc (1 / 16 : ℝ) 16
  · have hu₀ : 0 < u := by
      by_contra! hn
      exact (by norm_num : ¬ (1 / 16 : ℝ) ≤ 0)
        (hu.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn))
    rw [indicator_of_mem hu]
    apply hK hd hd₁ _ z
    exact hdr.trans_le (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hA) hu₀.le))
  · rwa [indicator_of_notMem hu]

/-- A terminal window can be extended if the row vanishes above its end. -/
theorem cylindricalTimeWindow_eq_of_zero_above
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b H : ℝ≥0} (hH : b ≤ H) {R : ℝ × Torus2 → E}
    (hZero : ∀ z : ℝ × Torus2, (b : ℝ) < z.1 → R z = 0) :
    cylindricalTimeWindow H R = cylindricalTimeWindow b R := by
  funext z
  unfold cylindricalTimeWindow
  by_cases hz : z.1 ∈ Ioc (0 : ℝ) (b : ℝ)
  · have hzH : z.1 ∈ Ioc (0 : ℝ) (H : ℝ) := ⟨hz.1, hz.2.trans (NNReal.coe_le_coe.2 hH)⟩
    simp only [indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) from hz),
      indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ) from hzH)]
  · rw [indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) from hz)]
    by_cases hzH : z.1 ∈ Ioc (0 : ℝ) (H : ℝ)
    · rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ) from hzH)]
      exact hZero z (lt_of_not_ge fun h => hz ⟨hzH.1, h⟩)
    · exact indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ) from hzH) _

private theorem cylindricalTimeWindow_tested_lagLocalizedCurvature_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) {χ : ℝ → ℝ}
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) (ρ : ℝ → ℝ) (ε N : ℝ)
    {b H : ℝ≥0} (hH : b ≤ H) (φ : C(Torus2, E)) :
    let R := fun z => ∫ x : Torus2,
      (lagLocalizedCovariantHeatKernel q ρ χ ε N (b : ℝ) x z.1 z.2).adjoint (φ x)
    cylindricalTimeWindow H R = cylindricalTimeWindow b R := by
  intro R
  apply cylindricalTimeWindow_eq_of_zero_above hH
  intro z hz
  have hOut : N ^ 2 * ((b : ℝ) - z.1) ∉ Icc (1 / 16 : ℝ) 16 := fun h =>
    (by norm_num : ¬ (1 / 16 : ℝ) ≤ 0)
      (h.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.2 hz.le)))
  simp only [R, lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem q hSupp ρ ε N b _ _ _ hOut,
    map_zero, zero_apply, integral_zero]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- Internal (TeX L11564–11572). For a fixed flat heat test and original Wiener
process, the actual tested lag-band integrands have the actual tested derivative
in ambient quadratic mean. Its Wiener integral is the quadratic-mean derivative
of the original tested Wiener integral, with the stated scale bound. -/
theorem exists_hasDerivAt_tested_terminal_lagLocalizedCurvature_sameWiener
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)] (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∃ C : ℝ, 0 < C ∧
        ∀ {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket T B q →
        let M := gronwallPertLoss S C₀ T B 2
        M ≠ ⊤ ∧ ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass →
          ∀ {ε N r : ℝ} {H : ℝ≥0}, 0 < ε → 0 < N → T ≤ (H : ℝ) →
          ∀ (hr : 0 < r), r ≤ 1 → ∀ (x₀ : Torus2) (v : OneFormVal 𝔤)
            (hW : IsCylindricalWiener 𝓕 P W),
            let R (u : ℝ) := cylindricalTimeWindow H (fun z => ∫ x : Torus2,
              (lagLocalizedCovariantHeatKernel q ρ χ ε N u x z.1 z.2).adjoint
                (torusHeatSmoothingTest hr x₀ v x))
            let D (u : ℝ) := cylindricalTimeWindow H (fun z => ∫ x : Torus2,
              (deriv (fun t => lagLocalizedCovariantHeatKernel q ρ χ ε N t x z.1 z.2) u).adjoint
                (torusHeatSmoothingTest hr x₀ v x))
            let μ : Measure (ℝ × Torus2) := volume
            ∃ F : ℝ → cylindricalIntervalClosure (OneFormVal 𝔤),
              (∀ u ∈ Ioo 0 T, (F u : Lp (OneFormVal 𝔤) 2 μ) =ᵐ[μ] R u) ∧
              ∀ b ∈ Ioo 0 T, ∃ G : cylindricalIntervalClosure (OneFormVal 𝔤),
                (G : Lp (OneFormVal 𝔤) 2 μ) =ᵐ[μ] D b ∧
                HasDerivAt (fun u => (F u : Lp (OneFormVal 𝔤) 2 μ))
                  (G : Lp (OneFormVal 𝔤) 2 μ) b ∧
                HasDerivAt (fun u => (hW.cylindricalIntegration (F u) : Lp ℝ 2 P))
                  (hW.cylindricalIntegration G : Lp ℝ 2 P) b ∧
                ‖G‖ ^ 2 ≤ C * M.toReal ^ 2 * N ^ 4 * ‖v‖ ^ 2 * min 1 (N ^ 2 * r)⁻¹ := by
  filter_upwards [exists_closed_tested_terminal_lagLocalizedCurvature_deriv S,
    exists_norm_tested_terminal_lagLocalizedCurvature_deriv_le_heat S] with C₀ hClosed hHeat
  obtain ⟨hC₀, hClosed⟩ := hClosed
  refine ⟨hC₀, ?_⟩
  intro χ hχ hχ01 hSupp
  obtain ⟨C, hC, hClosed⟩ := hClosed hχ hχ01 hSupp
  obtain ⟨A, K, hA, hK, hHeat⟩ := hHeat.2 hχ hχ01 hSupp
  refine ⟨C, hC, ?_⟩
  intro κ T A₀ B hI hκ hT q hq M
  obtain ⟨hM, hClosed⟩ := hClosed hI hκ hT hq
  obtain ⟨_, hHeat⟩ := hHeat hI hκ hT hq
  refine ⟨hM, ?_⟩
  intro ρ hρ ε N r H hε hN hH hr hr₁ x₀ v hW R D μ
  classical
  let Y := OneFormVal 𝔤
  let : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  let φ := torusHeatSmoothingTest hr x₀ v
  have hRows (u : Ioo (0 : ℝ) T) :
      ∃ G : cylindricalIntervalClosure Y, (G : Lp Y 2 μ) =ᵐ[μ] R u := by
    let b : ℝ≥0 := ⟨u, u.2.1.le⟩
    have hbT : (b : ℝ) ≤ T := u.2.2.le
    obtain ⟨_, G, _, _, _, _, _, _, hG, _⟩ :=
      hI.exists_tested_lagBandCurvature_sameWiener hκ hT hbT hq hρ hχ hχ01 hSupp ε hN hW φ
    have hbH : b ≤ H := NNReal.coe_le_coe.1 (hbT.trans hH)
    have hWin := cylindricalTimeWindow_tested_lagLocalizedCurvature_eq q hSupp ρ ε N hbH φ
    exact ⟨G, hG.trans (Eventually.of_forall fun z => (congrFun hWin z).symm)⟩
  choose f hf using hRows
  let F (u : ℝ) : cylindricalIntervalClosure Y := if hu : u ∈ Ioo 0 T then f ⟨u, hu⟩ else 0
  have hF (u : ℝ) (hu : u ∈ Ioo 0 T) : (F u : Lp Y 2 μ) =ᵐ[μ] R u := by
    simpa only [F, dite_eq_left hu] using hf ⟨u, hu⟩
  refine ⟨F, hF, ?_⟩
  intro b hb
  let bNN : ℝ≥0 := ⟨b, hb.1.le⟩
  have hbH : bNN ≤ H := NNReal.coe_le_coe.1 (hb.2.le.trans hH)
  obtain ⟨G, hG, hNorm⟩ := hClosed hρ hε hN (b := bNN) hb hbH hr hr₁ x₀ v
  let S₀ : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ)
  have hS₀ : MeasurableSet S₀ := measurableSet_Ioc.preimage measurable_fst
  have hS₀fin : μ S₀ ≠ ∞ := by
    have hProd : S₀ = Ioc (0 : ℝ) (H : ℝ) ×ˢ (univ : Set Torus2) := by
      ext z
      simp [S₀]
    change (volume : Measure (ℝ × Torus2)) S₀ ≠ ∞
    rw [hProd, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  obtain ⟨L, hL, hLBound⟩ := exists_uniform_broad_heat_band_majorant (N := N) hr hA
  let J := K * M.toReal * N ^ 2 * ‖v‖
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hJL : 0 ≤ J * L := mul_nonneg hJ hL
  have hZero (u : ℝ) (_ : u ∈ Ioo 0 T) (z : ℝ × Torus2) (hz : z ∉ S₀) :
      R u z = 0 ∧ D u z = 0 :=
    ⟨indicator_of_notMem hz _, indicator_of_notMem hz _⟩
  have hBound (u : ℝ) (hu : u ∈ Ioo 0 T) (z : ℝ × Torus2) : ‖D u z‖ ≤ J * L := by
    by_cases hz : z ∈ S₀
    · have hs : 0 < z.1 := (show z.1 ∈ Ioc (0 : ℝ) (H : ℝ) from hz).1
      change ‖(S₀.indicator _) z‖ ≤ _
      rw [indicator_of_mem hz]
      exact ((hHeat hρ hε hN hs hu hr x₀ z.2 v).2).trans
        (mul_le_mul_of_nonneg_left (hLBound (u - z.1) (x₀ - z.2)) hJ)
    · rw [(hZero u hu z hz).2, norm_zero]
      exact hJL
  have hDiff (u : ℝ) (hu : u ∈ Ioo 0 T) (z : ℝ × Torus2) :
      HasDerivAt (fun t => R t z) (D u z) u :=
    hasDerivAt_tested_terminal_lagLocalizedCurvature hq hρ hχ hSupp ε N H φ hu z
  have hDeriv : HasDerivAt (fun u => (F u : Lp Y 2 μ)) (G : Lp Y 2 μ) b :=
    hasDerivAt_lp_of_finiteMeasure_representatives hb hJL hS₀ hS₀fin hF hG hDiff hBound hZero
  refine ⟨G, hG, hDeriv, ?_, hNorm⟩
  exact hW.hasDerivAt_cylindricalIntegration_of_hasDerivAt hDeriv

end YangMillsGlobal
