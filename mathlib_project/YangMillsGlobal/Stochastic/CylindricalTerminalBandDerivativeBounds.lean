module

public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Stochastic.CylindricalTimeLocalization

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import YangMillsGlobal.Heat.CurvatureMidpointRestart
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.KernelSpaceTimeWords
import YangMillsGlobal.Heat.ParametrixGaussianConvolution
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.SharpDerivativeBandRows
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison

/-! # Terminal derivative estimate for the regulated curvature lag band -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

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

private theorem lagGaussian_le_scaled_torusHeatKernel {c A u : ℝ}
    (hA : 0 < A) (hu : 0 < u) (hcA : 1 ≤ 2 * c * A) (z : Torus2) :
    u⁻¹ * Real.exp (-(c * ‖z‖ ^ 2 / u)) ≤ 4 * Real.pi * A * torusHeatKernel (A * u) z := by
  have hAu := mul_pos hA hu
  have hx : ‖z‖ ^ 2 / (2 * (A * u)) ≤ c * ‖z‖ ^ 2 / u := by
    apply (div_le_div_iff₀ (by positivity) hu).2
    calc ‖z‖ ^ 2 * u = u * ‖z‖ ^ 2 := mul_comm _ _
      _ ≤ u * ((2 * c * A) * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hcA) hu.le
      _ = (c * ‖z‖ ^ 2) * (2 * (A * u)) := by ring
  have hExp : -(c * ‖z‖ ^ 2 / u) ≤ -(‖z‖ ^ 2) / (2 * (A * u)) := by
    rw [neg_div]
    exact neg_le_neg hx
  calc u⁻¹ * Real.exp (-(c * ‖z‖ ^ 2 / u))
      ≤ u⁻¹ * Real.exp (-(‖z‖ ^ 2) / (2 * (A * u))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (inv_nonneg.2 hu.le)
    _ = 4 * Real.pi * A *
        ((4 * Real.pi * (A * u))⁻¹ * Real.exp (-(‖z‖ ^ 2) / (2 * (A * u)))) := by
          have hScale : 4 * Real.pi * A * (4 * Real.pi * (A * u))⁻¹ = u⁻¹ := by
            rw [show 4 * Real.pi * (A * u) = (4 * Real.pi * A) * u by ring, mul_inv,
              ← mul_assoc, mul_inv_cancel₀ (by positivity : 4 * Real.pi * A ≠ 0), one_mul]
          exact (congrArg (fun b : ℝ => b * Real.exp (-(‖z‖ ^ 2) / (2 * (A * u))))
            hScale).symm.trans (mul_assoc _ _ _)
    _ ≤ 4 * Real.pi * A * torusHeatKernel (A * u) z :=
      mul_le_mul_of_nonneg_left (gaussian_le_torusHeatKernel hAu z) (by positivity)

private theorem exists_abs_deriv_lagBandCoefficient_le
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ01 : ∀ v ≥ 0, χ v ∈ Icc (0 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass →
      ∀ {ε N u : ℝ}, 0 < ε → 0 < N → 0 ≤ u → N ^ 2 * u ∈ Icc (1 / 16 : ℝ) 16 →
        |deriv (rhoEps ρ ε) u * χ (N ^ 2 * u) +
          rhoEps ρ ε u * (deriv χ (N ^ 2 * u) * N ^ 2)| ≤ C * N ^ 2 := by
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := deriv χ) (s := Icc (1 / 16 : ℝ) 16)
    (contDiff_infty_iff_deriv.1 hχ).2.continuous.continuousOn
  refine ⟨32 * (Nat.factorial 1000 : ℝ) + |D|, by positivity, ?_⟩
  intro ρ hρ ε N u hε hN hu hband
  have hχu := hχ01 (N ^ 2 * u) (mul_nonneg (sq_nonneg _) hu)
  have hρu := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) hu
  have hχ' : |deriv χ (N ^ 2 * u)| ≤ |D| := by
    have h := (hD (N ^ 2 * u) hband).trans (le_abs_self D)
    simpa only [Real.norm_eq_abs] using h
  calc
    _ ≤ |deriv (rhoEps ρ ε) u * χ (N ^ 2 * u)| +
          |rhoEps ρ ε u * (deriv χ (N ^ 2 * u) * N ^ 2)| := abs_add_le _ _
    _ = |deriv (rhoEps ρ ε) u| * χ (N ^ 2 * u) +
          rhoEps ρ ε u * (|deriv χ (N ^ 2 * u)| * N ^ 2) := by
      simp only [abs_mul, abs_of_nonneg hχu.1, abs_of_nonneg hρu.1,
        abs_of_nonneg (sq_nonneg N)]
    _ ≤ (32 * (Nat.factorial 1000 : ℝ) * N ^ 2) * 1 + 1 * (|D| * N ^ 2) := by
      exact add_le_add
        (mul_le_mul (abs_deriv_rhoEps_le_of_scaled_mem_Icc hρ hε hN hband) hχu.2 hχu.1
          (by positivity))
        (mul_le_mul hρu.2 (mul_le_mul_of_nonneg_right hχ' (sq_nonneg _)) (by positivity)
          zero_le_one)
    _ = _ := by ring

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


end YangMillsGlobal
