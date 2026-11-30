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

import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.KernelSpaceTimeWords
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.LocalTheory.SpaceTimeWordCalculus
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.CylindricalLagBandCoefficientBounds
import YangMillsGlobal.Stochastic.CylindricalTerminalBandDerivativeBounds

/-! # Terminal derivative of the regulated Higgs lag band -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem hasDerivAt_higgsKernel_terminalTime
    {S : YMHSetting n 𝔤 V} {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hK : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K)
    (hs : 0 < s) (hst : s < t) (ht : t < T) (x y : Torus2) :
    HasDerivAt (fun r => K s y r x)
      (Proofs.mixedKernelRow ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
        B K T [none] [] 0 s y t x) t := by
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  have hB' : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Ioc s T ×ˢ univ) :=
    hB.1.mono (fun _ p => ⟨⟨hs.trans p.1.1, p.1.2⟩, p.2⟩)
  have hP : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => K s y p.1 (torusProj p.2)) (Ioc s T ×ˢ univ) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    exact hK.1.comp (contDiff_const.prodMk (contDiff_const.prodMk
      (contDiff_fst.prodMk contDiff_snd))).contDiffOn
      (fun _ h => ⟨hs, h.1.1, h.1.2⟩)
  have hDiff : DifferentiableAt ℝ (fun r => K s y r x) t := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have h := hP.comp (s := Ioo s T) (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hr => ⟨⟨hr.1, hr.2.le⟩, mem_univ ξ⟩)
    exact (h.differentiableOn (by simp)).differentiableAt (Ioo_mem_nhds hst ht)
  have hEq : deriv (fun r => K s y r x) t =
      Proofs.mixedKernelRow act B K T [none] [] 0 s y t x := by
    apply ContinuousLinearMap.ext
    intro v
    have hColumn := (ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp_hasDerivAt t
      hDiff.hasDerivAt
    exact hColumn.deriv.symm.trans
      (Proofs.mixedKernelRow_terminalTime_apply_deriv act hs hst ht hB' y hP x v).symm
  exact hEq ▸ hDiff.hasDerivAt

/-- The terminal derivative of the actual regulated Higgs kernel is bounded
by a scaled heat kernel times (N^2) on the exact lag band (TeX L11564–11571). -/
theorem exists_norm_deriv_terminal_lagLocalizedHiggs_le_heat (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧
        ∀ {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 →
        ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K →
        let M := gronwallPertLoss S C₀ T B 2
        M ≠ ⊤ ∧ ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass →
          ∀ {ε N s t : ℝ}, 0 < ε → 0 < N → 0 < s → t ∈ Ioo 0 T →
          ∀ x y : Torus2,
            ‖deriv (fun v => lagLocalizedCovariantHeatKernel K ρ χ ε N v x s y) t‖ ≤
              C * M.toReal * N ^ 2 * (Icc (1 / 16 : ℝ) 16).indicator
                (fun _ => torusHeatKernel (A * (t - s)) (x - y)) (N ^ 2 * (t - s)) := by
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  filter_upwards [Proofs.exists_isCovHeatKernel_terminalSpaceTimeWord_gaussian
    S act S.ρStar_act S.inner_rhoStar_left] with C₀ h
  obtain ⟨hC₀, c, hc, hEst⟩ := h
  choose Cj hCj hWord using hEst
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
  let C := (16 * Cj 2 + D * Cj 0) * L
  have hL : 0 < L := by dsimp only [L]; positivity
  have hC : 0 < C := mul_pos
    (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (hCj 2)) (mul_nonneg hD (hCj 0).le)) hL
  refine ⟨A, C, hA₁, hC, ?_⟩
  intro κ T A₀ B hI hκ hT K hK M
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
      nlinarith only [hband.1]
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
        ‖Proofs.mixedKernelRow act B K T w [] 0 s y t x‖ ≤
          Cj j * M.toReal * (u ^ (-((j : ℝ) + 2) / 2) * g) := by
      have h := hWord j hI.1.2.1 hK hs hst ht.2.le hlu w hw y x
      simp only [Proofs.mixedLagGaussianBound, max_zero, Nat.add_zero, Nat.cast_zero, neg_zero,
        zero_div, Real.rpow_zero, one_mul, dist_eq_norm] at h
      let G := u ^ (-((j : ℝ) + 2) / 2) * g
      have hG : 0 ≤ G := mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _)
      have hCo : ENNReal.ofReal (Cj j * M.toReal * G) =
          ENNReal.ofReal (Cj j) * M * ENNReal.ofReal G := by
        rw [ENNReal.ofReal_mul (mul_nonneg (hCj j).le ENNReal.toReal_nonneg),
          ENNReal.ofReal_mul (hCj j).le, ENNReal.ofReal_toReal hM]
      apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
        (mul_nonneg (hCj j).le ENNReal.toReal_nonneg) hG)).1
      rw [ofReal_norm, hCo]
      refine h.trans ?_
      simpa only [mul_assoc] using
        mul_le_mul' (mul_le_mul' (le_refl (ENNReal.ofReal (Cj j))) (hLoss j hj))
          (le_refl (ENNReal.ofReal G))
    have h₀ : ‖K s y t x‖ ≤ Cj 0 * M.toReal * (L * H) := by
      have hBase : ‖K s y t x‖ ≤ Cj 0 * M.toReal * (u⁻¹ * g) := by
        have h := hRaw 0 (by norm_num) [] rfl
        rw [show (-(((0 : ℕ) : ℝ) + 2) / 2) = -1 by norm_num, Real.rpow_neg_one] at h
        exact h
      exact hBase.trans (mul_le_mul_of_nonneg_left hHeat
        (mul_nonneg (hCj 0).le ENNReal.toReal_nonneg))
    have hDeriv := hasDerivAt_higgsKernel_terminalTime hI.1.2.1 hK hs hst ht.2 x y
    have h₂ : ‖Proofs.mixedKernelRow act B K T [none] [] 0 s y t x‖ ≤
        Cj 2 * M.toReal * (16 * N ^ 2 * (L * H)) := by
      have h := hRaw 2 le_rfl [none] rfl
      rw [show (-(((2 : ℕ) : ℝ) + 2) / 2) = -(2 : ℝ) by norm_num,
        Real.rpow_neg hu.le, Real.rpow_two, pow_two, mul_inv, mul_assoc u⁻¹ u⁻¹ g] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hInv hHeat (mul_nonneg (inv_nonneg.2 hu.le) (Real.exp_nonneg _))
          (by positivity))
        (mul_nonneg (hCj 2).le ENNReal.toReal_nonneg))
    have hχu := hχ01 (N ^ 2 * u) (mul_nonneg (sq_nonneg N) hu.le)
    have hρu := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) hu.le
    have hw₀ : |rhoEps ρ ε u * χ (N ^ 2 * u)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg hρu.1 hχu.1)]
      simpa only [mul_one] using (mul_le_mul hρu.2 hχu.2 hχu.1
        (zero_le_one : (0 : ℝ) ≤ 1))
    have hw₁ := hCutoff hρ hε hN hu.le hband
    rw [(hasDerivAt_terminal_lagLocalizedCovariantHeatKernel K hρ hχ ε N x y hDeriv).deriv,
      indicator_of_mem hband]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ 1 * (Cj 2 * M.toReal * (16 * N ^ 2 * (L * H))) +
          (D * N ^ 2) * (Cj 0 * M.toReal * (L * H)) :=
        add_le_add (mul_le_mul hw₀ h₂ (norm_nonneg _) zero_le_one)
          (mul_le_mul hw₁ h₀ (norm_nonneg _) (mul_nonneg hD (sq_nonneg N)))
      _ = _ := by dsimp only [C, H, u]; ring
  · rw [indicator_of_notMem hband, mul_zero]
    have hOpen : IsOpen ((fun v : ℝ => N ^ 2 * (v - s)) ⁻¹' (Icc (1 / 16 : ℝ) 16)ᶜ) :=
      isClosed_Icc.isOpen_compl.preimage (continuous_const.mul (continuous_id.sub continuous_const))
    have hz : (fun v => lagLocalizedCovariantHeatKernel K ρ χ ε N v x s y) =ᶠ[𝓝 t]
        fun _ => (0 : V →L[ℝ] V) := by
      filter_upwards [hOpen.mem_nhds hband] with v hv
      exact lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N v x s y hv
    rw [hz.deriv_eq, deriv_const, norm_zero]

/-- Testing the actual regulated Higgs derivative against a flat heat
component adds the test lag to the dominating heat kernel. -/
theorem exists_norm_tested_terminal_lagLocalizedHiggs_deriv_le_heat (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧
        ∀ {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 →
        ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K →
        let M := gronwallPertLoss S C₀ T B 2
        M ≠ ⊤ ∧ ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass →
          ∀ {ε N s t r : ℝ}, 0 < ε → 0 < N → 0 < s → t ∈ Ioo 0 T →
          ∀ (hr : 0 < r) (x₀ y : Torus2) (v : V),
            let R := fun x =>
              (deriv (fun b => lagLocalizedCovariantHeatKernel K ρ χ ε N b x s y) t).adjoint
                (torusHeatSmoothingTest hr x₀ v x)
            Integrable R ∧ ‖∫ x, R x‖ ≤
              C * M.toReal * N ^ 2 * ‖v‖ * (Icc (1 / 16 : ℝ) 16).indicator
                (fun _ => torusHeatKernel (r + A * (t - s)) (x₀ - y)) (N ^ 2 * (t - s)) := by
  filter_upwards [exists_norm_deriv_terminal_lagLocalizedHiggs_le_heat S] with C₀ h
  obtain ⟨hC₀, h⟩ := h
  refine ⟨hC₀, ?_⟩
  intro χ hχ hχ01 hSupp
  obtain ⟨A, C, hA, hC, hK⟩ := h hχ hχ01 hSupp
  refine ⟨A, C, hA, hC, ?_⟩
  intro κ T A₀ B hI hκ hT K hKin M
  obtain ⟨hM, hD⟩ := hK hI hκ hT hKin
  refine ⟨hM, ?_⟩
  intro ρ hρ ε N s t r hε hN hs ht hr x₀ y v R
  let D (x : Torus2) := deriv (fun b => lagLocalizedCovariantHeatKernel K ρ χ ε N b x s y) t
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  by_cases hband : N ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
  · have hu : 0 < t - s := by
      by_contra hn
      exact (by norm_num : ¬ (1 / 16 : ℝ) ≤ 0)
        (hband.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_gt hn)))
    have hst := sub_pos.1 hu
    have hFund : IsFundamentalSolOn
        (fun t => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t)) T K := hKin
    have hDiff := continuous_deriv_terminal_fundamentalSol hFund hs hst ht.2 y
    have hQ : Continuous (fun x : Torus2 => K s y t x) :=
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
      have hDeriv := hasDerivAt_higgsKernel_terminalTime hI.1.2.1 hKin hs hst ht.2 x y
      exact (deriv_terminal_lagLocalizedCovariantHeatKernel K hρ hχ ε N x y
        hDeriv.differentiableAt).symm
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

/-- The squared time-space mass of the flat-tested Higgs terminal derivative
has the (N^4) factor and the original smoothing gain. -/
theorem exists_lintegral_enorm_sq_tested_terminal_lagLocalizedHiggs_deriv_le
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∃ C : ℝ, 0 < C ∧
        ∀ {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 →
        ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K →
        let M := gronwallPertLoss S C₀ T B 2
        M ≠ ⊤ ∧ ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass →
          ∀ {ε N r : ℝ} {b : ℝ≥0}, 0 < ε → 0 < N → (b : ℝ) ∈ Ioo 0 T →
          ∀ (hr : 0 < r), r ≤ 1 → ∀ (x₀ : Torus2) (v : V),
            let R := cylindricalTimeWindow b (fun z => ∫ x : Torus2,
              (deriv (fun t => lagLocalizedCovariantHeatKernel K ρ χ ε N t x z.1 z.2)
                (b : ℝ)).adjoint (torusHeatSmoothingTest hr x₀ v x))
            (∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ)) ≤
              ENNReal.ofReal (C * M.toReal ^ 2 * N ^ 4 * ‖v‖ ^ 2 * min 1 (N ^ 2 * r)⁻¹) := by
  obtain ⟨D, hD, hMass⟩ := exists_const_lintegral_enorm_sq_terminalBand_le_of_heat
  filter_upwards [exists_norm_tested_terminal_lagLocalizedHiggs_deriv_le_heat S] with C₀ h
  obtain ⟨hC₀, h⟩ := h
  refine ⟨hC₀, ?_⟩
  intro χ hχ hχ01 hSupp
  obtain ⟨A, C, hA, hC, hCore⟩ := h hχ hχ01 hSupp
  refine ⟨D * C ^ 2, by positivity, ?_⟩
  intro κ T a₀ B hI hκ hT K hK M
  obtain ⟨hM, hTest⟩ := hCore hI hκ hT hK
  refine ⟨hM, ?_⟩
  intro ρ hρ ε N r b hε hN hb hr hr₁ x₀ v R
  let F := C * M.toReal * N ^ 2 * ‖v‖
  refine (hMass (b := b) (F := F) (hb.2.le.trans hT) hA hN hr hr₁ x₀
    (fun z => ∫ x : Torus2,
      (deriv (fun t => lagLocalizedCovariantHeatKernel K ρ χ ε N t x z.1 z.2)
        (b : ℝ)).adjoint (torusHeatSmoothingTest hr x₀ v x))
    (fun s hs y => (hTest hρ hε hN hs.1 hb hr x₀ y v).2)).trans_eq ?_
  congr 1
  dsimp only [F]
  ring

end YangMillsGlobal
