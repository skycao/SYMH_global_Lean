module

public import YangMillsGlobal.Stochastic.CylindricalHiggsLollipopRows
public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss

import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.MixedDerivativeBounds
import YangMillsGlobal.LocalTheory.SpaceTimeWordCalculus
import YangMillsGlobal.Prelim.CovariantCommutators

/-! # Terminal variation of the outgoing Higgs kernel -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The terminal time derivative of the covariant Higgs kernel has the
order-two Gaussian bound on the positive segment of the lollipop. -/
theorem eventually_exists_norm_deriv_terminal_isHiggsHeatKernel_le_gaussian
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 U) B →
      ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) U B K →
      let M := gronwallPertLoss S C₀ U B 2
      M ≠ ⊤ → ∀ {u t : ℝ}, 0 < u → u < t → t < U → t - u ≤ 2 → ∀ y x : Torus2,
        ‖deriv (fun r => K u y r x) t‖ ≤
          (C * M.toReal) * ((t - u)⁻¹ ^ 2 * Real.exp (-(c * dist x y ^ 2 / (t - u)))) := by
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  filter_upwards [Proofs.exists_isCovHeatKernel_terminalSpaceTimeWord_gaussian
    S act S.ρStar_act S.inner_rhoStar_left] with C₀ h
  obtain ⟨hC₀, c, hc, hWord⟩ := h
  obtain ⟨C₀', hC₀', hZero⟩ := hWord 0
  obtain ⟨C₂, hC₂, hTime⟩ := hWord 2
  obtain ⟨D, hD, hMix⟩ := Proofs.mixedKernelRow_le_of_oneSided_gaussians_of_le_two
    S act hC₀ hC₂ hC₀' hc 2 0 0 (by decide)
  refine ⟨hC₀, c / 2, D, half_pos hc, hD, ?_⟩
  intro U B hB K hK M hM u t hu hut htU hLag y x
  have hGen : deriv (fun r => K u y r x) t =
      Proofs.mixedKernelRow act B K U [none] [] 0 u y t x := by
    change _ = derivWithin (fun r => K u y r x) (Ioc 0 U) t
    rw [derivWithin_of_mem_nhds (Ioc_mem_nhds (hu.trans hut) htU)]
  have hComp {a b r : ℝ} (ha : 0 < a) (hab : a < b) (hbr : b < r) (hr : r ≤ U)
      (x y : Torus2) : K a y r x = ∫ z, (K b z r x).comp (K a y b z) :=
    Proofs.isCovHeatKernel_comp act S.inner_rhoStar_left hK ha hab hbr hr
      (hB.1.mono fun _ hz => ⟨⟨(ha.trans hab).trans_le hz.1.1, hz.1.2⟩, hz.2⟩) y x
  have hSource {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ U) (hlag : b - a ≤ 1)
      (v : List (Fin 2)) (hv : v.length = 0) (y x : Torus2) :
      ‖Proofs.mixedKernelRow act B K U [] v 0 a y b x‖ₑ ≤
        Proofs.mixedLagGaussianBound S B U C₀ C₀' c a b 0 (0 + 2 * 0) y x := by
    obtain rfl := List.length_eq_zero_iff.mp hv
    exact hZero hB hK ha hab hb hlag [] rfl y x
  have h := hMix hB hK.1 hComp (hTime hB hK) hSource hu hut htU.le hLag
    [none] [] rfl rfl y x
  let d := t - u
  have hd : 0 < d := sub_pos.mpr hut
  have hPow : (t - u) ^ (-(((2 : ℕ) : ℝ) + 2) / 2) = (t - u)⁻¹ ^ 2 := by
    rw [show (-(((2 : ℕ) : ℝ) + 2) / 2) = -(2 : ℝ) by norm_num,
      Real.rpow_neg hd.le, Real.rpow_two, inv_pow]
  let F := fun r => curvature S (B r)
  let P := (1 + curvNorm S B F 0 U 2) ^ 2
  let g := d⁻¹ ^ 2 * Real.exp (-((c / 2) * dist x y ^ 2 / d))
  have hg : 0 ≤ g := mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  have hRaw : ‖Proofs.mixedKernelRow act B K U [none] [] 0 u y t x‖ₑ ≤
      ENNReal.ofReal D * gronwallFactor C₀ F u t * P * ENNReal.ofReal g := by
    simpa only [Proofs.mixedLagGaussianBound, Nat.mul_zero, Nat.add_zero, max_zero,
      Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, one_mul, hPow, F, P, g, d] using h
  have hLoss : gronwallFactor C₀ F u t * P ≤ M :=
    mul_le_mul' (gronwallFactor_mono_interval hC₀ F hu.le htU.le) le_rfl
  change ‖deriv (fun r => K u y r x) t‖ ≤ D * M.toReal * g
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hD.le ENNReal.toReal_nonneg) hg)).1
  rw [ofReal_norm, hGen, ENNReal.ofReal_mul (mul_nonneg hD.le ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul hD.le,
    ENNReal.ofReal_toReal hM]
  exact hRaw.trans (by
    rw [mul_assoc (ENNReal.ofReal D) (gronwallFactor C₀ F u t) P]
    exact mul_le_mul' (mul_le_mul' le_rfl hLoss) le_rfl)

end YangMillsGlobal

end
