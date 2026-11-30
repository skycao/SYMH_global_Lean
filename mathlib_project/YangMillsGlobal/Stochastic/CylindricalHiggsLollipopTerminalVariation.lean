/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalHiggsLollipopRows
public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss

import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.MixedDerivativeBounds
import YangMillsGlobal.LocalTheory.SpaceTimeWordCalculus
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.Stochastic.CylindricalKernelChaining
import YangMillsGlobal.Stochastic.CylindricalLollipopTerminalVariation

/-! # Terminal variation of the outgoing Higgs kernel -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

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

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

/-- The fixed-start increment of the outgoing Higgs pairing is linear in
the relative change of the terminal lag (TeX L11622–11641). -/
theorem eventually_exists_eLpNorm_sub_higgsLollipop_fixedStart_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 U) B →
      ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) U B K →
      let M := gronwallPertLoss S C₀ U B 2
      M ≠ ⊤ → ∀ {t a b : ℝ}, 0 < t → t < a → a ≤ b → b ≤ U → b ≤ 2 →
        b - t ≤ 2 * (a - t) → ∀ (x : Torus2) (hW : IsCylindricalWiener 𝓕 P w)
        {Ψ : Ω → TestDual V},
        (∀ (φ : testFunctions) (v : V), ∃ J : cylindricalIntervalClosure V,
          (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            covariantSpatialTestedRow K t ⇑(testComponentEmbedding v φ) ∧
          (fun ω => inner ℝ v (Ψ ω φ)) =ᵐ[P]
            (hW.noiseHiggs.cylindricalIntegration J : Ω → ℝ)) →
        ∀ p : ℝ, 2 ≤ p →
          eLpNorm (fun ω => pairKernel (Ψ ω) (fun y => K t y b x) -
            pairKernel (Ψ ω) (fun y => K t y a x)) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (Real.sqrt (p + 2) *
              (Real.sqrt ((Module.finrank ℝ V : ℝ) * C) *
                (M.toReal * ((b - a) / (a - t))))) := by
  filter_upwards [eventually_exists_norm_deriv_terminal_isHiggsHeatKernel_le_gaussian S]
    with C₀ h
  obtain ⟨hC₀, c, C, hc, hC, hDeriv⟩ := h
  obtain ⟨Q, hQ, hMass⟩ := exists_integral_norm_sq_le_of_terminalLag_gaussian
    (E := V →L[ℝ] V) (half_pos hc)
  refine ⟨hC₀, Q * C ^ 2 / 2, by positivity, ?_⟩
  intro U B hB K hK M hM t a b ht hta hab hbU hb₂ hComp x hW Ψ hΨ p hp
  obtain ⟨F, hF, hPairF⟩ :=
    exists_higgsLollipop_outgoing_sameWiener S hB hK ht (hta.trans_le hab) hbU x hW hΨ
  obtain ⟨G, hG, hPairG⟩ :=
    exists_higgsLollipop_outgoing_sameWiener S hB hK ht hta (hab.trans hbU) x hW hΨ
  let D := Q * (C * M.toReal) ^ 2 * (b - a) ^ 2
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hSlice (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) t) :
      (∫ y, ‖K u y b x - K u y a x‖ ^ 2) ≤ D * (a - u)⁻¹ ^ 3 := by
    have hua := hu.2.trans_lt hta
    have hLag : b - u ≤ 2 := (sub_le_self b hu.1.le).trans hb₂
    have hComparable : b - u ≤ 2 * (a - u) := by linarith [hu.2]
    have hCont {r : ℝ} (hur : u < r) (hr : r ≤ U) : Continuous (fun y => K u y r x) :=
      continuous_terminalKernel_sourceSlice hK.1 hu.1 hur hr x
    exact hMass ((hCont (hua.trans_le hab) hbU).sub (hCont hua (hab.trans hbU)))
      (sub_pos.mpr hua) x (fun y => norm_sub_terminalKernel_le_gaussian_of_deriv hK.1 hc
        (mul_nonneg hC.le ENNReal.toReal_nonneg) (hDeriv hB hK hM)
        hu.1 hua hab hbU hLag hComparable y x)
  let δ := (b - a) / (a - t)
  let d := Module.finrank ℝ V
  let L := Q * C ^ 2 / 2
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hab) (sub_pos.mpr hta).le
  have hSq (j : Fin d) : ‖F j - G j‖ ^ 2 ≤ L * (M.toReal * δ) ^ 2 := by
    refine (norm_sq_sub_cylindricalWindow_le_of_terminalSlices hK.1 hD ht.le hta hab hbU
      x j (F j) (G j) (hF j) (hG j) hSlice).trans_eq ?_
    dsimp only [D, L, δ]
    rw [div_eq_mul_inv (b - a), mul_pow]
    ring
  have hTrace : (∑ j, ‖F j - G j‖ ^ 2) ≤ (d : ℝ) * L * (M.toReal * δ) ^ 2 := by
    refine (Finset.sum_le_sum fun j _ => hSq j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  calc
    _ = eLpNorm (fun ω => hW.noiseHiggs.cylindricalVectorIntegral F ω -
        hW.noiseHiggs.cylindricalVectorIntegral G ω) (ENNReal.ofReal p) P :=
      eLpNorm_congr_ae (hPairF.sub hPairG)
    _ ≤ _ := ?_
  apply hW.noiseHiggs.eLpNorm_sub_cylindricalVectorIntegral_le_of_rowBound _ _ hp
  refine (Real.sqrt_le_sqrt hTrace).trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg d) hL),
    Real.sqrt_sq (mul_nonneg ENNReal.toReal_nonneg hδ)]

end YangMillsGlobal

end
