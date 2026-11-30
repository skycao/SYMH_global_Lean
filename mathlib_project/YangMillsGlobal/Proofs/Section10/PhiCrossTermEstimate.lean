/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Process.Filtration
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
public import YangMillsGlobal.Frozen.InvNorm.CovDTwoForm
public import YangMillsGlobal.Frozen.SYMHEps.CovCodiff
public import YangMillsGlobal.Frozen.SYMHEps.NoisePathIntegral
public import YangMillsGlobal.Frozen.CurvNorm.TwoFormL1LinfNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm

import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.ScalarClosedSourceKernel
import YangMillsGlobal.Stochastic.HiggsJumpKernel
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Higgs cross-term estimate across a jump

Source: `Yang-Mills_Global.tex` L13159–13182 (`le:phi_cross_term_estimate`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal.Proofs.Section10

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Candidate for `le:phi_cross_term_estimate` (L13159–13182), jump allowed, Q4, Q2 route (b),
W5. Higgs objects with the action `ρ_* = (ContinuousLinearMap.coeLM ℝ).comp S.ρStar`: `pm` the
frozen `𝔭` kernel of `Bm(a + ·)`, `Pg` the glued Higgs kernel (frozen `IsCovHeatPropagation`
along `B(σ + ·)` of `pm(s − a, y; σ − a, ·) v`), `U` any version of
`e^{(t−σ)Δ_{B(σ+)}} Φ_lin[B](σ)` (Higgs noise `Wh`), and `φ` the propagation of a smooth `φ̃`
from `σ`, `Φ = φ(t − σ) = e^{(t−σ)Δ_{B(σ+)}} φ̃`. For `p ≥ 2`:
`‖∫_x |Φ|² ⟨Φ, U(x)⟩_V‖_{L^p(Ω)} ≤ C p^{1/2} (σ − a)^{1/2} ‖Φ‖³_{L⁶}`.
No Gronwall factor (diamagnetic inequality), so no `C₀` and no hypothesis H.
Helper (no jump, smooth background on `Icc a (a + 2)`, Q1 one-sided limit, continuous `Φ`):
`IsCylindricalWiener.eLpNorm_integral_norm_sq_mul_inner_isCovHeatKernel_shiftField_le`. Missing:
backgrounds singular at `a` (`Ioc`); the glued Higgs kernel (`Pg = ∫ p⁺ pm` via uniqueness of the
propagation) and its diamagnetic bound across `σ`; the `L²`-window version (generic
`IsCylindricalWiener.exists_stronglyMeasurable_windowField` and
`IsCylindricalWiener.eLpNorm_integral_inner_windowField_le` of `w7j/DraftJ.lean`, still `sorry`;
no Higgs-specific jump-field lemma there yet); continuity of `φ (t − σ)` from the
frozen propagation (classical solution). -/
theorem phi_cross_term_estimate (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
      {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
      {Wh : Ω → ℝ → TestDual V} {a σ t κ p : ℝ}
      {B Bm : ℝ → Torus2 → OneFormVal 𝔤}
      {pm Pg : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
      {φ₀ : Torus2 → V} {φ : ℝ → Torus2 → V} {U : Torus2 × Ω → V},
      IsCylindricalWiener 𝓕 P Wh → 0 ≤ a → a < σ → σ < t → t ≤ a + 2 →
      IsYMFlowOn S (Ioc a σ) Bm → (∀ r ∈ Ioo a σ, Bm r = B r) →
      IsYMFlowOn S (Icc σ (a + 2)) B →
      IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (σ - a)
        (fun τ => Bm (a + τ)) pm →
      0 < κ → κ < 1 / 2 →
      (∀ s ∈ Ioo a σ, ∀ y v, ∃ u₀ : TestDual V,
        IsRepresentedBy u₀ (fun z => pm (s - a) y (σ - a) z v) ∧
        IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ (a + 2 - σ)
          (fun τ => B (σ + τ)) u₀ (fun τ x => Pg s y (σ + τ) x v)) →
      ContDiff ℝ (⊤ : ℕ∞) (φ₀ ∘ torusProj) →
      (∃ u₀ : TestDual V, IsRepresentedBy u₀ φ₀ ∧
        IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ (a + 2 - σ)
          (fun τ => B (σ + τ)) u₀ φ) →
      AEStronglyMeasurable U ((volume : Measure Torus2).prod P) →
      (∀ x, Tendsto (fun r : ℝ × ℝ => eLpNorm (fun ω =>
          noisePathIntegral (Wh ω) (fun s y => Pg s y t x) r.1 r.2 - U (x, ω)) 2 P)
        (𝓝[>] a ×ˢ 𝓝[<] σ) (𝓝 0)) →
      2 ≤ p →
      (∀ᵐ ω ∂P, Integrable
          (fun x => ‖φ (t - σ) x‖ ^ 2 * inner ℝ (φ (t - σ) x) (U (x, ω)))) ∧
        eLpNorm (fun ω => ∫ x, ‖φ (t - σ) x‖ ^ 2 * inner ℝ (φ (t - σ) x) (U (x, ω)))
            (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (C * p ^ (1 / 2 : ℝ) * (σ - a) ^ (1 / 2 : ℝ)) *
            eLpNorm (φ (t - σ)) 6 volume ^ 3 := by
  refine ⟨Real.sqrt 2, ?_⟩
  intro Ω mΩ 𝓕 P hP Wh a σ t κ p B Bm pm Pg φ₀ φ U hW ha haσ hσt ht hBm _ hB
    hpm hκ hκhalf hprop _ hφ hU hlim hp
  let b := t - σ
  have hb : 0 < b := sub_pos.mpr hσt
  have hbT : b ≤ a + 2 - σ := sub_le_sub_right ht _
  have hShift : IsYMFlowOn S (Icc 0 (a + 2 - σ)) (fun τ => B (σ + τ)) :=
    (hB.comp_const_add σ).mono fun r hr =>
      show σ + r ∈ Icc σ (a + 2) from ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨⟨pp, hpp⟩, -⟩ :=
    existsUnique_isCovHeatKernel_of_liftedEvolution S (hb.trans_le hbT)
      (hShift.mono Ioc_subset_Icc_self)
  obtain ⟨K, hK, hKId, hKbound⟩ := exists_covHeatKernel_closed_source_joint
    ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) S.inner_rhoStar_left
    (half_pos hb) (half_lt_self hb) hbT
    (hShift.1.mono (prod_mono_left (Icc_subset_Icc_right hbT))) hpp
  have hKzero : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => K 0 (torusProj p.1) (torusProj p.2)) :=
    hK.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ⟨⟨le_rfl, (half_pos hb).le⟩, mem_univ _⟩)
  have hKcont : Continuous (Function.uncurry (K 0)) :=
    (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
      hKzero.continuous
  have hGlue := higgsJumpKernel_eq_integral_comp_of_isCovHeatPropagation S hB hpm hpp
    (half_pos hb) (half_lt_self hb) ht hκ (by linarith) hK hKId hprop
  have hSmooth := contDiffOn_higgsJumpKernel_source S hpm hKzero hGlue
  have hJoint := continuous_higgsJumpKernel_target S hpm hKcont hGlue
  have hCont : ∀ s ∈ Ioo a σ, ∀ y, Continuous (fun x => Pg s y t x) := fun s hs y =>
    (hJoint s hs).comp (continuous_const.prodMk continuous_id)
  have hBound := norm_higgsJumpKernel_le S hσt hBm hpm
    (by simpa only [sub_zero, b] using hKbound 0 ⟨le_rfl, (half_pos hb).le⟩) hGlue
  obtain ⟨M, hM⟩ := exists_norm_higgsJumpKernel_le_uniform hσt hBound
  obtain ⟨u₀, -, hv⟩ := hφ
  have hΦ := continuous_of_isCovHeatPropagation hv (b := b) ⟨hb, hbT⟩
  let Φ := φ (t - σ)
  let G : Torus2 → V := fun x => ‖Φ x‖ ^ 2 • Φ x
  have hG : MemLp G 2 :=
    ((hΦ.norm.pow 2).smul hΦ).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hU₂ := hW.memLp_windowField ha haσ hSmooth hM hCont hU hlim
  have he := stdOrthonormalBasis ℝ V
  have hChaos := (hW.eLpNorm_integral_inner_windowField_le
    ha haσ hSmooth hM hCont hU hlim hG he hp).2
  have hSquare := (setIntegral_sum_sq_integral_inner_norm_sq_smul_higgsJumpKernel_le
    haσ hσt hSmooth hJoint hBound hΦ he).2
  have hIntegrable := ae_integrable_inner_section_of_memLp_prod hU₂ hG
  have hPair (x : Torus2) (ω : Ω) :
      inner ℝ (G x) (U (x, ω)) = ‖φ (t - σ) x‖ ^ 2 * inner ℝ (φ (t - σ) x) (U (x, ω)) :=
    real_inner_smul_left _ _ _
  simp only [hPair] at hIntegrable hChaos
  refine ⟨hIntegrable, hChaos.trans ?_⟩
  calc
    _ ≤ ENNReal.ofReal
        ((Real.sqrt 2 * p ^ (1 / 2 : ℝ)) * Real.sqrt ((σ - a) * ∫ x, ‖Φ x‖ ^ 6)) :=
      ENNReal.ofReal_le_ofReal
        (mul_le_mul (sqrt_add_two_le_sqrt_two_mul_rpow_half hp) (Real.sqrt_le_sqrt hSquare)
          (Real.sqrt_nonneg _) (by positivity))
    _ = ENNReal.ofReal (Real.sqrt 2 * p ^ (1 / 2 : ℝ) * (σ - a) ^ (1 / 2 : ℝ)) *
        eLpNorm (φ (t - σ)) 6 volume ^ 3 := by
      rw [Real.sqrt_mul (sub_nonneg.mpr haσ.le), ← mul_assoc, Real.sqrt_eq_rpow (σ - a),
        ENNReal.ofReal_mul (by positivity), ofReal_sqrt_integral_norm_pow_six_eq_eLpNorm_cube hΦ]

end YangMillsGlobal.Proofs.Section10

end
