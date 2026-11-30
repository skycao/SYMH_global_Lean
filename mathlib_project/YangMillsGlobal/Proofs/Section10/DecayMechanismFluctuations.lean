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

import Mathlib.MeasureTheory.Function.L2Space
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Stochastic.JumpFluctuationMoments

/-!
# Provider for the frozen Section 10 anchor `decay_mechanism_fluctuations_v1`

The source is `Yang-Mills_Global.tex` revision `54eeb35`, L13185–13224.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal.Proofs.Section10

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Candidate for `le:decay_mechanism_fluctuations` (L13185–13224), jump allowed, Q4, Q2 route
(b), W5. `U` any version of `Z = e^{(t−σ)Δ^F_{B(σ+)}} Ψ_B(σ)` (kernel `Q(·, ·; t, x)`), `F` any
essentially bounded `𝔤`-valued function (`MemLp F ⊤`: the printed `‖F‖_{L^∞}` is implicitly
finite, FINDINGS F-c), `X = ⟨F, [Z¹, Z²]⟩_{L²_x}`, Wick product `X − E X`. For `p ≥ 2`:
`‖X − E X‖_{L^p(Ω)} ≤ C p Gr_t(2C₀F_B) (σ − a)^{1/2} ‖F‖_{L^∞}`.
Hypothesis H states that `‖F_B‖_{L¹L^∞([a,t])} < ∞` (FINDINGS F-c).
Helper (no jump, `Icc a (a + 2)` background, Q1 one-sided limit, `∀ x, ‖F x‖ ≤ M`):
`exists_eLpNorm_wick_integral_inner_bracket_shiftField_le`. Missing: backgrounds singular at `a`
(`Ioc`); the glued kernel (`Q = ∫ q⁺ qm`) and the jump bound `e:jump_heat_kernel_bound`; the
`L²`-window version and its Wick bound (`w7j/DraftJ.lean`, still `sorry`:
`IsCylindricalWiener.exists_stronglyMeasurable_jumpField`,
`exists_eLpNorm_wick_integral_inner_bracket_jumpField_le`; stated there for `Bm` on `Icc a σ` and
`Q = ∫ Kp ∘ qm`); the `Gr` transfer (`exp(c‖[·,·]‖∫sup|F₀₁|)` → `gronwallFactor (2 * C₀)`);
modifying `F` on a null set to a pointwise bound `‖F‖_{L^∞}`. -/
theorem decay_mechanism_fluctuations (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∃ C : ℝ, ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
      {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
      {W : Ω → ℝ → TestDual (OneFormVal 𝔤)} {a σ t κ p : ℝ}
      {B Bm : ℝ → Torus2 → OneFormVal 𝔤}
      {qm Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {F : Torus2 → 𝔤} {U : Torus2 × Ω → OneFormVal 𝔤},
      IsCylindricalWiener 𝓕 P W → 0 ≤ a → a < σ → σ < t → t ≤ a + 2 →
      IsYMFlowOn S (Ioc a σ) Bm → (∀ r ∈ Ioo a σ, Bm r = B r) →
      IsYMFlowOn S (Icc σ (a + 2)) B →
      twoFormL1LinfNorm (fun r => curvature S (B r)) a t ≠ ⊤ →
      IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm →
      0 < κ → κ < 1 / 2 →
      (∀ s ∈ Ioo a σ, ∀ y v, ∃ u₀ : TestDual (OneFormVal 𝔤),
        IsRepresentedBy u₀ (fun z => qm (s - a) y (σ - a) z v) ∧
        IsCovHeatPropagationCurv S S.bracket κ (a + 2 - σ) (fun τ => B (σ + τ)) u₀
          (fun τ x => Q s y (σ + τ) x v)) →
      MemLp F ⊤ volume →
      AEStronglyMeasurable U ((volume : Measure Torus2).prod P) →
      (∀ x, Tendsto (fun r : ℝ × ℝ => eLpNorm (fun ω =>
          noisePathIntegral (W ω) (fun s y => Q s y t x) r.1 r.2 - U (x, ω)) 2 P)
        (𝓝[>] a ×ˢ 𝓝[<] σ) (𝓝 0)) →
      2 ≤ p →
      (∀ᵐ ω ∂P, Integrable
          (fun x => inner ℝ (F x) (S.bracket (U (x, ω) 0) (U (x, ω) 1)))) ∧
        Integrable (fun ω => ∫ x, inner ℝ (F x) (S.bracket (U (x, ω) 0) (U (x, ω) 1))) P ∧
        eLpNorm (fun ω => (∫ x, inner ℝ (F x) (S.bracket (U (x, ω) 0) (U (x, ω) 1))) -
            ∫ ω', (∫ x, inner ℝ (F x) (S.bracket (U (x, ω') 0) (U (x, ω') 1))) ∂P)
            (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (C * p * (σ - a) ^ (1 / 2 : ℝ)) *
            gronwallFactor (2 * C₀) (fun r => curvature S (B r)) a t *
            eLpNorm F ⊤ volume := by
  let b := ‖S.bracket.toContinuousBilinearMap‖
  have hb : 0 ≤ b := norm_nonneg S.bracket.toContinuousBilinearMap
  obtain ⟨Cwick, hCwick, hwick⟩ := exists_eLpNorm_wick_integral_inner_bracket_jumpField_le
    (n := n) (𝔤 := 𝔤) (V := V)
  filter_upwards [eventually_ge_atTop (2 * b)] with C₀ hC₀
  refine ⟨Cwick * (b + 1), ?_⟩
  intro Ω mΩ 𝓕 P hP W a σ t κ p B Bm qm Q F U
    hW ha haσ hσt ht hBm hBmB hB hcurv hqm hκ hκhalf hprop hF hU hlim hp
  have hInt := intervalIntegrable_iSup_curvature01_of_twoFormL1LinfNorm_ne_top
    S haσ.le hσt.le hBm hBmB hcurv
  obtain ⟨qp, hqp, Kp, hKp⟩ := exists_jumpKernel_data S (hσt.trans_le ht) hB
  have hQ := jumpKernel_eq_integral_comp_of_isCovHeatPropagationCurv S hB hqm hqp hKp hκ
    (by linarith) hprop
  -- The essential bound applies almost everywhere to the original test function.
  let M := (eLpNorm F ⊤ volume).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hFbound : ∀ᵐ x ∂(volume : Measure Torus2), ‖F x‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := F) (μ := volume)] with x hx
    rw [← ofReal_norm, ← eLpNorm_exponent_top hF.aestronglyMeasurable] at hx
    exact (ENNReal.ofReal_le_iff_le_toReal hF.eLpNorm_ne_top).mp hx
  -- The product-space L² bound controls the quadratic pairing on spatial sections.
  have hU₂ := hW.memLp_jumpField S ha haσ hBm hInt hB hqm hqp hKp hQ hσt ht hU hlim
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_memLp_two_section_of_memLp_prod hU₂] with ω hω
    have hslot (i : Fin 2) : Continuous (fun u : OneFormVal 𝔤 => u i) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous
    have hc := (S.bracket.toContinuousBilinearMap.continuous.comp (hslot 0)).clm_apply (hslot 1)
    have hbr := hc.comp_aestronglyMeasurable hω.aestronglyMeasurable
    have hsq := (memLp_two_iff_integrable_sq_norm hω.aestronglyMeasurable).mp hω
    refine (hsq.const_mul (M * b)).mono' (hF.aestronglyMeasurable.inner hbr) ?_
    filter_upwards [hFbound] with x hx
    calc
      _ ≤ ‖F x‖ * ‖S.bracket (U (x, ω) 0) (U (x, ω) 1)‖ := norm_inner_le_norm _ _
      _ ≤ M * (b * ‖U (x, ω)‖ * ‖U (x, ω)‖) :=
        mul_le_mul hx (S.bracket.toContinuousBilinearMap.le_of_opNorm₂_le_of_le le_rfl
          (PiLp.norm_apply_le _ 0) (PiLp.norm_apply_le _ 1)) (norm_nonneg _) hM
      _ = _ := by ring
  · let F' (x : Torus2) : 𝔤 := if ‖F x‖ ≤ M then F x else 0
    have hF'eq : F' =ᵐ[volume] F := hFbound.mono fun _ hx => ite_eq_left hx
    have hF'bound (x : Torus2) : ‖F' x‖ ≤ M := by
      simp only [F']
      split_ifs with hx
      · exact hx
      · simpa only [norm_zero] using hM
    let X (G : Torus2 → 𝔤) (ω : Ω) :=
      ∫ x, inner ℝ (G x) (S.bracket (U (x, ω) 0) (U (x, ω) 1))
    change Integrable (X F) P ∧
      eLpNorm (fun ω => X F ω - ∫ ω', X F ω' ∂P) (ENNReal.ofReal p) P ≤ _
    have hX : X F' = X F := by
      funext ω
      exact integral_congr_ae (hF'eq.mono fun x hx =>
        congrArg (fun v => inner ℝ v (S.bracket (U (x, ω) 0) (U (x, ω) 1))) hx)
    obtain ⟨hXi, -, hXwick⟩ := hwick S hW ha haσ hBm hInt hB hqm hqp hKp hQ hσt ht
      (hF.aestronglyMeasurable.congr hF'eq.symm) hF'bound hU hlim hp
    change Integrable (X F') P at hXi
    let J := (∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
      ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
    change eLpNorm (fun ω => X F' ω - ∫ ω', X F' ω' ∂P) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (Cwick * p * b * M * Real.exp (4 * b * J) * Real.sqrt (σ - a)) at hXwick
    rw [← hX]
    refine ⟨hXi, hXwick.trans ?_⟩
    have hGr := (ofReal_exp_jump_le_gronwallFactor S (c := 4 * b) (s := t)
      (by positivity) haσ.le hσt.le le_rfl hBmB).trans
      (gronwallFactor_mono_const (show 4 * b ≤ 2 * C₀ by linarith)
        (fun r => curvature S (B r)) a t)
    have he : ENNReal.ofReal M = eLpNorm F ⊤ volume :=
      ENNReal.ofReal_toReal hF.eLpNorm_ne_top
    have hp₀ : 0 ≤ p := zero_le_two.trans hp
    have hCb : Cwick * b ≤ Cwick * (b + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hCwick.le
    rw [← Real.sqrt_eq_rpow, ← he]
    calc
      _ = ENNReal.ofReal
          (Cwick * b * p * Real.sqrt (σ - a) * Real.exp (4 * b * J) * M) := by
        congr 1
        ring
      _ ≤ ENNReal.ofReal
          (Cwick * (b + 1) * p * Real.sqrt (σ - a) * Real.exp (4 * b * J) * M) := by
        apply ENNReal.ofReal_le_ofReal
        gcongr
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul' hM, ENNReal.ofReal_mul' (Real.exp_pos _).le]
        exact mul_le_mul' (mul_le_mul' le_rfl hGr) le_rfl

end YangMillsGlobal.Proofs.Section10

end
