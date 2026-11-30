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
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Stochastic.JumpFluctuationMoments
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.RoughComparison

/-!
# Provider for `cross_term_expansion_v1`

The source is `Yang-Mills_Global.tex` revision `54eeb35`, L13136–13157.
The jump-kernel and window-moment helpers supply the estimates listed in the anchor docstring.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal.Proofs.Section10

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Candidate for `le:cross_term_expansion` (L13136–13157), jump allowed (L13135), Q4, Q2 route
(b), W5. `U` is any version of `∇^k_{B(t)} Z(t, ·)`, `Z = e^{(t−σ)Δ^F_{B(σ+)}} Ψ_B(σ)`, kernel
`K_x(s, y) v = ∇^k_{B(t)} Q(s, y; t, ·) v (x)`. The pairing `⟨F_B(t, x), ∇^k Z(x)⟩_𝔤` is read with
`F_B(t) = F^{12}_B(t)` in slot `j` of the one-form `∇^k Z` (FINDINGS F-b). This includes
the contraction used at L13973, pairing `F^{12}` with `curl = ∇¹Z² − ∇²Z¹`. For `p ≥ 2`:
`‖∫_x ⟨F^{12}_B(t), (∇^k Z)_j⟩‖_{L^p(Ω)} ≤ C p^{1/2} Gr_t(C₀F_B) (σ − a)^{1/2} ‖∇_B F_B(t)‖_{L²}`.
Hypothesis H retains the bound with its integrability conclusions under finite curvature
norm (FINDINGS F-c).
Helper (no jump, `Icc a (a + 2)` background, Q1 one-sided limit):
`IsCylindricalWiener.eLpNorm_integral_inner_terminalGradient_shiftField_le`. Missing: backgrounds
singular at `a` (`Ioc`); the glued kernel (`Q = ∫ q⁺ qm` via uniqueness of the propagation) and
the jump bounds `e:jump_heat_kernel_bound(_derivatives)`; the `L²`-window version and its moment
bound (`w7j/DraftJ.lean`, still `sorry`:
`IsCylindricalWiener.exists_stronglyMeasurable_terminalGradient_jumpField` for existence,
`IsCylindricalWiener.eLpNorm_integral_inner_terminalGradient_jumpField_le`; stated there for `Bm`
on `Icc a σ` and the glued kernel as `∫ Kp ∘ qm`, so the `Ioc` case and the identification with
the propagation form of `Q` remain); the `Gr` transfer
(`exp(c‖[·,·]‖∫sup|F₀₁|)` → `gronwallFactor C₀`); identification of the frozen-`covD` kernel `K`
with `curvatureTerminalGradientKernel`. -/
theorem cross_term_expansion (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∃ C : ℝ, ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
      {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
      {W : Ω → ℝ → TestDual (OneFormVal 𝔤)} {a σ t κ p : ℝ}
      {B Bm : ℝ → Torus2 → OneFormVal 𝔤}
      {qm Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {K : Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {U : Torus2 × Ω → OneFormVal 𝔤} (k j : Fin 2),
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
      (∀ x, ∀ s ∈ Ioo a σ, ∀ y v i,
        K x s y v i = covD S.bracket (B t) k (fun x' => Q s y t x' v i) x) →
      AEStronglyMeasurable U ((volume : Measure Torus2).prod P) →
      (∀ x, Tendsto (fun r : ℝ × ℝ => eLpNorm (fun ω =>
          noisePathIntegral (W ω) (K x) r.1 r.2 - U (x, ω)) 2 P)
        (𝓝[>] a ×ˢ 𝓝[<] σ) (𝓝 0)) →
      2 ≤ p →
      (∀ᵐ ω ∂P, Integrable (fun x => inner ℝ (curvature S (B t) x 0 1) (U (x, ω) j))) ∧
        eLpNorm (fun ω => ∫ x, inner ℝ (curvature S (B t) x 0 1) (U (x, ω) j))
            (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (C * p ^ (1 / 2 : ℝ) * (σ - a) ^ (1 / 2 : ℝ)) *
            gronwallFactor C₀ (fun r => curvature S (B r)) a t *
            (∫⁻ x, ∑ i : Fin 2, ENNReal.ofReal
              (twoFormNorm (covDTwoForm S.bracket (B t) i (curvature S (B t)) x)) ^ 2) ^
              (1 / 2 : ℝ) := by
  classical
  let c : ℝ := 2 * ‖S.bracket.toContinuousBilinearMap‖
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (norm_nonneg S.bracket.toContinuousBilinearMap)
  filter_upwards [eventually_ge_atTop c] with C₀ hC₀
  refine ⟨Real.sqrt 2, ?_⟩
  intro Ω mΩ 𝓕 P hP W a σ t κ p B Bm qm Q K U k j hW ha haσ hσt ht
    hBm hBmB hB hH hqm hκ hκsmall hprop hK hU hlim hp
  have ht' : t ∈ Ioc σ (a + 2) := ⟨hσt, ht⟩
  have hσ : σ < a + 2 := hσt.trans_le ht
  have hInt := intervalIntegrable_iSup_curvature01_of_twoFormL1LinfNorm_ne_top
    S haσ.le hσt.le hBm hBmB hH
  obtain ⟨qp, hqp, Kp, hKp⟩ := exists_jumpKernel_data S hσ hB
  have hQ := jumpKernel_eq_integral_comp_of_isCovHeatPropagationCurv S hB hqm hqp hKp
    hκ (by linarith) hprop
  have hKernel := eq_curvatureTerminalGradientKernel_of_covD_jump S hB hqm hqp hKp hQ k ht' hK
  have hWindow (x : Torus2) := tendsto_eLpNorm_noisePathIntegral_window_congr haσ
    (hKernel x) (hlim x)
  have hField := hW.memLp_terminalGradient_jumpField S ha haσ hBm hInt hB hqm hqp hKp hQ
    hσt ht k hU hWindow
  -- Put the independent curvature component in the slot paired with U.
  let F : Torus2 → 𝔤 := fun x => curvature S (B t) x 0 1
  let G (x : Torus2) : OneFormVal 𝔤 := WithLp.toLp 2 (Pi.single j (F x))
  have hF : ContDiff ℝ 1 (F ∘ torusProj) :=
    contDiff_torusLift_slice (f := fun r x => curvature S (B r) x 0 1)
      (Proofs.contDiffOn_curvature_torusLift S hσ (m := 1) (hB.1.of_le (by simp)) 0 1)
      (Ioc_subset_Icc_self ht')
  have hComponent (x : Torus2) (l : Fin 2) : G x l = if l = j then F x else 0 := by
    change (Pi.single j (F x) : Fin 2 → 𝔤) l = _
    simp [Pi.single_apply]
  have hG : ContDiff ℝ 1 (G ∘ torusProj) := by
    refine (contDiff_piLp 2).2 fun l => ?_
    by_cases hl : l = j
    · simpa [Function.comp_def, hComponent, hl] using hF
    · simpa [Function.comp_def, hComponent, hl] using
        (contDiff_const : ContDiff ℝ 1 (fun _ : Fin 2 → ℝ => (0 : 𝔤)))
  have hPair (x : Torus2) (u : OneFormVal 𝔤) : inner ℝ (G x) u = inner ℝ (F x) (u j) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single j]
    · simp [hComponent]
    · intro l _ hl
      simp [hComponent, hl]
    · simp
  have hGLp : MemLp G 2 :=
    (continuous_of_continuous_comp_torusProj hG.continuous).memLp_of_hasCompactSupport
      (.of_compactSpace _)
  obtain ⟨_, hMoment⟩ := hW.eLpNorm_integral_inner_terminalGradient_jumpField_le
    S ha haσ hBm hInt hB hqm hqp hKp hQ hσt ht k hU hWindow hG hp
  simp_rw [hPair] at hMoment
  refine ⟨?_, ?_⟩
  · simpa only [hPair, F] using ae_integrable_inner_section_of_memLp_prod hField hGLp
  -- Only slot j contributes to the gradient of the test one-form.
  have hGradientSum (x : Torus2) :
      (∑ l : Fin 2, ‖covD S.bracket (B t) k (fun y => G y l) x‖ ^ 2) =
        ‖covD S.bracket (B t) k F x‖ ^ 2 := by
    rw [Finset.sum_eq_single j]
    · simp [hComponent]
    · intro l _ hl
      simp [hComponent, hl, covD, torusPartial]
    · simp
  simp_rw [hGradientSum] at hMoment
  have hBt : ContDiff ℝ 1 (B t ∘ torusProj) :=
    (contDiff_torusLift_slice hB.1 (Ioc_subset_Icc_self ht')).of_le (by simp)
  have hGradientIntegrable : Integrable (fun x => ‖covD S.bracket (B t) k F x‖ ^ 2) :=
    ((continuous_covD_bracket S hBt hF k).norm.pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hGradientBound :
      ENNReal.ofReal (Real.sqrt (∫ x, ‖covD S.bracket (B t) k F x‖ ^ 2)) ≤
        (∫⁻ x, ∑ i : Fin 2, ENNReal.ofReal
          (twoFormNorm (covDTwoForm S.bracket (B t) i (curvature S (B t)) x)) ^ 2) ^
          (1 / 2 : ℝ) := by
    rw [ofReal_sqrt_integral_eq_lintegral_rpow_half hGradientIntegrable
      (ae_of_all _ fun _ => sq_nonneg _)]
    refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by norm_num)
    rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ← twoFormNorm_covDTwoForm_curvature_eq_norm]
    exact Finset.single_le_sum (f := fun i => ENNReal.ofReal
      (twoFormNorm (covDTwoForm S.bracket (B t) i (curvature S (B t)) x)) ^ 2)
      (fun _ _ => zero_le) (Finset.mem_univ k)
  have hGronwall :=
    (ofReal_exp_jump_le_gronwallFactor S hc haσ.le hσt.le (s := t) le_rfl hBmB).trans
      (gronwallFactor_mono_const hC₀ (fun r => curvature S (B r)) a t)
  have hPrefactor :
      ENNReal.ofReal (Real.sqrt (p + 2) * Real.sqrt (σ - a)) ≤
        ENNReal.ofReal (Real.sqrt 2 * p ^ (1 / 2 : ℝ) * (σ - a) ^ (1 / 2 : ℝ)) := by
    rw [← Real.sqrt_eq_rpow (σ - a)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (sqrt_add_two_le_sqrt_two_mul_rpow_half hp) (Real.sqrt_nonneg _))
  rw [mul_right_comm (Real.sqrt (p + 2)) _ (Real.sqrt (σ - a)),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)] at hMoment
  exact hMoment.trans (mul_le_mul' (mul_le_mul' hPrefactor hGronwall) hGradientBound)

end YangMillsGlobal.Proofs.Section10

end
