/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.CurvatureGradientLocalization

import Mathlib.Topology.ContinuousMap.Compact
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.RoughComparison

/-! # Curvature norm transfers across a jump

Internal helpers for #107, §10. These transfer the pre-jump integrability, the accumulated
Gronwall exponent, and the weighted curvature bounds to the frozen `gronwallFactor` and
`curvNorm` for backgrounds that can be singular at the initial time `a` and jump at `σ`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal

section JumpGronwallTransfer

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (T1; L12522, L13136–13261, L15188: hypothesis H, FINDINGS F-c, gives the finiteness
of the pre-jump Gronwall exponent uniformly as the source time `s ↓ a`). If `Bm` is a flow on
`(a, σ]` that agrees with `B` on `(a, σ)`, `σ ≤ t` and `‖F_B‖_{L¹L^∞([a, t])} < ∞`, then
`r ↦ sup_z |F_{Bm}(r, z)_{01}|` is interval integrable on `[a, σ]`. Route: measurability on
`Ioo a σ` (the supremum is continuous on each `[a + 1/n, σ]` by `continuousOn_iSup_norm_torus_slab`
and `continuous_curvature_on_torus_slab`, so a.e.-measurable on `Ioc a σ`); then
`∫⁻ ofReal (sup_z |F_{Bm,01}|) ≤ ∫⁻_{Icc a t} ⨆_z ofReal (twoFormNorm F_B) < ∞` by
`ENNReal.ofReal_iSup_le` pointwise (the real `⨆` is `0` when unbounded),
`twoFormNorm_curvature_eq_norm` (`SmoothData/EnergyIdentity`), `hBmB` a.e. on `Ioc a σ` and
`lintegral_mono_set`; `hasFiniteIntegral_iff_ofReal`. -/
theorem intervalIntegrable_iSup_curvature01_of_twoFormL1LinfNorm_ne_top (S : YMHSetting n 𝔤 V)
    {a σ t : ℝ} (haσ : a ≤ σ) (hσt : σ ≤ t) {B Bm : ℝ → Torus2 → OneFormVal 𝔤}
    (hBm : IsYMFlowOn S (Ioc a σ) Bm) (hBmB : ∀ r ∈ Ioo a σ, Bm r = B r)
    (hH : twoFormL1LinfNorm (fun r => curvature S (B r)) a t ≠ ⊤) :
    IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) volume a σ := by
  let g : ℝ → ℝ := fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖
  have hg : ContinuousOn g (Ioo a σ) := by
    intro r hr
    obtain ⟨b, hab, hbr⟩ := exists_between hr.1
    have hbσ : b < σ := hbr.trans hr.2
    have hsub : Icc b σ ⊆ Ioc a σ := fun _ hu => ⟨hab.trans_le hu.1, hu.2⟩
    have hslab := hBm.1.mono (prod_mono hsub Subset.rfl)
    have hF := Proofs.contDiffOn_curvature_torusLift S hbσ (m := 0)
      (hslab.of_le (by simp)) 0 1
    let F : C(Icc b σ × Torus2, 𝔤) :=
      ⟨_, continuous_torusLift_slab (f := fun u z => curvature S (Bm u) z 0 1) hF.continuousOn⟩
    have hgc : ContinuousOn g (Icc b σ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert F.curry.continuous.norm using 1
      funext u
      exact (ContinuousMap.norm_eq_iSup_norm (F.curry u)).symm
    exact ((hgc r ⟨hbr.le, hr.2.le⟩).continuousAt
      (Filter.mem_of_superset (Ioo_mem_nhds hbr hr.2) Ioo_subset_Icc_self)).continuousWithinAt
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le haσ, IntegrableOn,
    ← restrict_Ioo_eq_restrict_Ioc]
  change Integrable g (volume.restrict (Ioo a σ))
  refine ⟨hg.aestronglyMeasurable measurableSet_Ioo, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => Real.iSup_nonneg fun _ => norm_nonneg _)]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_of_le_of_lt
    (lintegral_mono_set (s := Ioo a σ) (t := Icc a t)
      (fun _ hr => ⟨hr.1.le, hr.2.le.trans hσt⟩)) hH.lt_top)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
  rw [hBmB r hr]
  simp_rw [twoFormNorm_curvature_eq_norm S (B r)]
  exact ofReal_iSup_le_iSup_ofReal _

/-- Internal (T2; L12458, L13149, L15188: the jump exponent `∫_a^σ sup|F_{B⁻}| + ∫_σ^s sup|F_{B⁺}|`
of the JumpKernel bounds is dominated by `Gr_{[a,t]}(c F_B)`). For `c ≥ 0`, `a ≤ σ ≤ s ≤ t` and
`Bm = B` on `(a, σ)`. No integrability hypothesis is needed. Route: the two Bochner integrals are
`0` when not integrable, so split cases: `∫_a^σ sup|F_{Bm}| = ∫_a^σ sup|F_B|`
(`intervalIntegral.integral_congr_ae`, `hBmB` off the null point `σ`); if both pieces are
integrable, `intervalIntegral.integral_add_adjacent_intervals` and
`ofReal_exp_curvature01_le_gronwallFactor` (`Heat/CurvatureNormTransfer`, #307) on `[a, s]`;
otherwise the same lemma on `[a, σ]` or on `[σ, s]`; finally `gronwallFactor_mono_interval`. -/
theorem ofReal_exp_jump_le_gronwallFactor (S : YMHSetting n 𝔤 V) {c a σ s t : ℝ} (hc : 0 ≤ c)
    (haσ : a ≤ σ) (hσs : σ ≤ s) (hst : s ≤ t) {B Bm : ℝ → Torus2 → OneFormVal 𝔤}
    (hBmB : ∀ r ∈ Ioo a σ, Bm r = B r) :
    ENNReal.ofReal (Real.exp (c * ((∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
        ∫ r in σ..s, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))) ≤
      gronwallFactor c (fun r => curvature S (B r)) a t := by
  set g : ℝ → ℝ := fun r => ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  have h1 : (∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) = ∫ r in a..σ, g r := by
    apply intervalIntegral.integral_congr_Ioo_of_le haσ
    intro r hr
    simp only [g, hBmB r hr]
  rw [h1]
  have hmono (u v : ℝ) (hau : a ≤ u) (hvt : v ≤ t) (huv : u ≤ v) :
      ENNReal.ofReal (Real.exp (c * ∫ r in u..v, g r)) ≤
        gronwallFactor c (fun r => curvature S (B r)) a t :=
    (ofReal_exp_curvature01_le_gronwallFactor S B hc huv).trans
      (gronwallFactor_mono_interval hc _ hau hvt)
  by_cases hi1 : IntervalIntegrable g volume a σ
  · by_cases hi2 : IntervalIntegrable g volume σ s
    · rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      exact hmono a s le_rfl hst (haσ.trans hσs)
    · rw [intervalIntegral.integral_undef hi2, add_zero]
      exact hmono a σ le_rfl (hσs.trans hst) haσ
  · rw [intervalIntegral.integral_undef hi1, zero_add]
    exact hmono σ s haσ hst hσs

end JumpGronwallTransfer

section Transfers

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (T3; L13227–13261 `le:curl_square_fluctuations`, L15188/L15288, with
`def:Fnorm` L1476–1486 at `I = [σ, t]`, `k = 1`). The `(1 + 𝓕)²` factor of the jump moment
helpers transfers to the shared curvature norm: for `σ ≤ t` and `B ∈ C²` on `[σ, t] × 𝕋²`,
`(1 + W)² ≤ max(1, 2‖[·,·]‖)² (1 + 𝓕_{[σ,t],1}(F_B))²` in `ℝ≥0∞`, where
`W = weightedCurvatureGradient01L1 S S.bracket B σ t` (weight `√(r − σ)`, the source's
`s₀ = σ`). Route: `0 ≤ W` (`intervalIntegral.integral_nonneg`, nonnegative integrand on
`[σ, t]`), so `ofReal ((1 + W)²) = (1 + ofReal W)²` (`ENNReal.ofReal_pow`, `ENNReal.ofReal_add`);
`ofReal_weightedCurvatureGradient01L1_le_curvNorm` (`CurvatureNormTransfer`) with its `h0` from
`aemeasurable_weightedTwoFormSup_of_continuousOn` (the derivative word `[0]` of `F_B` is
`covDTwoForm`, continuous on `[σ, t]` for `B ∈ C²`, as in `jump_weighted_gradient_mono`); then
`1 + c X ≤ max 1 c (1 + X)` and `pow_le_pow_left`. Consumers: `curl_square_fluctuations`,
`centered_curl_square_fluctuations` (the helpers' factor `(1 + W)²`). -/
theorem ofReal_one_add_weightedCurvatureGradient01L1_sq_le_curvNorm (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {σ t : ℝ} (hσt : σ ≤ t)
    (hB : ContDiffOn ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc σ t ×ˢ univ)) :
    ENNReal.ofReal ((1 + weightedCurvatureGradient01L1 S S.bracket B σ t) ^ 2) ≤
      ENNReal.ofReal (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖) ^ 2) *
        (1 + curvNorm S B (fun r => curvature S (B r)) σ t 1) ^ 2 := by
  have h0 : AEMeasurable (fun r => weightedTwoFormSup S B (fun u => curvature S (B u))
      [0] (1 / 2) σ r) (volume.restrict (Icc σ t)) := by
    rcases hσt.lt_or_eq with hlt | rfl
    · apply aemeasurable_weightedTwoFormSup_of_continuousOn
      intro x
      change ContinuousOn (fun r =>
        twoFormNorm (covDTwoForm S.bracket (B r) 0 (curvature S (B r)) x)) (Icc σ t)
      simp_rw [twoFormNorm_covDTwoForm_curvature_eq_norm]
      obtain ⟨ξ, rfl⟩ := torusProj_surjective x
      let R : ℝ → Torus2 → 𝔤 := fun r y => curvature S (B r) y 0 1
      have hR := Proofs.contDiffOn_curvature_torusLift S hlt (m := 1)
        (by simpa only [one_add_one_eq_two] using hB) 0 1
      have hD := Proofs.contDiffOn_covD_torusLift (u := R) S.bracket hlt (m := 0)
        (hB.of_le (by simp)) (by simpa only [zero_add] using hR) 0
      have hx := hD.continuousOn.comp (continuous_id.prodMk
        (continuous_const (y := ξ))).continuousOn
        (fun r (hr : r ∈ Icc σ t) => ⟨hr, mem_univ _⟩)
      exact hx.norm
    · rw [← restrict_Ioc_eq_restrict_Icc, Ioc_self, Measure.restrict_empty]
      exact aemeasurable_zero_measure
  let W := weightedCurvatureGradient01L1 S S.bracket B σ t
  let X := curvNorm S B (fun r => curvature S (B r)) σ t 1
  let c := 2 * ‖S.bracket.toContinuousBilinearMap‖
  have hW : 0 ≤ W := by
    unfold W weightedCurvatureGradient01L1
    exact intervalIntegral.integral_nonneg_of_forall hσt fun _ =>
      mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity)
        (Real.iSup_nonneg fun _ => norm_nonneg _))
  have hWX : ENNReal.ofReal W ≤ ENNReal.ofReal c * X :=
    ofReal_weightedCurvatureGradient01L1_le_curvNorm S S.bracket B hσt h0
  have hmax : 0 ≤ max 1 c := zero_le_one.trans (le_max_left _ _)
  change ENNReal.ofReal ((1 + W) ^ 2) ≤ ENNReal.ofReal (max 1 c ^ 2) * (1 + X) ^ 2
  rw [ENNReal.ofReal_pow (add_nonneg zero_le_one hW), ENNReal.ofReal_add zero_le_one hW,
    ENNReal.ofReal_one, ENNReal.ofReal_pow hmax, ← mul_pow]
  refine pow_le_pow_left' ?_ _
  rw [mul_add, mul_one]
  exact add_le_add
    (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (le_max_left 1 c))
    (hWX.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right 1 c)) zero_le))

/-- Internal (T4a; L13146–13148 and L12528–12534: the `L²`-norm factors). For an integrable,
a.e. nonnegative `f`, `ofReal √(∫ f) = (∫⁻ ofReal f)^{1/2}`. Route:
`ofReal_integral_eq_lintegral_ofReal`, `Real.sqrt_eq_rpow`, `ENNReal.ofReal_rpow_of_nonneg`
(`integral_nonneg_of_ae`). Consumers: `cross_term_expansion` (the helper's
`√(∫ x, Σ_l ‖∇^k G_l‖²)` against the frozen `(∫⁻ x, Σ_i ofReal(twoFormNorm …)²)^{1/2}`), and
the `‖h(s)‖_{L²}` factors of `uh_derivative_estimate1/2`. -/
theorem ofReal_sqrt_integral_eq_lintegral_rpow_half {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) (hf₀ : 0 ≤ᵐ[μ] f) :
    ENNReal.ofReal (Real.sqrt (∫ x, f x ∂μ)) = (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf hf₀, Real.sqrt_eq_rpow,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg_of_ae hf₀) (by norm_num)]

/-- Internal (T4b; L12528–12534, `‖F_B(s)‖_{L^∞}` in `uh_derivative_estimate1/2`). The real sup of
`|F_{B,01}|` is below the frozen `ℝ≥0∞` sup of `twoFormNorm F_B`. Route:
`ofReal_iSup_le_iSup_ofReal` (`CurvatureNormTransfer`) and `twoFormNorm_curvature_eq_norm`
(`SmoothData/EnergyIdentity`). No regularity is needed (a junk real sup, e.g. of an unbounded
family, is `0`, and `0 ≤` anything). -/
theorem ofReal_iSup_norm_curvature01_le_iSup_twoFormNorm (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) :
    ENNReal.ofReal (⨆ z : Torus2, ‖curvature S A z 0 1‖) ≤
      ⨆ z : Torus2, ENNReal.ofReal (twoFormNorm (curvature S A z)) := by
  simp_rw [twoFormNorm_curvature_eq_norm S A]
  exact ofReal_iSup_le_iSup_ofReal _

end Transfers

/-- Internal (T4c; L13136–13157, L13159–13182: hypercontractivity constant). For `p ≥ 2`,
`√(p + 2) ≤ √2 · p^{1/2}` (`p + 2 ≤ 2p`). Route: `Real.sqrt_eq_rpow`, `Real.sqrt_le_sqrt`,
`Real.sqrt_mul`. Consumers: `cross_term_expansion`, `phi_cross_term_estimate` (the first-chaos
helpers' `√(p + 2)` against the frozen `C p^{1/2}`). -/
theorem sqrt_add_two_le_sqrt_two_mul_rpow_half {p : ℝ} (hp : 2 ≤ p) :
    Real.sqrt (p + 2) ≤ Real.sqrt 2 * p ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt (by linarith)


end YangMillsGlobal

end
