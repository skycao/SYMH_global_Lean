/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module
public import YangMillsGlobal.Stochastic.NearYMWholeSlabCurvatureJets
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.Frozen.Section10.CurlSquareExpectationSmoothB
import YangMillsGlobal.Frozen.Section10.RemarkCurlSquareExpectationSmoothB
import YangMillsGlobal.Frozen.Initial.ExistsUniqueSmoothYMFlowFrom
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatKernelCurv
import YangMillsGlobal.YMFlow.SmoothUniqueness
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.FlatCovHeatKernel
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.CurvatureGradientLocalization
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.Stochastic.RefinedExpectations
import YangMillsGlobal.Stochastic.CurlSquareDualityBound
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantDuhamel
import YangMillsGlobal.Global.AdmissibleRestartSmallness
/-! # Comparison of signed bracket traces on a smooth Yang–Mills slab -/
public section
open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology
namespace YangMillsGlobal
universe u
variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
local notation "Conn" => OneFormVal 𝔤
local notation "Kern" => ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn
local notation "ad" S:arg => LinearMap.toContinuousBilinearMap (YMHSetting.bracket S)
local notation "BasisIndex" => Fin (Module.finrank ℝ Conn)
local notation "Grad" => covariantGradientOneForm
open Proofs
/-- Internal (#98; TeX L12709 and L12987–13023). The signed terminal bracket
expectation written as the deterministic sum over Gaussian input columns. -/
@[expose] noncomputable def nearYMWholeSlab_bracketTrace
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → Conn) (q : Kern)
    (a b t : ℝ) : ℝ :=
  ∫ x : Torus2, ∫ z in Prod.fst ⁻¹' Ioc a b,
    ∑ i : Fin (Module.finrank ℝ Conn),
      let v := q z.1 z.2 t x (stdOrthonormalBasis ℝ Conn i)
      inner ℝ (curvature S (B t) x 0 1) (S.bracket (v 0) (v 1))
private theorem slab_integrable {I : Set ℝ} {f : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun p : I × Torus2 => f p.1 p.2)) (r : I) : Integrable (f r) volume :=
  (hf.comp (continuous_const (y := r) |>.prodMk continuous_id)).integrable_of_hasCompactSupport
    (.of_compactSpace _)
private theorem comparison_extend_flow_kernel (S : YMHSetting n 𝔤 V)
    {a T : ℝ} (ha : 0 ≤ a) (haT : a < T) (hT : T ≤ 2)
    {B : ℝ → Torus2 → Conn} {q : Kern}
    (hB : IsYMFlowOn S (Icc 0 T) B) (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    ∃ (A : ℝ → Torus2 → Conn) (p : Kern), IsYMFlowOn S (Icc a (a + 2)) A ∧
      IsCovHeatKernelCurv S S.bracket 2 (fun r => A (a + r)) p ∧
      (∀ t ∈ Icc a T, A t = B t) ∧
      ∀ s ∈ Ioo a T, ∀ t ∈ Ioc s T, ∀ y x, p (s - a) y (t - a) x = q s y t x := by
  obtain ⟨U, hU⟩ := (existsUnique_isSmoothYMFlowFrom S
    (contDiff_torusLift_slice (t := a) hB.1 ⟨ha, haT.le⟩)).1
  let A : ℝ → Torus2 → Conn := fun r => U (r - a)
  have hU₂ : IsYMFlowOn S (Icc 0 2) U := hU.1.mono (fun _ hr => hr.1)
  have hA : IsYMFlowOn S (Icc a (a + 2)) A := by
    have h := hU₂.comp_const_add (-a)
    exact (show IsYMFlowOn S ((fun r : ℝ => -a + r) ⁻¹' Icc 0 2) A by
      simpa only [A, sub_eq_add_neg, add_comm] using h).mono fun r hr =>
        show -a + r ∈ Icc 0 2 from ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hAT : IsYMFlowOn S (Icc a T) A := hA.mono (Icc_subset_Icc_right (by linarith))
  have hEq : ∀ t ∈ Icc a T, A t = B t :=
    isYMFlowOn_Icc_unique S hAT (hB.mono (Icc_subset_Icc_left ha)) (by simpa [A] using hU.2)
  obtain ⟨p, hp⟩ := (existsUnique_isCovHeatKernelCurv S (by norm_num : (0 : ℝ) < 2)
    (hU₂.mono Ioc_subset_Icc_self)).1
  have hpA : IsCovHeatKernelCurv S S.bracket 2 (fun r => A (a + r)) p := by
    simpa only [A, add_comm a, add_sub_cancel_right] using hp
  have hq' := IsCovHeatKernelCurv.comp_const_add S S.bracket ha hq
  have hp' := IsCovHeatKernelCurv.mono_horizon S S.bracket (show T - a ≤ 2 by linarith) hpA
  have hAB : ∀ r ∈ Icc 0 (T - a), A (a + r) = B (a + r) := fun r hr =>
    hEq _ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hp'' : IsCovHeatKernelCurv S S.bracket (T - a) (fun r => B (a + r)) p := by
    refine ⟨hp'.1, fun r hr v hv => ?_⟩
    obtain ⟨f, hf, hfv, hfp⟩ := hp'.2 r hr v hv
    refine ⟨f, ⟨hf.1, fun t ht x => ?_⟩, hfv, hfp⟩
    have ht' := interior_subset ht
    change HasDerivAt (fun r => f r x) (covLapCurv S S.bracket (B (a + t)) (f t) x) t
    rw [← hAB t ⟨hr.1.le.trans ht'.1, ht'.2⟩]
    exact hf.2 t ht x
  have hB' : IsYMFlowOn S (Ioc 0 (T - a)) (fun r => B (a + r)) :=
    (hB.comp_const_add a).mono fun r hr =>
      show a + r ∈ Icc 0 T from ⟨by linarith [hr.1], by linarith [hr.2]⟩
  refine ⟨A, p, hA, hpA, hEq, fun s hs t ht y x => ?_⟩
  have h := isCovHeatKernelCurv_unique_on S hB' _ _ hp'' hq' (s - a) y (t - a) x
    (sub_pos.mpr hs.1) (sub_lt_sub_right ht.1 a) (sub_le_sub_right ht.2 a)
  simpa only [add_comm a, sub_add_cancel] using h

/-- Internal (#98; TeX L12992–13022). Curl and divergence power summed over input columns. -/
private noncomputable abbrev curlDivTrace (S : YMHSetting n 𝔤 V)
    (A : Torus2 → Conn) (q : Kern) (a b t : ℝ) (x : Torus2) : ℝ :=
  ∫ z in Prod.fst ⁻¹' Ioc a b, ∑ i : BasisIndex,
    let v := fun y => q z.1 z.2 t y (stdOrthonormalBasis ℝ Conn i)
    ‖covariantCurl S A v x‖ ^ 2 + ‖covCodiff S.bracket A v x‖ ^ 2
private theorem curlDivTrace_moment {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ → TestDual Conn} (hW : IsCylindricalWiener 𝓕 P W)
    (S : YMHSetting n 𝔤 V) {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbt : b < t)
    (ht : t ≤ a + 2) {A : ℝ → Torus2 → Conn} {p : Kern}
    (hA : IsYMFlowOn S (Icc a (a + 2)) A)
    (hp : IsCovHeatKernelCurv S S.bracket 2 (fun r => A (a + r)) p) (x : Torus2) :
    ∃ (K : ℝ → Torus2 → Conn →L[ℝ] Conn) (X : Ω → Conn), (∀ s ∈ Ioo a t, ∀ y v,
        K s y v 0 = covariantCurl S (A t) (fun z => p (s - a) y (t - a) z v) x ∧
        K s y v 1 = -covCodiff S.bracket (A t) (fun z => p (s - a) y (t - a) z v) x) ∧
      (∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) K r b) (𝓝[>] a) (𝓝 (X ω))) ∧
      (∫⁻ ω, ‖X ω 0‖ₑ ^ 2 ∂P) + (∫⁻ ω, ‖X ω 1‖ₑ ^ 2 ∂P) = ENNReal.ofReal
        (curlDivTrace S (A t) (fun s y r z => p (s - a) y (r - a) z) a b t x) := by
  let b' : ℝ≥0 := ⟨b, ha.trans hab.le⟩
  obtain ⟨K, hK⟩ := exists_curlDivKernel_isCovHeatKernelCurv_shift S hp ht (A t) x
  obtain ⟨X, hX⟩ := hW.exists_ae_tendsto_noisePathIntegral_curlDivKernel_shift
    S ha hA hp (σ := b') hab hbt ht (A t) x hK
  refine ⟨K, X, hK, hX, ?_⟩
  have hSmooth := kernelSmoothOnTailsFrom_curlDivKernel_shift S hp (σ := b') hbt ht (A t) x hK
  obtain ⟨C, -, hC⟩ := exists_norm_curlDivKernel_shift_le S hA hp (σ := b') hbt ht (A t) x hK
  have hRows (i : BasisIndex) := memLp_cylindricalKernelRowOn_of_norm_le hSmooth hC i
  let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤)
  let e := stdOrthonormalBasis ℝ Conn
  have hX₂ := hW.memLp_curlDiv_shift_of_pathwise_tendsto
    S ha hA hp (σ := b') hab hbt ht (A t) x hK hX
  have hi (i : Fin 2) : Integrable (fun ω => ‖X ω i‖ ^ 2) P :=
    ((proj i).comp_memLp' hX₂).norm.integrable_sq
  have hconvert (i : Fin 2) : ENNReal.ofReal (∫ ω, ‖X ω i‖ ^ 2 ∂P) =
      ∫⁻ ω, ‖X ω i‖ₑ ^ 2 ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ fun _ => sq_nonneg _)]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← hconvert, ← hconvert, ← ENNReal.ofReal_add
    (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)]
  congr 1
  have hsq (v : Conn) : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  have hm := hW.integral_sq_norm_clm_of_pathwise_tendsto_from (T := b') ha hab hSmooth hRows hX
    (ContinuousLinearMap.id ℝ Conn) e
  simp only [ContinuousLinearMap.id_apply] at hm
  rw [← integral_add (hi 0) (hi 1)]
  simp_rw [← hsq, hm]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)]
    with z (hz : z.1 ∈ Ioc a b)
  exact Finset.sum_congr rfl fun j _ => by
    have hk := hK z.1 ⟨hz.1, hz.2.trans_lt hbt⟩ z.2 (e j)
    rw [hsq, hk.1, hk.2, norm_neg]
private theorem comparison_growth_bound (S : YMHSetting n 𝔤 V)
    {C₀ ϰ T a b : ℝ} (hC₀ : 0 ≤ C₀) (ha : 0 ≤ a) (hb : b ≤ T)
    {A B : ℝ → Torus2 → Conn} (hAB : ∀ s ∈ Icc a b, A s = B s) :
    gronwallFactor (2 * C₀) (fun s => curvature S (A s)) a b *
      (1 + curvNorm S A (fun s => curvature S (A s)) a b 0) ^ 2 ≤
      lossFactor S C₀ ϰ T B ^ 2 := by
  let F := fun s => curvature S (B s)
  have hGr : gronwallFactor (2 * C₀) (fun s => curvature S (A s)) a b =
      gronwallFactor (2 * C₀) F a b := by
    apply congrArg (ennrealExpMul (2 * C₀))
    exact setLIntegral_congr_fun measurableSet_Icc fun s hs => by simp only [hAB s hs, F]
  have hNorm : curvNorm S A (fun s => curvature S (A s)) a b 0 =
      curvNorm S B F a b 0 := by
    unfold curvNorm
    refine Finset.sum_congr rfl fun j _ => congrArg List.sum (List.map_congr_left fun w _ => ?_)
    have hW (s : ℝ) (hs : s ∈ Icc a b) (c : ℝ) :
        weightedTwoFormSup S A (fun s => curvature S (A s)) w c a s =
          weightedTwoFormSup S B F w c a s := by
      unfold weightedTwoFormSup
      have hword (x : Torus2) : twoFormDerivativeWord S A (fun s => curvature S (A s)) w s x =
          twoFormDerivativeWord S B F w s x := by
        funext i k
        change covariantDerivativeWord S.bracket (A s) (fun x => curvature S (A s) x i k) w x =
          covariantDerivativeWord S.bracket (B s) (fun x => F s x i k) w x
        rw [hAB s hs]
      simp_rw [hword]
    exact congrArg₂ (· + ·) (congrArg (fun v : ℝ≥0∞ => v ^ (1 / 2 : ℝ))
      (setLIntegral_congr_fun measurableSet_Icc fun s hs => by rw [hW s hs]))
      (setLIntegral_congr_fun measurableSet_Icc fun s hs => hW s hs _)
  rw [hGr, hNorm]
  calc
    _ ≤ gronwallFactor (2 * C₀) F 0 T * (1 + curvNorm S B F 0 T 0) ^ 2 :=
      mul_le_mul' (gronwallFactor_mono_interval (by positivity) F ha hb)
        (pow_le_pow_left' (add_le_add le_rfl (curvNorm_mono_interval S B F ha hb 0)) 2)
    _ ≤ lossFactor S C₀ ϰ T B ^ 2 := by
      rw [← gronwallFactor_sq, ← mul_pow]
      apply pow_le_pow_left' _ 2
      exact (mul_le_mul' le_rfl
        ((add_le_add le_rfl (curvNorm_mono_k S B F 0 T (show 0 ≤ 2 by decide))).trans
          (le_self_pow₀ le_self_add (by decide : (10 : ℕ) ≠ 0)))).trans
        (AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T B)
private theorem comparison_flat_weight (S : YMHSetting n 𝔤 V) {a c d t : ℝ}
    (hac : a ≤ c) (hdt : d ≤ t) (ht : t ≤ a + 2)
    {A B : ℝ → Torus2 → Conn} (hAB : ∀ s ∈ Icc c d, A s = B s)
    {p : ℝ → Torus2 → ℝ → Torus2 → ℝ →L[ℝ] ℝ}
    (hp : IsCovHeatKernel (0 : 𝔤 →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 2 (fun _ _ => 0) p) (x : Torus2) :
    (∫⁻ s in Icc c d, ∫⁻ y, ENNReal.ofReal (p (s - a) y (t - a) x 1) *
      ∑ i : Fin 2, ENNReal.ofReal
        (twoFormNorm (covDTwoForm S.bracket (A s) i (curvature S (A s)) y)) ^ 2) =
      curlGradientHeatWeight S B c d t x := by
  unfold curlGradientHeatWeight
  rw [← restrict_Ioo_eq_restrict_Icc]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := c) (b := d))] with s hs
  apply lintegral_congr
  intro y
  rw [isCovHeatKernel_zero_apply_eq_torusHeatKernel_mul hp (sub_pos.mpr (hac.trans_lt hs.1))
    (sub_lt_sub_right (hs.2.trans_le hdt) a) (by linarith : t - a ≤ 2) y x 1,
    mul_one, sub_sub_sub_cancel_right, hAB s (Ioo_subset_Icc_self hs)]
private theorem comparison_curlDiv_estimate (S : YMHSetting n 𝔤 V) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ C₀ in atTop, ∃ D : ℝ, 0 ≤ D ∧
      ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
        {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual Conn},
        IsCylindricalWiener 𝓕 P W →
        ∀ {a b t T ϰ R : ℝ}, 0 ≤ a → a < b → b < t → t ≤ T → T ≤ 2 →
          ∀ {B : ℝ → Torus2 → Conn} {q : Kern},
            IsYMFlowOn S (Icc 0 T) B → IsCovHeatKernelCurv S S.bracket T B q →
            lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal R →
            ∀ x : Torus2, ENNReal.ofReal (curlDivTrace S (B t) q a b t x) ≤
                ENNReal.ofReal (L * (t - b)⁻¹) +
                ENNReal.ofReal (D * (b - a) ^ (4 / 3 : ℝ) * (t - b) ^ (-(1 / 3) : ℝ)) *
                  (ENNReal.ofReal R) ^ 2 * curlGradientHeatWeight S B a b t x +
                ENNReal.ofReal (D * (b - a) ^ (1 / 2 : ℝ) * (t - b) ^ (1 / 2 : ℝ)) *
                  (ENNReal.ofReal R) ^ 2 * curlGradientHeatWeight S B b t t x := by
  obtain ⟨L, hL⟩ := Section10Draft.curl_square_expectation_smoothB S
  refine ⟨max L 0, le_max_right _ _, ?_⟩
  filter_upwards [hL, eventually_ge_atTop (0 : ℝ)] with C₀ hC hC₀
  obtain ⟨D, hD⟩ := hC
  refine ⟨max D 0, le_max_right _ _, ?_⟩
  intro Ω mΩ 𝓕 P hP W hW a b t T ϰ R ha hab hbt htT hT B q hB hq hLoss x
  obtain ⟨A, p, hA, hp, hAB, hpq⟩ :=
    comparison_extend_flow_kernel S ha (hab.trans (hbt.trans_le htT)) hT hB hq
  have ht : t ≤ a + 2 := by linarith
  obtain ⟨p₀, hp₀⟩ := (exists_isCovHeatKernel_and_unique_on_of_smooth_skewAction
    (𝔤 := 𝔤) (B := fun _ _ => 0) (T := 2) (0 : 𝔤 →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
    (fun _ _ _ => by simp) contDiffOn_const).1
  obtain ⟨K, X, hK, hX, hMoment⟩ := curlDivTrace_moment hW S ha hab hbt ht hA hp x
  have hTrace :
      curlDivTrace S (A t) (fun s y r z => p (s - a) y (r - a) z) a b t x =
        curlDivTrace S (B t) q a b t x := by
    rw [hAB t ⟨(hab.trans hbt).le, htT⟩]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)]
      with z (hz : z.1 ∈ Ioc a b)
    dsimp only
    simp_rw [hpq z.1 ⟨hz.1, hz.2.trans_lt (hbt.trans_le htT)⟩ t ⟨hz.2.trans_lt hbt, htT⟩ z.2]
  have h := hD x hW ha hab hbt ht hA hp hp₀ hK hX
  rw [hMoment, hTrace, comparison_flat_weight S le_rfl hbt.le ht
      (fun s hs => hAB s ⟨hs.1, hs.2.trans (hbt.le.trans htT)⟩) hp₀,
    comparison_flat_weight S hab.le le_rfl ht
      (fun s hs => hAB s ⟨hab.le.trans hs.1, hs.2.trans htT⟩) hp₀] at h
  have hg {r : ℝ} (hr : r ≤ T) := (comparison_growth_bound S (ϰ := ϰ) hC₀ ha hr
      (fun s hs => hAB s ⟨hs.1, hs.2.trans hr⟩)).trans (pow_le_pow_left' hLoss 2)
  refine h.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · gcongr
    exact le_max_left _ _
  · rw [mul_assoc _ (gronwallFactor _ _ _ _)]
    exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
      (hg (hbt.le.trans htT))) le_rfl
  · rw [mul_assoc _ (gronwallFactor _ _ _ _)]
    exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
      (hg htT)) le_rfl
private theorem comparison_heat_weight_mass (S : YMHSetting n 𝔤 V) {a b t : ℝ}
    (hab : a < b) (hbt : b ≤ t) {B : ℝ → Torus2 → Conn}
    (hB : IsYMFlowOn S (Icc a b) B) :
    AEMeasurable (curlGradientHeatWeight S B a b t) volume ∧
      (∫⁻ x, curlGradientHeatWeight S B a b t x) =
        ∫⁻ s in Ioc a b, ∫⁻ y, ENNReal.ofReal (‖covDivCurvature S (B s) y‖ ^ 2) := by
  let μ := (volume : Measure Torus2)
  let ν := (volume : Measure ℝ).restrict (Ioo a b)
  let d (s : ℝ) (y : Torus2) := ‖covDivCurvature S (B s) y‖ ^ 2
  let p (x : Torus2) (z : ℝ × Torus2) :=
    ENNReal.ofReal (torusHeatKernel (t - z.1) (x - z.2) * d z.1 z.2)
  have hDc := (hB.continuous_energy_densities S hab).2
  have hC : ContinuousOn (Function.uncurry p) (univ ×ˢ (Ioo a b ×ˢ univ)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let U := (univ ×ˢ (Ioo a b ×ˢ univ) : Set (Torus2 × (ℝ × Torus2)))
    have hK : Continuous (fun z : Ioi (0 : ℝ) × Torus2 => torusHeatKernel z.1 z.2) :=
      continuous_torusLift_slab contDiffOn_torusHeatKernel_lift.continuousOn
    have hv : Continuous (fun z : U => z.val) := continuous_subtype_val
    have hx : Continuous (fun z : U => z.val.1) := continuous_fst.comp hv
    have hs : Continuous (fun z : U => z.val.2.1) := continuous_fst.comp (continuous_snd.comp hv)
    have hy : Continuous (fun z : U => z.val.2.2) := continuous_snd.comp (continuous_snd.comp hv)
    have hk : Continuous (fun z : U => torusHeatKernel (t - z.val.2.1) (z.val.1 - z.val.2.2)) :=
      hK.comp (((continuous_const.sub hs).subtype_mk
        (fun (z : U) => sub_pos.mpr (z.property.2.1.2.trans_le hbt))).prodMk (hx.sub hy))
    let f (z : U) : Icc a b × Torus2 := (⟨z.val.2.1, Ioo_subset_Icc_self z.property.2.1⟩, z.val.2.2)
    have hf : Continuous f :=
      (hs.subtype_mk (fun (z : U) => Ioo_subset_Icc_self z.property.2.1)).prodMk hy
    have hden : Continuous (fun z : U => d z.val.2.1 z.val.2.2) := by
      change Continuous ((fun r : Icc a b × Torus2 => d r.1 r.2) ∘ f)
      exact hDc.comp hf
    exact ENNReal.continuous_ofReal.comp (hk.mul hden)
  have hν : ν.prod μ = ((volume : Measure ℝ).prod μ).restrict (Ioo a b ×ˢ univ) :=
    Measure.restrict_prod_eq_prod_univ (Ioo a b)
  have hp : AEMeasurable (Function.uncurry p) (μ.prod (ν.prod μ)) := by
    have hprod := Measure.prod_restrict (μ := μ) (ν := (volume : Measure ℝ).prod μ)
      (univ : Set Torus2) (Ioo a b ×ˢ (univ : Set Torus2))
    rw [Measure.restrict_univ] at hprod
    rw [hν, hprod]
    exact hC.aemeasurable
      (MeasurableSet.univ.prod (measurableSet_Ioo.prod MeasurableSet.univ))
  have hpRow (x : Torus2) : AEMeasurable (p x) (ν.prod μ) := by
    rw [hν]
    exact (hC.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨mem_univ _, hz⟩)).aemeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have hrow (x : Torus2) : curlGradientHeatWeight S B a b t x = ∫⁻ z, p x z ∂(ν.prod μ) := by
    unfold curlGradientHeatWeight
    rw [← restrict_Ioo_eq_restrict_Icc, lintegral_prod _ (hpRow x)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := a) (b := b))] with s hs
    apply lintegral_congr
    intro y
    simp only [p, d, norm_covDivCurvature_sq, Fin.sum_univ_two,
      twoFormNorm_covDTwoForm_curvature_eq_norm, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_mul
        (torusHeatKernel_pos (sub_pos.mpr (hs.2.trans_le hbt)) (x - y)).le]
  refine ⟨hp.lintegral_prod_right.congr (Eventually.of_forall fun x => (hrow x).symm), ?_⟩
  simp_rw [hrow]
  rw [lintegral_lintegral_swap hp, ← restrict_Ioo_eq_restrict_Ioc]
  have hmass : (fun z => ∫⁻ x, p x z ∂μ) =ᵐ[ν.prod μ] fun z => ENNReal.ofReal (d z.1 z.2) := by
    have hs : ∀ᵐ z ∂(ν.prod μ), z.1 ∈ Ioo a b := by
      rw [hν]
      exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun _ h => h.1
    filter_upwards [hs] with z hz
    have hlag := sub_pos.mpr (hz.2.trans_le hbt)
    let f (x : Torus2) := torusHeatKernel (t - z.1) (x - z.2) * d z.1 z.2
    have hc : Continuous f :=
      ((continuous_torusHeatKernel hlag).comp
        (continuous_id.sub continuous_const)).mul continuous_const
    have hf₀ : ∀ᵐ x ∂μ, 0 ≤ f x :=
      ae_of_all _ fun x => mul_nonneg (torusHeatKernel_pos hlag (x - z.2)).le (sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) hf₀]
    simp only [f, μ, integral_mul_const, integral_sub_right_eq_self,
      integral_torusHeatKernel hlag, one_mul]
  rw [← lintegral_prod _ (hp.lintegral_prod_left.congr hmass), lintegral_congr_ae hmass]
private theorem comparison_continuous_integral {I : Set ℝ} [LocallyCompactSpace I]
    {f : ℝ → Torus2 → ℝ} (hf : Continuous (fun p : I × Torus2 => f p.1 p.2)) :
    ContinuousOn (fun t => ∫ x, f t x) I := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun t : I => ∫ x, f t x)
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ) (f := fun (t : I) x => f t x) hf isCompact_univ
private theorem comparison_lintegral_dissipation (S : YMHSetting n 𝔤 V) {T : ℝ}
    (hT : 0 < T) {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc 0 T) B) :
    (∫⁻ s in Ioc (0 : ℝ) T, ∫⁻ y, ENNReal.ofReal (‖covDivCurvature S (B s) y‖ ^ 2)) =
      ENNReal.ofReal (nearYMWholeSlab_dissipation S B 0 T ^ 2) := by
  let d (s : ℝ) (x : Torus2) := ‖covDivCurvature S (B s) x‖ ^ 2
  have hd := (hB.continuous_energy_densities S hT).2
  have hc := comparison_continuous_integral (f := d) hd
  rw [nearYMWholeSlab_dissipation, Real.sq_sqrt (integral_nonneg (fun _ => integral_nonneg
    fun _ => sq_nonneg _)), ofReal_integral_eq_lintegral_ofReal
      ((hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
      (ae_of_all _ fun _ => integral_nonneg (fun _ => sq_nonneg _))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0 : ℝ)) (b := T))] with s hs
  exact (ofReal_integral_eq_lintegral_ofReal
    (slab_integrable (f := d) hd ⟨s, Ioc_subset_Icc_self hs⟩)
    (ae_of_all _ fun _ => sq_nonneg _)).symm
private theorem comparison_weights_le {T a b t p q : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hbt : b < t) (htT : t ≤ T)
    (hp : 0 ≤ p) (hq : 0 ≤ q + 1) (h : p + (q + 1) = 2) :
    (b - a) ^ p * (t - b) ^ q ≤ T ^ 2 / (t - b) := by
  have hΔ : 0 < t - b := sub_pos.mpr hbt
  have hd : 0 < b - a := sub_pos.mpr hab
  have hT : 0 < T := ha.trans_lt (hab.trans (hbt.trans_le htT))
  have hΔT : t - b ≤ T := by linarith
  have hdT : b - a ≤ T := by linarith
  apply (le_div_iff₀ hΔ).2
  rw [mul_assoc, show (t - b) ^ q * (t - b) = (t - b) ^ (q + 1) by
    rw [Real.rpow_add hΔ, Real.rpow_one]]
  calc
    _ ≤ T ^ p * T ^ (q + 1) := mul_le_mul (Real.rpow_le_rpow hd.le hdT hp)
      (Real.rpow_le_rpow hΔ.le hΔT hq) (by positivity) (by positivity)
    _ = T ^ 2 := by rw [← Real.rpow_add hT, h, Real.rpow_two]
private theorem comparison_integrate_curlDiv (S : YMHSetting n 𝔤 V) {a b t T L D R C : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hbt : b < t) (htT : t ≤ T)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hR : 0 ≤ R) (hSmall : R ^ 2 * T ≤ 1) (hC : 0 < C)
    {B : ℝ → Torus2 → Conn} {q : Kern} (hB : IsYMFlowOn S (Icc 0 T) B)
    (hDiss : nearYMWholeSlab_dissipation S B 0 T ≤ C / Real.sqrt T)
    (hTrace : ∀ x : Torus2, ENNReal.ofReal (curlDivTrace S (B t) q a b t x) ≤
        ENNReal.ofReal (L * (t - b)⁻¹) +
        ENNReal.ofReal (D * (b - a) ^ (4 / 3 : ℝ) * (t - b) ^ (-(1 / 3) : ℝ)) *
          (ENNReal.ofReal R) ^ 2 * curlGradientHeatWeight S B a b t x +
        ENNReal.ofReal (D * (b - a) ^ (1 / 2 : ℝ) * (t - b) ^ (1 / 2 : ℝ)) *
          (ENNReal.ofReal R) ^ 2 * curlGradientHeatWeight S B b t t x) :
    (∫ x, curlDivTrace S (B t) q a b t x) ≤
      (L * (volume : Measure Torus2).real univ + 2 * D * C ^ 2) / (t - b) := by
  have hT : 0 < T := ha.trans_lt (hab.trans (hbt.trans_le htT))
  have hΔ : 0 < t - b := sub_pos.mpr hbt
  obtain ⟨hme₁, hw₁⟩ := comparison_heat_weight_mass S hab hbt.le
    (hB.mono (Icc_subset_Icc ha (hbt.le.trans htT)))
  obtain ⟨hme₂, hw₂⟩ := comparison_heat_weight_mass S hbt le_rfl
    (hB.mono (Icc_subset_Icc (ha.trans hab.le) htT))
  have hbudget : nearYMWholeSlab_dissipation S B 0 T ^ 2 ≤ C ^ 2 / T := by
    simpa only [div_pow, Real.sq_sqrt hT.le] using
      (pow_le_pow_left₀ (show 0 ≤ nearYMWholeSlab_dissipation S B 0 T from Real.sqrt_nonneg _)
        hDiss 2)
  have hw {c d : ℝ} (hc : 0 ≤ c) (hd : d ≤ T) :
      (∫⁻ s in Ioc c d, ∫⁻ y, ENNReal.ofReal (‖covDivCurvature S (B s) y‖ ^ 2)) ≤
        ENNReal.ofReal (C ^ 2 / T) :=
    (lintegral_mono_set (Ioc_subset_Ioc hc hd)).trans
      ((comparison_lintegral_dissipation S hT hB).le.trans (ENNReal.ofReal_le_ofReal hbudget))
  have he := comparison_weights_le (p := 4 / 3) (q := -(1 / 3)) ha hab hbt htT (by norm_num)
    (by norm_num) (by norm_num)
  have hl := comparison_weights_le (p := 1 / 2) (q := 1 / 2) ha hab hbt htT (by norm_num)
    (by norm_num) (by norm_num)
  let A := ENNReal.ofReal (L * (t - b)⁻¹)
  let M := ENNReal.ofReal (D * (T ^ 2 / (t - b))) * (ENNReal.ofReal R) ^ 2
  have hpoint (x : Torus2) : ENNReal.ofReal (curlDivTrace S (B t) q a b t x) ≤
      A + M * curlGradientHeatWeight S B a b t x + M * curlGradientHeatWeight S B b t t x :=
    (hTrace x).trans (add_le_add
    (add_le_add le_rfl (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he hD)) le_rfl) le_rfl))
    (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl hD)) le_rfl) le_rfl))
  have hx := lintegral_mono (μ := (volume : Measure Torus2)) hpoint
  have hmeM₁ : AEMeasurable (fun x => M * curlGradientHeatWeight S B a b t x) volume :=
    aemeasurable_const.mul hme₁
  have hmeM₂ : AEMeasurable (fun x => M * curlGradientHeatWeight S B b t t x) volume :=
    aemeasurable_const.mul hme₂
  rw [lintegral_add_right' _ hmeM₂, lintegral_add_right' _ hmeM₁,
    lintegral_const, lintegral_const_mul'' _ hme₁, lintegral_const_mul'' _ hme₂, hw₁, hw₂] at hx
  have hM : M * ENNReal.ofReal (C ^ 2 / T) ≤ ENNReal.ofReal (D * C ^ 2 / (t - b)) := by
    dsimp only [M]
    rw [← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (R ^ 2 * T) * (D * C ^ 2 / (t - b)) := by field_simp
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hSmall
  have hvol : A * (volume : Measure Torus2) univ =
      ENNReal.ofReal (L * (volume : Measure Torus2).real univ / (t - b)) := by
    dsimp only [A]
    rw [measureReal_def, ← ENNReal.ofReal_toReal (measure_ne_top _ _),
      ← ENNReal.ofReal_mul (by positivity)]
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    congr 1
    rw [div_eq_mul_inv]
    ring
  have hsum := hx.trans (add_le_add (add_le_add hvol.le
    (mul_le_mul' le_rfl (hw ha (hbt.le.trans htT)) |>.trans hM))
    (mul_le_mul' le_rfl (hw (ha.trans hab.le) htT) |>.trans hM))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hsum
  have hNonneg (x : Torus2) : 0 ≤ curlDivTrace S (B t) q a b t x :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hreal : (∫ x, curlDivTrace S (B t) q a b t x) ≤
      L * volume.real (univ : Set Torus2) / (t - b) + D * C ^ 2 / (t - b)
        + D * C ^ 2 / (t - b) := by
    by_cases hi : Integrable (curlDivTrace S (B t) q a b t) volume
    · apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rwa [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hNonneg)]
    · rw [integral_undef hi]
      positivity
  convert hreal using 1
  ring
private theorem comparison_bracket_cyclic (S : YMHSetting n 𝔤 V) (X Y Z : 𝔤) :
    inner ℝ (S.bracket X Y) Z = inner ℝ X (S.bracket Y Z) := by
  rw [S.bracket_swap Y X, inner_neg_left, S.inner_bracket_left, neg_neg]
private theorem comparison_hessian_variation (S : YMHSetting n 𝔤 V)
    (A v w : Torus2 → Conn)
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hv : ContDiff ℝ 2 (v ∘ torusProj))
    (hw : ContDiff ℝ 1 (w ∘ torusProj)) :
    (∑ i : Fin 2, ∑ j : Fin 2, ∫ x, inner ℝ
        (covD S.bracket A j (fun y => v y i) x) (covD S.bracket A j (fun y => w y i) x)) +
      2 * (∫ x, inner ℝ (curvature S A x 0 1)
        (S.bracket (w x 0) (v x 1) + S.bracket (v x 0) (w x 1))) =
      -(∑ i : Fin 2, ∫ x, inner ℝ (covLapCurv S S.bracket A v x i) (w x i)) := by
  let p (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  let u (i : Fin 2) (x : Torus2) := v x i
  let z (i : Fin 2) (x : Torus2) := w x i
  let d (i j : Fin 2) := covD S.bracket A j (u i)
  let F (x : Torus2) := curvature S A x 0 1
  have hu (i : Fin 2) : ContDiff ℝ 2 (u i ∘ torusProj) := (p i).contDiff.comp hv
  have hz (i : Fin 2) : ContDiff ℝ 1 (z i ∘ torusProj) := (p i).contDiff.comp hw
  have hd (i j : Fin 2) : ContDiff ℝ 1 (d i j ∘ torusProj) :=
    contDiff_covD_comp_torusProj S.bracket hA (by simpa only [one_add_one_eq_two] using hu i) j
  have hzc (i : Fin 2) := continuous_of_continuous_comp_torusProj (hz i).continuous
  have huc (i : Fin 2) := continuous_of_continuous_comp_torusProj (hu i).continuous
  have hF : Continuous F := by
    change Continuous (fun x => curvature S A x 0 1)
    unfold curvature
    exact ((continuous_torusPartial ((p 1).contDiff.comp hA) 0).sub
      (continuous_torusPartial ((p 0).contDiff.comp hA) 1)).add
      (((ad S).continuous.comp
        (continuous_of_continuous_comp_torusProj ((p 0).contDiff.comp hA).continuous)).clm_apply
        (continuous_of_continuous_comp_torusProj ((p 1).contDiff.comp hA).continuous))
  let H (i : Fin 2) (x : Torus2) := (2 : ℝ) •
    ∑ j : Fin 2, S.bracket (curvature S A x i j) (u j x)
  have H₀ : H 0 = fun x => (2 : ℝ) • S.bracket (F x) (u 1 x) := by
    funext x
    simp only [H, F, Fin.sum_univ_two, curvature_self, map_zero, LinearMap.zero_apply, zero_add]
  have H₁ : H 1 = fun x => -((2 : ℝ) • S.bracket (F x) (u 0 x)) := by
    funext x
    simp only [H, F, Fin.sum_univ_two, curvature_self, map_zero, LinearMap.zero_apply, add_zero,
      curvature_swap S A x 0 1, map_neg, LinearMap.neg_apply, smul_neg]
  have hbr {f g : Torus2 → 𝔤} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun x => S.bracket (f x) (g x)) :=
    ((ad S).continuous.comp hf).clm_apply hg
  have hH (i : Fin 2) : Continuous (H i) := by
    fin_cases i
    · change Continuous (H 0)
      rw [H₀]
      exact (hbr hF (huc 1)).const_smul _
    · change Continuous (H 1)
      rw [H₁]
      exact ((hbr hF (huc 0)).const_smul _).neg
  have hInt {f : Torus2 → ℝ} (hf : Continuous f) : Integrable f volume :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpot : (∑ i : Fin 2, ∫ x, inner ℝ (H i x) (z i x)) =
      -2 * (∫ x, inner ℝ (F x) (S.bracket (z 0 x) (u 1 x) + S.bracket (u 0 x) (z 1 x))) := by
    rw [Fin.sum_univ_two, ← integral_add (hInt ((hH 0).inner (hzc 0)))
      (hInt ((hH 1).inner (hzc 1))), ← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [H₀, H₁, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
      comparison_bracket_cyclic S, inner_add_right]
    rw [S.bracket_swap (z 0 x) (u 1 x), inner_neg_right]
    ring
  have hLap (i : Fin 2) : Continuous (covLap S.bracket A (u i)) := by
    change Continuous (fun x => ∑ j : Fin 2, covD S.bracket A j (d i j) x)
    simp only [Fin.sum_univ_two]
    exact (continuous_covD_bracket S hA (hd i 0) 0).add
      (continuous_covD_bracket S hA (hd i 1) 1)
  have hSum (i : Fin 2) :
      (∑ j : Fin 2, ∫ x, inner ℝ (d i j x) (covD S.bracket A j (z i) x)) =
        -(∫ x, inner ℝ (covLap S.bracket A (u i) x) (z i x)) := by
    have hIBP (j : Fin 2) := integral_inner_covD_eq_neg S hA (hd i j) (hz i) j
    rw [Fin.sum_univ_two, ← neg_inj, neg_add, ← hIBP 0, ← hIBP 1, neg_neg]
    simp only [covLap, Fin.sum_univ_two, inner_add_left]
    rw [integral_add (hInt ((continuous_covD_bracket S hA (hd i 0) 0).inner (hzc i)))
      (hInt ((continuous_covD_bracket S hA (hd i 1) 1).inner (hzc i)))]
  have hWork (i : Fin 2) :
      (∫ x, inner ℝ (covLapCurv S S.bracket A v x i) (w x i)) =
        (∫ x, inner ℝ (covLap S.bracket A (u i) x) (z i x)) +
          ∫ x, inner ℝ (H i x) (z i x) := by
    change (∫ x, inner ℝ (covLap S.bracket A (u i) x + H i x) (z i x)) = _
    simp_rw [inner_add_left]
    exact integral_add (hInt ((hLap i).inner (hzc i))) (hInt ((hH i).inner (hzc i)))
  change (∑ i : Fin 2, ∑ j : Fin 2, ∫ x, inner ℝ (d i j x) (covD S.bracket A j (z i) x)) + _ = _
  simp only [hSum, hWork, Finset.sum_add_distrib, Finset.sum_neg_distrib, hpot]
  ring
private theorem comparison_integral_derivative {a b : ℝ} {f g : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun p : Icc a b × Torus2 => f p.1 p.2))
    (hg : Continuous (fun p : Icc a b × Torus2 => g p.1 p.2))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => f r x) (g t x) t)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun r => ∫ x, f r x) (∫ x, g t x) t := by
  let I := Icc a b
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let s (r : ℝ) (hr : r ∈ Ioo a b) : I := ⟨r, Ioo_subset_Icc_self hr⟩
  obtain ⟨L, hL⟩ := isCompact_univ.bddAbove_image hg.norm.continuousOn
  have hNear : ∀ᶠ r in 𝓝 t, r ∈ Ioo a b := Ioo_mem_nhds ht.1 ht.2
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hNear
    (hNear.mono fun r hr => (slab_integrable hf (s r hr)).aestronglyMeasurable)
    (slab_integrable hf (s t ht)) (slab_integrable hg (s t ht)).aestronglyMeasurable
    (Eventually.of_forall fun x r hr =>
      hL ⟨((⟨r, Ioo_subset_Icc_self hr⟩ : I), x), mem_univ _, rfl⟩)
    (integrable_const L) (Eventually.of_forall fun x r hr => hd r hr x)).2
private theorem comparison_hasDerivAt_bracket (S : YMHSetting n 𝔤 V)
    {f g : ℝ → 𝔤} {df dg : 𝔤} {t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun r => S.bracket (f r) (g r))
      (S.bracket (f t) dg + S.bracket df (g t)) t := by
  let A := ad S
  simpa only [A, Function.comp_apply, LinearMap.toContinuousBilinearMap_apply, add_comm] using
    (A.hasFDerivAt.comp_hasDerivAt t hf).clm_apply hg
private theorem comparison_covLapCurv_smooth (S : YMHSetting n 𝔤 V) {a b : ℝ}
    (hab : a < b) {B v : ℝ → Torus2 → Conn}
    (hB : IsYMFlowOn S (Icc a b) B)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => v p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      covLapCurv S S.bracket (B p.1) (v p.1) (torusProj p.2)) (Icc a b ×ˢ univ) := by
  let p (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have hi (i : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun r : ℝ × (Fin 2 → ℝ) => v r.1 (torusProj r.2) i) (Icc a b ×ˢ univ) :=
    (p i).contDiff.comp_contDiffOn hv
  have hD (i j : Fin 2) :=
    contDiffOn_covD_torusLift S.bracket hab (m := (⊤ : ℕ∞)) (u := fun t x => v t x i) hB.1
      (by simpa using hi i) j
  have hDD (i j : Fin 2) := contDiffOn_covD_torusLift S.bracket hab (m := (⊤ : ℕ∞))
      (u := fun t => covD S.bracket (B t) j (fun x => v t x i)) hB.1 (by simpa using hD i j) j
  have hF (i j : Fin 2) := contDiffOn_curvature_torusLift S hab (m := (⊤ : ℕ∞))
    (by simpa using hB.1) i j
  apply (contDiffOn_piLp 2).2
  intro i
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun r : ℝ × (Fin 2 → ℝ) =>
    (∑ j : Fin 2, covD S.bracket (B r.1) j
      (covD S.bracket (B r.1) j (fun z => v r.1 z i)) (torusProj r.2)) +
    (2 : ℝ) • ∑ j : Fin 2, S.bracket (curvature S (B r.1) (torusProj r.2) i j)
      (v r.1 (torusProj r.2) j)) (Icc a b ×ˢ univ)
  have hb (j : Fin 2) := ((ad S).contDiff.comp_contDiffOn (hF i j)).clm_apply
      ((p j).contDiff.comp_contDiffOn hv)
  simp only [Fin.sum_univ_two]
  exact ((hDD i 0).add (hDD i 1)).add (((hb 0).add (hb 1)).const_smul (2 : ℝ))
private theorem comparison_bracket_pair_le (S : YMHSetting n 𝔤 V) (X Y Z : 𝔤) :
    |inner ℝ X (S.bracket Y Z)| ≤ ‖X‖ * (‖ad S‖ * ‖Y‖ * ‖Z‖) :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((ad S).le_opNorm₂ Y Z) (norm_nonneg _))
private theorem comparison_curvature_variation (S : YMHSetting n 𝔤 V)
    (A v : Torus2 → Conn) (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (hF : ContDiff ℝ 2 ((fun x => curvature S A x 0 1) ∘ torusProj)) :
    (∫ x, inner ℝ (covLap S.bracket A (fun y => curvature S A y 0 1) x)
      (S.bracket (v x 0) (v x 1))) ≤
      4 * ‖ad S‖ *
        ∫ x, ‖covDivCurvature S A x‖ * ‖v x‖ * ‖Grad S.bracket A v x‖ := by
  let F (x : Torus2) := curvature S A x 0 1
  let D (i j : Fin 2) := covD S.bracket A j (fun z => v z i)
  let G (j : Fin 2) := covD S.bracket A j F
  let P (x : Torus2) := S.bracket (v x 0) (v x 1)
  let U (x : Torus2) := ‖covDivCurvature S A x‖ * ‖v x‖ * ‖Grad S.bracket A v x‖
  let M := ‖ad S‖
  have hM : 0 ≤ M := norm_nonneg (ad S)
  have hv' (i : Fin 2) : ContDiff ℝ 1 ((fun x => v x i) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp hv
  have hP : ContDiff ℝ 1 (P ∘ torusProj) := ((ad S).contDiff.comp (hv' 0)).clm_apply (hv' 1)
  have hG (j : Fin 2) : ContDiff ℝ 1 (G j ∘ torusProj) :=
    contDiff_covD_comp_torusProj S.bracket hA (by simpa only [one_add_one_eq_two] using hF) j
  have hGc (j : Fin 2) := continuous_of_continuous_comp_torusProj (hG j).continuous
  have hPc := continuous_of_continuous_comp_torusProj hP.continuous
  have hi {f : Torus2 → ℝ} (hf : Continuous f) : Integrable f volume :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hUc : Continuous U := by
    have hdiv : Continuous (covDivCurvature S A) := by
      apply (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact (hGc 1).congr fun x => (covDivCurvature_apply_zero S A x).symm
      · exact (hGc 0).neg.congr fun x => (covDivCurvature_apply_one S A x).symm
    have hg : Continuous (Grad S.bracket A v) := by
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
          continuous_covD_bracket S hA (hv' i) j))
    exact (hdiv.norm.mul (continuous_of_continuous_comp_torusProj hv.continuous).norm).mul hg.norm
  have hG_le (j : Fin 2) (x : Torus2) : ‖G j x‖ ≤ ‖covDivCurvature S A x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_covDivCurvature_sq S A]
    fin_cases j
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have hD_le (i j : Fin 2) (x : Torus2) :
      ‖D i j x‖ ≤ ‖Grad S.bracket A v x‖ :=
    (PiLp.norm_apply_le ((Grad S.bracket A v x) i) j).trans
      (PiLp.norm_apply_le _ i)
  have hb (j : Fin 2) :
      -(∫ x, inner ℝ (G j x) (covD S.bracket A j P x)) ≤ 2 * M * ∫ x, U x := by
    rw [← integral_neg, ← integral_const_mul]
    refine integral_mono (hi ((hGc j).inner (continuous_covD_bracket S hA hP j))).neg
      (hi (hUc.const_mul _)) fun x => ?_
    rw [show covD S.bracket A j P x = S.bracket (D 0 j x) (v x 1) +
        S.bracket (v x 0) (D 1 j x) from
      covD_bracket_apply S A ((hv' 0).differentiable (by simp))
        ((hv' 1).differentiable (by simp)) j x,
      inner_add_right, neg_add]
    have h₀ := (neg_le_abs _).trans (comparison_bracket_pair_le S (G j x) (D 0 j x) (v x 1))
    have h₁ := (neg_le_abs _).trans (comparison_bracket_pair_le S (G j x) (v x 0) (D 1 j x))
    have h₀' : ‖G j x‖ * (M * ‖D 0 j x‖ * ‖v x 1‖) ≤ M * U x := calc
      _ ≤ ‖covDivCurvature S A x‖ * (M * ‖Grad S.bracket A v x‖ * ‖v x‖) :=
        mul_le_mul (hG_le j x) (mul_le_mul (mul_le_mul_of_nonneg_left (hD_le 0 j x) hM)
          (PiLp.norm_apply_le (v x) 1) (norm_nonneg _) (by positivity))
            (by positivity) (norm_nonneg _)
      _ = _ := by dsimp [U]; ring
    have h₁' : ‖G j x‖ * (M * ‖v x 0‖ * ‖D 1 j x‖) ≤ M * U x := calc
      _ ≤ ‖covDivCurvature S A x‖ * (M * ‖v x‖ * ‖Grad S.bracket A v x‖) :=
        mul_le_mul (hG_le j x) (mul_le_mul
          (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (v x) 0) hM)
          (hD_le 1 j x) (norm_nonneg _) (by positivity)) (by positivity) (norm_nonneg _)
      _ = _ := by dsimp [U]; ring
    linarith only [h₀.trans h₀', h₁.trans h₁']
  change (∫ x, inner ℝ (covLap S.bracket A F x) (P x)) ≤ 4 * M * ∫ x, U x
  simp only [covLap, Fin.sum_univ_two, inner_add_left]
  rw [integral_add (hi ((continuous_covD_bracket S hA (hG 0) 0).inner hPc))
    (hi ((continuous_covD_bracket S hA (hG 1) 1).inner hPc)),
    integral_inner_covD_eq_neg S hA (hG 0) hP 0, integral_inner_covD_eq_neg S hA (hG 1) hP 1]
  linarith only [hb 0, hb 1]
/-- Internal (#98; TeX L12941–12958). Hessian of a spatial kernel column. -/
private noncomputable abbrev comparison_hessian
    (S : YMHSetting n 𝔤 V) (A v : Torus2 → Conn) : ℝ :=
  (∑ i : Fin 2, ∑ j : Fin 2, ∫ x, ‖covD S.bracket A j (fun z => v z i) x‖ ^ 2) +
    4 * ∫ x, inner ℝ (curvature S A x 0 1) (S.bracket (v x 0) (v x 1))
private theorem comparison_connection_work_le (S : YMHSetting n 𝔤 V)
    (A v : Torus2 → Conn) (x : Torus2) (i j : Fin 2) :
    inner ℝ (covD S.bracket A j (fun y => v y i) x)
        (S.bracket ((-covDivCurvature S A x) j) (v x i)) ≤
      ‖ad S‖ *
        (‖covDivCurvature S A x‖ * ‖v x‖ * ‖Grad S.bracket A v x‖) := by
  let d := Grad S.bracket A v x
  let X := covDivCurvature S A x
  let M := ‖ad S‖
  have hD : ‖d i j‖ ≤ ‖d‖ := (PiLp.norm_apply_le (d i) j).trans (PiLp.norm_apply_le d i)
  have hX : ‖(-X) j‖ ≤ ‖X‖ := (PiLp.norm_apply_le (-X) j).trans_eq (norm_neg X)
  change inner ℝ (d i j) (S.bracket ((-X) j) (v x i)) ≤ M * (‖X‖ * ‖v x‖ * ‖d‖)
  calc
    _ ≤ |inner ℝ (d i j) (S.bracket ((-X) j) (v x i))| := le_abs_self _
    _ ≤ _ := comparison_bracket_pair_le S (d i j) ((-X) j) (v x i)
    _ ≤ ‖d‖ * (M * ‖X‖ * ‖v x‖) := by gcongr; exact PiLp.norm_apply_le (v x) i
    _ = _ := by ring
private theorem comparison_integrate_rate {a b : ℝ} (hab : a < b)
    {f g : Fin 2 → Fin 2 → ℝ → Torus2 → ℝ} {P Q : ℝ → Torus2 → ℝ} {R : ℝ → ℝ}
    (hf : ∀ i j, Continuous (fun p : Icc a b × Torus2 => f i j p.1 p.2))
    (hg : ∀ i j, Continuous (fun p : Icc a b × Torus2 => g i j p.1 p.2))
    (hP : Continuous (fun p : Icc a b × Torus2 => P p.1 p.2))
    (hQ : Continuous (fun p : Icc a b × Torus2 => Q p.1 p.2))
    (hd : ∀ i j r, r ∈ Ioo a b → ∀ x, HasDerivAt (fun t => f i j t x) (g i j r x) r)
    (hD : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun t => P t x) (Q r x) r)
    (hR : ContinuousOn R (Icc a b))
    (hle : ∀ r ∈ Icc a b, (∑ i : Fin 2, ∑ j : Fin 2, ∫ x, g i j r x) + 4 * ∫ x, Q r x ≤ R r) :
    let H (r : ℝ) := (∑ i : Fin 2, ∑ j : Fin 2, ∫ x, f i j r x) + 4 * ∫ x, P r x
    H b ≤ H a + ∫ r in a..b, R r := by
  intro H
  let G (r : ℝ) := (∑ i : Fin 2, ∑ j : Fin 2, ∫ x, g i j r x) + 4 * ∫ x, Q r x
  have hcH : ContinuousOn H (Icc a b) :=
    (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      comparison_continuous_integral (hf i j)).add ((comparison_continuous_integral hP).const_mul 4)
  have hcG : ContinuousOn G (Icc a b) :=
    (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      comparison_continuous_integral (hg i j)).add ((comparison_continuous_integral hQ).const_mul 4)
  have hG (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt H (G r) r :=
    (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      comparison_integral_derivative (hf i j) (hg i j) (hd i j) hr).add
      ((comparison_integral_derivative hP hQ hD hr).const_mul 4)
  have hGi := hcG.intervalIntegrable_of_Icc (μ := volume) hab.le
  have hm := intervalIntegral.integral_mono_on hab.le hGi (hR.intervalIntegrable_of_Icc hab.le) hle
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcH hG hGi] at hm
  exact sub_le_iff_le_add'.mp hm
private theorem comparison_hessian_drift (S : YMHSetting n 𝔤 V) {a b : ℝ}
    (hab : a < b) {B v : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc a b) B)
    (hv : IsClassicalSolOn (fun r => covLapCurv S S.bracket (B r)) (Icc a b) v) :
    Continuous (fun p : Icc a b × Torus2 => ‖covDivCurvature S (B p.1) p.2‖ * ‖v p.1 p.2‖ *
      ‖Grad S.bracket (B p.1) (v p.1) p.2‖) ∧
    comparison_hessian S (B b) (v b) ≤ comparison_hessian S (B a) (v a) +
      (24 * ‖ad S‖) *
        ∫ r in a..b, ∫ x, ‖covDivCurvature S (B r) x‖ * ‖v r x‖ *
          ‖Grad S.bracket (B r) (v r) x‖ := by
  let I := Icc a b
  let p (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  let u (i : Fin 2) (r : ℝ) (x : Torus2) := v r x i
  let w (r : ℝ) := covLapCurv S S.bracket (B r) (v r)
  let z (i : Fin 2) (r : ℝ) (x : Torus2) := w r x i
  let F (r : ℝ) (x : Torus2) := curvature S (B r) x 0 1
  let G (i : Fin 2) (r : ℝ) (x : Torus2) := covD S.bracket (B r) i (F r) x
  let P (r : ℝ) (x : Torus2) := S.bracket (u 0 r x) (u 1 r x)
  let D (i j : Fin 2) (r : ℝ) (x : Torus2) := covD S.bracket (B r) j (u i r) x
  let E (i j : Fin 2) (r : ℝ) (x : Torus2) := covD S.bracket (B r) j (z i r) x
  let A (r : ℝ) (x : Torus2) := covDivCurvature S (B r) x
  let J (i j : Fin 2) (r : ℝ) (x : Torus2) := S.bracket ((-A r x) j) (u i r x)
  let Y (r : ℝ) (x : Torus2) := covLap S.bracket (B r) (F r) x
  let Z (r : ℝ) (x : Torus2) := S.bracket (z 0 r x) (u 1 r x) + S.bracket (u 0 r x) (z 1 r x)
  let U (r : ℝ) (x : Torus2) := ‖A r x‖ * ‖v r x‖ *
    ‖Grad S.bracket (B r) (v r) x‖
  let M := ‖ad S‖
  let rate (r : ℝ) :=
    (∑ i : Fin 2, ∑ j : Fin 2, 2 * ∫ x, inner ℝ (D i j r x) (E i j r x + J i j r x)) +
      4 * ∫ x, inner ℝ (F r x) (Z r x) + inner ℝ (Y r x) (P r x)
  have hw := comparison_covLapCurv_smooth S hab hB hv.1
  have hu (i : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => u i q.1 (torusProj q.2)) (I ×ˢ univ) :=
    (p i).contDiff.comp_contDiffOn hv.1
  have hz (i : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => z i q.1 (torusProj q.2)) (I ×ˢ univ) :=
    (p i).contDiff.comp_contDiffOn hw
  have hF : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => F q.1 (torusProj q.2)) (I ×ˢ univ) :=
    contDiffOn_curvature_torusLift S hab (by simpa using hB.1) 0 1
  have hD (i j : Fin 2) := contDiffOn_covD_torusLift S.bracket hab (u := u i)
    hB.1 (by simpa using hu i) j
  have hE (i j : Fin 2) := contDiffOn_covD_torusLift S.bracket hab (u := z i)
    hB.1 (by simpa using hz i) j
  have hG (i : Fin 2) := contDiffOn_covD_torusLift S.bracket hab (u := F)
    hB.1 (by simpa using hF) i
  have huc (i : Fin 2) := continuous_torusLift_slab (hu i).continuousOn
  have hzc (i : Fin 2) := continuous_torusLift_slab (hz i).continuousOn
  have hFc : Continuous (fun r : I × Torus2 => F r.1 r.2) :=
    continuous_torusLift_slab hF.continuousOn
  have hDc (i j : Fin 2) : Continuous (fun r : I × Torus2 => D i j r.1 r.2) :=
    continuous_torusLift_slab (hD i j).continuousOn
  have hEc (i j : Fin 2) : Continuous (fun r : I × Torus2 => E i j r.1 r.2) :=
    continuous_torusLift_slab (hE i j).continuousOn
  have hGc (i : Fin 2) : Continuous (fun r : I × Torus2 => G i r.1 r.2) :=
    continuous_torusLift_slab (hG i).continuousOn
  have hAc : Continuous (fun r : I × Torus2 => A r.1 r.2) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (hGc 1).congr fun x => (covDivCurvature_apply_zero S (B x.1) x.2).symm
    · exact (hGc 0).neg.congr fun x => (covDivCurvature_apply_one S (B x.1) x.2).symm
  have hbr {f g : I × Torus2 → 𝔤} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun x => S.bracket (f x) (g x)) :=
    ((ad S).continuous.comp hf).clm_apply hg
  have hJc (i j : Fin 2) : Continuous (fun r : I × Torus2 => J i j r.1 r.2) :=
    hbr ((p j).continuous.comp hAc.neg) (huc i)
  have hYc : Continuous (fun r : I × Torus2 => Y r.1 r.2) := by
    have hGG (i : Fin 2) := contDiffOn_covD_torusLift S.bracket hab (u := G i)
      hB.1 (by simpa using hG i) i
    change Continuous (fun r : I × Torus2 => ∑ i : Fin 2, covD S.bracket (B r.1) i (G i r.1) r.2)
    simp only [Fin.sum_univ_two]
    have hc (i : Fin 2) : Continuous (fun r : I × Torus2 =>
        covD S.bracket (B r.1) i (G i r.1) r.2) :=
      continuous_torusLift_slab (f := fun r => covD S.bracket (B r) i (G i r)) (hGG i).continuousOn
    exact (hc 0).add (hc 1)
  have hPc : Continuous (fun r : I × Torus2 => P r.1 r.2) := hbr (huc 0) (huc 1)
  have hZc : Continuous (fun r : I × Torus2 => Z r.1 r.2) :=
    (hbr (hzc 0) (huc 1)).add (hbr (huc 0) (hzc 1))
  have hUc : Continuous (fun r : I × Torus2 => U r.1 r.2) := by
    have hV := continuous_torusLift_slab hv.1.continuousOn
    have hGrad : Continuous (fun r : I × Torus2 => Grad S.bracket (B r.1) (v r.1) r.2) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => hDc i j))
    exact (hAc.norm.mul hV.norm).mul hGrad.norm
  have hderivD (i j : Fin 2) {r : ℝ} (hr : r ∈ Ioo a b) (x : Torus2) :
      HasDerivAt (fun t => ‖D i j t x‖ ^ 2) (2 * inner ℝ (D i j r x) (E i j r x + J i j r x))
              r := by
    have hi : r ∈ interior I := by simpa only [I, interior_Icc] using hr
    have du (y : Torus2) : HasDerivAt (fun t => u i t y) (z i r y) r :=
      (p i).hasFDerivAt.comp_hasDerivAt r (hv.2 r hi y)
    have hd := hasDerivAt_covD_time S.bracket hi ((hu i).of_le (by simp)) du j x (hB.2 r hi x)
    simpa only [D, E, J, A, two_mul, real_inner_comm (E i j r x + J i j r x),
      real_inner_self_eq_norm_sq] using hd.inner ℝ hd
  have hderivP {r : ℝ} (hr : r ∈ Ioo a b) (x : Torus2) :
      HasDerivAt (fun t => inner ℝ (F t x) (P t x))
        (inner ℝ (F r x) (Z r x) + inner ℝ (Y r x) (P r x)) r := by
    have hi : r ∈ interior I := by simpa only [I, interior_Icc] using hr
    have du (i : Fin 2) : HasDerivAt (fun t => u i t x) (z i r x) r :=
      (p i).hasFDerivAt.comp_hasDerivAt r (hv.2 r hi x)
    have hp := comparison_hasDerivAt_bracket S (du 0) (du 1)
    have hp' : HasDerivAt (fun t => P t x) (Z r x) r := by simpa only [P, Z, add_comm] using hp
    exact (hB.hasDerivAt_curvature hi x).inner ℝ hp'
  have hrate {r : ℝ} (hr : r ∈ Icc a b) : rate r ≤ (24 * M) * ∫ x, U r x := by
    let s : I := ⟨r, hr⟩
    have hJle (i j : Fin 2) : ∫ x, inner ℝ (D i j r x) (J i j r x) ≤ M * ∫ x, U r x := by
      rw [← integral_const_mul]
      exact integral_mono
        (slab_integrable (f := fun t x => inner ℝ (D i j t x) (J i j t x))
          ((hDc i j).inner (hJc i j)) s)
        (slab_integrable (f := fun t x => M * U t x) (hUc.const_mul M) s)
        (fun x => comparison_connection_work_le S (B r) (v r) x i j)
    have ha := contDiff_torusLift_slice hB.1 hr
    have hv₀ := contDiff_torusLift_slice hv.1 hr
    have hw₀ := contDiff_torusLift_slice (f := w) hw hr
    have hf₀ := contDiff_torusLift_slice hF hr
    have hBg : (∫ x, inner ℝ (Y r x) (P r x)) ≤ 4 * M * ∫ x, U r x :=
      comparison_curvature_variation S (B r) (v r)
        (ha.of_le (by simp)) (hv₀.of_le (by simp)) (hf₀.of_le (by simp))
    have hV : (∑ i : Fin 2, ∑ j : Fin 2, ∫ x, inner ℝ (D i j r x) (E i j r x)) +
        2 * (∫ x, inner ℝ (F r x) (Z r x)) = -(∑ i : Fin 2, ∫ x, inner ℝ (w r x i) (w r x i)) :=
      comparison_hessian_variation S (B r) (v r) (w r)
        (ha.of_le (by simp)) (hv₀.of_le (by simp)) (hw₀.of_le (by simp))
    have hneg : -(∑ i : Fin 2, ∫ x, inner ℝ (w r x i) (w r x i)) ≤ 0 :=
      neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => real_inner_self_nonneg)
    have hDEJ (i j : Fin 2) :
        (∫ x, inner ℝ (D i j r x) (E i j r x + J i j r x)) =
          (∫ x, inner ℝ (D i j r x) (E i j r x)) + ∫ x, inner ℝ (D i j r x) (J i j r x) := by
      simp_rw [inner_add_right]
      exact integral_add
        (slab_integrable (f := fun t x => inner ℝ (D i j t x) (E i j t x))
          ((hDc i j).inner (hEc i j)) s)
        (slab_integrable (f := fun t x => inner ℝ (D i j t x) (J i j t x))
          ((hDc i j).inner (hJc i j)) s)
    dsimp only [rate]
    have hsplit : (∫ x, inner ℝ (F r x) (Z r x) + inner ℝ (Y r x) (P r x)) =
        (∫ x, inner ℝ (F r x) (Z r x)) + ∫ x, inner ℝ (Y r x) (P r x) :=
      integral_add (slab_integrable (f := fun t x => inner ℝ (F t x) (Z t x)) (hFc.inner hZc) s)
        (slab_integrable (f := fun t x => inner ℝ (Y t x) (P t x)) (hYc.inner hPc) s)
    rw [hsplit]
    simp only [Fin.sum_univ_two] at hV hneg
    simp only [hDEJ, Fin.sum_univ_two]
    linarith only [hV, hneg, hJle 0 0, hJle 0 1, hJle 1 0, hJle 1 1, hBg]
  have h := comparison_integrate_rate hab (f := fun i j r x => ‖D i j r x‖ ^ 2)
    (g := fun i j r x => 2 * inner ℝ (D i j r x) (E i j r x + J i j r x))
    (fun i j => (hDc i j).norm.pow 2)
    (fun i j => ((hDc i j).inner ((hEc i j).add (hJc i j))).const_mul 2)
    (hFc.inner hPc) ((hFc.inner hZc).add (hYc.inner hPc))
    (fun i j _ hr x => hderivD i j hr x) (fun _ hr x => hderivP hr x)
    ((comparison_continuous_integral hUc).const_mul (24 * M))
    (fun r hr => by simpa only [integral_const_mul] using hrate hr)
  exact ⟨hUc, by simpa only [intervalIntegral.integral_const_mul, comparison_hessian] using h⟩
private theorem comparison_kernel_bounds (S : YMHSetting n 𝔤 V) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ C₀ : ℝ in atTop, ∀ {T ϰ R : ℝ},
      T ≤ 1 → 0 ≤ R → ∀ {B : ℝ → Torus2 → Conn} {q : Kern},
      IsYMFlowOn S (Icc 0 T) B → IsCovHeatKernelCurv S S.bracket T B q →
      lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal R →
      ∀ {s t : ℝ}, 0 < s → s < t → t ≤ T → ∀ y x (v : Conn),
        ‖q s y t x v‖ ≤ R * torusHeatKernel (t - s) (x - y) * ‖v‖ ∧
        ‖Grad S.bracket (B t) (fun z => q s y t z v) x‖ ≤
          D * R * ‖v‖ / ((t - s) * Real.sqrt (t - s)) := by
  obtain ⟨D, hD, hGrad⟩ := exists_norm_covariantGradientOneForm_isCovHeatKernelCurv_le_gaussian
    (𝔨 := 𝔤) (V := V) (n := n) (E := 𝔤)
  let M := ‖ad S‖
  let L := max 1 (2 * M)
  have hM : 0 ≤ M := norm_nonneg (ad S)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨D * L, mul_pos hD hL, ?_⟩
  filter_upwards [eventually_ge_atTop (4 * M)] with C₀ hC₀
  intro T ϰ R hT hR B q hB hq hLoss s t hs hst ht y x v
  let F (r : ℝ) := curvature S (B r)
  let N := curvNorm S B F 0 T 2
  let A := gronwallFactor C₀ F 0 T
  have hC : 0 ≤ C₀ := (mul_nonneg (by norm_num) hM).trans hC₀
  have hAN : A * (1 + N) ^ 10 ≤ ENNReal.ofReal R :=
    (AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T B).trans hLoss
  have hA : A ≤ ENNReal.ofReal R :=
    (le_mul_of_one_le_right zero_le (one_le_pow₀ le_self_add)).trans hAN
  have hExp₀ :
      Real.exp (2 * M * ∫ r in s..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ≤ R :=
    (ENNReal.ofReal_le_ofReal_iff hR).mp
      ((ofReal_exp_curvature01_le_gronwallFactor S B (by positivity) hst.le).trans
        ((gronwallFactor_mono_const (by linarith) F s t).trans
          ((gronwallFactor_mono_interval hC F hs.le ht).trans hA)))
  have hFlow := hB.mono Ioc_subset_Icc_self
  have hδ := sub_pos.mpr hst
  refine ⟨(q s y t x).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right
    ((norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hFlow hq hs hst ht y x).trans
      (mul_le_mul_of_nonneg_right hExp₀ (torusHeatKernel_pos hδ _).le)) (norm_nonneg _)), ?_⟩
  let W := weightedCurvatureGradient01L1 S S.bracket B s t
  let e := Real.exp (2 * ∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S S.bracket (B r) z‖)
  have hW : 0 ≤ W :=
    intervalIntegral.integral_nonneg_of_forall hst.le fun _ => mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by positivity) (Real.iSup_nonneg fun _ => norm_nonneg _))
  have hExp : ENNReal.ofReal e ≤ A :=
    (ofReal_exp_curvatureHeatPotential_le_gronwallFactor S B (by norm_num) hst.le).trans
      ((gronwallFactor_mono_const (by linarith) F s t).trans
        (gronwallFactor_mono_interval hC F hs.le ht))
  have hOne : ENNReal.ofReal (1 + W) ≤ ENNReal.ofReal L * (1 + N) := by
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
    rw [ENNReal.rpow_two, ENNReal.rpow_two]
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, ← ENNReal.ofReal_pow hL.le]
    refine (ofReal_one_add_weightedCurvatureGradient01L1_sq_le_curvNorm S hst.le
      ((hB.1.of_le (by simp)).mono (prod_mono (Icc_subset_Icc hs.le ht) Subset.rfl))).trans ?_
    exact mul_le_mul' le_rfl (pow_le_pow_left' (add_le_add le_rfl
      ((curvNorm_mono_interval S B F hs.le ht 1).trans (curvNorm_mono_k S B F 0 T (by decide)))) 2)
  have hf : e * (1 + W) ≤ L * R := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ e), ENNReal.ofReal_mul hL.le]
    calc
      _ ≤ A * (ENNReal.ofReal L * (1 + N)) := mul_le_mul' hExp hOne
      _ = ENNReal.ofReal L * (A * (1 + N)) := by ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl
        ((mul_le_mul' le_rfl (le_self_pow₀ le_self_add (by decide))).trans hAN)
  refine (hGrad S S.bracket S.bracket_act S.inner_bracket_left hFlow hq hs hst ht
    (by linarith) y x v).trans ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  calc
    _ = D * (e * (1 + W)) * ‖v‖ * Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) := by
      dsimp only [e, W]
      ring
    _ ≤ D * (L * R) * ‖v‖ * 1 := by gcongr
    _ = _ := by ring
private noncomputable abbrev comparison_column_bracket (S : YMHSetting n 𝔤 V)
    (A v : Torus2 → Conn) (x : Torus2) : ℝ :=
  inner ℝ (curvature S A x 0 1) (S.bracket (v x 0) (v x 1))
private theorem comparison_closed_source_continuous {E : Type*} [TopologicalSpace E] {b : ℝ}
    {g : ℝ → Torus2 → Torus2 → E}
    (hg : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      g p.1 (torusProj p.2.1) (torusProj p.2.2)) (Icc 0 b ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × Torus2 × Torus2 => g p.1 p.2.1 p.2.2) (Icc 0 b ×ˢ univ) := by
  let I := Icc (0 : ℝ) b
  let H := I ×ˢ (univ : Set (Torus2 × Torus2))
  rw [continuousOn_iff_continuous_domRestrict]
  have hi : Continuous fun z : H => ((⟨z.val.1, z.property.1⟩ : I), z.val.2) :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  have hc : Continuous (fun z : I × (Torus2 × Torus2) => g z.1 z.2.1 z.2.2) := by
    apply (IsOpenQuotientMap.id.prodMap
      (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap)).continuous_comp_iff.mp
    exact hg.comp_continuous (continuous_subtype_val.prodMap continuous_id)
      (fun z => ⟨z.1.property, mem_univ _⟩)
  exact hc.comp hi
open scoped ContDiff in
private theorem comparison_traces (S : YMHSetting n 𝔤 V) {a b t T : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hbt : b < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → Conn} {q : Kern} (hB : IsYMFlowOn S (Icc 0 T) B)
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    let v (z : ℝ × Torus2) (i : BasisIndex) (x : Torus2) :=
      q z.1 z.2 t x (stdOrthonormalBasis ℝ Conn i)
    let f (z : ℝ × Torus2) := ∫ x, ∑ i, comparison_column_bracket S (B t) (v z i) x
    let h (z : ℝ × Torus2) := ∑ i, comparison_hessian S (B t) (v z i)
    let U := Prod.fst ⁻¹' Ioc a b
    let cd := ∫ x, curlDivTrace S (B t) q a b t x
    IntegrableOn f U ∧ IntegrableOn h U ∧
      nearYMWholeSlab_bracketTrace S B q a b t = ∫ z in U, f z ∧
      (∫ z in U, h z) = cd + 2 * nearYMWholeSlab_bracketTrace S B q a b t ∧
      2 * nearYMWholeSlab_bracketTrace S B q a b t ≤ cd ∧ 0 ≤ cd := by
  intro v f h U cd
  let μ := (volume : Measure (ℝ × Torus2)).restrict U
  let e := stdOrthonormalBasis ℝ Conn
  have hb := ha.trans_lt hab
  obtain ⟨K, hK, hKq⟩ := exists_curvatureKernel_closed_source_joint S S.bracket
    S.inner_bracket_left hb hbt ht (hB.1.mono (prod_mono (Icc_subset_Icc_right ht) Subset.rfl)) hq
  let E := Fin 2 → ℝ
  let I := Icc (0 : ℝ) b
  let V₀ := I ×ˢ (univ : Set (E × E))
  let k (z : ℝ × Torus2) (i : BasisIndex) (x : Torus2) := K z.1 z.2 x (e i)
  let TV := I ×ˢ (univ : Set (Torus2 × Torus2))
  have hKc := comparison_closed_source_continuous (g := K) hK.continuousOn
  have hKp (j : Fin 2) :
      ContinuousOn (fun p : ℝ × Torus2 × Torus2 => torusPartial j (K p.1 p.2.1) p.2.2) TV := by
    apply comparison_closed_source_continuous (g := fun s y x => torusPartial j (K s y) x)
    have hdiff := (uniqueDiffOn_Icc hb).prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := E × E))
    let w : ℝ × E × E := (0, 0, Pi.single j 1)
    have hc := (hK.fderivWithin hdiff
      (show (0 : ℕ∞ω) + 1 ≤ (⊤ : ℕ∞) by simp)).continuousOn.clm_apply
      (continuousOn_const (c := w))
    refine hc.congr fun p hp => ?_
    have hl := ((hasFDerivAt_const (c := p.1) p.2.2).prodMk
      ((hasFDerivAt_const (c := p.2.1) p.2.2).prodMk
        (hasFDerivAt_id (𝕜 := ℝ) p.2.2)))
    have hd := hK.differentiableOn (by simp) _ hp
    have h := hd.hasFDerivWithinAt.comp_hasFDerivAt p.2.2 hl
      (Eventually.of_forall fun z => show (p.1, p.2.1, z) ∈ V₀ from ⟨hp.1, mem_univ _⟩)
    change HasFDerivAt (K p.1 (torusProj p.2.1) ∘ torusProj) _ _ at h
    rw [torusPartial_torusProj h.differentiableAt, h.fderiv]
    rfl
  have ht₀ : t ∈ Icc 0 T := ⟨by linarith, ht⟩
  have hA := contDiff_torusLift_slice hB.1 ht₀
  have hFc : Continuous (fun x => curvature S (B t) x 0 1) :=
    continuous_of_continuous_comp_torusProj
      ((contDiff_torusLift_slice (f := fun r x => curvature S (B r) x 0 1)
        (contDiffOn_curvature_torusLift S (show 0 < T by linarith)
          (m := (⊤ : ℕ∞)) (by simpa using hB.1) 0 1) ht₀).continuous)
  let C (i : BasisIndex) (j l : Fin 2) (z : ℝ × Torus2) (x : Torus2) :=
    covD S.bracket (B t) j (fun x => k z i x l) x
  have hkc (i : BasisIndex) (l : Fin 2) :
      ContinuousOn (fun p : ℝ × Torus2 × Torus2 => k (p.1, p.2.1) i p.2.2 l) TV :=
    (PiLp.proj (𝕜 := ℝ) 2 _ l).continuous.comp_continuousOn (hKc.clm_apply continuousOn_const)
  have hrow (r : ℝ) (hr : r ∈ I) (y : Torus2) : ContDiff ℝ (⊤ : ℕ∞) (K r y ∘ torusProj) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    exact hK.comp_contDiff (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
      (fun _ => ⟨hr, mem_univ _⟩)
  have hCc (i : BasisIndex) (j l : Fin 2) :
      ContinuousOn (fun p : ℝ × Torus2 × Torus2 => C i j l (p.1, p.2.1) p.2.2) TV := by
    let L := (PiLp.proj (𝕜 := ℝ) 2 _ l).comp (ContinuousLinearMap.apply ℝ Conn (e i))
    have hBase := (L.continuous.comp_continuousOn (hKp j)).add
      (((ad S).continuous.comp_continuousOn
        (((PiLp.proj (𝕜 := ℝ) 2 _ j).continuous.comp
          (continuous_of_continuous_comp_torusProj hA.continuous)).comp
            (continuous_snd.comp continuous_snd)).continuousOn).clm_apply (hkc i l))
    refine hBase.congr fun p hp => ?_
    change C i j l (p.1, p.2.1) p.2.2 = L (torusPartial j (K p.1 p.2.1) p.2.2) + _
    rw [show C i j l (p.1, p.2.1) p.2.2 =
        torusPartial j (fun y => L (K p.1 p.2.1 y)) p.2.2 +
          S.bracket (B t p.2.2 j) (k (p.1, p.2.1) i p.2.2 l) from rfl,
      torusPartial_clm_comp L ((hrow p.1 hp.1 p.2.1).of_le (by simp))]
    rfl
  let bD (z : ℝ × Torus2) (x : Torus2) := ∑ i, comparison_column_bracket S (B t) (k z i) x
  let cD (z : ℝ × Torus2) (x : Torus2) :=
    ∑ i, (‖C i 0 1 z x - C i 1 0 z x‖ ^ 2 + ‖C i 0 0 z x + C i 1 1 z x‖ ^ 2)
  have hbD : ContinuousOn (fun p : ℝ × Torus2 × Torus2 => bD (p.1, p.2.1) p.2.2) TV :=
    continuousOn_finsetSum _ fun i _ =>
      (hFc.comp (continuous_snd.comp continuous_snd)).continuousOn.inner
        (((ad S).continuous.comp_continuousOn (hkc i 0)).clm_apply (hkc i 1))
  have hcD : ContinuousOn (fun p : ℝ × Torus2 × Torus2 => cD (p.1, p.2.1) p.2.2) TV :=
    continuousOn_finsetSum _ fun i _ =>
      (((hCc i 0 1).sub (hCc i 1 0)).norm.pow 2).add (((hCc i 0 0).add (hCc i 1 1)).norm.pow 2)
  have hInt {g : (ℝ × Torus2) → Torus2 → ℝ}
      (hg : ContinuousOn (fun p : ℝ × Torus2 × Torus2 => g (p.1, p.2.1) p.2.2) TV) :
      Integrable (Function.uncurry g) (μ.prod (volume : Measure Torus2)) := by
    have h₁ : ContinuousOn (Function.uncurry g)
        ((I ×ˢ (univ : Set Torus2)) ×ˢ (univ : Set Torus2)) :=
      hg.comp (f := fun p : (ℝ × Torus2) × Torus2 => (p.1.1, p.1.2, p.2))
        (by fun_prop) (fun p hp => ⟨hp.1.1, mem_univ _⟩)
    dsimp only [μ, U]
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (h₁.integrableOn_compact
      ((isCompact_Icc.prod isCompact_univ).prod isCompact_univ)).mono_set
      (fun p hp => ⟨⟨⟨ha.trans hp.1.1.le, hp.1.2⟩, mem_univ _⟩, mem_univ _⟩)
  have hμ : ∀ᵐ z : ℝ × Torus2 ∂μ, z.1 ∈ Ioc a b :=
    ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)
  have hqk (z : ℝ × Torus2) (hz : z.1 ∈ Ioc a b) : ∀ i, v z i = k z i := fun i =>
    funext fun x => congrArg (fun L : Conn →L[ℝ] Conn => L (e i))
      (hKq z.1 ⟨ha.trans_lt hz.1, hz.2⟩ z.2 x).symm
  have hBq : ∀ᵐ z ∂μ, ∀ x, bD z x = ∑ i, comparison_column_bracket S (B t) (v z i) x :=
    hμ.mono fun z hz x => by simp only [bD, hqk z hz]
  have hCq : ∀ᵐ z ∂μ, ∀ x, cD z x = ∑ i, (‖covariantCurl S (B t) (v z i) x‖ ^ 2 +
      ‖covCodiff S.bracket (B t) (v z i) x‖ ^ 2) :=
    hμ.mono fun z hz x => by
      simp only [cD, hqk z hz, C, covariantCurl, covCodiff, Fin.sum_univ_two, norm_neg]
  have hFb := (hInt hbD).integral_prod_left.congr
    (hBq.mono fun _ h => integral_congr_ae (ae_of_all _ h))
  have hswap {g : (ℝ × Torus2) → Torus2 → ℝ}
      (hg : Integrable (Function.uncurry g) (μ.prod (volume : Measure Torus2))) :
      (∫ x, ∫ z, g z x ∂μ) = ∫ z, (∫ x, g z x) ∂μ :=
    (integral_integral_swap hg).symm
  have hfSwap : nearYMWholeSlab_bracketTrace S B q a b t = ∫ z, f z ∂μ := by
    rw [← integral_congr_ae (hBq.mono fun _ h => integral_congr_ae (ae_of_all _ h)),
      ← hswap (hInt hbD)]
    exact integral_congr_ae (ae_of_all _ fun x => integral_congr_ae
      (hBq.mono fun z h => (h x).symm))
  have hcdSwap : cd = ∫ z, (∫ x, cD z x) ∂μ := by
    rw [← hswap (hInt hcD)]
    exact integral_congr_ae (ae_of_all _ fun x => integral_congr_ae
      (hCq.mono fun z h => (h x).symm))
  have hCol : ∀ᵐ z ∂μ, h z = (∫ x, cD z x) + 2 * f z ∧ 2 * f z ≤ ∫ x, cD z x := by
    filter_upwards [hμ, hCq] with z hz hzC
    have hv (i : BasisIndex) : ContDiff ℝ (⊤ : ℕ∞) (v z i ∘ torusProj) := by
      rw [hqk z hz]
      exact (ContinuousLinearMap.apply ℝ Conn (e i)).contDiff.comp
        (hrow z.1 ⟨ha.trans hz.1.le, hz.2⟩ z.2)
    have h₁ (i : BasisIndex) := (two_mul_integral_inner_curvature_bracket_eq S (B t) (v z i)
        (hA.of_le (by simp)) ((hv i).of_le (by simp))).1
    rw [show f z = ∑ i, ∫ x, comparison_column_bracket S (B t) (v z i) x from
      integral_finsetSum _ (fun i _ => by
        have hcv := continuous_of_continuous_comp_torusProj (hv i).continuous
        exact (hFc.inner (((ad S).continuous.comp
          ((PiLp.proj (𝕜 := ℝ) 2 _ 0).continuous.comp hcv)).clm_apply
          ((PiLp.proj (𝕜 := ℝ) 2 _ 1).continuous.comp hcv))).integrable_of_hasCompactSupport
          (.of_compactSpace _))]
    have hc_eq : (∫ x, cD z x) = ∑ i, ((∫ x, ‖covariantCurl S (B t) (v z i) x‖ ^ 2) +
        (∫ x, ‖covCodiff S.bracket (B t) (v z i) x‖ ^ 2)) := by
      simp_rw [hzC]
      have hD (i : BasisIndex) (j l : Fin 2) :
          Continuous (covD S.bracket (B t) j (fun y => v z i y l)) :=
        continuous_covD_bracket S (u := fun y => v z i y l) (hA.of_le (by simp))
          (((PiLp.proj (𝕜 := ℝ) 2 _ l).contDiff.comp (hv i)).of_le (by simp)) j
      have hcurl (i : BasisIndex) : Continuous (covariantCurl S (B t) (v z i)) :=
        (hD i 0 1).sub (hD i 1 0)
      have hdiv (i : BasisIndex) : Continuous (covCodiff S.bracket (B t) (v z i)) := by
        change Continuous (fun x => -(∑ j : Fin 2, covD S.bracket (B t) j (fun y => v z i y j) x))
        simp only [Fin.sum_univ_two]
        exact ((hD i 0 0).add (hD i 1 1)).neg
      have hI (i : BasisIndex) :
          Integrable (fun x => ‖covariantCurl S (B t) (v z i) x‖ ^ 2) volume :=
        ((hcurl i).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hJ (i : BasisIndex) :
          Integrable (fun x => ‖covCodiff S.bracket (B t) (v z i) x‖ ^ 2) volume :=
        ((hdiv i).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [integral_finsetSum _ (f := fun i x => ‖covariantCurl S (B t) (v z i) x‖ ^ 2 +
        ‖covCodiff S.bracket (B t) (v z i) x‖ ^ 2) (fun i _ => (hI i).add (hJ i))]
      exact Finset.sum_congr rfl fun i _ => integral_add (hI i) (hJ i)
    rw [hc_eq, Finset.mul_sum]
    constructor
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        dsimp only [comparison_hessian]
        have hi := h₁ i
        dsimp only at hi
        linarith
    · exact Finset.sum_le_sum fun i _ => by
        have hi := h₁ i
        dsimp only [comparison_column_bracket] at hi ⊢
        rw [hi]
        exact sub_le_self _ (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
          integral_nonneg fun x => sq_nonneg ‖covD S.bracket (B t) l (fun y => v z i y j) x‖)
  have hIc : Integrable (fun z => ∫ x, cD z x) μ := (hInt hcD).integral_prod_left
  have hh : Integrable h μ := (hIc.add (hFb.const_mul 2)).congr (hCol.mono fun _ hz => hz.1.symm)
  refine ⟨hFb, hh, hfSwap, ?_, ?_, integral_nonneg ?_⟩
  · rw [integral_congr_ae (hCol.mono fun _ hz => hz.1), integral_add hIc (hFb.const_mul 2),
      integral_const_mul, hfSwap, hcdSwap]
  · rw [hfSwap, hcdSwap, ← integral_const_mul]
    exact integral_mono_ae (hFb.const_mul 2) hIc (hCol.mono fun _ hz => hz.2)
  · exact fun x => integral_nonneg fun z => Finset.sum_nonneg fun i _ =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)
private theorem comparison_integral_majorant {a b : ℝ} (hab : a ≤ b) {f g : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun p : Icc a b × Torus2 => f p.1 p.2))
    (hg : Continuous (fun p : Icc a b × Torus2 => g p.1 p.2))
    (hle : ∀ t ∈ Icc a b, ∀ x, f t x ≤ g t x) :
    (∫ t in a..b, ∫ x, f t x) ≤ ∫ t in a..b, ∫ x, g t x :=
  intervalIntegral.integral_mono_on hab
    ((comparison_continuous_integral hf).intervalIntegrable_of_Icc hab)
    ((comparison_continuous_integral hg).intervalIntegrable_of_Icc hab) fun t ht =>
      integral_mono (slab_integrable hf ⟨t, ht⟩)
        (slab_integrable hg ⟨t, ht⟩) (hle t ht)
private theorem comparison_integral_lag {a b t : ℝ} (hab : a < b) (hbt : b < t) :
    (∫ s in Ioc a b, ((t - s) * Real.sqrt (t - s))⁻¹) ≤ 2 / Real.sqrt (t - b) := by
  rw [← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_comp_sub_left (f := fun r : ℝ => (r * Real.sqrt r)⁻¹) t]
  have hs := sub_le_sub_left hab.le t
  have hn : 0 ∉ uIcc (t - b) (t - a) := by
    rw [uIcc_of_le hs]
    exact fun h => (sub_pos.mpr hbt).not_ge h.1
  have he : (∫ r in t - b..t - a, (r * Real.sqrt r)⁻¹) =
      ∫ r in t - b..t - a, r ^ (-(3 / 2) : ℝ) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hs] at hr
    have hr₀ := (sub_pos.mpr hbt).trans_le hr.1
    change (r * Real.sqrt r)⁻¹ = r ^ (-(3 / 2) : ℝ)
    rw [show -(3 / 2 : ℝ) = -(1 + 1 / 2) by ring, Real.rpow_neg hr₀.le,
      Real.rpow_add hr₀, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [he, integral_rpow (Or.inr ⟨by norm_num, hn⟩), show -(3 / 2 : ℝ) + 1 = -(1 / 2) by ring,
    Real.rpow_neg (sub_pos.mpr hbt).le, ← Real.sqrt_eq_rpow]
  simp only [div_eq_mul_inv]
  linarith only [Real.rpow_nonneg (by linarith : 0 ≤ t - a) (-(1 / 2))]
private theorem comparison_trace_drift (S : YMHSetting n 𝔤 V) {a b t T D R C : ℝ}
    (ha : 0 < a) (hab : a < b) (hbt : b < t) (ht : t < T)
    (hD : 0 < D) (hR : 0 ≤ R) (hC : 0 < C)
    {B : ℝ → Torus2 → Conn} {q : Kern} (hB : IsYMFlowOn S (Icc 0 T) B)
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (hDiss : nearYMWholeSlab_dissipation S B 0 T ≤ C / Real.sqrt T)
    (hK : ∀ {s r : ℝ}, 0 < s → s < r → r ≤ T → ∀ y x (v : Conn),
      ‖q s y r x v‖ ≤ R * torusHeatKernel (r - s) (x - y) * ‖v‖ ∧
      ‖Grad S.bracket (B r) (fun z => q s y r z v) x‖ ≤
        D * R * ‖v‖ / ((r - s) * Real.sqrt (r - s))) :
    let J (r : ℝ) := ∫ z in Prod.fst ⁻¹' Ioc a b, ∑ i : BasisIndex,
      comparison_hessian S (B r) (fun x => q z.1 z.2 r x (stdOrthonormalBasis ℝ Conn i))
    J T ≤ J t + (24 * ‖ad S‖ * D * (Module.finrank ℝ Conn : ℝ) *
      ((volume : Measure Torus2).real univ + C ^ 2)) * (R ^ 2 / Real.sqrt (t - b)) := by
  intro J
  let μ₀ := (volume : Measure Torus2)
  let ν (a b : ℝ) := (volume : Measure ℝ).restrict (Ioc a b)
  let μ := (ν t T).prod μ₀
  let η := (ν a b).prod μ₀
  let L (r s : ℝ) := ((r - s) * Real.sqrt (r - s))⁻¹
  let A (p : ℝ × Torus2) := ‖covDivCurvature S (B p.1) p.2‖
  let F (p z : ℝ × Torus2) := A p * L p.1 z.1 * torusHeatKernel (p.1 - z.1) (p.2 - z.2)
  let I (a b : ℝ) := Icc a b ×ˢ (univ : Set Torus2)
  let e := stdOrthonormalBasis ℝ Conn
  let N : ℝ := Module.finrank ℝ Conn
  let K := 24 * ‖ad S‖ * D * N * R ^ 2
  have hT : 0 < T := by linarith
  have hA : ContinuousOn A (I t T) := by
    have hc := ((hB.mono
      (Icc_subset_Icc_left (show 0 ≤ t by linarith))).continuous_energy_densities S ht).2
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous fun p : I t T => ((⟨p.val.1, p.property.1⟩ : Icc t T), p.val.2) :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
    exact (Real.continuous_sqrt.comp (hc.comp h)).congr fun p => Real.sqrt_sq (norm_nonneg _)
  have hF : ContinuousOn (Function.uncurry F) (I t T ×ˢ I a b) := by
    have hp : ContinuousOn (fun z : (ℝ × Torus2) × (ℝ × Torus2) => z.1.1 - z.2.1)
        (I t T ×ˢ I a b) := by fun_prop
    have hp₀ : ∀ z ∈ I t T ×ˢ I a b, 0 < z.1.1 - z.2.1 :=
      fun z hz => sub_pos.mpr (hz.2.1.2.trans_lt (hbt.trans_le hz.1.1.1))
    have hk := continuous_torusLift_slab contDiffOn_torusHeatKernel_lift.continuousOn
    have hc : ContinuousOn (fun z : (ℝ × Torus2) × (ℝ × Torus2) =>
        torusHeatKernel (z.1.1 - z.2.1) (z.1.2 - z.2.2)) (I t T ×ˢ I a b) := by
      rw [continuousOn_iff_continuous_domRestrict] at hp ⊢
      exact hk.comp ((hp.subtype_mk (fun z => hp₀ z.val z.property)).prodMk
        ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).sub
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
    exact ((hA.comp continuous_fst.continuousOn (fun z (hz : z ∈ I t T ×ˢ I a b) => hz.1)).mul
      ((hp.mul (Real.continuous_sqrt.comp_continuousOn hp)).inv₀
        (fun z hz => mul_ne_zero (hp₀ z hz).ne' (Real.sqrt_ne_zero'.mpr (hp₀ z hz))))).mul hc
  have hRest (a b : ℝ) : (ν a b).prod μ₀ = (volume : Measure (ℝ × Torus2)).restrict
      (Prod.fst ⁻¹' Ioc a b) := by
    rw [Measure.volume_eq_prod, show (Prod.fst ⁻¹' Ioc a b : Set (ℝ × Torus2)) =
      Ioc a b ×ˢ univ from by ext p; simp]
    exact Measure.restrict_prod_eq_prod_univ _
  have hFi : Integrable (Function.uncurry F) (μ.prod η) := by
    dsimp only [μ, η]
    rw [hRest, hRest, Measure.prod_restrict]
    exact (hF.integrableOn_compact ((isCompact_Icc.prod isCompact_univ).prod
      (isCompact_Icc.prod isCompact_univ))).mono_set
      (fun p hp => ⟨⟨Ioc_subset_Icc_self hp.1, mem_univ _⟩, ⟨Ioc_subset_Icc_self hp.2, mem_univ _⟩⟩)
  have hμ : ∀ᵐ p ∂μ, p ∈ I t T := by
    dsimp only [μ]; rw [hRest]
    exact (ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)).mono fun p hp =>
      ⟨Ioc_subset_Icc_self hp, mem_univ _⟩
  have hη : ∀ᵐ z : ℝ × Torus2 ∂η, z.1 ∈ Ioc a b := by
    dsimp only [η]; rw [hRest]; exact ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)
  have hiA : Integrable A μ := by
    dsimp only [μ]; rw [hRest]
    exact (hA.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
      (fun p hp => ⟨Ioc_subset_Icc_self hp, mem_univ _⟩)
  have hABudget : (∫ p, A p ∂μ) ≤ (μ₀.real univ + C ^ 2) / 2 := by
    have hi₂ : Integrable (fun p => A p ^ 2) μ := by
      dsimp only [μ]; rw [hRest]
      exact ((hA.pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
        (fun p hp => ⟨Ioc_subset_Icc_self hp, mem_univ _⟩)
    have h₂ : (∫ p, A p ^ 2 ∂μ) ≤ C ^ 2 / T := by
      rw [integral_prod _ hi₂]
      have hbig := (hB.continuous_energy_densities S hT).2
      have hiB := (comparison_continuous_integral
        (f := fun r x => ‖covDivCurvature S (B r) x‖ ^ 2) hbig).integrableOn_compact
          (μ := (volume : Measure ℝ)) isCompact_Icc
      refine (setIntegral_mono_set (hiB.mono_set Ioc_subset_Icc_self)
        (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc (by linarith : 0 ≤ t) le_rfl))).trans ?_
      rw [← Real.sq_sqrt (integral_nonneg (fun _ => integral_nonneg fun _ => sq_nonneg _))]
      simpa only [nearYMWholeSlab_dissipation, div_pow, Real.sq_sqrt hT.le] using
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hDiss 2
    have hm : μ.real univ = (T - t) * μ₀.real univ := by
      dsimp only [μ, ν]
      rw [measureReal_def, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
        Real.volume_Ioc, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (sub_nonneg.mpr ht.le), measureReal_def]
    calc
      _ ≤ ∫ p, (2 * T)⁻¹ + (T / 2) * A p ^ 2 ∂μ := by
        refine integral_mono hiA ((integrable_const _).add (hi₂.const_mul _)) fun p => ?_
        rw [show (2 * T)⁻¹ + (T / 2) * A p ^ 2 = (1 + (T * A p) ^ 2) / (2 * T) by
          field_simp, le_div_iff₀ (by positivity : 0 < 2 * T)]
        nlinarith [sq_nonneg (T * A p - 1)]
      _ = μ.real univ * (2 * T)⁻¹ + (T / 2) * ∫ p, A p ^ 2 ∂μ := by
        rw [integral_add (integrable_const _) (hi₂.const_mul _), integral_const,
          integral_const_mul, smul_eq_mul]
      _ ≤ _ := by
        rw [hm]
        have h₀ : (T - t) * μ₀.real univ * (2 * T)⁻¹ ≤ μ₀.real univ / 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < 2 * T)]
          nlinarith [mul_nonneg (show 0 ≤ t by linarith) (measureReal_nonneg (μ := μ₀) (s := univ))]
        have h₁ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ T / 2 by positivity)
        rw [show T / 2 * (C ^ 2 / T) = C ^ 2 / 2 by field_simp] at h₁
        linarith
  have hMass : (∫ z, ∫ p, F p z ∂μ ∂η) ≤ (μ₀.real univ + C ^ 2) / Real.sqrt (t - b) := by
    rw [← integral_integral_swap hFi]
    have hrow : ∀ᵐ p ∂μ, (∫ z, F p z ∂η) ≤ A p * (2 / Real.sqrt (t - b)) := by
      filter_upwards [hμ, hFi.prod_right_ae] with p hp hpi
      rw [integral_prod (fun z => F p z) hpi]
      have hmass : ∀ᵐ s ∂ν a b, (∫ y, F p (s, y) ∂μ₀) = A p * L p.1 s := by
        filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := a) (b := b))] with s hs
        change (∫ y, (A p * L p.1 s) * torusHeatKernel (p.1 - s) (p.2 - y)) = _
        have hd := sub_pos.mpr (hs.2.trans_lt (hbt.trans_le hp.1.1))
        simp_rw [show ∀ y : Torus2, torusHeatKernel (p.1 - s) (p.2 - y) =
          torusHeatKernel (p.1 - s) (y - p.2) from fun y => by
            rw [← neg_sub y p.2, torusHeatKernel_neg hd]]
        rw [integral_const_mul, integral_sub_right_eq_self, integral_torusHeatKernel hd, mul_one]
      rw [integral_congr_ae hmass, integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((comparison_integral_lag hab (hbt.trans_le hp.1.1)).trans
        (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 (sub_pos.mpr hbt))
          (Real.sqrt_le_sqrt (sub_le_sub_right hp.1.1 _)))) (norm_nonneg _)
    calc
      _ ≤ ∫ p, A p * (2 / Real.sqrt (t - b)) ∂μ :=
        integral_mono_ae hFi.integral_prod_left (hiA.mul_const _) hrow
      _ ≤ _ := by
        rw [integral_mul_const]
        exact (mul_le_mul_of_nonneg_right hABudget (by positivity)).trans_eq (by ring)
  let H (r : ℝ) (z : ℝ × Torus2) := ∑ i, comparison_hessian S (B r) (fun x => q z.1 z.2 r x (e i))
  have hInt (r : ℝ) (hr : b < r) (hrT : r ≤ T) : Integrable (H r) η := by
    dsimp only [η]; rw [hRest]; exact (comparison_traces S ha.le hab hr hrT hB hq).2.1
  have hBound : ∀ᵐ z ∂η, H T z ≤ H t z + K * ∫ p, F p z ∂μ := by
    filter_upwards [hη, hFi.prod_left_ae] with z hz hzI
    have hEach (i : BasisIndex) :
        comparison_hessian S (B T) (fun x => q z.1 z.2 T x (e i)) ≤
          comparison_hessian S (B t) (fun x => q z.1 z.2 t x (e i)) +
            (24 * ‖ad S‖ * D * R ^ 2) * ∫ p, F p z ∂μ := by
      have hv := isClassicalSolOn_isCovHeatKernelCurv_column S S.bracket S.inner_bracket_left
        (ha.trans hz.1) (hz.2.trans_lt hbt) ht le_rfl
        (hB.1.mono (prod_mono (Icc_subset_Icc_left (show 0 ≤ t by linarith)) Subset.rfl))
          hq z.2 (e i)
      obtain ⟨hUc, hd⟩ := comparison_hessian_drift S ht
        (hB.mono (Icc_subset_Icc_left (by linarith))) hv
      have hc : Continuous (fun p : Icc t T × Torus2 => D * R ^ 2 * F (p.1, p.2) z) :=
        (hF.comp_continuous (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
          ).prodMk continuous_const) (fun p => ⟨⟨p.1.property, mem_univ _⟩,
            ⟨Ioc_subset_Icc_self hz, mem_univ _⟩⟩)).const_mul _
      have hm := comparison_integral_majorant ht.le
        (f := fun r x => A (r, x) * ‖q z.1 z.2 r x (e i)‖ *
          ‖Grad S.bracket (B r) (fun x => q z.1 z.2 r x (e i)) x‖)
        (g := fun r x => D * R ^ 2 * F (r, x) z) hUc hc (fun r hr x => by
          obtain ⟨h₀, h₁⟩ := hK (ha.trans hz.1) (hz.2.trans_lt (hbt.trans_le hr.1)) hr.2 z.2 x (e i)
          rw [e.norm_eq_one, mul_one] at h₀ h₁
          have hheat := (torusHeatKernel_pos (sub_pos.mpr (hz.2.trans_lt (hbt.trans_le hr.1)))
            (x - z.2)).le
          exact (mul_le_mul (mul_le_mul_of_nonneg_left h₀ (norm_nonneg _)) h₁ (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (mul_nonneg hR hheat))).trans_eq (by dsimp [F, A, L]; ring))
      have hprod : (∫ p, F p z ∂μ) = ∫ r in t..T, ∫ x, F (r, x) z := by
        rw [intervalIntegral.integral_of_le ht.le]
        exact integral_prod (fun p => F p z) hzI
      simp_rw [integral_const_mul, intervalIntegral.integral_const_mul, ← hprod] at hm
      exact hd.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by positivity))).trans_eq
        (by ring))
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hEach i)
    simpa only [H, K, N, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, mul_left_comm, mul_comm] using hs
  rw [show J T = ∫ z, H T z ∂η by dsimp only [η]; rw [hRest],
    show J t = ∫ z, H t z ∂η by dsimp only [η]; rw [hRest]]
  refine (integral_mono_ae (hInt T (hbt.trans ht) le_rfl)
    ((hInt t hbt ht.le).add (hFi.integral_prod_right.const_mul K)) hBound).trans ?_
  change (∫ z, H t z + K * (∫ p, F p z ∂μ) ∂η) ≤ _
  have hFi' : Integrable (fun z => ∫ p, F p z ∂μ) η := hFi.integral_prod_right
  rw [integral_add (hInt t hbt ht.le) (hFi'.const_mul K), integral_const_mul]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hMass (by dsimp [K, N]; positivity))).trans_eq
    (by dsimp [K, N]; ring)

/-- Internal (#98; TeX L12972–13025, R-054). Compare the signed whole-window
trace with the short-window trace at its own terminal time. -/
theorem nearYMWholeSlab_bracketTrace_compare (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      ∀ C₁ : ℝ, 0 < C₁ → ∃ K T₀ : ℝ, 0 < K ∧ 0 < T₀ ∧
        ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
          {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual Conn},
          IsCylindricalWiener 𝓕 P W →
          ∀ {T : ℝ}, T ∈ Ioo 0 T₀ → ∀ {B : ℝ → Torus2 → Conn} {q : Kern},
            IsYMFlowOn S (Icc 0 T) B → IsCovHeatKernelCurv S S.bracket T B q →
            lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
            nearYMWholeSlab_dissipation S B 0 T ≤ C₁ / Real.sqrt T →
            ∀ {t₀ m t₁ : ℝ}, T / 8 ≤ t₀ → t₀ < m → m < t₁ →
              m + T ^ (1 + kappaOf ϰ) ≤ t₁ → t₁ ≤ 3 * T / 8 →
              nearYMWholeSlab_bracketTrace S B q 0 (T / 2) T ≤
                nearYMWholeSlab_bracketTrace S B q t₀ m t₁ + K / (t₁ - m) := by
  obtain ⟨L, hL, hCurl⟩ := comparison_curlDiv_estimate S
  obtain ⟨D, hD, hKernel⟩ := comparison_kernel_bounds S
  filter_upwards [hCurl, hKernel] with C₀ hCurl hKernel
  obtain ⟨E, hE, hCurl⟩ := hCurl
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with ϰ hϰ
  have hκ : kappaOf ϰ ≤ 1 / 4 :=
    (pow_le_of_le_one hϰ.1.le (by linarith [hϰ.2]) (by decide : 64 ≠ 0)).trans hϰ.2.le
  have hδ : deltaLossOf ϰ ≤ 1 / 16 := by
    unfold deltaLossOf
    exact (pow_le_pow_left₀ hϰ.1.le hϰ.2.le 256).trans (by norm_num)
  intro C₁ hC₁
  let V₀ := (volume : Measure Torus2).real univ
  let A := L * V₀ + 2 * E * C₁ ^ 2
  let M := 24 * ‖ad S‖ * D * (Module.finrank ℝ Conn : ℝ) * (V₀ + C₁ ^ 2)
  have hA : 0 ≤ A := by dsimp [A, V₀]; positivity
  have hM : 0 ≤ M := by dsimp [M, V₀]; positivity
  refine ⟨3 * A + M + 1, 1, by positivity, zero_lt_one, ?_⟩
  intro Ω mΩ 𝓕 P hP W hW T hT B q hB hq hLoss hDiss t₀ m t₁ h₀ h₀m hm₁ hGap h₁
  let R := T ^ (-deltaLossOf ϰ)
  have hR : 0 ≤ R := Real.rpow_nonneg hT.1.le _
  have hR₂ : R ^ 2 = T ^ (-2 * deltaLossOf ϰ) := by
    dsimp only [R]
    rw [pow_two, ← Real.rpow_add hT.1]
    congr 1
    ring
  have hSmall : R ^ 2 * T ≤ 1 := by
    rw [hR₂, show T ^ (-2 * deltaLossOf ϰ) * T = T ^ (-2 * deltaLossOf ϰ + 1) by
      rw [Real.rpow_add hT.1, Real.rpow_one]]
    exact Real.rpow_le_one hT.1.le hT.2.le (by linarith)
  have hScale : R ^ 2 / Real.sqrt (t₁ - m) ≤ T⁻¹ := calc
    _ ≤ R ^ 2 / Real.sqrt (T ^ (1 + kappaOf ϰ)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.2 (Real.rpow_pos_of_pos hT.1 _))
        (Real.sqrt_le_sqrt (by linarith))
    _ = T ^ (-2 * deltaLossOf ϰ - (1 + kappaOf ϰ) / 2) := by
      rw [hR₂, Real.sqrt_eq_rpow, ← Real.rpow_mul hT.1.le, ← Real.rpow_sub hT.1]; congr 1; ring
    _ ≤ _ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2.le (by linarith)
  have h0t : 0 < t₀ := by linarith [hT.1]
  have hmt : m < T / 2 := by linarith [hT.1]
  have hhalf : T / 2 < T := by linarith [hT.1]
  have h1T : t₁ < T := by linarith [hT.1]
  have hCD {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbt : b < t) (ht : t ≤ T) :=
    comparison_integrate_curlDiv S ha hab hbt ht hL hE hR hSmall hC₁ hB hDiss
      (hCurl hW ha hab hbt ht (by linarith [hT.2]) hB hq hLoss)
  obtain ⟨hi, _, hf, _, _, _⟩ := comparison_traces S le_rfl (half_pos hT.1) hhalf le_rfl hB hq
  obtain ⟨hia, _, hfa, _, hla, _⟩ := comparison_traces S le_rfl h0t (by linarith) le_rfl hB hq
  obtain ⟨hib, _, hfb, hbT, _, hnb⟩ := comparison_traces S h0t.le h₀m (hmt.trans hhalf) le_rfl hB hq
  obtain ⟨hic, _, hfc, _, hlc, _⟩ :=
    comparison_traces S (h0t.le.trans h₀m.le) hmt hhalf le_rfl hB hq
  have hsplit {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
      {f : ℝ × Torus2 → ℝ} (h₁ : IntegrableOn f (Prod.fst ⁻¹' Ioc a b))
      (h₂ : IntegrableOn f (Prod.fst ⁻¹' Ioc b c)) :
      (∫ z in Prod.fst ⁻¹' Ioc a c, f z) =
        (∫ z in Prod.fst ⁻¹' Ioc a b, f z) + ∫ z in Prod.fst ⁻¹' Ioc b c, f z := by
    rw [← Ioc_union_Ioc_eq_Ioc hab hbc, preimage_union, setIntegral_union _
      (measurableSet_Ioc.preimage measurable_fst) h₁ h₂]
    exact Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy.1
  have hsum : nearYMWholeSlab_bracketTrace S B q 0 (T / 2) T =
      nearYMWholeSlab_bracketTrace S B q 0 t₀ T +
      nearYMWholeSlab_bracketTrace S B q t₀ m T
        + nearYMWholeSlab_bracketTrace S B q m (T / 2) T := by
    rw [hf, hfa, hfb, hfc, add_assoc]
    exact (hsplit h0t.le (h₀m.trans hmt).le hia
      (hi.mono_set (preimage_mono (Ioc_subset_Ioc h0t.le le_rfl)))).trans
      (congrArg (_ + ·) (hsplit h₀m.le hmt.le hib hic))
  obtain ⟨_, _, _, hb₁, _, _⟩ := comparison_traces S h0t.le h₀m hm₁ h1T.le hB hq
  have hd := comparison_trace_drift S h0t h₀m hm₁ h1T hD hR hC₁ hB hq hDiss
    (hKernel hT.2.le hR hB hq hLoss)
  dsimp only at hd
  change _ ≤ _ + M * (R ^ 2 / Real.sqrt (t₁ - m)) at hd
  rw [hbT, hb₁] at hd
  rw [hsum]
  have hInv : T⁻¹ ≤ (t₁ - m)⁻¹ := inv_anti₀ (sub_pos.mpr hm₁) (by linarith)
  have hSide : A / (T - t₀) ≤ 2 * A * T⁻¹ := by
    rw [div_eq_mul_inv]
    have h := mul_le_mul_of_nonneg_left (inv_anti₀ (half_pos hT.1)
      (show T / 2 ≤ T - t₀ by linarith)) hA
    rw [inv_div] at h
    exact h.trans_eq (by rw [div_eq_mul_inv]; ring)
  have hHalf : A / (T - T / 2) = 2 * A * T⁻¹ := by
    rw [show T - T / 2 = T / 2 by ring, div_div_eq_mul_div, div_eq_mul_inv]; ring
  have hda := hla.trans ((hCD le_rfl h0t (show t₀ < T by linarith) le_rfl).trans hSide)
  have hdc := hlc.trans ((hCD (h0t.le.trans h₀m.le) hmt hhalf le_rfl).trans_eq hHalf)
  have hdm := hCD h0t.le h₀m hm₁ h1T.le
  rw [div_eq_mul_inv (3 * A + M + 1) (t₁ - m)]
  change _ ≤ A / (t₁ - m) at hdm
  rw [div_eq_mul_inv] at hdm
  nlinarith only [hd, hnb, hda, hdc, hdm, mul_le_mul_of_nonneg_left hScale hM,
    mul_le_mul_of_nonneg_left hInv hA, mul_le_mul_of_nonneg_left hInv hM,
      inv_nonneg.mpr (sub_nonneg.mpr hm₁.le),
    mul_nonneg hM (inv_nonneg.mpr (sub_nonneg.mpr hm₁.le)),
      mul_nonneg hA (inv_nonneg.mpr (sub_nonneg.mpr hm₁.le))]

end YangMillsGlobal
end
