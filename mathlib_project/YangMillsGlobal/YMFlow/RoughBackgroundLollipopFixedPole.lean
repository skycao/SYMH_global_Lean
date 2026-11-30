/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundShiftedCurvedComparison

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import YangMillsGlobal.Frozen.Heat.CurvedKernelTerminalGaussian
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.RoughBackgroundCurvedHeatLpBounds
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothHeatComparison

/-!
# Fixed-pole curved heat kernel comparison

Smooth positive-time data approximate a pole in the same-gauge comparison. The resulting
terminal `L¹` bound combines with the Gaussian pointwise bound to give `L²`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ 𝔤] in
private theorem fixedPole_bump_smooth {ε : ℝ} (hε : 0 < ε)
    (y : Torus2) (e : OneFormVal 𝔤) :
    ContDiff ℝ ∞ ((fun z => torusHeatKernel ε (y - z) • e) ∘ torusProj) := by
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  have hsub (z : Fin 2 → ℝ) : torusProj η - torusProj z = torusProj (η - z) := by
    funext i
    exact (AddCircle.coe_sub (2 * Real.pi) (η i) (z i)).symm
  simp only [Function.comp_def, hsub]
  exact (contDiffOn_torusHeatKernel_lift.comp_contDiff
    (contDiff_const.prodMk (contDiff_const.sub contDiff_id))
    (fun _ => ⟨hε, mem_univ _⟩)).smul contDiff_const

omit [FiniteDimensional ℝ 𝔤] in
private theorem fixedPole_bump_l1 {ε : ℝ} (hε : 0 < ε)
    (y : Torus2) (e : OneFormVal 𝔤) (he : ‖e‖ ≤ 1) :
    eLpNorm (fun z => torusHeatKernel ε (y - z) • e) 1 volume ≤ 1 := by
  have hK : Continuous (fun z : Torus2 => torusHeatKernel ε (y - z)) :=
    (continuous_torusHeatKernel hε).comp (continuous_const.sub continuous_id)
  have hInt : Integrable (fun z : Torus2 => torusHeatKernel ε (y - z) • e) :=
    (hK.smul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [eLpNorm_one_eq_lintegral_enorm hInt.aestronglyMeasurable]
  simp_rw [← ofReal_norm]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt.norm
    (Eventually.of_forall fun _ => norm_nonneg _)]
  simp only [norm_smul, Real.norm_of_nonneg (torusHeatKernel_pos hε _).le,
    integral_mul_const]
  rw [integral_sub_left_eq_self (torusHeatKernel ε) volume y, integral_torusHeatKernel hε,
    one_mul, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal he

open scoped Matrix.Norms.Elementwise in
private theorem fixedPole_adjoint_slice_smooth (S : YMHSetting n 𝔤 V)
    {g : ℝ → Torus2 → S.G} {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    (hg : ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2)) (I ×ˢ univ))
    {f : Torus2 → OneFormVal 𝔤} (hf : ContDiff ℝ ∞ (f ∘ torusProj)) :
    ContDiff ℝ ∞ ((fun z => adjointOneFormOperator S (g t z) (f z)) ∘ torusProj) :=
  contDiff_torusLift_slice
    (f := fun r z => adjointOneFormOperator S (g r z) (f z))
    (contDiffOn_adjointOneForm_lift S hg (w := fun _ => f)
      ((hf.comp contDiff_snd).contDiffOn)) ht

private theorem fixedPole_bump_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Torus2 → E) (hf : Continuous f) (y : Torus2)
    {ε : ℕ → NNReal} (hε : ∀ m, 0 < (ε m : ℝ)) (hε₀ : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun m => ∫ z, torusHeatKernel (ε m) (y - z) • f z) atTop (𝓝 (f y)) := by
  let F : C(Torus2, E) := ⟨f, hf⟩
  have h := (ContinuousMap.evalCLM ℝ y).continuous.continuousAt.tendsto.comp
    ((continuousAt_flatHeatEvolution_zero F).tendsto.comp hε₀)
  change Tendsto (fun m => flatHeatEvolution (ε m) F y) atTop
    (𝓝 (flatHeatEvolution 0 F y)) at h
  rw [flatHeatEvolution_zero, ContinuousLinearMap.id_apply] at h
  exact h.congr' (Eventually.of_forall fun m =>
    flatHeatEvolution_apply_pos_kernel_sub (hε m) F y)

private theorem fixedPole_lintegral_enorm_le_of_tendsto
    {E : Type*} [NormedAddCommGroup E] {f : Torus2 → E} {F : ℕ → Torus2 → E} {A : ℝ≥0∞}
    (hF : ∀ m, Continuous (F m)) (hlim : ∀ x, Tendsto (fun m => F m x) atTop (𝓝 (f x)))
    (hA : ∀ m, (∫⁻ x, ‖F m x‖ₑ) ≤ A) :
    (∫⁻ x, ‖f x‖ₑ) ≤ A := by
  calc
    (∫⁻ x, ‖f x‖ₑ) = ∫⁻ x, liminf (fun m => ‖F m x‖ₑ) atTop := by
      exact lintegral_congr fun x => ((continuous_enorm.tendsto _).comp (hlim x)).liminf_eq.symm
    _ ≤ liminf (fun m => ∫⁻ x, ‖F m x‖ₑ) atTop :=
      lintegral_liminf_le fun m => (hF m).enorm.measurable
    _ ≤ A := liminf_le_of_frequently_le' (Frequently.of_forall hA)

private theorem eventually_fixedPole_kernel_enorm_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ A : ℝ, 0 < A ∧
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {q : OperatorKernel (OneFormVal 𝔤)}, IsCovHeatKernelCurv S S.bracket T B q →
      0 < s → s < t → t ≤ T → t - s ≤ 1 →
      ∀ y x, ‖q s y t x‖ₑ ≤
        ENNReal.ofReal A * gronwallPertLoss S C₀ T B 1 * ENNReal.ofReal (t - s)⁻¹ := by
  filter_upwards [curved_kernel_terminal_gaussian_posSource S S.bracket
    S.bracket_act S.inner_bracket_left] with C₀ h
  obtain ⟨hC₀, c, hc, h⟩ := h
  obtain ⟨A, hA, hbound⟩ := h 0
  refine ⟨2 * A, by positivity, ?_⟩
  intro s t T B hB q hq hs hst ht hh y x
  have hrow := hbound hB hq hs hst ht hh y x [] rfl
  simp only [List.map_nil, spaceTimeDerivativeWord, pow_zero, Nat.cast_zero, zero_add] at hrow
  rw [show (-(2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one,
    show (1 : ℝ≥0∞) + 1 = 2 by norm_num] at hrow
  have hGr := (gronwallFactor_mono_interval hC₀ (fun r => curvature S (B r)) hs.le ht).trans
    (gronwallFactor_le_gronwallPertLoss S C₀ T B 1)
  have hexp : Real.exp (-c * dist x y ^ 2 / (t - s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have hd : 0 < t - s := sub_pos.mpr hst
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _)) hd.le)
  rw [← ofReal_norm]
  calc
    _ ≤ _ := hrow
    _ ≤ ENNReal.ofReal A * gronwallPertLoss S C₀ T B 1 * 2 *
        ENNReal.ofReal ((t - s)⁻¹ * 1) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hGr) le_rfl)
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp
          (inv_nonneg.mpr (sub_nonneg.mpr hst.le))))
    _ = _ := by
      rw [mul_one, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      ring

open scoped Matrix.Norms.Elementwise in
private theorem fixedPole_l1_of_classical_comparison (S : YMHSetting n 𝔤 V)
    {s T : ℝ} (hs : s ∈ Ioo (0 : ℝ) T) {B Bs : ℝ → Torus2 → OneFormVal 𝔤}
    {qB qs : OperatorKernel (OneFormVal 𝔤)}
    (hFundB : IsFundamentalSolOn (fun t => covLapCurv S S.bracket (B t)) T qB)
    (hFundS : IsFundamentalSolOn (fun t => covLapCurv S S.bracket (Bs t)) T qs)
    {g : ℝ → Torus2 → S.G}
    (hGs : ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
        (Ioc 0 T ×ˢ univ))
    {Q A : ℝ≥0∞} (hQ : 1 ≤ Q)
    (hLp : ∀ t ∈ Ioc s T, ∀ f : C(Torus2, OneFormVal 𝔤),
      eLpNorm (fun x => ∫ z, qs s z t x (f z)) 1 volume ≤ Q * eLpNorm f 1 volume)
    (hCompare : ∀ {v w : ℝ → Torus2 → OneFormVal 𝔤},
      IsClassicalSolOn (fun t => covLapCurv S S.bracket (Bs t)) (Icc s T) v →
      IsClassicalSolOn (fun t => covLapCurv S S.bracket (B t)) (Icc s T) w →
      (∀ z, w s z = adjointOneFormOperator S (g s z) (v s z)) →
      (⨆ t ∈ Icc s T, eLpNorm (v t) 1 volume) ≤ Q →
      eLpNorm (fun x => adjointOneFormOperator S (g T x)⁻¹ (w T x) - v T x) 1 volume ≤ A)
    (y : Torus2) (e : OneFormVal 𝔤) (he : ‖e‖ ≤ 1) :
    let Δ := fun x => adjointOneFormOperator S (g T x)⁻¹
      (qB s y T x (adjointOneFormOperator S (g s y) e)) - qs s y T x e
    Measurable (fun x => ‖Δ x‖ₑ) ∧ (∫⁻ x, ‖Δ x‖ₑ) ≤ A := by
  intro Δ
  have hT' : T ∈ Icc s T := ⟨hs.2.le, le_rfl⟩
  have hspos : s ∈ Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le⟩
  have hSlab : Icc s T ⊆ Ioc 0 T := fun _ ht => ⟨hs.1.trans_le ht.1, ht.2⟩
  have hInv := S.contDiffOn_matrixOf_inv
    (f := fun z : ℝ × (Fin 2 → ℝ) => g z.1 (torusProj z.2)) hGs
  let completeLie : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  let ε (m : ℕ) : NNReal := 1 / ((m : NNReal) + 1)
  have hε (m : ℕ) : 0 < (ε m : ℝ) := by
    dsimp only [ε]
    positivity
  have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let f (m : ℕ) (z : Torus2) := torusHeatKernel (ε m) (y - z) • e
  let fB (m : ℕ) (z : Torus2) := adjointOneFormOperator S (g s z) (f m z)
  have hf (m : ℕ) : ContDiff ℝ ∞ (f m ∘ torusProj) := fixedPole_bump_smooth (hε m) y e
  have hfB (m : ℕ) : ContDiff ℝ ∞ (fB m ∘ torusProj) :=
    fixedPole_adjoint_slice_smooth S hspos hGs (hf m)
  choose v hv hv₀ hvInt using fun m => hFundS.2 s hs (f m) (hf m)
  choose w hw hw₀ hwInt using fun m => hFundB.2 s hs (fB m) (hfB m)
  let pull (m : ℕ) (t : ℝ) (z : Torus2) := adjointOneFormOperator S (g t z)⁻¹ (w m t z)
  let Δm (m : ℕ) := (pull m - v m) T
  let N (u : ℝ → Torus2 → OneFormVal 𝔤) := ⨆ t ∈ Icc s T, eLpNorm (u t) 1 volume
  have hΔm (m : ℕ) : Continuous (Δm m) := by
    have hp := contDiffOn_adjointOneForm_lift S (g := fun t z => (g t z)⁻¹) (w := w m)
      (hInv.mono (prod_mono_left hSlab)) (hw m).1
    apply continuous_of_continuous_comp_torusProj
    exact (contDiff_torusLift_slice (f := pull m) hp hT').continuous.sub
      (contDiff_torusLift_slice (hv m).1 hT').continuous
  have hN (m : ℕ) : N (v m) ≤ Q := by
    let fm : C(Torus2, OneFormVal 𝔤) :=
      ⟨f m, continuous_of_continuous_comp_torusProj (hf m).continuous⟩
    have hfm : eLpNorm fm 1 volume ≤ 1 := fixedPole_bump_l1 (hε m) y e he
    refine iSup₂_le fun t ht => ?_
    rcases eq_or_lt_of_le ht.1 with rfl | hst
    · rw [hv₀ m]
      exact hfm.trans hQ
    · rw [show v m t = fun x => ∫ z, qs s z t x (fm z) from funext (hvInt m t ⟨hst, ht.2⟩)]
      exact (hLp t ⟨hst, ht.2⟩ fm).trans (mul_le_of_le_one_right' hfm)
  have hBound (m : ℕ) : (∫⁻ x, ‖Δm m x‖ₑ) ≤ A := by
    have hPair (z : Torus2) : w m s z = adjointOneFormOperator S (g s z) (v m s z) := by
      rw [hw₀ m, hv₀ m]
    rw [← eLpNorm_one_eq_lintegral_enorm (hΔm m).aestronglyMeasurable]
    exact hCompare (hv m) (hw m) hPair (hN m)
  have hLimit (x : Torus2) : Tendsto (fun m => Δm m x) atTop (𝓝 (Δ x)) := by
    let E (z : Torus2) := adjointOneFormOperator S (g s z) e
    have hE : Continuous E := continuous_of_continuous_comp_torusProj
      (fixedPole_adjoint_slice_smooth S hspos hGs (f := fun _ => e) contDiff_const).continuous
    have hqBc : Continuous (fun z : Torus2 => qB s z T x) :=
      (continuous_fundamentalSol_spatial_pair_lp hFundB hs.1 hs.2 le_rfl).comp
        (continuous_id.prodMk continuous_const)
    have hqsc : Continuous (fun z : Torus2 => qs s z T x) :=
      (continuous_fundamentalSol_spatial_pair_lp hFundS hs.1 hs.2 le_rfl).comp
        (continuous_id.prodMk continuous_const)
    have hwlim : Tendsto (fun m => w m T x) atTop (𝓝 (qB s y T x (E y))) := by
      refine (fixedPole_bump_tendsto _ (hqBc.clm_apply hE) y hε hε₀).congr' ?_
      refine Eventually.of_forall fun m => ?_
      dsimp only
      rw [hwInt m T ⟨hs.2, le_rfl⟩ x]
      simp only [fB, f, E, map_smul]
    have hvlim : Tendsto (fun m => v m T x) atTop (𝓝 (qs s y T x e)) := by
      refine (fixedPole_bump_tendsto _ (hqsc.clm_apply continuous_const) y hε hε₀).congr' ?_
      refine Eventually.of_forall fun m => ?_
      dsimp only
      rw [hvInt m T ⟨hs.2, le_rfl⟩ x]
      simp only [f, map_smul]
    exact (((adjointOneFormOperator S (g T x)⁻¹).continuous.tendsto _).comp hwlim).sub hvlim
  have hMeas : Measurable (fun x => ‖Δ x‖) :=
    measurable_of_tendsto_metrizable (fun m => (hΔm m).norm.measurable)
      (tendsto_pi_nhds.mpr fun x => (continuous_norm.tendsto _).comp (hLimit x))
  exact ⟨by simpa only [ofReal_norm] using hMeas.ennreal_ofReal,
    fixedPole_lintegral_enorm_le_of_tendsto hΔm hLimit hBound⟩

/-- Internal (L13119–13128, `le:lollipop_difference`). For a pole `(s, y)` with `s ≤ T/2` and a
vector `e` of norm at most one, the gauge-conjugated rough curved kernel and the smooth one differ
in `L²_x` at time `T` by the printed bound. -/
theorem lollipop_fixedPole_l2_bound (S : YMHSetting n 𝔤 V) :
  ∀ᶠ C₀ : ℝ in atTop, ∀ {κ : ℝ}, 0 < κ → κ < 1 / 2 → ∀ {C : ℝ}, 0 ≤ C →
    ∃ c₀ ∈ Ioc (0 : ℝ) 1, ∃ D : ℝ, 0 < D ∧
      ∀ {T : ℝ}, T ∈ Ioc (0 : ℝ) 1 →
      ∀ {Bs : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) Bs →
      ∀ {K : ℝ}, 1 ≤ K →
        gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) ≤
          ENNReal.ofReal c₀ →
      ∀ {u₀ : TestDual (OneFormVal 𝔤)},
        covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal K →
      ∀ {B U L : ℝ → Torus2 → OneFormVal 𝔤} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G},
        RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀ →
      ∀ {qB qs : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T B qB → IsCovHeatKernelCurv S S.bracket T Bs qs →
      ∀ s ∈ Ioc (0 : ℝ) (T / 2), ∀ (y : Torus2) (e : OneFormVal 𝔤), ‖e‖ ≤ 1 →
        (∫⁻ x : Torus2, ‖adjointOneFormOperator S (g T x)⁻¹
            (qB s y T x (adjointOneFormOperator S (g s y) e)) - qs s y T x e‖ₑ ^ (2 : ℕ)) ≤
          ENNReal.ofReal D * (gronwallPertLoss S C₀ T Bs 1) ^ (2 : ℕ) *
            (gronwallPertLoss S C₀ T B 1 + gronwallPertLoss S C₀ T Bs 1) *
            ENNReal.ofReal (T ^ ((1 - κ) / 2) * K / (T - s)) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_exists_roughCurvedSameGaugeComparison_on_positive_slab S,
    eventually_exists_curvedHeat_terminal_sliceLp_le S,
    eventually_fixedPole_kernel_enorm_le S] with C₀ hC₀ hCompare hLp hKernel
  obtain ⟨A, hA, hKernel⟩ := hKernel
  obtain ⟨P₀, hP₀, hLp⟩ := hLp 0 (by simp)
  let P := P₀ + 1
  have hP : 0 < P := by dsimp [P]; positivity
  have hP₁ : 1 ≤ ENNReal.ofReal P :=
    ENNReal.one_le_ofReal.mpr (by dsimp [P]; linarith)
  intro κ hκ hκ' C hC
  obtain ⟨c₀, hc₀, D, hD, hCompare⟩ := hCompare hκ hκ' hC
  refine ⟨c₀, hc₀, (D * P) * A, by positivity, ?_⟩
  intro T hT Bs hBs K hK hSmall u₀ hDatum B U L g g₀ hWitness qB qs hqB hqs s hs y e he
  have hsT : s ∈ Ioo (0 : ℝ) T := ⟨hs.1, hs.2.trans_lt (by linarith [hT.1])⟩
  have hT' : T ∈ Icc s T := ⟨hsT.2.le, le_rfl⟩
  have hGap {t : ℝ} (ht : t ≤ T) : t - s ≤ 1 :=
    (sub_le_self _ hs.1.le).trans (ht.trans hT.2)
  have hLag : 0 < T - s := sub_pos.mpr hsT.2
  have hGs := hWitness.2.2.2.1
  obtain ⟨_, _, _, _, hB⟩ := hWitness.2.2.2.2.2.1
  have hFundB : IsFundamentalSolOn (fun t => covLapCurv S S.bracket (B t)) T qB := hqB
  have hFundS : IsFundamentalSolOn (fun t => covLapCurv S S.bracket (Bs t)) T qs := hqs
  let Δ (x : Torus2) :=
    adjointOneFormOperator S (g T x)⁻¹ (qB s y T x (adjointOneFormOperator S (g s y) e)) -
      qs s y T x e
  let M := gronwallPertLoss S C₀ T Bs 1
  let MB := gronwallPertLoss S C₀ T B 1
  let Z := T ^ ((1 - κ) / 2) * K
  have hM : 1 ≤ M := (one_le_gronwallFactor hC₀ _ _ _).trans
    (gronwallFactor_le_gronwallPertLoss S C₀ T Bs 1)
  have hQ : 1 ≤ ENNReal.ofReal P * M := by simpa only [one_mul] using mul_le_mul' hP₁ hM
  have hZ : ENNReal.ofReal ((T - s) ^ ((1 - κ) / 2) * K) ≤ ENNReal.ofReal Z :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hLag.le (sub_le_self _ hs.1.le) (by linarith))
      (zero_le_one.trans hK))
  have hSlice (t : ℝ) (ht : t ∈ Ioc s T) (f : C(Torus2, OneFormVal 𝔤)) :
      eLpNorm (fun x => ∫ z, qs s z t x (f z)) 1 volume ≤
        (ENNReal.ofReal P * M) * eLpNorm f 1 volume := by
    have hbound := hLp hs.1 ht.1 ht.2 le_rfl (hGap ht.2) hBs hqs [] rfl f (p := 1) le_rfl
    simp only [covariantDerivativeKernelWord, Nat.cast_zero, neg_zero, zero_div,
      Real.rpow_zero, mul_one] at hbound
    exact hbound.trans (mul_le_mul' (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)) le_rfl) le_rfl)
  have hCompareTerminal {v w : ℝ → Torus2 → OneFormVal 𝔤}
      (hv : IsClassicalSolOn (fun t => covLapCurv S S.bracket (Bs t)) (Icc s T) v)
      (hw : IsClassicalSolOn (fun t => covLapCurv S S.bracket (B t)) (Icc s T) w)
      (hPair : ∀ z, w s z = adjointOneFormOperator S (g s z) (v s z))
      (hN : (⨆ t ∈ Icc s T, eLpNorm (v t) 1 volume) ≤ ENNReal.ofReal P * M) :
      eLpNorm (fun x => adjointOneFormOperator S (g T x)⁻¹ (w T x) - v T x) 1 volume ≤
        ENNReal.ofReal (D * P) * M ^ (2 : ℕ) * ENNReal.ofReal Z := by
    let N (u : ℝ → Torus2 → OneFormVal 𝔤) := ⨆ t ∈ Icc s T, eLpNorm (u t) 1 volume
    let pull (t : ℝ) (x : Torus2) := adjointOneFormOperator S (g t x)⁻¹ (w t x)
    calc
      _ ≤ N (pull - v) := le_iSup_of_le T (le_iSup_of_le hT' le_rfl)
      _ ≤ ENNReal.ofReal D * M * ENNReal.ofReal ((T - s) ^ ((1 - κ) / 2) * K) * N v :=
        hCompare hT hBs hK hSmall hDatum hWitness s hsT 1 le_rfl hv hw hPair
      _ ≤ ENNReal.ofReal D * M * ENNReal.ofReal Z * (ENNReal.ofReal P * M) :=
        mul_le_mul' (mul_le_mul' le_rfl hZ) hN
      _ = _ := by rw [ENNReal.ofReal_mul hD.le, pow_two]; ring
  have ⟨hMeas, hL1⟩ : Measurable (fun x => ‖Δ x‖ₑ) ∧ (∫⁻ x, ‖Δ x‖ₑ) ≤
      ENNReal.ofReal (D * P) * M ^ (2 : ℕ) * ENNReal.ofReal Z :=
    fixedPole_l1_of_classical_comparison S hsT hFundB hFundS hGs hQ hSlice hCompareTerminal y e he
  have hPoint (x : Torus2) :
      ‖Δ x‖ₑ ≤ ENNReal.ofReal A * (MB + M) * ENNReal.ofReal (T - s)⁻¹ := by
    have hOp (q : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (u : OneFormVal 𝔤) (hu : ‖u‖ ≤ 1) :
        ‖q u‖ₑ ≤ ‖q‖ₑ := by
      have hu' : ‖u‖ₑ ≤ 1 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hu
      simpa only [mul_one] using q.le_opENorm_of_le hu'
    have hRough :=
      hKernel hB.2.1 hqB hs.1 hsT.2 le_rfl (hGap le_rfl) y x
    have hBs' : IsYMFlowOn S (Ioc 0 T) Bs :=
      ⟨hBs.1.mono (prod_mono_left Ioc_subset_Icc_self),
        fun t ht => hBs.2 t (interior_mono Ioc_subset_Icc_self ht)⟩
    have hSmooth :=
      hKernel hBs' hqs hs.1 hsT.2 le_rfl (hGap le_rfl) y x
    have hIso (k : S.G) (u : OneFormVal 𝔤) : ‖adjointOneFormOperator S k u‖ₑ = ‖u‖ₑ := by
      rw [← ofReal_norm, adjointOneFormOperator_norm_eq, ofReal_norm]
    calc
      _ ≤ ‖adjointOneFormOperator S (g T x)⁻¹ (qB s y T x
          (adjointOneFormOperator S (g s y) e))‖ₑ + ‖qs s y T x e‖ₑ := enorm_sub_le
      _ ≤ ‖qB s y T x‖ₑ + ‖qs s y T x‖ₑ := by
        rw [hIso]
        exact add_le_add (hOp _ _ (by simpa only [adjointOneFormOperator_norm_eq] using he))
          (hOp _ _ he)
      _ ≤ _ := (add_le_add hRough hSmooth).trans_eq (by dsimp only [MB, M]; ring)
  change (∫⁻ x, ‖Δ x‖ₑ ^ (2 : ℕ)) ≤ ENNReal.ofReal ((D * P) * A) *
    M ^ (2 : ℕ) * (MB + M) * ENNReal.ofReal (Z / (T - s))
  calc
    _ ≤ ∫⁻ x, (ENNReal.ofReal A * (MB + M) * ENNReal.ofReal (T - s)⁻¹) * ‖Δ x‖ₑ :=
      lintegral_mono fun x => by rw [pow_two]; exact mul_le_mul' (hPoint x) le_rfl
    _ = (ENNReal.ofReal A * (MB + M) * ENNReal.ofReal (T - s)⁻¹) * ∫⁻ x, ‖Δ x‖ₑ := by
      exact lintegral_const_mul _ hMeas
    _ ≤ (ENNReal.ofReal A * (MB + M) * ENNReal.ofReal (T - s)⁻¹) *
        (ENNReal.ofReal (D * P) * M ^ (2 : ℕ) * ENNReal.ofReal Z) := mul_le_mul' le_rfl hL1
    _ = _ := by
      have hZnonneg : 0 ≤ Z := mul_nonneg (Real.rpow_nonneg hT.1.le _) (zero_le_one.trans hK)
      rw [ENNReal.ofReal_mul (mul_nonneg hD.le hP.le), div_eq_mul_inv,
        ENNReal.ofReal_mul hZnonneg]
      ring

end YangMillsGlobal.Proofs

end
