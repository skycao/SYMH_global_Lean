/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Gauge.IsSmoothGaugeActionConn
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNorm
public import YangMillsGlobal.Global.AdmissibleRoughLoss

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Gauge.HiggsActionLimit
import YangMillsGlobal.Global.Admissibility
import YangMillsGlobal.Heat.CovariantHolderNormBounds
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CovariantRoughPropagation
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.InvNorm.HolderGaugeOperations
import YangMillsGlobal.InvNorm.RelativeGaugeTemporal
import YangMillsGlobal.YMFlow.GlobalSmooth
import YangMillsGlobal.YMFlow.RoughBackgroundAdmissibleCurvatureNorm
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison
import YangMillsGlobal.YMFlow.RoughBackgroundScalarHeatBounds

/-! # The Higgs datum on the admissible rough restart horizon -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem existsUnique_scalarHeatPropagation_of_isYMFlowOn_Icc
    (S : YMHSetting n 𝔤 V) {κ T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (hT : 0 < T) (hT₁ : T ≤ 1) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) {H₀ : TestDual V}
    (hH₀ : H₀ ∈ negHolderSpace (-κ)) :
    (∃ v, IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B H₀ v) ∧
      ∀ v w, IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B H₀ v →
        IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B H₀ w →
          EqOn v w (Ioc 0 T) := by
  have hBpos : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (prod_mono_left Ioc_subset_Icc_self),
      fun t ht => hB.2 t (interior_mono Ioc_subset_Icc_self ht)⟩
  obtain ⟨M, N, _, _, hBounds⟩ := exists_uniform_curvature_covDiv_bounds_of_isYMFlowOn_Icc S hT hB
  obtain ⟨W, hW, hRep⟩ := exists_contNegHolderOn_of_contDiffOn_torusLift (neg_neg_of_pos hκ) hB.1
  refine existsUnique_isCovHeatPropagation_of_roughEvolution S hκ hκ' hT hBpos
    ⟨W, hW, fun t ht => hRep t (Ioc_subset_Icc_self ht)⟩ ⟨M, ?_⟩ ⟨N, ?_⟩ hH₀
  · intro t ht x
    have hF : 0 ≤ twoFormNorm (curvature S (B t) x) := Real.sqrt_nonneg _
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_one ht.1.le (ht.2.trans hT₁)
      (by positivity)) hF).trans ?_
    simpa only [one_mul] using (hBounds t (Ioc_subset_Icc_self ht) x).1
  · intro t ht x
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_one ht.1.le (ht.2.trans hT₁)
      (by positivity)) (norm_nonneg _)).trans ?_
    simpa only [one_mul] using (hBounds t (Ioc_subset_Icc_self ht) x).2

private theorem covHolderNorm_eq_of_unique_scalarHeatPropagation
    (S : YMHSetting n 𝔤 V) {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {H₀ : TestDual V} {v : ℝ → Torus2 → V}
    (hv : IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B H₀ v)
    (hUnique : ∀ w, IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      κ T B H₀ w → EqOn v w (Ioc 0 T)) :
    covHolderNorm ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ (-κ) T B H₀ =
      covHolderNormOf (fun s i => covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B s) i)
        (-κ) T v := by
  unfold covHolderNorm
  refine le_antisymm (iInf_le_of_le v (iInf_le_of_le hv le_rfl)) ?_
  refine le_iInf fun w => le_iInf fun hw => ?_
  exact (covHolderNormOf_congr_Ioc _ _ _ (hUnique w hw)).le

private theorem one_add_curvNorm_one_toReal_le_gronwallPertLoss
    (S : YMHSetting n 𝔤 V) {T C₀ : ℝ} (hT : 0 < T) (hC₀ : 0 ≤ C₀)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) :
    1 + (curvNorm S B (fun t => curvature S (B t)) 0 T 1).toReal ≤
      (gronwallPertLoss S C₀ T B 2).toReal := by
  let F (t : ℝ) := curvature S (B t)
  have h12 : curvNorm S B F 0 T 1 ≤ curvNorm S B F 0 T 2 :=
    curvNorm_mono_k S B F 0 T (by decide)
  have hFin1 := ne_top_of_le_ne_top (curvNorm_ne_top_of_isYMFlowOn S hT hB) h12
  have hLe :
      1 + curvNorm S B F 0 T 1 ≤ gronwallPertLoss S C₀ T B 2 := by
    have hOne : 1 ≤ 1 + curvNorm S B F 0 T 2 := le_self_add
    calc
      _ ≤ 1 + curvNorm S B F 0 T 2 := add_le_add le_rfl h12
      _ ≤ (1 + curvNorm S B F 0 T 2) ^ 2 := by
        rw [pow_two]
        exact le_mul_of_one_le_right bot_le hOne
      _ ≤ gronwallPertLoss S C₀ T B 2 :=
        le_mul_of_one_le_left bot_le (one_le_gronwallFactor hC₀ F 0 T)
  have hReal := ENNReal.toReal_mono (gronwallPertLoss_ne_top_of_isYMFlowOn S hT hB) hLe
  rw [ENNReal.toReal_add ENNReal.one_ne_top hFin1, ENNReal.toReal_one] at hReal
  exact hReal

local notation "GaugeMatrixDerivWithinAt" =>
  @HasDerivWithinAt ℝ _ (GaugeMatrixSpace _)
    Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
    (@UniformSpace.toTopologicalSpace _
      Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace) _

/-- The scalar covariant Hölder norm transfers to the gauge-related rough
flow on the same horizon (TeX L6656–6698 and L13429–13440). -/
theorem exists_covHolderNorm_gaugeHiggs_le_on_rough_flow
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {B u : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
      ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
        (Ioc 0 T ×ˢ univ) →
      ∀ {g : ℝ → Torus2 → S.G}, (∀ t ∈ Icc 0 T, IsHolderGauge S (1 - κ) (g t)) →
      ContDiffOn ℝ ∞
        (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2)) (Ioc 0 T ×ˢ univ) →
      Tendsto (fun t => holderNormLtOne (1 - κ) (gaugeMatrix S (g t) - gaugeMatrix S (g 0)))
        (𝓝[Icc 0 T] 0) (𝓝 0) →
      (∀ t ∈ Ioc 0 T, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
        (S.matrixOf (g t x) * S.ι (backgroundCovDivergence S (B t) (u t) x)) (Ioc 0 T) t) →
      ∀ {A₀ : TestDual (OneFormVal 𝔤)} {H₀ : TestDual V} {K : ℝ},
      let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
      let B_g (t : ℝ) := S.matrixGaugeActionConn (g t) (B t + u t)
      let F (t : ℝ) := curvature S (B t)
      let F_g (t : ℝ) := curvature S (B_g t)
      let M := covHolderNorm act κ (-κ) T B H₀
      IsInitialClassFlow S κ T A₀ B_g → curvNorm S B_g F_g 0 T 0 ≠ ⊤ →
      H₀ ∈ negHolderSpace (-κ) → M ≠ ⊤ → 0 ≤ K →
      (∀ t ∈ Ioc 0 T, ∀ x, ‖u t x‖ ≤ K * t ^ (-(κ / 2))) →
      (∀ t ∈ Ioc 0 T, ∀ x (j : Fin 2),
        ‖covD S.bracket (B t) j (fun y => u t y j) x‖ ≤ K * t ^ (-((1 + κ) / 2))) →
      (1 + (curvNorm S B F 0 T 1).toReal) * (K * T ^ ((1 - κ) / 2)) ≤ c →
      ∃ H : TestDual V, IsGaugeActionHiggs S κ (g 0) H₀ H ∧ H ∈ negHolderSpace (-κ) ∧
        covHolderNorm act κ (-κ) T B_g H ≤
          ENNReal.ofReal (C * (1 + (curvNorm S B_g F_g 0 T 0).toReal) * M.toReal) := by
  have hκ₁ : κ < 1 := by linarith
  obtain ⟨_, c, _, hc, hCompare⟩ := Proofs.exists_scalarHeat_gaugeInv_difference_le S hκ hκ'
  obtain ⟨C, hC, hHolder⟩ :=
    Proofs.exists_covHolderNormOf_le_of_scalarHeat_weighted_value S hκ₁.le
  refine ⟨2 * C, c, by positivity, hc, ?_⟩
  intro T hT hT₁ B u hB hu g hg hgSmooth hgLim hgDeriv A₀ H₀ K act B_g F F_g M
    hInitial hFg hH₀ hM hK hU hDU hSmall
  obtain ⟨H, hAction, hH⟩ := exists_isGaugeActionHiggs_and_mem_negHolderSpace S
    (hg 0 ⟨le_rfl, hT.le⟩) hH₀
  obtain ⟨⟨_, hYM, W, hW, _, hRep⟩, hCurv, hDiv⟩ := hInitial
  obtain ⟨φ₁, hφ₁⟩ := (existsUnique_isCovHeatPropagation_of_roughEvolution S hκ hκ' hT hYM
    ⟨W, hW, hRep⟩ hCurv hDiv hH).1
  obtain ⟨⟨φ₂, hφ₂⟩, hUnique⟩ :=
    existsUnique_scalarHeatPropagation_of_isYMFlowOn_Icc S hκ hκ' hT hT₁ hB hH₀
  have hM_eq : M = covHolderNormOf (fun s i => covD act (B s) i) (-κ) T φ₂ :=
    covHolderNorm_eq_of_unique_scalarHeatPropagation S hφ₂ (fun w hw => hUnique φ₂ w hφ₂ hw)
  have hValue (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      t ^ (κ / 2) * ‖φ₂ t x‖ ≤ M.toReal := by
    rw [hM_eq]
    exact weighted_norm_le_toReal_covHolderNormOf hκ.le ht (ht.2.trans hT₁)
      (hM_eq ▸ hM) x
  have hBpos : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (prod_mono_left Ioc_subset_Icc_self),
      fun t ht => hB.2 t (interior_mono Ioc_subset_Icc_self ht)⟩
  obtain ⟨p, hp⟩ := (existsUnique_isCovHeatKernel_of_liftedEvolution S hT hBpos).1
  obtain ⟨p_g, hp_g⟩ := (existsUnique_isCovHeatKernel_of_liftedEvolution S hT hYM).1
  have hgLim' :
      Tendsto (fun t => holderNormLtOne (1 - κ) (gaugeMatrix S (g 0) - gaugeMatrix S (g t)))
        (𝓝[Icc 0 T] 0) (𝓝 0) := by
    refine hgLim.congr' (Filter.Eventually.of_forall fun t => ?_)
    rw [← holderNormLtOne_neg ⟨by linarith, by linarith⟩
      (gaugeMatrix S (g t) - gaugeMatrix S (g 0)), neg_sub]
  have hValues := hCompare hT hT₁ hB hu hg hgSmooth hgLim' hgDeriv hAction hφ₁ hφ₂ hp hK
    ENNReal.toReal_nonneg hU hDU hValue hSmall
  have hNorm := hHolder hYM hp_g hT₁ hFg (by positivity : 0 ≤ 2 * M.toReal) hφ₁.1
    (fun t ht x => (hValues t ht x).2)
  refine ⟨H, hAction, hH, ?_⟩
  calc
    covHolderNorm act κ (-κ) T B_g H ≤
        covHolderNormOf (fun s i => covD act (B_g s) i) (-κ) T φ₁ := by
      unfold covHolderNorm
      exact iInf_le_of_le φ₁ (iInf_le_of_le hφ₁ le_rfl)
    _ ≤ _ := hNorm.trans_eq (by congr 1; ring)

/-- The scalar norm on a shorter slab is controlled by its global norm,
using uniqueness of the smooth background (TeX L13370–13372 and L13433). -/
theorem covHolderNorm_le_globalCovHolderNorm_of_restartHorizon
    (S : YMHSetting n 𝔤 V) {κ ε δ r γ₀ L T : ℝ}
    {A : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsSmoothYMFlowFrom S A B)
    (hT : T ≤ (min (min (timeScale1 S ε δ r γ₀ A Φ) (timeScale2 S ε A))
      (ENNReal.ofReal L⁻¹)).toReal) (H₀ : TestDual V) :
    let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
    covHolderNorm act κ (-κ) T B H₀ ≤ globalCovHolderNorm S act κ (-κ) ε δ r γ₀ A H₀ := by
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  let H := (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal
  have hTH : T ≤ H := hT.trans (restartHorizon_toReal_le_timeScale_zero S ε δ r γ₀ L A Φ)
  change covHolderNorm act κ (-κ) T B H₀ ≤ globalCovHolderNorm S act κ (-κ) ε δ r γ₀ A H₀
  unfold globalCovHolderNorm
  refine le_iInf fun B' => le_iInf fun hB' => ?_
  unfold covHolderNorm
  refine le_iInf fun v => le_iInf fun hv => ?_
  have hv' : IsCovHeatPropagation act κ T B' H₀ v := isPropagationFrom_of_horizon_le hTH hv
  have hEq : EqOn B B' (Ioc 0 T) := fun s hs =>
    isSmoothYMFlowFrom_unique_on_Ici S B B' hB hB' s (mem_Ici.2 hs.1.le)
  have hvB : IsCovHeatPropagation act κ T B H₀ v := by
    refine ⟨⟨hv'.1.1, fun t ht x => ?_⟩, hv'.2⟩
    change HasDerivAt (fun s => v s x) (covLap act (B t) (v t) x) t
    rw [hEq (interior_subset ht)]
    exact hv'.1.2 t ht x
  have hNorm :
      covHolderNormOf (fun s i => covD act (B s) i) (-κ) T v =
        covHolderNormOf (fun s i => covD act (B' s) i) (-κ) T v := by
    unfold covHolderNormOf
    congr 1
    refine iSup_congr fun s => iSup_congr fun hs => ?_
    simp only [hEq hs]
  calc
    _ ≤ covHolderNormOf (fun s i => covD act (B s) i) (-κ) T v :=
      iInf_le_of_le v (iInf_le_of_le hvB le_rfl)
    _ = covHolderNormOf (fun s i => covD act (B' s) i) (-κ) T v := hNorm
    _ ≤ _ := covHolderNormOf_le_of_horizon_le _ _ hTH _

private theorem exists_rpow_neg_mul_le_of_exponent_lt {C a b : ℝ}
    (hC : 0 < C) (hab : a < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {T : ℝ}, 0 < T → T ≤ ε → C * T ^ (-a) ≤ T ^ (-b) := by
  let d := b - a
  have hd : 0 < d := sub_pos.mpr hab
  let ε := (C⁻¹) ^ d⁻¹
  have hC_inv : 0 < C⁻¹ := inv_pos.mpr hC
  refine ⟨ε, Real.rpow_pos_of_pos hC_inv _, ?_⟩
  intro T hT hTε
  have heq : ε ^ d = C⁻¹ := by
    dsimp only [ε]
    rw [← Real.rpow_mul hC_inv.le, inv_mul_cancel₀ hd.ne', Real.rpow_one]
  have hSmall := (Real.rpow_le_rpow hT.le hTε hd.le).trans_eq heq
  calc
    C * T ^ (-a) = (C * T ^ d) * T ^ (-b) := by
      rw [mul_assoc, ← Real.rpow_add hT, show d + -b = -a by dsimp only [d]; ring]
    _ ≤ (C * C⁻¹) * T ^ (-b) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hSmall hC.le) (Real.rpow_nonneg hT.le _)
    _ = _ := by rw [mul_inv_cancel₀ hC.ne', one_mul]

/-- An admissible restart controls the rough Higgs datum by any power
`T ^ (-β)` with `a < β`, on a sufficiently small horizon. The same
initial gauge and flow also provide the smooth Higgs bound and initial-class
membership (TeX L13429–13444). -/
theorem YMHSetting.exists_rough_yangMills_loss_and_higgs_on_admissible_horizon_of_exponent_lt
    (S : YMHSetting n 𝔤 V) {κ ϰ a C₀ α γ₀ β : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hκw : κ < roughDataWeightOf ϰ)
    (hw : roughDataWeightOf ϰ < 1) (ha : 0 < a) (he : 0 < (1 - κ) / 2 - 3 * a)
    (hC₀ : 0 ≤ C₀) (hα : 0 < α) (hγ₀ : 0 < γ₀) (haβ : a < β) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ {ε δ r L T : ℝ}
      {A : Torus2 → OneFormVal 𝔤} {Φ : C(Torus2, V)} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {u₀ : TestDual (OneFormVal 𝔤)} {H₀ : TestDual V},
      IsSmoothYMFlowFrom S A B → u₀ ∈ negHolderSpace (-κ) → H₀ ∈ negHolderSpace (-κ) →
      0 < ε → ε ≤ ε₁ → 1 ≤ L → 0 < T →
      T ≤ (min (min (timeScale1 S ε δ r γ₀ A Φ) (timeScale2 S ε A))
        (ENNReal.ofReal L⁻¹)).toReal →
      globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ A u₀ ≤ ENNReal.ofReal (L ^ a) →
      globalCovHolderNorm S ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ (-κ) ε δ r γ₀
        A H₀ ≤ ENNReal.ofReal (L ^ a) →
      ∃ u : ℝ → C(Torus2, OneFormVal 𝔤), ∃ g : ℝ → Torus2 → S.G,
      ∃ B₀ : C(Torus2, OneFormVal 𝔤), ∃ A₀ : TestDual (OneFormVal 𝔤), ∃ H : TestDual V,
        let B_g (t : ℝ) := S.matrixGaugeActionConn (g t) (B t + ⇑(u t))
        (∀ x, g T x = 1) ∧ (∀ t ∈ Icc 0 T, IsHolderGauge S (1 - κ) (g t)) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
          (Ioc 0 T ×ˢ univ) ∧
        (∀ t ∈ Icc 0 T, Tendsto
          (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S (g s) - gaugeMatrix S (g t)))
          (𝓝[Icc 0 T] t) (𝓝 0)) ∧
        ⇑B₀ = B 0 ∧ IsGaugeActionConn S κ (g 0) (torusContinuousTestDual B₀ + u₀) A₀ ∧
        IsInitialClassFlow S κ T A₀ B_g ∧
        (∃ Y : ℝ → TestDual (OneFormVal 𝔤), IsContNegHolderOn (-κ) (Icc 0 T) Y ∧
          Y 0 = torusContinuousTestDual B₀ + u₀ ∧
          ∀ t ∈ Ioc 0 T, ∃ A_t : Torus2 → OneFormVal 𝔤,
            IsSmoothGaugeActionConn S (g t)⁻¹ (B_g t) A_t ∧ IsRepresentedBy (Y t) A_t) ∧
        lossFactor S C₀ ϰ T B_g ≤ ENNReal.ofReal (T ^ (-α)) ∧
        IsGaugeActionHiggs S κ (g 0) H₀ H ∧
        eLpNorm (fun x => S.ρ (g 0 x) (Φ x)) (ENNReal.ofReal r) volume ≤
          ENNReal.ofReal (T ^ (-γ₀⁻¹)) ∧
        covHolderNorm ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ (-κ) T B_g H ≤
          ENNReal.ofReal (T ^ (-β)) ∧
        ∀ {H₀' : TestDual V}, H₀' ∈ negHolderSpace (-κ) →
          ∃ H' : TestDual V, IsGaugeActionHiggs S κ (g 0) H₀' H' ∧ InitialClass S κ T A₀ H' := by
  obtain ⟨c₀, _, _, hc₀, hc₀₁, _, _, hSolve⟩ :=
    S.exists_rough_yangMills_on_admissible_horizon_with_gauge_velocity hκ hκ'
  obtain ⟨C_H, c_H, hC_H, hc_H, hTransfer⟩ :=
    exists_covHolderNorm_gaugeHiggs_le_on_rough_flow S hκ hκ'
  let c := min c₀ (c_H / 2)
  have hc : 0 < c := lt_min hc₀ (by positivity)
  obtain ⟨C, εJet, hC, hεJet, hJet⟩ :=
    exists_restartHorizon_smallness_with_power_bound S hκ hκ' ha he hc
  obtain ⟨εLoss, hεLoss, hLoss⟩ := exists_lossFactor_le_rpow_neg_of_admissible_comparison
    S (a := a) hκ hκ' hκw hw (by linarith) hC₀ hα (zero_lt_one.trans_le hC)
  let C_g := 108 * ‖S.bracket.toContinuousBilinearMap‖
  have hC_g : 0 ≤ C_g := by dsimp only [C_g]; positivity
  obtain ⟨a', ha', haa'⟩ : ∃ a' : ℝ, 0 < a' ∧ a + a' < β :=
    ⟨(β - a) / 2, by linarith, by linarith⟩
  obtain ⟨εGr, hεGr, hGr⟩ :=
    IsSmoothYMFlowFrom.exists_gronwallPertLoss_toReal_le_rpow_neg_of_le_restartHorizon S hC_g ha'
  let D := (2 + ‖S.bracket.toContinuousBilinearMap‖) * 2
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let C_R := C_H * (1 + 6 * D)
  have hC_R : 0 < C_R := by dsimp only [C_R]; positivity
  obtain ⟨εH, hεH, hHorizon⟩ := exists_rpow_neg_mul_le_of_exponent_lt hC_R haa'
  refine ⟨min εJet (min εLoss (min εGr (min (1 / 2) εH))),
    lt_min hεJet (lt_min hεLoss (lt_min hεGr (lt_min one_half_pos hεH))), ?_⟩
  intro ε δ r L T A Φ B u₀ H₀ hB hu₀ hH₀ hε₀ hε hL hT hTH hAdm hHAdm
  have hε' := hε.trans (min_le_right _ _)
  have hε'' := hε'.trans (min_le_right _ _)
  have hε''' := hε''.trans (min_le_right _ _)
  have hεhalf := hε'''.trans (min_le_left _ _)
  let K := C * T ^ (-(2 * a))
  obtain ⟨hT₁, hWindow, hK, hBound, hSmall⟩ :=
    hJet hB hu₀ hε₀ (hε.trans (min_le_left _ _)) hL hT hTH hAdm
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hSmall₀ := hSmall.trans (min_le_left c₀ (c_H / 2))
  obtain ⟨_, u, g, B₀, Z, _, hu, hg, hEnd, hgVel, hHol, hCont, hYM, hB₀, hZ, hGauge, hRep,
    hTrace, hJets, _, _, hCurv, _, _⟩ :=
    hSolve hT hT₁ hWindow hu₀ le_rfl hK hBound hSmall₀
  let B_g (t : ℝ) := S.matrixGaugeActionConn (g t) (B t + ⇑(u t))
  let F (t : ℝ) := curvature S (B t)
  let F_g (t : ℝ) := curvature S (B_g t)
  let P := (gronwallPertLoss S C_g T B 2).toReal
  let Q := 1 + (curvNorm S B F 0 T 1).toReal
  let b := (1 - κ) / 2
  have hQ : 1 ≤ Q := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hQP : Q ≤ P := one_add_curvNorm_one_toReal_le_gronwallPertLoss S hT hC_g hWindow
  have hZ₀ : 0 ≤ K * T ^ b := mul_nonneg hK₀ (Real.rpow_nonneg hT.le _)
  have hZ₁ : K * T ^ b ≤ 1 := calc
    _ ≤ P * (K * T ^ b) := le_mul_of_one_le_left hZ₀ (hQ.trans hQP)
    _ = P * T ^ b * K := by ring
    _ ≤ 1 := hSmall₀.trans hc₀₁
  have hSmallH : Q * ((2 * K) * T ^ b) ≤ c_H := calc
    _ ≤ P * ((2 * K) * T ^ b) := mul_le_mul_of_nonneg_right hQP (by positivity)
    _ = 2 * (P * T ^ b * K) := by ring
    _ ≤ 2 * (c_H / 2) :=
      mul_le_mul_of_nonneg_left (hSmall.trans (min_le_right c₀ (c_H / 2))) (by norm_num)
    _ = _ := by ring
  have hTε : T ≤ ε := hTH.trans (AdmissibleRestart.restartHorizon_le_eps S δ r γ₀ L hε₀.le A Φ)
  have hTmin : T ≤ (min (timeScale1 S ε δ r γ₀ A Φ) (timeScale2 S ε A)).toReal :=
    hTH.trans (ENNReal.toReal_mono (AdmissibleRestart.min_timeScale_ne_top S ε δ r γ₀ A Φ)
      (min_le_left _ _))
  have hP : P ≤ T ^ (-a') := hGr hB hε₀ (hε''.trans (min_le_left _ _)) hεhalf hT hTH
  have hTinv : T ≤ L⁻¹ :=
    hTH.trans (AdmissibleRestart.toReal_min_ofReal_inv_le_inv _ (zero_le_one.trans hL))
  have hCurvComp := curvNorm_curvature_zero_le_add_of_pointwise_le S hκ hκ' hT hD hK₀
    hWindow (B' := B_g) (fun t ht x => by
      have h := ((hCurv t ht).1 x).1
      simpa only [D, K, mul_assoc] using h)
  have hF01 : curvNorm S B F 0 T 0 ≤ curvNorm S B F 0 T 1 := curvNorm_mono_k S B F 0 T (by decide)
  have hF12 : curvNorm S B F 0 T 1 ≤ curvNorm S B F 0 T 2 := curvNorm_mono_k S B F 0 T (by decide)
  have hF₁ := ne_top_of_le_ne_top (curvNorm_ne_top_of_isYMFlowOn S hT hWindow) hF12
  have hF₀ := ne_top_of_le_ne_top hF₁ hF01
  have hFin :
      curvNorm S B F 0 T 0 + ENNReal.ofReal (6 * D * K * T ^ b) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hF₀, ENNReal.ofReal_ne_top⟩
  have hFg := ne_top_of_le_ne_top hFin hCurvComp
  have hReal := ENNReal.toReal_mono hFin hCurvComp
  rw [ENNReal.toReal_add hF₀ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at hReal
  have hPower : 1 ≤ T ^ (-a') := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hT hT₁
      (neg_nonpos.mpr ha'.le)
  have hFactor : 1 + (curvNorm S B_g F_g 0 T 0).toReal ≤ (1 + 6 * D) * T ^ (-a') := calc
    _ ≤ Q + (6 * D) * (K * T ^ b) := by
      dsimp only [Q, b]
      linarith only [hReal, ENNReal.toReal_mono hF₁ hF01]
    _ ≤ T ^ (-a') + (6 * D) * 1 :=
      add_le_add (hQP.trans hP) (mul_le_mul_of_nonneg_left hZ₁ (by positivity))
    _ ≤ _ := by nlinarith only [mul_nonneg (show 0 ≤ 6 * D by positivity) (sub_nonneg.mpr hPower)]
  have hFlow : IsYMFlowFrom S κ T (Z 0) B_g := ⟨hT, hYM, Z, hZ, rfl, hRep⟩
  have hInitial := isInitialClassFlow_of_rough_curvature_comparison S hκ hT₁ hK₀ hWindow hFlow
    (fun t ht x => (hCurv t ht).1 x)
  have hBoundLoss := hLoss (B₁ := B_g) hB hYM hε₀ (hε'.trans (min_le_left _ _)) hT hTε hTmin
    (fun t ht x => (hCurv t ht).1 x)
  have hM_le := (covHolderNorm_le_globalCovHolderNorm_of_restartHorizon S hB hTH H₀).trans hHAdm
  have hM_fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hM_le
  have hU (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) : ‖u s x‖ ≤ (2 * K) * s ^ (-(κ / 2)) := by
    rw [Real.rpow_neg hs.1.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hs.1 _)).2 (by rw [mul_comm]; exact (hJets s hs x).1)
  have hDU (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) (j : Fin 2) :
      ‖covD S.bracket (B s) j (fun y => u s y j) x‖ ≤ (2 * K) * s ^ (-((1 + κ) / 2)) := by
    rw [Real.rpow_neg hs.1.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hs.1 _)).2
      (by rw [mul_comm]; exact (hJets s hs x).2.1 j j)
  obtain ⟨H, hgH, _, hH⟩ := hTransfer hT hT₁ hWindow hu hHol hg
    (hCont 0 ⟨le_rfl, hT.le⟩) hgVel hInitial hFg hH₀ hM_fin (by positivity) hU hDU hSmallH
  have hH_bound := AdmissibleRestart.le_mul_rpow_neg_add_of_le_inv hT hTinv ha.le hC_R.le
    (Real.rpow_nonneg hT.le (-a')) le_rfl
    (ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg (zero_le_one.trans hL) a) hM_le)
    (H := C_H * (1 + (curvNorm S B_g F_g 0 T 0).toReal) *
      (covHolderNorm ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ (-κ) T B H₀).toReal)
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFactor hC_H.le)
      ENNReal.toReal_nonneg).trans_eq (by dsimp only [C_R]; ring))
  have hTHiggs := hTε.trans (hε'''.trans (min_le_right _ _))
  have hHiggs := hH.trans (ENNReal.ofReal_le_ofReal (hH_bound.trans (hHorizon hT hTHiggs)))
  have hT₁fin : timeScale1 S ε δ r γ₀ A Φ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ r γ₀ A Φ)
  have hTfirst := hTmin.trans (ENNReal.toReal_mono hT₁fin (min_le_left _ _))
  have hSmooth := (eLpNorm_rho_apply_comp_of_isHolderGauge S (hHol 0 ⟨le_rfl, hT.le⟩)
    Φ (ENNReal.ofReal r) volume).le.trans
      (AdmissibleRestart.eLpNorm_le_of_le_timeScale1 S hγ₀ hT hTfirst)
  refine ⟨u, g, B₀, Z 0, H, hEnd, hHol, hg, hCont, hB₀, hGauge, hInitial, ?_, hBoundLoss,
    hgH, hSmooth, hHiggs, ?_⟩
  · obtain ⟨Y, hY, hY₀, hRepY⟩ := hTrace
    refine ⟨Y, hY, hY₀, fun t ht => ⟨B t + ⇑(u t), ?_, hRepY t ht⟩⟩
    have hg_t : IsSmoothGauge S (g t) :=
      contDiff_torusLift_slice (f := fun s => gaugeMatrix S (g s)) hg ht
    have hAction := S.isSmoothGaugeActionConn_matrixGaugeActionConn (g t)⁻¹
      (S.isSmoothGauge_inv hg_t) (B_g t)
    simpa only [B_g, S.matrixGaugeActionConn_inv hg_t] using hAction
  · intro H₀' hH₀'
    exact hInitial.exists_initialClass_after_higgsGauge S hκ hκ' hT₁
      (hHol 0 ⟨le_rfl, hT.le⟩) hH₀'

/-- An admissible restart yields the curvature loss, both Higgs size bounds,
and membership in the initial class using the same initial gauge and flow
(TeX L13400–13444). -/
theorem YMHSetting.exists_rough_yangMills_loss_and_higgs_on_admissible_horizon
    (S : YMHSetting n 𝔤 V) {κ ϰ a C₀ α γ₀ : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hκw : κ < roughDataWeightOf ϰ)
    (hw : roughDataWeightOf ϰ < 1) (ha : 0 < a) (he : 0 < (1 - κ) / 2 - 3 * a)
    (hC₀ : 0 ≤ C₀) (hα : 0 < α) (hγ₀ : 0 < γ₀) (haγ : 2 * a < γ₀⁻¹) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ {ε δ r L T : ℝ}
      {A : Torus2 → OneFormVal 𝔤} {Φ : C(Torus2, V)} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {u₀ : TestDual (OneFormVal 𝔤)} {H₀ : TestDual V},
      IsSmoothYMFlowFrom S A B → u₀ ∈ negHolderSpace (-κ) → H₀ ∈ negHolderSpace (-κ) →
      0 < ε → ε ≤ ε₁ → 1 ≤ L → 0 < T →
      T ≤ (min (min (timeScale1 S ε δ r γ₀ A Φ) (timeScale2 S ε A))
        (ENNReal.ofReal L⁻¹)).toReal →
      globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ A u₀ ≤ ENNReal.ofReal (L ^ a) →
      globalCovHolderNorm S ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ (-κ) ε δ r γ₀
        A H₀ ≤ ENNReal.ofReal (L ^ a) →
      ∃ u : ℝ → C(Torus2, OneFormVal 𝔤), ∃ g : ℝ → Torus2 → S.G,
      ∃ B₀ : C(Torus2, OneFormVal 𝔤), ∃ A₀ : TestDual (OneFormVal 𝔤), ∃ H : TestDual V,
        let B_g (t : ℝ) := S.matrixGaugeActionConn (g t) (B t + ⇑(u t))
        (∀ x, g T x = 1) ∧ (∀ t ∈ Icc 0 T, IsHolderGauge S (1 - κ) (g t)) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
          (Ioc 0 T ×ˢ univ) ∧
        (∀ t ∈ Icc 0 T, Tendsto
          (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S (g s) - gaugeMatrix S (g t)))
          (𝓝[Icc 0 T] t) (𝓝 0)) ∧
        ⇑B₀ = B 0 ∧ IsGaugeActionConn S κ (g 0) (torusContinuousTestDual B₀ + u₀) A₀ ∧
        IsInitialClassFlow S κ T A₀ B_g ∧
        (∃ Y : ℝ → TestDual (OneFormVal 𝔤), IsContNegHolderOn (-κ) (Icc 0 T) Y ∧
          Y 0 = torusContinuousTestDual B₀ + u₀ ∧
          ∀ t ∈ Ioc 0 T, ∃ A_t : Torus2 → OneFormVal 𝔤,
            IsSmoothGaugeActionConn S (g t)⁻¹ (B_g t) A_t ∧ IsRepresentedBy (Y t) A_t) ∧
        lossFactor S C₀ ϰ T B_g ≤ ENNReal.ofReal (T ^ (-α)) ∧
        IsGaugeActionHiggs S κ (g 0) H₀ H ∧
        eLpNorm (fun x => S.ρ (g 0 x) (Φ x)) (ENNReal.ofReal r) volume ≤
          ENNReal.ofReal (T ^ (-γ₀⁻¹)) ∧
        covHolderNorm ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ (-κ) T B_g H ≤
          ENNReal.ofReal (T ^ (-γ₀⁻¹)) ∧
        ∀ {H₀' : TestDual V}, H₀' ∈ negHolderSpace (-κ) →
          ∃ H' : TestDual V, IsGaugeActionHiggs S κ (g 0) H₀' H' ∧ InitialClass S κ T A₀ H' := by
  exact S.exists_rough_yangMills_loss_and_higgs_on_admissible_horizon_of_exponent_lt
    hκ hκ' hκw hw ha he hC₀ hα hγ₀ (by linarith)

/-- A propagation on a nonnegative horizon has little negative Hölder initial data
by its represented trace at time zero. -/
theorem IsPropagationFrom.mem_negHolderSpace_of_nonneg_horizon
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ → (Torus2 → E) → Torus2 → E} {κ T : ℝ} {v₀ : TestDual E}
    {v : ℝ → Torus2 → E} (h : IsPropagationFrom L κ T v₀ v) (hT : 0 ≤ T) :
    v₀ ∈ negHolderSpace (-κ) := by
  obtain ⟨W, hW, hW₀, _⟩ := h.2.1
  exact hW₀ ▸ hW.1 0 ⟨le_rfl, hT⟩

/-- Finiteness of the global scalar covariant norm supplies the corresponding
little negative Hölder membership of the initial datum. -/
theorem mem_negHolderSpace_of_globalCovHolderNorm_ne_top
    (S : YMHSetting n 𝔤 V) {κ α ε δ r γ₀ : ℝ} {A : Torus2 → OneFormVal 𝔤}
    {v₀ : TestDual V}
    (h : globalCovHolderNorm S ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      κ α ε δ r γ₀ A v₀ ≠ ⊤) :
    v₀ ∈ negHolderSpace (-κ) := by
  by_contra hn
  apply h
  unfold globalCovHolderNorm covHolderNorm
  refine iInf_eq_top.2 fun B => iInf_eq_top.2 fun _ => iInf_eq_top.2 fun v =>
    iInf_eq_top.2 fun hv => ?_
  exact (hn (IsPropagationFrom.mem_negHolderSpace_of_nonneg_horizon hv ENNReal.toReal_nonneg)).elim

/-- Finiteness of the global covariant curvature norm supplies the corresponding
little negative Hölder membership of the initial one-form. -/
theorem mem_negHolderSpace_of_globalCovHolderNormCurv_ne_top
    (S : YMHSetting n 𝔤 V) {κ α ε δ r γ₀ : ℝ} {A : Torus2 → OneFormVal 𝔤}
    {u₀ : TestDual (OneFormVal 𝔤)}
    (h : globalCovHolderNormCurv S S.bracket κ α ε δ r γ₀ A u₀ ≠ ⊤) :
    u₀ ∈ negHolderSpace (-κ) := by
  by_contra hn
  apply h
  unfold globalCovHolderNormCurv covHolderNormCurv
  refine iInf_eq_top.2 fun B => iInf_eq_top.2 fun _ => iInf_eq_top.2 fun u =>
    iInf_eq_top.2 fun hu => ?_
  exact (hn (IsPropagationFrom.mem_negHolderSpace_of_nonneg_horizon hu ENNReal.toReal_nonneg)).elim

end YangMillsGlobal

end
