/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedFirstFluctuationsThree

import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagationCurv
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.ModifiedFirstMean
import YangMillsGlobal.Global.ModifiedCompletedKernels
import YangMillsGlobal.Global.OrdinaryForecastMajorantFive
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.ScalarClosedSourceKernel
import YangMillsGlobal.Stochastic.CutoffLinearEquations
import YangMillsGlobal.Stochastic.CutoffLinearLimit
import YangMillsGlobal.Stochastic.CylindricalHiggsCutoffLimitIdentification
import YangMillsGlobal.Stochastic.CylindricalHiggsLollipopRows
import YangMillsGlobal.Stochastic.CylindricalLollipopPairingContinuity
import YangMillsGlobal.Stochastic.HiggsJumpKernel
import YangMillsGlobal.Stochastic.WindowFieldChaos
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.Global.OrdinaryRoughJumpThree
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Stochastic.JumpCurlDiv
import YangMillsGlobal.Stochastic.JumpKernel
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.GlobalSmooth
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-! # Connection-window identification for the centered first forecast -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Kern" => (ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn)

private theorem firstFluctuation_smooth_propagation (S : YMHSetting n 𝔤 V)
    {κ t : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2) (ht : 0 < t)
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc 0 t) B)
    {u₀ : TestDual Conn} (hu₀ : u₀ ∈ negHolderSpace (-κ)) :
    ∃ u, IsCovHeatPropagationCurv S S.bracket κ t B u₀ u := by
  have hpos : IsYMFlowOn S (Ioc 0 t) B :=
    ⟨hB.1.mono (prod_mono_left Ioc_subset_Icc_self),
      fun r hr => hB.2 r (interior_mono Ioc_subset_Icc_self hr)⟩
  obtain ⟨M, N, hM, hN, hBd⟩ := exists_uniform_curvature_covDiv_bounds_of_isYMFlowOn_Icc S ht hB
  obtain ⟨A, hA, hRep⟩ := exists_contNegHolderOn_of_contDiffOn_torusLift (neg_lt_zero.mpr hκ) hB.1
  refine (existsUnique_isCovHeatPropagationCurv S hκ hκ₁ ht hpos
    ⟨A, hA, fun r hr => hRep r (Ioc_subset_Icc_self hr)⟩
    ⟨t ^ ((1 + κ) / 2) * M, ?_⟩ ⟨t ^ ((2 + κ) / 2) * N, ?_⟩ hu₀).1
  · intro r hr x
    have hF : 0 ≤ twoFormNorm (curvature S (B r) x) := by
      unfold twoFormNorm
      exact Real.sqrt_nonneg _
    exact mul_le_mul (Real.rpow_le_rpow hr.1.le hr.2 (by positivity))
      (hBd r (Ioc_subset_Icc_self hr) x).1 hF (Real.rpow_nonneg ht.le _)
  · intro r hr x
    exact mul_le_mul (Real.rpow_le_rpow hr.1.le hr.2 (by positivity))
      (hBd r (Ioc_subset_Icc_self hr) x).2 (norm_nonneg _) (Real.rpow_nonneg ht.le _)

private theorem firstFluctuation_propagation_congr (S : YMHSetting n 𝔤 V)
    {κ t : ℝ} {B : ℝ → Torus2 → Conn} {u₀ : TestDual Conn} {u v : ℝ → Torus2 → Conn}
    (he : EqOn v u (Ioc 0 t)) (hu : IsCovHeatPropagationCurv S S.bracket κ t B u₀ u) :
    IsCovHeatPropagationCurv S S.bracket κ t B u₀ v := by
  refine ⟨⟨hu.1.1.congr (fun z hz => congrFun (he hz.1) (torusProj z.2)), ?_⟩, ?_, ?_⟩
  · intro r hr x
    rw [he (interior_subset hr)]
    exact (hu.1.2 r hr x).congr_of_eventuallyEq (by
      filter_upwards [mem_interior_iff_mem_nhds.mp hr] with w hw
      exact congrFun (he hw) x)
  · obtain ⟨w, hw, hw₀, hwv⟩ := hu.2.1
    exact ⟨w, hw, hw₀, fun r hr => by rw [he hr]; exact hwv r hr⟩
  · obtain ⟨C, hC⟩ := hu.2.2
    exact ⟨C, fun r hr x => (he hr).symm ▸ hC r hr x⟩

private theorem firstFluctuation_connection_columns (S : YMHSetting n 𝔤 V)
    {s T κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2) (hT : T < s + 2)
    {Bm B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc T (s + 2)) B)
    {qm qp : Kern} (hqm : IsCovHeatKernelCurv S S.bracket (T - s) (fun r => Bm (s + r)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (s + 2 - T) (fun r => B (T + r)) qp)
    {Kp : ℝ → Torus2 → Torus2 → Conn →L[ℝ] Conn}
    (hKp : ∀ t ∈ Ioc T (s + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - T) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : Kern}
    (hQ : ∀ r ∈ Ioo s T, ∀ y, ∀ t ∈ Ioc T (s + 2), ∀ x,
      Q r y t x = ∫ z, (Kp t x z).comp (qm (r - s) y (T - s) z)) :
    ∀ r ∈ Ioo s T, ∀ y v, ∃ u₀ : TestDual Conn,
      IsRepresentedBy u₀ (fun z => qm (r - s) y (T - s) z v) ∧
      IsCovHeatPropagationCurv S S.bracket κ (s + 2 - T) (fun τ => B (T + τ)) u₀
        (fun τ x => Q r y (T + τ) x v) := by
  intro r hr y v
  let f : C(Torus2, Conn) := ⟨fun z => qm (r - s) y (T - s) z v,
    (continuous_isCovHeatKernelCurv_jump_column S hqm
      (sub_pos.mpr hr.1) (sub_lt_sub_right hr.2 s) y).clm_apply continuous_const⟩
  let u₀ := torusContinuousTestDual f
  have hRep : IsRepresentedBy u₀ (fun z => qm (r - s) y (T - s) z v) :=
    isRepresentedBy_torusContinuousTestDual f
  have hShift : IsYMFlowOn S (Icc 0 (s + 2 - T)) (fun τ => B (T + τ)) :=
    (hB.comp_const_add T).mono (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  obtain ⟨u, hu⟩ := firstFluctuation_smooth_propagation S hκ hκ₁ (sub_pos.mpr hT) hShift
    (torusContinuousTestDual_mem_negHolderSpace (neg_lt_zero.mpr hκ) f)
  refine ⟨u₀, hRep, firstFluctuation_propagation_congr S (fun τ hτ => funext fun x => ?_) hu⟩
  have hτ' : T + τ ∈ Ioc T (s + 2) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have he := IsCovHeatPropagationCurv.apply_eq_jumpKernel S hB hqm hqp hKp hQ hκ
    (hκ₁.le.trans (by norm_num)) hr y v hRep hu hτ' x
  simpa only [add_sub_cancel_left] using he.symm

/-- Internal (#98; H). The retained connection forecast transfers the full curl
square and both curvature pairings to the fixed connection window. -/
theorem firstFluctuation_connection_of_linearLimit (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ),
    ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise},
    IsCylindricalWiener 𝓕 P W →
    ∀ {ϰ s T t : ℝ}, 0 < kappaOf ϰ → kappaOf ϰ < 1 / 2 →
    T ∈ Ioc 0 (1 / 128) → t ∈ Ioc 0 (1 / 128) → 0 ≤ s → s < T →
    ∀ {z : Split 𝔤 V} {d : Prepared S}, IsPrepared S ϰ T.toNNReal z d →
    ∀ {A : Torus2 → Conn} {B Bmix : ℝ → Torus2 → Conn},
    IsSmoothYMFlowFrom S A B →
    IsYMFlowOn S (Icc T (s + 2)) Bmix →
    (∀ r ∈ Ioo s T, d.B r = Bmix r) →
    (∀ r ∈ Icc T (s + 2), Bmix r = B (r - T)) →
    twoFormL1LinfNorm (fun r => curvature S (Bmix r)) s (T + t) ≠ ⊤ →
    ∀ {χ ρ : ℝ → ℝ}, χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass →
    ∀ (U : Ω → TestDual Conn) (u : Ω → ℝ → Torus2 → Conn),
    (∀ᵐ sample ∂P, ∃ (F : ℝ → TestDual Conn) (Z : ℝ → TestDual V),
      IsLinearLimit ϰ (T - s) χ ρ (modWindowQ d s) (modWindowP d s)
        (modWindowNoise (W sample) s) F Z ∧ U sample = F (T - s) ∧
      IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) t B (U sample) (u sample)) →
    let X (sample : Ω) := ∫ x, ‖covariantCurl S (B t) (u sample t) x‖ ^ 2
    let F x := curvature S (B t) x 0 1
    let Y (sample : Ω) := ∫ x, inner ℝ (F x) (covariantCurl S (B t) (u sample t) x)
    let Z (sample : Ω) := ∫ x, inner ℝ (F x) (S.bracket (u sample t x 0) (u sample t x 1))
    let cent (f : Ω → ℝ) (sample : Ω) := f sample - ∫ y, f y ∂P
    let H := fun r => curvature S (Bmix r)
    Integrable X P ∧ Integrable Y P ∧ Integrable Z P ∧ ∀ p ≥ 2,
      let w := ENNReal.ofReal (C * p * (T - s) ^ (1 / 2 : ℝ))
      eLpNorm (cent X) (ENNReal.ofReal p) P ≤
        w * (ENNReal.ofReal t⁻¹ * gronwallFactor (2 * C₀) H s (T + t) *
          (1 + curvNorm S Bmix H T (T + t) 1) ^ 2) ∧
      eLpNorm (cent Y) (ENNReal.ofReal p) P ≤
        w * (gronwallFactor C₀ H s (T + t) *
          (∫⁻ x, ∑ i : Fin 2, ENNReal.ofReal
            (twoFormNorm (covDTwoForm S.bracket (B t) i (curvature S (B t)) x)) ^ 2) ^
            (1 / 2 : ℝ)) ∧
      eLpNorm (cent Z) (ENNReal.ofReal p) P ≤
        w * (gronwallFactor (2 * C₀) H s (T + t) * eLpNorm F ⊤ volume) := by
  filter_upwards [firstFluctuation_centered_connection S] with C₀ hFixed
  obtain ⟨C, hC, hFixed⟩ := hFixed
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P _ 𝓕 W hW ϰ s T t hκ hκ₁ hT ht hs hsT z d hd A B Bmix hB hMix hPre hPost
    hFin χ ρ hχ hρ U u hu X F Y Z cent H
  have hκ₂ := hκ₁.trans (by norm_num : (1 / 2 : ℝ) < 1)
  have hEnd : T + t ∈ Ioc T (s + 2) :=
    ⟨lt_add_of_pos_right _ ht.1, by linarith [hT.2, ht.2]⟩
  have hEqEnd : Bmix (T + t) = B t := by
    rw [hPost _ (Ioc_subset_Icc_self hEnd), add_sub_cancel_left]
  have hMore : ∀ᵐ sample ∂P, ∃ F Z,
      IsLinearLimit ϰ (T - s) χ ρ (modWindowQ d s) (modWindowP d s)
        (modWindowNoise (W sample) s) F Z ∧ U sample = F (T - s) ∧
      IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) t
        (fun r => Bmix (T + r)) (U sample) (u sample) := by
    filter_upwards [hu] with sample ⟨F, Z, hL, he, hU⟩
    refine ⟨F, Z, hL, he, ⟨⟨hU.1.1, ?_⟩, hU.2⟩⟩
    intro r hr x
    have hr' := interior_subset hr
    have hbr : Bmix (T + r) = B r := by
      rw [hPost _ ⟨by linarith [hr'.1], by linarith [hr'.2, hEnd.2]⟩, add_sub_cancel_left]
    simpa only [hbr] using hU.1.2 r hr x
  obtain ⟨qp, hqp, Kp, hKp⟩ := exists_jumpKernel_data S (hEnd.1.trans_le hEnd.2) hMix
  let Q : Kern := fun r y b x => ∫ w, (Kp b x w).comp (d.q r y T w)
  have hLim := roughJump_glued_value_window_internal S hW hκ hκ₂ hT ht hs hsT hd
    hMix hqp hKp hχ hρ U u hMore
  have hU := (firstForecast_connection_pairing_internal S hW hκ hκ₂ hT ht hs hsT hd
    hB hχ hρ U u hu).1.aestronglyMeasurable
  have hd' := hd
  unfold IsPrepared at hd'
  rw [Real.coe_toNNReal _ hT.1.le] at hd'
  obtain ⟨_, _, _, _, _, _, _, _, hInit, _, _, _, _, _, _, hq, _⟩ := hd'
  let q : Kern := modWindowQ d s
  have hq' : IsCovHeatKernelCurv S S.bracket (T - s) (fun r => d.B (s + r)) q :=
    IsCovHeatKernelCurv.comp_const_add S S.bracket hs hq
  have hQ (r : ℝ) (_ : r ∈ Ioo s T) (y : Torus2) (b : ℝ)
      (_ : b ∈ Ioc T (s + 2)) (x : Torus2) :
      Q r y b x = ∫ w, (Kp b x w).comp (q (r - s) y (T - s) w) := by
    simp only [Q, q, modWindowQ, add_sub_cancel]
  have hFlow : IsYMFlowOn S (Ioc s T) d.B :=
    hInit.1.2.1.mono fun _ hr => ⟨hs.trans_lt hr.1, hr.2⟩
  obtain ⟨_, hInt, _⟩ := hInit.exists_integral_curvatureSup_le hκ₂
  have hInt' : IntervalIntegrable
      (fun r => ⨆ y : Torus2, ‖curvature S (d.B r) y 0 1‖) volume s T := by
    apply hInt.mono_set
    rw [uIcc_of_le hsT.le, uIcc_of_le hT.1.le]
    exact Icc_subset_Icc_left hs
  have hSmooth : ∀ᵐ sample ∂P, ContDiff ℝ 2 (u sample t ∘ torusProj) :=
    hu.mono fun _ ⟨_, _, _, _, hP⟩ => (contDiff_torusLift_slice hP.1.1
      (show t ∈ Ioc 0 t from ⟨ht.1, le_rfl⟩)).of_le (by simp)
  obtain ⟨K, L, hK, hLm, hLL, hLI⟩ := roughJump_glued_curlDiv_window_internal S hW.noiseConn
    hs hsT hT.2 ht hFlow hMix hInt' hq' hqp hKp hQ hSmooth hLim
  choose G hGm hGL hGI using fun i : Fin 2 => roughJump_glued_gradient_window_internal
    S hW.noiseConn hs hsT hT.2 ht hFlow hMix hInt' hq' hqp hKp hQ i hSmooth hLim
  let D k x r y := curvatureTerminalGradientKernel S Bmix Q k r y (T + t) x
  have hD k x r (hr : r ∈ Ioo s T) y v i :=
    curvatureTerminalGradientKernel_jump_apply S hMix hq' hqp hKp hQ k hr hEnd y x v i
  have hCols := firstFluctuation_connection_columns S hκ hκ₁ (hEnd.1.trans_le hEnd.2)
    hMix hq' hqp hKp hQ
  have hRaw := fun p hp => hFixed hW.noiseConn hs hsT hEnd.1 hEnd.2 hFlow hPre hMix hFin
    hq' hκ hκ₁ hCols (fun x r hr => hK x r hr) hD hU hLm.aestronglyMeasurable
    (fun k => (hGm k).aestronglyMeasurable) hLim hLL hGL (p := p) hp
  have hF₂ : MemLp (fun x => curvature S (Bmix (T + t)) x 0 1) 2 volume := by
    rw [hEqEnd]
    have hAt := contDiff_torusLift_slice hB.1.1 (show t ∈ Ici 0 from ht.1.le)
    have hc := continuous_of_continuous_comp_torusProj
      (contDiff_curvature S (m := 0) (hAt.of_le (by simp)) 0 1).continuous
    exact hc.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hCross := hW.noiseConn.ae_integral_inner_curl_jumpField_eq_sub S hs hsT hFlow hInt'
    hMix hq' hqp hKp hQ hEnd.1 hEnd.2 (fun x r hr => hK x r hr) hD
    hLm.aestronglyMeasurable (fun k => (hGm k).aestronglyMeasurable) hLL hGL hF₂
  let X' (sample : Ω) := ∫ x, ‖L (x, sample) 0‖ ^ 2
  let Y' (sample : Ω) :=
    (∫ x, inner ℝ (curvature S (Bmix (T + t)) x 0 1) (G 0 (x, sample) 1)) -
      ∫ x, inner ℝ (curvature S (Bmix (T + t)) x 0 1) (G 1 (x, sample) 0)
  have hX : X' =ᵐ[P] X := by
    filter_upwards [hLI] with sample hI
    apply integral_congr_ae
    filter_upwards [hI] with x hx
    change ‖L (x, sample) 0‖ ^ 2 = ‖covariantCurl S (B t) (u sample t) x‖ ^ 2
    rw [hx.1, hEqEnd]
  have hY : Y' =ᵐ[P] Y := by
    filter_upwards [hLI, hCross] with sample hI hC
    refine hC.2.2.2.symm.trans (integral_congr_ae ?_)
    filter_upwards [hI] with x hx
    rw [hx.1, hEqEnd]
  have heX : ∀ p, eLpNorm (cent X) p P = eLpNorm (cent X') p P :=
    fun p => eLpNorm_congr_ae (hX.symm.sub (ae_of_all _ fun _ => integral_congr_ae hX.symm))
  have heY : ∀ p, eLpNorm (cent Y) p P = eLpNorm (cent Y') p P :=
    fun p => eLpNorm_congr_ae (hY.symm.sub (ae_of_all _ fun _ => integral_congr_ae hY.symm))
  obtain ⟨hiX, hiY, hiZ, _⟩ := hRaw 2 le_rfl
  rw [hEqEnd] at hiZ
  refine ⟨hiX.congr hX, hiY.congr hY, hiZ, ?_⟩
  intro p hp w
  obtain ⟨_, _, _, hX, hY, hZ⟩ := hRaw p hp
  simp only [add_sub_cancel_left] at hX
  refine ⟨(heX _).trans_le hX, ?_, ?_⟩
  · simpa only [hEqEnd, H, w] using (heY _).trans_le hY
  · simpa only [hEqEnd, Z, F, cent, H, w] using hZ

private theorem firstFluctuation_shift_lintegral {T t : ℝ} (f g : ℝ → ℝ≥0∞)
    (hf : ∀ r ∈ Ioc 0 t, f (T + r) = g r) :
    (∫⁻ r in Ioc T (T + t), f r) = ∫⁻ r in Ioc 0 t, g r := by
  let e : ℝ ≃ₜ ℝ := Homeomorph.addLeft T
  have he : e ⁻¹' Ioc T (T + t) = Ioc 0 t := by
    ext r
    change T + r ∈ Ioc T (T + t) ↔ r ∈ Ioc 0 t
    simp only [mem_Ioc, lt_add_iff_pos_right, add_le_add_iff_left]
  have hP : MeasurePreserving e volume volume :=
    measurePreserving_add_left (volume : Measure ℝ) T
  refine (hP.setLIntegral_comp_preimage_emb e.measurableEmbedding f (Ioc T (T + t))).symm.trans ?_
  rw [he]
  exact setLIntegral_congr_fun measurableSet_Ioc hf

private theorem firstFluctuation_curvNorm_shift (S : YMHSetting n 𝔤 V)
    {T t : ℝ} {B Bmix : ℝ → Torus2 → Conn}
    (hEq : ∀ r ∈ Ioc 0 t, Bmix (T + r) = B r) (k : ℕ) :
    curvNorm S Bmix (fun r => curvature S (Bmix r)) T (T + t) k =
      curvNorm S B (fun r => curvature S (B r)) 0 t k := by
  rw [curvNorm_eq_Ioc, curvNorm_eq_Ioc]
  refine Finset.sum_congr rfl fun j _ => congrArg List.sum
    (List.map_congr_left fun w _ => ?_)
  have hw (c : ℝ) (r : ℝ) (hr : r ∈ Ioc 0 t) :
      weightedTwoFormSup S Bmix (fun r => curvature S (Bmix r)) w c T (T + r) =
        weightedTwoFormSup S B (fun r => curvature S (B r)) w c 0 r := by
    unfold weightedTwoFormSup twoFormDerivativeWord
    simp only [add_sub_cancel_left, sub_zero, hEq r hr]
  exact congrArg₂ (fun x y : ℝ≥0∞ => x ^ (1 / 2 : ℝ) + y)
    (firstFluctuation_shift_lintegral _ _ fun r hr => congrArg (fun x : ℝ≥0∞ => x ^ (2 : ℝ))
      (hw _ r hr))
    (firstFluctuation_shift_lintegral _ _ (hw _))

/-- Internal (#98; H). The two slab losses bound the Grönwall factors on the joined
carrier and the derivative loss on its outgoing slab. -/
theorem firstFluctuation_connection_growth_internal (S : YMHSetting n 𝔤 V)
    {C₀ ϰ T t s : ℝ} (hC₀ : 0 ≤ C₀) (ht : 0 < t) (hs : s ∈ Icc 0 T)
    {Bm B Bmix : ℝ → Torus2 → Conn}
    (hPre : ∀ r ∈ Ioo s T, Bmix r = Bm r)
    (hPost : ∀ r ∈ Ioc 0 t, Bmix (T + r) = B r)
    (hIn : lossFactor S C₀ ϰ T Bm ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)))
    (hOut : lossFactor S C₀ ϰ t B ≤ ENNReal.ofReal (t ^ (-deltaLossOf ϰ))) :
    let H := fun r => curvature S (Bmix r)
    let α := deltaLossOf ϰ
    twoFormL1LinfNorm H s (T + t) ≠ ⊤ ∧
    gronwallFactor C₀ H s (T + t) ≤ ENNReal.ofReal (T ^ (-α)) * ENNReal.ofReal (t ^ (-α)) ∧
    gronwallFactor (2 * C₀) H s (T + t) * (1 + curvNorm S Bmix H T (T + t) 1) ^ 2 ≤
      (ENNReal.ofReal (T ^ (-α)) * ENNReal.ofReal (t ^ (-α))) ^ 2 := by
  intro H α
  let Fm := fun r => curvature S (Bm r)
  let F := fun r => curvature S (B r)
  have hInEq : twoFormL1LinfNorm H s T = twoFormL1LinfNorm Fm s T := by
    have hi : Ioc s T =ᵐ[(volume : Measure ℝ)] Ioo s T := by
      filter_upwards [Measure.ae_ne volume T] with r hr
      exact propext ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2 hr⟩, fun h => ⟨h.1, h.2.le⟩⟩
    rw [twoFormL1LinfNorm_eq_Ioc, twoFormL1LinfNorm_eq_Ioc, Measure.restrict_congr_set hi]
    exact setLIntegral_congr_fun measurableSet_Ioo fun r hr => by simp only [H, Fm, hPre r hr]
  have hOutEq : twoFormL1LinfNorm H T (T + t) = twoFormL1LinfNorm F 0 t := by
    rw [twoFormL1LinfNorm_eq_Ioc, twoFormL1LinfNorm_eq_Ioc]
    exact firstFluctuation_shift_lintegral _ _ fun r hr => by simp only [H, F, hPost r hr]
  have hG : gronwallFactor C₀ H s (T + t) = gronwallFactor C₀ Fm s T *
      gronwallFactor C₀ F 0 t := by
    rw [← gronwallFactor_mul_split C₀ H hs.2 (le_add_of_nonneg_right ht.le)]
    simp only [gronwallFactor, hInEq, hOutEq]
  have hI : gronwallFactor C₀ Fm s T ≤ ENNReal.ofReal (T ^ (-α)) :=
    (gronwallFactor_mono_interval hC₀ Fm hs.1 le_rfl).trans
      ((gronwallFactor_le_gronwallPertLoss S C₀ T Bm 10).trans
        ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T Bm).trans hIn))
  have hO : gronwallFactor C₀ F 0 t * (1 + curvNorm S B F 0 t 1) ^ (2 : ℕ) ≤
      ENNReal.ofReal (t ^ (-α)) := by
    refine le_trans (?_ : _ ≤ gronwallPertLoss S C₀ t B 2)
      ((gronwallPertLoss_mono_k S C₀ t B (show 2 ≤ 10 by decide)).trans
        ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ t B).trans hOut))
    have hN : 1 + curvNorm S B F 0 t 1 ≤ 1 + curvNorm S B F 0 t 2 :=
      add_le_add le_rfl (curvNorm_mono_k S B F 0 t (show 1 ≤ 2 by decide))
    exact mul_le_mul_right (pow_le_pow_left' hN 2) _
  have hO' := (le_mul_of_one_le_right' (a := gronwallFactor C₀ F 0 t)
    (one_le_pow₀ (le_self_add : 1 ≤ 1 + curvNorm S B F 0 t 1))).trans hO
  have hG' : gronwallFactor C₀ H s (T + t) ≤
      ENNReal.ofReal (T ^ (-α)) * ENNReal.ofReal (t ^ (-α)) := hG ▸ mul_le_mul' hI hO'
  refine ⟨?_, hG', ?_⟩
  · intro htop
    have ht' : gronwallFactor C₀ H s (T + t) = ⊤ := by
      simp only [gronwallFactor, htop, ennrealExpMul_top]
    exact (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) hG') ht'
  · rw [← gronwallFactor_sq, hG, firstFluctuation_curvNorm_shift S hPost]
    let G := gronwallFactor C₀ Fm s T * gronwallFactor C₀ F 0 t
    let N := 1 + curvNorm S B F 0 t 1
    change G ^ 2 * N ^ 2 ≤ _
    have hGN : G * N ≤ ENNReal.ofReal (T ^ (-α)) * ENNReal.ofReal (t ^ (-α)) := by
      dsimp only [G, N]
      rw [mul_assoc]
      exact mul_le_mul' hI ((mul_le_mul_right
        (by simpa only [pow_one] using pow_le_pow_right₀ (le_self_add :
          1 ≤ 1 + curvNorm S B F 0 t 1) (show 1 ≤ 2 by decide)) _).trans hO)
    rw [← mul_pow]
    exact pow_le_pow_left' hGN 2

/-- Internal (#98; H). The deterministic Higgs coefficient leaves the required
positive gain over the inverse forecast time when `γ₁ - 2 ≤ γ₀ (1 - 2κ)`. -/
theorem firstFluctuation_higgs_time_budget {T t κ γ₀ γ₁ a K M Q D : ℝ}
    (hT : T ∈ Ioc 0 1) (ht : t ∈ Ioc 0 1)
    (hγ₀ : 0 < γ₀) (hγ₁ : 4 < γ₁)
    (hκ : γ₁ - 2 ≤ γ₀ * (1 - 2 * κ)) (ha : a ≤ 1 / 2)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hD : 0 ≤ D)
    (hScale : Q ≤ D * t ^ (-γ₀⁻¹)) :
    (K * Q ^ (γ₁ - 4)) * T ^ (1 / 2 : ℝ) * (M * T ^ (-a) * Q ^ (2 : ℕ)) ≤
      K * M * D ^ (γ₁ - 2) * t ^ (-1 + 2 * κ) := by
  have hExp : 0 ≤ γ₁ - 2 := by linarith
  have hQ' : Q ^ (γ₁ - 2) ≤ D ^ (γ₁ - 2) * t ^ (-1 + 2 * κ) := by
    refine (Real.rpow_le_rpow hQ hScale hExp).trans ?_
    rw [Real.mul_rpow hD (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul ht.1.le]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hD _)
    apply Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2
    rw [neg_mul, inv_mul_eq_div]
    have h := (div_le_iff₀ hγ₀).2 (by simpa only [mul_comm γ₀] using hκ)
    linarith
  have hT' : T ^ (1 / 2 - a) ≤ 1 := Real.rpow_le_one hT.1.le hT.2 (by linarith)
  have hQT : Q ^ (γ₁ - 4) * Q ^ (2 : ℕ) = Q ^ (γ₁ - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add' hQ (by linarith)]
    push_cast
    ring_nf
  have hTT : T ^ (1 / 2 : ℝ) * T ^ (-a) = T ^ (1 / 2 - a) := by
    rw [← Real.rpow_add hT.1, sub_eq_add_neg]
  calc
    _ = (K * M) * (T ^ (1 / 2 - a) * Q ^ (γ₁ - 2)) := by
      rw [← hQT, ← hTT]
      ring_nf
    _ ≤ (K * M) * Q ^ (γ₁ - 2) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.rpow_nonneg hQ _) hT')
        (mul_nonneg hK hM)
    _ ≤ _ := by
      rw [mul_assoc (K * M)]
      exact mul_le_mul_of_nonneg_left hQ' (mul_nonneg hK hM)

section HiggsWindow

private theorem firstFluctuation_jointly_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [IsProbabilityMeasure P]
    {F : Ω → Torus2 → E} {G : Torus2 × Ω → E}
    (hG : StronglyMeasurable G) (hF : ∀ᵐ x ∂P, Continuous (F x))
    (hEq : ∀ y, (fun x => G (y, x)) =ᵐ[P] fun x => F x y) :
    G =ᵐ[(volume : Measure Torus2).prod P] fun p => F p.2 p.1 := by
  borelize E
  let r (j : ℕ) := (stronglyMeasurable_id (α := Torus2)).approx j
  let U (j : ℕ) (p : Torus2 × Ω) := G (r j p.1, p.2)
  have hU (j : ℕ) : StronglyMeasurable (U j) :=
    (hG.measurable.comp (((r j).measurable.comp measurable_fst).prodMk
      measurable_snd)).stronglyMeasurable
  have hCountable : ∀ᵐ x ∂P, ∀ j (y : (r j).range), G (y, x) = F x y :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun y => hEq y
  have hLim : ∀ᵐ x ∂P, ∀ y, Tendsto (fun j => U j (y, x)) atTop (𝓝 (F x y)) := by
    filter_upwards [hF, hCountable] with x hx htest y
    exact ((hx.tendsto y).comp
      ((stronglyMeasurable_id (α := Torus2)).tendsto_approx y)).congr fun j =>
        (htest j ⟨r j y, SimpleFunc.mem_range_self _ _⟩).symm
  let f (p : Torus2 × Ω) := F p.2 p.1
  have hf : AEStronglyMeasurable f ((volume : Measure Torus2).prod P) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hU j).aestronglyMeasurable)
      ((Measure.quasiMeasurePreserving_snd.ae hLim).mono fun p hp => hp p.1)
  refine EventuallyEq.trans ?_ hf.ae_eq_mk.symm
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun hG.measurable hf.stronglyMeasurable_mk.measurable)).2
  filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk] with y hy
  exact (hEq y).trans hy

open Proofs

local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#98; H). The endpoint of each represented Higgs cutoff limit has the
uncut tested response on the original noise window. -/
private theorem firstFluctuation_higgs_cutoff_endpoint (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W)
    {ϰ T : ℝ} (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hT : T ∈ Ioc 0 (1 / 128))
    {A₀ : TestDual Conn} {B : ℝ → Torus2 → Conn} (hB : IsInitialClassFlow S (kappaOf ϰ) T A₀ B)
    {q : Kernel Conn} {p : Kernel V}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hp : IsCovHeatKernel (higgsAct S) T B p)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (Z : Ω → TestDual V)
    (hZ : ∀ᵐ sample ∂P, ∃ (F : ℝ → TestDual Conn) (H : ℝ → TestDual V),
      IsLinearLimit ϰ T χ ρ q p (W sample) F H ∧ Z sample = H T) :
    ∀ (φ : testFunctions) (v : V), ∃ J : cylindricalIntervalClosure V,
      (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        covariantSpatialTestedRow p T ⇑(testComponentEmbedding v φ) ∧
      (fun sample => inner ℝ v (Z sample φ)) =ᵐ[P]
        (hW.noiseHiggs.cylindricalIntegration J : Ω → ℝ) := by
  classical
  borelize V
  let I := Icc (0 : ℝ) T
  let Tn := Real.toNNReal T
  have hTn : (Tn : ℝ) = T := Real.coe_toNNReal _ hT.1.le
  let b : I := ⟨T, hT.1.le, le_rfl⟩
  have ht : T ∈ Ioc 0 T := ⟨hT.1, le_rfl⟩
  have hT₁ : T ≤ 1 := hT.2.trans (by norm_num)
  obtain ⟨X, _, u, hXc, _, _, hXPath, _, hULim, hTest⟩ :=
    hB.exists_continuousHiggsCutoffLimit_with_uncutTestedResponse hκ hκ₁ hT.1 hT₁ hp hρ hχ hW
  have hResp := Proofs.ae_cutoffLinearSum_eq_pathwiseResponse S hW hκ₁ hT.1 hT.2
    hB hq hp hχ hρ
  have hClassical := Proofs.ae_cutoffLinearSum_classical_internal S hW hκ hκ₁ hB hq hp hχ hρ
    hT.1 hT.2
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Torus2
  have hDense (m : ℕ) := (ae_ball_iff hDc).2 fun x (_ : x ∈ D) =>
    hXPath m (b, x) hT.1
  have hEq : ∀ᵐ sample ∂P, Z sample = u sample T := by
    filter_upwards [hZ, hULim, ae_all_iff.2 hDense, hResp, hClassical] with
      sample hZs hULims hDenses hResps hClasss
    obtain ⟨F, H, hLim, hZs⟩ := hZs
    obtain ⟨_, _, _, _, _, _, hRep, _, hH⟩ := hLim
    let cutoff (m : ℕ) (x : Torus2) := (cutoffLinearSum T χ ρ q p (W sample) m T x).snd
    have hField (m : ℕ) : (fun x => X m ((b, x), sample)) = cutoff m := by
      have hX : Continuous (fun x => X m ((b, x), sample)) :=
        (hXc m sample).comp (continuous_const.prodMk continuous_id)
      obtain ⟨_, _, _, _, _, hHC, _, _⟩ := hClasss m
      have hS := contDiff_torusLift_slice
        (f := fun t x => (cutoffLinearSum T χ ρ q p (W sample) m t x).snd) hHC.1 ht
      have hF : Continuous (cutoff m) := continuous_of_continuous_comp_torusProj hS.continuous
      apply Continuous.ext_on hDd hX hF
      intro x hx
      have he : ((2 : ℝ) ^ m)⁻¹ = (1 / 2 : ℝ) ^ m := by rw [one_div, inv_pow]
      have hPath := (hResps m T ht x).2
      change X m ((b, x), sample) = (cutoffLinearSum T χ ρ q p (W sample) m T x).snd
      rw [hPath, he]
      simpa only [pathwiseResponse, ite_eq_left hT.1] using
        (hDenses m x hx).limUnder_eq.symm
    rw [hZs]
    apply LinearMap.ext
    intro φ
    have hTmem : T ∈ Icc (0 : ℝ) T := b.2
    have hf := tendsto_apply_of_negHolderUniformLimit hκ (by linarith) hTmem hH φ
    have hg := tendsto_apply_of_negHolderUniformLimit hκ (by linarith) hTmem hULims.2.2.2.2 φ
    exact tendsto_nhds_unique hf (hg.congr fun m => by
      have h := ((hRep m).2.2.2.2 T ht).2
      let Xc : C(Torus2, V) :=
        ⟨fun x => X m ((b, x), sample), (hXc m sample).comp (continuous_const.prodMk continuous_id)⟩
      have hXRep : IsRepresentedBy (torusContinuousTestDual Xc) (cutoff m) := by
        rw [← hField m]
        exact isRepresentedBy_torusContinuousTestDual Xc
      have he := congrArg (fun f : TestDual V => f φ) (hXRep.testDual_eq h)
      simpa only [Xc, dite_eq_left hTmem] using he)
  intro φ v
  obtain ⟨J, hJ, hPair⟩ := hTest Tn (NNReal.coe_pos.1 (hTn ▸ hT.1)) hTn.le φ v
  rw [hTn] at hJ hPair
  refine ⟨J, hJ, ?_⟩
  filter_upwards [hEq, hPair] with sample hs h
  simpa only [hs] using h

/-- Internal (#98; H). The outgoing pairing identifies the window rows of the glued
scalar kernel. -/
private theorem firstFluctuation_higgs_pair_window
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual V} (hW : IsCylindricalWiener 𝓕 P W)
    {T : ℝ} (hT : 0 < T)
    {L : ℝ → (Torus2 → V) → Torus2 → V} {p : Kernel V} (hp : IsFundamentalSolOn L T p)
    {Z : Ω → TestDual V}
    (hZ : ∀ (φ : testFunctions) (v : V), ∃ J : cylindricalIntervalClosure V,
      (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        covariantSpatialTestedRow p T ⇑(testComponentEmbedding v φ) ∧
      (fun sample => inner ℝ v (Z sample φ)) =ᵐ[P] (hW.cylindricalIntegration J : Ω → ℝ))
    {H : Torus2 → V →L[ℝ] V} (hH : ContDiff ℝ ∞ (H ∘ torusProj))
    {K : ℝ → Torus2 → V →L[ℝ] V}
    (hK : ∀ r ∈ Ioo 0 T, ∀ y, K r y = ∫ z, (H z).comp (p r y T z))
    (hSmooth : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (Ioo 0 T ×ˢ univ))
    {C : ℝ} (hBound : ∀ r ∈ Ioo 0 T, ∀ y, ‖K r y‖ ≤ C) :
    Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (W sample) K w.1 w.2 - pairKernel (Z sample) H) 2 P)
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[<] T)) (𝓝 0) := by
  obtain ⟨F, hF, hLim⟩ := hW.exists_tendsto_eLpNorm_noisePathIntegral_window
    (le_rfl (a := (0 : ℝ))) hT hSmooth hBound
  obtain ⟨J, hJ, hPair⟩ :=
    hW.exists_pairKernel_eq_cylindricalVectorIntegral_of_uncutTests le_rfl hp hH hZ
  have hEq : F = J := by
    funext j
    apply Subtype.ext
    apply Lp.ext
    refine (hF j).trans (Filter.EventuallyEq.trans ?_ (hJ j).symm)
    have hNull : ∀ᵐ z : ℝ × Torus2 ∂volume, z.1 ≠ T := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume T)
    filter_upwards [hNull] with z hz
    have hSame : z.1 ∈ Ioc 0 T ↔ z.1 ∈ Ioo 0 T :=
      ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2 hz⟩, fun h => Ioo_subset_Ioc_self h⟩
    by_cases h : z.1 ∈ Ioo 0 T
    · have hIn : z ∈ Prod.fst ⁻¹' Ioc 0 T := hSame.mpr h
      rw [covariantSpatialTestedRow, cylindricalKernelRowOn, indicator_of_mem hIn,
        indicator_of_mem (show z ∈ Ioo 0 T ×ˢ (univ : Set Torus2) from ⟨h, mem_univ _⟩),
        cylindricalKernelRow_eq_adjoint, hK z.1 h z.2]
      let e := stdOrthonormalBasis ℝ V
      let A : (V →L[ℝ] V) →L[ℝ] V := (ContinuousLinearMap.apply ℝ V (e j)).comp
        (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
      change A (∫ y, (H y).comp (p z.1 z.2 T y)) = _
      have hpc : Continuous (fun y : Torus2 => p z.1 z.2 T y) :=
        (continuous_fundamentalSol_spatial_pair_lp hp h.1 h.2 le_rfl).comp
          (continuous_const.prodMk continuous_id)
      have hHc : Continuous H := continuous_of_continuous_comp_torusProj hH.continuous
      rw [← A.integral_comp_comm (𝕜 := ℝ) (Fₗ := V)
        ((hHc.clm_comp hpc).integrable_of_hasCompactSupport (.of_compactSpace _))]
      apply integral_congr_ae
      filter_upwards with y
      change ((H y).comp (p z.1 z.2 T y)).adjoint (e j) = _
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
    · have hIn : z ∉ Prod.fst ⁻¹' Ioc 0 T := fun hz => h (hSame.mp hz)
      have hOut : z ∉ Ioo 0 T ×ˢ (univ : Set Torus2) := fun hz => h hz.1
      simp only [covariantSpatialTestedRow, cylindricalKernelRowOn, indicator_of_notMem hIn,
        indicator_of_notMem hOut]
  rw [hEq] at hLim
  exact hLim.congr fun w => eLpNorm_congr_ae (EventuallyEq.rfl.sub hPair.symm)

/-- Internal (#98; H). A fixed-history Higgs pairing has its Wiener window moment and
the smooth regular transfer obeys the spatial norm bounds of the input. -/
theorem firstFluctuation_higgs_gaussian_norm (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise} (hW : IsCylindricalWiener 𝓕 P W)
    {ϰ T t : ℝ} (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hT : T ∈ Ioc 0 (1 / 128)) (ht : 0 < t)
    {z : Split 𝔤 V} {d : Prepared S} (hd : IsPrepared S ϰ (Real.toNNReal T) z d)
    {A : Torus2 → Conn} {Bstar : ℝ → Torus2 → Conn}
    (hBstar : IsSmoothYMFlowFrom S A Bstar)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    {f : Torus2 → V} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hPoint : ∀ x, ‖f x‖ ≤ M)
    {order : ℝ} (hq₂ : 2 ≤ order) (v : Ω → TransferRows 𝔤 V)
    (hv : ∀ᵐ sample ∂P, ∃ (U : ℝ → TestDual Conn) (Z : ℝ → TestDual V) (Hplus : TestDual V),
      IsLinearLimit ϰ T χ ρ d.q d.p (W sample) U Z ∧ IsRepresentedBy Hplus f ∧
      IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) t Bstar Hplus (v sample).hplus ∧
      IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) t Bstar (Z T) (v sample).hminus) :
    let X sample := ∫ x, ‖(v sample).hplus t x‖ ^ 2 *
      inner ℝ ((v sample).hplus t x) ((v sample).hminus t x)
    MemLp X (ENNReal.ofReal order) P ∧ eLpNorm X (ENNReal.ofReal order) P ≤
      ENNReal.ofReal (Real.sqrt (order + 2) * Real.sqrt T * M) * eLpNorm f 4 volume ^ (2 : ℕ) := by
  classical
  intro X
  by_cases hq : order = 2
  · subst order
    have hsqrt : Real.sqrt ((2 : ℝ) + 2) = 2 := by
      rw [show (2 : ℝ) + 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa only [ENNReal.ofReal_ofNat, hsqrt]
      using firstForecast_higgs_window_moments_internal S hW hκ hκ₁ hT ht hd hBstar
        hχ hρ hf hM hPoint v hv
  unfold IsPrepared at hd
  rw [Real.coe_toNNReal _ hT.1.le] at hd
  obtain ⟨_, _, _, _, _, _, _, _, hInit, _, _, _, _, _, _, hq, _, hp⟩ := hd
  have hFlow : IsYMFlowOn S (Icc 0 t) Bstar := IsYMFlowOn.mono hBstar.1 Icc_subset_Ici_self
  have hFlow' : IsYMFlowOn S (Ioc 0 t) Bstar := hFlow.mono Ioc_subset_Icc_self
  obtain ⟨⟨pp, hpp⟩, _⟩ := existsUnique_isCovHeatKernel_of_liftedEvolution S ht hFlow'
  obtain ⟨K, hK, hKId, hKbound⟩ := exists_covHeatKernel_closed_source_joint
    (higgsAct S) S.inner_rhoStar_left (half_pos ht) (half_lt_self ht) le_rfl hFlow.1 hpp
  have hKzero : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => K 0 (torusProj p.1) (torusProj p.2)) :=
    hK.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ⟨⟨le_rfl, (half_pos ht).le⟩, mem_univ _⟩)
  have hKcont : Continuous (Function.uncurry (K 0)) :=
    (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
      hKzero.continuous
  have hKbd : ∀ y x, ‖K 0 y x‖ ≤ torusHeatKernel t (x - y) := by
    simpa only [sub_zero] using hKbound 0 ⟨le_rfl, (half_pos ht).le⟩
  let Φ (x : Torus2) := ∫ y, K 0 y x (f y)
  have hΦ : Continuous Φ := by
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (f := fun x y => K 0 y x (f y))
      ((hKcont.comp (continuous_snd.prodMk continuous_fst)).clm_apply (hf.comp continuous_snd))
      isCompact_univ
  have hΦ₄ : eLpNorm Φ 4 volume ≤ eLpNorm f 4 volume :=
    eLpNorm_integral_le_of_norm_le_torusHeatKernel ht hKcont hKbd
      (⟨f, hf⟩ : C(Torus2, V)) (by norm_num)
  have hΦbd (x : Torus2) : ‖Φ x‖ ≤ M := by
    have hk : Continuous (fun y => torusHeatKernel t (x - y)) :=
      (continuous_torusHeatKernel ht).comp (continuous_const.sub continuous_id)
    change ‖∫ y, K 0 y x (f y)‖ ≤ M
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ y, M * torusHeatKernel t (x - y) := by
        have hc := ((hKcont.comp (continuous_id.prodMk
          (continuous_const : Continuous fun _ : Torus2 => x))).clm_apply hf).norm
        apply integral_mono (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
          ((continuous_const.mul hk).integrable_of_hasCompactSupport (.of_compactSpace _))
        intro y
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul (hKbd y x) (hPoint y) (norm_nonneg _) (torusHeatKernel_pos ht _).le).trans_eq
            (mul_comm _ _))
      _ = M := by
        have hEven : (fun y => torusHeatKernel t (x - y)) = fun y => torusHeatKernel t (y - x) := by
          funext y
          rw [← neg_sub y x, torusHeatKernel_neg ht]
        rw [integral_const_mul, hEven, integral_sub_right_eq_self (torusHeatKernel t) x,
          integral_torusHeatKernel ht, mul_one]
  have hPlus : ∀ᵐ sample ∂P, (v sample).hplus t = Φ := by
    filter_upwards [hv] with sample ⟨_, _, _, _, hRep, hProp, _⟩
    funext x
    exact hProp.apply_eq_integral_sourceSlice S.inner_rhoStar_left hFlow'.1 hκ
      (hκ₁.le.trans (by norm_num)) hRep hf hpp (half_pos ht) (half_lt_self ht) le_rfl x hK hKId
  let Pg : Kernel V := fun r y _ x => ∫ w, (K 0 w x).comp (d.p r y T w)
  have hpm : IsCovHeatKernel (higgsAct S) (T - 0) (fun r => d.B (0 + r)) d.p := by
    simpa only [sub_zero, zero_add] using hp
  have hGlue : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y x,
      Pg s y (T + t) x = ∫ w, (K 0 w x).comp (d.p (s - 0) y (T - 0) w) := by
    simp only [Pg, sub_zero, implies_true]
  have hTt : T < T + t := lt_add_of_pos_right _ ht
  have hSmooth := contDiffOn_higgsJumpKernel_source S hpm hKzero hGlue
  have hJoint := continuous_higgsJumpKernel_target S hpm hKcont hGlue
  have hCont (s : ℝ) (hs : s ∈ Ioo 0 T) (y : Torus2) : Continuous (fun x => Pg s y (T + t) x) :=
    (hJoint s hs).comp (continuous_const.prodMk continuous_id)
  have hBound := norm_higgsJumpKernel_le S hTt hInit.1.2.1 hpm
    (by simpa only [add_sub_cancel_left] using hKbd) hGlue
  obtain ⟨C, hC⟩ := exists_norm_higgsJumpKernel_le_uniform hTt hBound
  let R (sample : Ω) := ∃ (U : ℝ → TestDual Conn) (Z : ℝ → TestDual V),
    IsLinearLimit ϰ T χ ρ d.q d.p (W sample) U Z ∧
    IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) t Bstar (Z T) (v sample).hminus
  let Z (sample : Ω) : TestDual V :=
    if h : R sample then h.choose_spec.choose T else 0
  have hR : ∀ᵐ sample ∂P, R sample :=
    hv.mono fun _ ⟨U, Z, _, hLim, _, _, hProp⟩ => ⟨U, Z, hLim, hProp⟩
  have hZ : ∀ᵐ sample ∂P, ∃ U F,
      IsLinearLimit ϰ T χ ρ d.q d.p (W sample) U F ∧ Z sample = F T := by
    filter_upwards [hR] with sample hs
    exact ⟨hs.choose, hs.choose_spec.choose, hs.choose_spec.choose_spec.1,
      by simp only [Z, dite_eq_left hs]⟩
  have hTests := firstFluctuation_higgs_cutoff_endpoint S hW hκ hκ₁ hT hInit hq hp hχ hρ Z hZ
  obtain ⟨G, hG, hLim⟩ := hW.noiseHiggs.exists_stronglyMeasurable_windowField
    le_rfl hT.1 hSmooth hC hCont
  have hVal (x : Torus2) : (fun sample => G (x, sample)) =ᵐ[P]
      fun sample => (v sample).hminus t x := by
    have hKx : ContDiff ℝ (⊤ : ℕ∞) ((fun y => K 0 y x) ∘ torusProj) := by
      obtain ⟨ξ, rfl⟩ := torusProj_surjective x
      exact hKzero.comp (contDiff_id.prodMk contDiff_const)
    have hWindow := firstFluctuation_higgs_pair_window hW.noiseHiggs hT.1 hp hTests hKx
      (fun s hs y => by simpa only [sub_zero] using hGlue s hs y x) (hSmooth x) (hC x)
    refine (tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hLim x))
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hWindow)).trans ?_
    filter_upwards [hR] with sample hs
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    let i (q : ℝ × (Fin 2 → ℝ)) : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) := (q.1, q.2, ξ)
    have hi : ContDiff ℝ (⊤ : ℕ∞) i :=
      contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    have hm : MapsTo i (Icc 0 (t / 2) ×ˢ univ) (Icc 0 (t / 2) ×ˢ univ) :=
      fun _ hq => ⟨hq.1, mem_univ _⟩
    have hKslice : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj q.2) (torusProj ξ))
        (Icc 0 (t / 2) ×ˢ univ) := hK.comp hi.contDiffOn hm
    have hvp := hs.choose_spec.choose_spec.2
    simpa only [Z, dite_eq_left hs] using (completed_scalar_pair_internal S hκ hκ₁
      (half_pos ht) (half_lt_self ht) le_rfl hFlow' hpp hvp (torusProj ξ) hKslice
      (fun s hs y => hKId s hs y (torusProj ξ))).symm
  have hMinus : ∀ᵐ sample ∂P, Continuous ((v sample).hminus t) := by
    filter_upwards [hR] with sample hs
    exact continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice
      hs.choose_spec.choose_spec.2.1.1 (show t ∈ Ioc 0 t from ⟨ht, le_rfl⟩)).continuous
  have hJointEq := firstFluctuation_jointly_ae_eq hG hMinus hVal
  have hswap := Measure.measurePreserving_swap (μ := P) (ν := (volume : Measure Torus2))
  let Ψ (x : Torus2) := ‖Φ x‖ ^ 2 • Φ x
  have hΨ : MemLp Ψ 2 :=
    ((hΦ.norm.pow 2).smul hΦ).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hIntEq : (fun sample => ∫ x, inner ℝ (Ψ x) (G (x, sample))) =ᵐ[P] X := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hJointEq), hPlus]
      with sample hs hP
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    change G (x, sample) = (v sample).hminus t x at hx
    simp only [Ψ, hP, hx, real_inner_smul_left]
  let e := stdOrthonormalBasis ℝ V
  have hChaos := hW.noiseHiggs.eLpNorm_integral_inner_windowField_le le_rfl hT.1 hSmooth
    hC hCont hG.aestronglyMeasurable hLim hΨ e hq₂
  have hVar := (setIntegral_sum_sq_integral_inner_norm_sq_smul_higgsJumpKernel_le
    hT.1 hTt hSmooth hJoint hBound hΦ e).2
  refine ⟨hChaos.1.ae_eq hIntEq, ?_⟩
  rw [← eLpNorm_congr_ae hIntEq]
  refine hChaos.2.trans ?_
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt (order + 2) * Real.sqrt (T * ∫ x, ‖Φ x‖ ^ 6)) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by simpa only [sub_zero] using hVar))
        (Real.sqrt_nonneg _)
    _ = ENNReal.ofReal (Real.sqrt (order + 2) * Real.sqrt T) * eLpNorm Φ 6 volume ^ (3 : ℕ) := by
      rw [Real.sqrt_mul hT.1.le, ← mul_assoc, ENNReal.ofReal_mul (by positivity),
        ofReal_sqrt_integral_norm_pow_six_eq_eLpNorm_cube hΦ]
    _ ≤ ENNReal.ofReal (Real.sqrt (order + 2) * Real.sqrt T) *
        (ENNReal.ofReal M * eLpNorm f 4 volume ^ (2 : ℕ)) :=
      mul_le_mul_right ((forecastHiggs_six_norm_le_internal hΦ hΦbd).trans
        (mul_le_mul_right (pow_le_pow_left' hΦ₄ 2) _)) _
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end HiggsWindow

end YangMillsGlobal.Modified
