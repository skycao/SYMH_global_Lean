/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryRoughJumpThree
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.Stochastic.JumpKernel
import YangMillsGlobal.Stochastic.JumpCurlSplit
import YangMillsGlobal.Stochastic.RefinedUhBound
import YangMillsGlobal.Stochastic.RefinedUhL2Forcing
import YangMillsGlobal.Stochastic.RefinedUhSingularStart
import YangMillsGlobal.Stochastic.RefinedUhWeighted
import YangMillsGlobal.Stochastic.RefinedFluctuations
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-! # Deterministic estimates for the curl at an ordinary forecast -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#100; C7). Moving the lower integration limit across a region of zero forcing
preserves the integral. -/
theorem roughJump_integral_trim_internal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s m T : ℝ} {f : ℝ → E}
    (hsm : s ≤ m) (hmT : m ≤ T) (hzero : ∀ r ∈ Ioo s m, f r = 0) :
    (∫ r in s..T, f r) = ∫ r in m..T, f r := by
  simp only [intervalIntegral.integral_of_le (hsm.trans hmT), intervalIntegral.integral_of_le hmT]
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume)
    measurableSet_Ioc.nullMeasurableSet (Ioc_subset_Ioc_left hsm) ?_
  filter_upwards [Measure.ae_ne volume m] with r hne hr
  exact hzero r ⟨hr.1.1, lt_of_le_of_ne
    (le_of_not_gt fun hmr => hr.2 ⟨hmr, hr.1.2⟩) hne⟩

/-- Internal (#100; C7). The scalar response to the incoming curl of the test forcing
costs only the inverse outgoing lag. -/
theorem roughJump_forcing_row_internal :
    ∃ C > (0 : ℝ), ∀ (S : YMHSetting n 𝔤 V) {s T b : ℝ} {Bm Bp : ℝ → Torus2 → Conn}
      {pm pp : Kernel 𝔤},
      s < T → 0 < b → T + b ≤ s + 2 →
      IsYMFlowOn S (Ioc s T) Bm → IsYMFlowOn S (Icc T (T + 2)) Bp →
      IsCovHeatKernel S.bracket (T - s) (fun r => Bm (s + r)) pm →
      IsCovHeatKernel S.bracket 2 (fun r => Bp (T + r)) pp →
      ∀ (x : Torus2) {Pp : Torus2 → 𝔤 →L[ℝ] 𝔤},
      (∀ y, Tendsto (fun r => pp r y b x) (𝓝[>] 0) (𝓝 (Pp y))) →
      ∀ {h : ℝ × Torus2 → Conn},
      ContDiff ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => h (z.1, torusProj z.2)) →
      ∀ {c : ℝ}, s < c → (∀ z : ℝ × Torus2, z.1 < c → h z = 0) →
      ‖∫ z, Pp z (∫ r in s..T, ∫ y, pm (r - s) y (T - s) z
        (covariantCurl S (Bm r) (fun w => h (r, w)) y))‖ ^ 2 ≤
        C * b⁻¹ * ∫ r in s..T, ∫ y, ‖h (r, y)‖ ^ 2 := by
  obtain ⟨C, hC, hf⟩ := exists_norm_sq_integral_scalarJumpSlice_curl_forcing_le
    (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S s T b Bm Bp pm pp hsT hb ht hBm hBp hpm hpp x Pp hPp h hh c hsc hzero
  let m := (s + min c T) / 2
  have hsm : s < m := by dsimp [m]; linarith [lt_min hsc hsT]
  have hm₂ : m < min c T := by dsimp [m]; linarith [lt_min hsc hsT]
  have hmc := hm₂.trans_le (min_le_left c T)
  have hmT := hm₂.trans_le (min_le_right c T)
  let f r y := covariantCurl S (Bm r) (fun w => h (r, w)) y
  have hfzero (r : ℝ) (hr : r < c) (y : Torus2) : f r y = 0 := by
    have hsl : (fun w => h (r, w)) = 0 := funext fun w => hzero (r, w) hr
    change covariantCurl S (Bm r) (fun w => h (r, w)) y = 0
    rw [hsl]
    simp [covariantCurl, covD, torusPartial]
  have hBm' := hBm.mono (show Icc m T ⊆ Ioc s T from fun _ hr =>
    ⟨hsm.trans_le hr.1, hr.2⟩)
  let p : Kernel 𝔤 := fun r y v z => pm (m - s + r) y (m - s + v) z
  have hp : IsCovHeatKernel S.bracket (T - m) (fun r => Bm (m + r)) p := by
    have hShift := IsFundamentalSolOn.comp_const_add (sub_nonneg.mpr hsm.le) hpm
    change IsFundamentalSolOn (fun r => covLap S.bracket (Bm (m + r))) (T - m) p
    simpa only [p, ← add_assoc, add_sub_cancel,
      show T - s - (m - s) = T - m by ring] using hShift
  have hDiff (j i : Fin 2) : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      covD S.bracket (Bm z.1) j (fun y => h (z.1, y) i) (torusProj z.2))
      (Icc m T ×ˢ univ) := by
    have hPart : ContDiff ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => h (z.1, torusProj z.2) i) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp hh
    exact Proofs.contDiffOn_covD_torusLift S.bracket hmT hBm'.1
      (u := fun r y => h (r, y) i) (hPart.of_le (by simp)).contDiffOn j
  have hfSmooth : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
      (Icc m T ×ˢ univ) := (hDiff 0 1).sub (hDiff 1 0)
  let u t z := ∫ r in m..t, ∫ y, p (r - m) y (t - m) z (f r y)
  have hu := isClassicalSolOn_duhamel_isCovHeatKernel_bracket_horizon S hBm' hp hfSmooth
  have hpp' : IsCovHeatKernel S.bracket (m + 2 - T) (fun r => Bp (T + r)) pp :=
    IsFundamentalSolOn.mono_horizon (by linarith) hpp
  have hBp' := hBp.mono (Icc_subset_Icc_right (by linarith : m + 2 ≤ T + 2))
  have hPp' (y : Torus2) : Tendsto (fun r => pp r y (T + b - T) x) (𝓝[>] 0) (𝓝 (Pp y)) := by
    simpa only [add_sub_cancel_left] using hPp y
  have hEst := hf S x (hBm'.mono Ioc_subset_Icc_self) hBp' hpp'
    hmT.le (by linarith) (by linarith) hPp'
    hh.contDiffOn hu (fun _ => intervalIntegral.integral_same)
  have hEq (z : Torus2) : (∫ r in s..T, ∫ y, pm (r - s) y (T - s) z (f r y)) = u T z := by
    have hVan (r : ℝ) (hr : r ∈ Ioo s m) :
        (∫ y, pm (r - s) y (T - s) z (f r y)) = 0 := by
      simp [hfzero r (hr.2.trans hmc)]
    rw [roughJump_integral_trim_internal hsm.le hmT.le
      hVan]
    simp only [u, p, show ∀ r : ℝ, m - s + (r - m) = r - s by intro r; ring]
  change ‖∫ z, Pp z (∫ r in s..T, ∫ y, pm (r - s) y (T - s) z (f r y))‖ ^ 2 ≤ _
  simp_rw [hEq]
  have hLag : T + b - T = b := add_sub_cancel_left T b
  rw [← div_eq_mul_inv, ← hLag]
  have hhc : ContinuousOn h (Icc s T ×ˢ univ) :=
    (((IsOpenQuotientMap.id (X := ℝ)).prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.1
      hh.continuous).continuousOn
  have hE : ContinuousOn (fun r => ∫ y, ‖h (r, y)‖ ^ 2) (Icc s T) :=
    continuousOn_integral_of_compact_support isCompact_univ (hhc.norm.pow 2) (by simp)
  refine hEst.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg hC.le (by linarith)))
  exact intervalIntegral.integral_mono_interval hsm.le hmT.le le_rfl
    (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    (hE.intervalIntegrable_of_Icc hsT.le)

/-- Internal (#100; C7). Scalar propagation of the jump in the curl has the fourth
forecast coefficient, with the incoming curvature loss absorbed. -/
theorem roughJump_jump_row_internal {ϰ : ℝ} (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) :
    ∃ C > (0 : ℝ), ∀ (S : YMHSetting n 𝔤 V) {s T b C₀ : ℝ}
      {Bm Bp : ℝ → Torus2 → Conn} {qm : Kernel Conn} {pp : Kernel 𝔤},
      0 ≤ s → s < T → 0 < b → T + b ≤ s + 2 →
      IsYMFlowOn S (Ioc 0 T) Bm → IsYMFlowOn S (Icc T (s + 2)) Bp →
      IsCovHeatKernelCurv S S.bracket (T - s) (fun r => Bm (s + r)) qm →
      IsCovHeatKernel S.bracket (s + 2 - T) (fun r => Bp (T + r)) pp →
      5 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
      lossFactor S C₀ ϰ T Bm ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
      ∀ (x : Torus2) {Pp : Torus2 → 𝔤 →L[ℝ] 𝔤},
      (∀ y, Tendsto (fun r => pp r y b x) (𝓝[>] 0) (𝓝 (Pp y))) →
      ∀ {h : ℝ × Torus2 → Conn}, ContinuousOn h (Icc s T ×ˢ univ) →
      let u z := ∫ r in s..T, ∫ y, qm (r - s) y (T - s) z (h (r, y))
      let jump := ⨆ y, ‖Bp T y - Bm T y‖
      ‖∫ z, Pp z (covariantCurl S (Bp T) u z - covariantCurl S (Bm T) u z)‖ ^ 2 ≤
        C * ‖S.bracket.toContinuousBilinearMap‖ ^ 2 *
          (T ^ (-2 * deltaLossOf ϰ + 1 - kappaOf ϰ) * b ^ (-1 + kappaOf ϰ) * jump ^ 2) *
          ∫ r in s..T, ∫ y, ‖h (r, y)‖ ^ 2 := by
  obtain ⟨C, hC, hJump⟩ := exists_norm_sq_integral_scalarJumpSlice_jumpTerm_le
    (n := n) (𝔤 := 𝔤) (V := V) hκ hκ₁
  refine ⟨C, hC, ?_⟩
  intro S s T b C₀ Bm Bp qm pp hs hsT hb ht hBm hBp hqm hpp hC₀ hLoss x Pp hPp h hh u jump
  let N := ‖S.bracket.toContinuousBilinearMap‖
  let X := ∫ r in s..T, ⨆ y : Torus2, ‖curvature S (Bm r) y 0 1‖
  obtain ⟨hInt, hg⟩ := roughJump_response_growth_internal S hs hsT hBm hC₀ hLoss
  have hBm' := hBm.mono (show Ioc s T ⊆ Ioc 0 T from fun _ hr => ⟨hs.trans_lt hr.1, hr.2⟩)
  have hPp' (y : Torus2) : Tendsto (fun r => pp r y (T + b - T) x) (𝓝[>] 0) (𝓝 (Pp y)) := by
    simpa only [add_sub_cancel_left] using hPp y
  have hEst := hJump S x hBm' hInt hBp hqm hpp hsT (by linarith) ht hPp' hh
    (u := u) (fun _ => rfl)
  simp_rw [covariantCurl_sub_covariantCurl_eq]
  have hT : 0 < T := hs.trans_lt hsT
  have hg₁ : Real.exp (4 * N * X) ≤ T ^ (-deltaLossOf ϰ) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ T ^ (-deltaLossOf ϰ))).mp
    have hOne : 1 ≤ 1 + ENNReal.ofReal N * ENNReal.ofReal X := le_self_add
    have hAux := (le_mul_of_one_le_right' (a := ENNReal.ofReal (Real.exp (2 * N * X)) ^ 2)
      hOne).trans hg
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul] at hAux
    convert hAux using 3
    norm_num
    ring
  have hD := Real.rpow_le_rpow (sub_nonneg.mpr hsT.le) (sub_le_self T hs)
    (sub_nonneg.mpr hκ₁.le)
  have hE : 0 ≤ ∫ r in s..T, ∫ y, ‖h (r, y)‖ ^ 2 :=
    intervalIntegral.integral_nonneg hsT.le fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hExp : Real.exp (4 * N * X) ≤ T ^ (-2 * deltaLossOf ϰ) := by
    have hX : 0 ≤ X := intervalIntegral.integral_nonneg hsT.le fun _ _ =>
      Real.iSup_nonneg fun _ => norm_nonneg _
    have hR : 1 ≤ T ^ (-deltaLossOf ϰ) := (Real.one_le_exp (by positivity)).trans hg₁
    rw [show -2 * deltaLossOf ϰ = (-deltaLossOf ϰ) * (2 : ℕ) by push_cast; ring,
      Real.rpow_mul_natCast hT.le]
    exact hg₁.trans (by nlinarith)
  refine hEst.trans ?_
  rw [add_sub_cancel_left, div_eq_mul_inv, ← Real.rpow_neg hb.le,
    show -(1 - kappaOf ϰ) = -1 + kappaOf ϰ by ring]
  change C * N ^ 2 * jump ^ 2 * Real.exp (4 * N * X) * (T - s) ^ (1 - kappaOf ϰ) *
      b ^ (-1 + kappaOf ϰ) * _ ≤ _
  calc
    _ ≤ C * N ^ 2 * jump ^ 2 * T ^ (-2 * deltaLossOf ϰ) * T ^ (1 - kappaOf ϰ) *
        b ^ (-1 + kappaOf ϰ) * _ := by gcongr
    _ = _ := by rw [show -2 * deltaLossOf ϰ + 1 - kappaOf ϰ =
      -2 * deltaLossOf ϰ + (1 - kappaOf ϰ) by ring, Real.rpow_add hT]; ring

/-- Internal (#100; C7). Descend continuity on a lifted slab to the torus slab. -/
theorem roughJump_continuousOn_slab_internal {E : Type*} [TopologicalSpace E]
    {J : Set ℝ} {f : ℝ × Torus2 → E}
    (hf : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => f (z.1, torusProj z.2)) (J ×ˢ univ)) :
    ContinuousOn f (J ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_torusLift_slab (f := fun r y => f (r, y)) hf).comp
    (((continuous_fst.comp continuous_subtype_val).subtype_mk fun z => z.property.1).prodMk
      (continuous_snd.comp continuous_subtype_val))

/-- Internal (#100; C7). The squared norm of a spatial field weighted by the flat
heat kernel on a time interval. -/
@[expose] noncomputable def roughJump_heatEnergy_internal (u v t : ℝ) (x : Torus2)
    (D : ℝ × Torus2 → ℝ) : ℝ :=
  ∫ r in u..v, ∫ y, torusHeatKernel (t - r) (x - y) * D (r, y) ^ 2

/-- Internal (#100; C7). The flat heat weight is integrable on an open slab and has
unit mass in each spatial slice. -/
theorem roughJump_heat_majorant_internal {a b t : ℝ} (hbt : b ≤ t) (x : Torus2) :
    let μ := (volume.restrict (Ioo a b)).prod (volume : Measure Torus2)
    let k (z : ℝ × Torus2) := torusHeatKernel (t - z.1) (x - z.2)
    ContinuousOn k (Ioo a b ×ˢ univ) ∧ Integrable k μ := by
  intro μ k
  have hμ : μ = volume.restrict (Ioo a b ×ˢ (univ : Set Torus2)) := by
    dsimp only [μ]
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
  have hk : ContinuousOn k (Ioo a b ×ˢ univ) :=
    (roughJump_continuousOn_slab_internal (f := fun z => torusHeatKernel z.1 z.2)
      contDiffOn_torusHeatKernel_lift.continuousOn).comp
      (((continuous_const.sub continuous_fst).prodMk
        (continuous_const.sub continuous_snd) :
        Continuous (fun z : ℝ × Torus2 => (t - z.1, x - z.2))).continuousOn)
      (fun _ hz => ⟨sub_pos.mpr (hz.1.2.trans_le hbt), mem_univ _⟩)
  refine ⟨hk, ?_⟩
  have hm : AEStronglyMeasurable k μ := by
    rw [hμ]
    exact hk.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  apply (integrable_prod_iff hm).mpr
  have he := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))
  refine ⟨he.mono fun r hr => ?_, (integrable_const (1 : ℝ)).congr ?_⟩
  · exact ((continuous_torusHeatKernel (sub_pos.mpr (hr.2.trans_le hbt))).comp
      (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport (.of_compactSpace _)
  · filter_upwards [he] with r hr
    have hp := sub_pos.mpr (hr.2.trans_le hbt)
    have hnon (y : Torus2) : ‖torusHeatKernel (t - r) (x - y)‖ =
        torusHeatKernel (t - r) (x - y) := Real.norm_of_nonneg (torusHeatKernel_pos hp _).le
    simp_rw [k, hnon]
    simp only [← neg_sub _ x, torusHeatKernel_neg hp]
    rw [integral_sub_right_eq_self, integral_torusHeatKernel hp]

/-- Internal (#100; C7). Cauchy–Schwarz against the flat heat weight controls a
propagated product by the two separate weighted energies. -/
private theorem roughJump_heat_cauchy_internal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b t : ℝ} (hab : a < b) (hbt : b ≤ t)
    (x : Torus2) {D U : ℝ × Torus2 → ℝ}
    (hD : ContinuousOn D (Icc a b ×ˢ univ)) (hU : ContinuousOn U (Icc a b ×ˢ univ))
    (hD₀ : ∀ z, 0 ≤ D z) (hU₀ : ∀ z, 0 ≤ U z) {J : ℝ × Torus2 → E}
    (hJ : ContinuousOn J (Ioo a b ×ˢ univ)) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ z ∈ Ioo a b ×ˢ (univ : Set Torus2), ‖J z‖ ≤
      A * (torusHeatKernel (t - z.1) (x - z.2) * D z * U z)) :
    IntervalIntegrable (fun r => ∫ y, J (r, y)) volume a b ∧
    IntervalIntegrable (fun r => ∫ y, torusHeatKernel (t - r) (x - y) * U (r, y) ^ 2)
      volume a b ∧
    ‖∫ r in a..b, ∫ y, J (r, y)‖ ^ 2 ≤ A ^ 2 *
      roughJump_heatEnergy_internal a b t x D * roughJump_heatEnergy_internal a b t x U := by
  let μ := (volume.restrict (Ioo a b)).prod (volume : Measure Torus2)
  let k (z : ℝ × Torus2) := torusHeatKernel (t - z.1) (x - z.2)
  obtain ⟨hk, hkI⟩ := roughJump_heat_majorant_internal (a := a) hbt x
  change Integrable k μ at hkI
  have hμ : μ = volume.restrict (Ioo a b ×ˢ (univ : Set Torus2)) := by
    dsimp only [μ]
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
  let B := Ioo a b ×ˢ (univ : Set Torus2)
  have hB : MeasurableSet B := measurableSet_Ioo.prod MeasurableSet.univ
  have hmem : ∀ᵐ z ∂μ, z ∈ B := hμ ▸ ae_restrict_mem hB
  have hk₀ {z : ℝ × Torus2} (hz : z ∈ B) : 0 ≤ k z :=
    (torusHeatKernel_pos (sub_pos.mpr (hz.1.2.trans_le hbt)) _).le
  have hsub : B ⊆ Icc a b ×ˢ univ := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hmul {f : ℝ × Torus2 → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ univ)) :
      Integrable (fun z => k z * f z) μ := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hf
    refine (hkI.const_mul M).mono' ?_ ?_
    · change AEStronglyMeasurable (fun z => k z * f z) μ
      rw [hμ]
      exact (hk.mul (hf.mono hsub)).aestronglyMeasurable hB
    · filter_upwards [hmem] with z hz
      rw [norm_mul, Real.norm_of_nonneg (hk₀ hz), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM z (hsub hz)) (hk₀ hz)
  have hDi := hmul (f := fun z => D z ^ 2) (hD.pow 2)
  have hUi := hmul (f := fun z => U z ^ 2) (hU.pow 2)
  have hDU : Integrable (fun z => k z * D z * U z) μ := by
    simpa only [mul_assoc] using hmul (f := fun z => D z * U z) (hD.mul hU)
  have hJi : Integrable J μ := (hDU.const_mul A).mono'
    (by rw [hμ]; exact hJ.aestronglyMeasurable hB) (hmem.mono hbound)
  have hrep {F : ℝ × Torus2 → E} (hF : Integrable F μ) :
      (∫ r in a..b, ∫ y, F (r, y)) = ∫ z, F z ∂μ := by
    rw [integral_prod _ hF, intervalIntegral.integral_of_le hab.le, restrict_Ioo_eq_restrict_Ioc]
  have hrepR {F : ℝ × Torus2 → ℝ} (hF : Integrable F μ) :
      (∫ r in a..b, ∫ y, F (r, y)) = ∫ z, F z ∂μ := by
    rw [integral_prod _ hF, intervalIntegral.integral_of_le hab.le, restrict_Ioo_eq_restrict_Ioc]
  have hLp {f : ℝ × Torus2 → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ univ))
      (hi : Integrable (fun z => k z * f z ^ 2) μ) :
      MemLp (fun z => Real.sqrt (k z) * f z) 2 μ ∧
        (∫ z, (Real.sqrt (k z) * f z) ^ (2 : ℝ) ∂μ) = ∫ z, k z * f z ^ 2 ∂μ := by
    have heq : (fun z => (Real.sqrt (k z) * f z) ^ 2) =ᵐ[μ] (fun z => k z * f z ^ 2) :=
      hmem.mono fun z hz => by
        change (Real.sqrt (k z) * f z) ^ 2 = _
        rw [mul_pow, Real.sq_sqrt (hk₀ hz)]
    refine ⟨(memLp_two_iff_integrable_sq_norm ?_).mpr ?_, ?_⟩
    · rw [hμ]
      exact (hk.sqrt.mul (hf.mono hsub)).aestronglyMeasurable hB
    · simpa only [Real.norm_eq_abs, sq_abs] using hi.congr heq.symm
    · simp only [Real.rpow_two]
      exact integral_congr_ae heq
  obtain ⟨hd, hd₂⟩ := hLp hD hDi
  obtain ⟨hu, hu₂⟩ := hLp hU hUi
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all μ fun z => mul_nonneg (Real.sqrt_nonneg (k z)) (hD₀ z))
    (ae_of_all μ fun z => mul_nonneg (Real.sqrt_nonneg (k z)) (hU₀ z))
    (by simpa using hd) (by simpa using hu)
  have hProd : (∫ z, (Real.sqrt (k z) * D z) * (Real.sqrt (k z) * U z) ∂μ) =
      ∫ z, k z * D z * U z ∂μ := by
    apply integral_congr_ae
    filter_upwards [hmem] with z hz
    rw [show Real.sqrt (k z) * D z * (Real.sqrt (k z) * U z) =
      (Real.sqrt (k z)) ^ 2 * D z * U z by ring, Real.sq_sqrt (hk₀ hz)]
  rw [hProd, hd₂, hu₂, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hcs
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hJi.integral_prod_left,
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hUi.integral_prod_left, ?_⟩
  have hle := norm_integral_le_of_norm_le (hDU.const_mul A) (hmem.mono hbound)
  rw [integral_const_mul] at hle
  have hbnd := hle.trans (mul_le_mul_of_nonneg_left hcs hA)
  have hDnon : 0 ≤ ∫ z, k z * D z ^ 2 ∂μ :=
    integral_nonneg_of_ae (hmem.mono fun z hz => mul_nonneg (hk₀ hz) (sq_nonneg _))
  have hUnon : 0 ≤ ∫ z, k z * U z ^ 2 ∂μ :=
    integral_nonneg_of_ae (hmem.mono fun z hz => mul_nonneg (hk₀ hz) (sq_nonneg _))
  rw [hrep hJi, roughJump_heatEnergy_internal, roughJump_heatEnergy_internal,
    hrepR hDi, hrepR hUi]
  calc
    _ ≤ (A * (√(∫ z, k z * D z ^ 2 ∂μ) * √(∫ z, k z * U z ^ 2 ∂μ))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbnd 2
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hDnon, Real.sq_sqrt hUnon, mul_assoc]

/-- Internal (#100; C7). Hölder's inequality for the spatial heat weight against
a square trades a power of the lag for a finite spatial moment. -/
private theorem roughJump_heat_holder_internal {D τ l : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hl : 0 < l) (hl' : l < 1) (x : Torus2) {u : Torus2 → ℝ}
    (hu : Continuous u) (hu₀ : ∀ y, 0 ≤ u y)
    (hK : ∀ r : ℝ, 1 ≤ r →
      (∫ y, torusHeatKernel τ (x - y) ^ r) ^ (1 / r) ≤ (D / τ) ^ (1 - 1 / r)) :
    (∫ y, torusHeatKernel τ (x - y) * u y ^ 2) ≤
      D ^ l * τ ^ (-l) * (∫ y, u y ^ (2 / l)) ^ l := by
  have hp : 1 < 1 / (1 - l) := (lt_div_iff₀ (sub_pos.mpr hl')).2 (by linarith)
  have hconj : (1 / (1 - l)).HolderConjugate (1 / l) := by
    refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
    simp only [one_div, inv_inv]
    ring
  have hk : Continuous (fun y => torusHeatKernel τ (x - y)) :=
    (continuous_torusHeatKernel hτ).comp (continuous_const.sub continuous_id)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (g := fun y => u y ^ 2) hconj
    (ae_of_all volume fun y => (torusHeatKernel_pos hτ (x - y)).le)
    (ae_of_all volume fun y => sq_nonneg (u y))
    (hk.memLp_of_hasCompactSupport (.of_compactSpace _))
    ((hu.pow 2).memLp_of_hasCompactSupport (.of_compactSpace _))
  have hpow (y : Torus2) : (u y ^ (2 : ℕ)) ^ (1 / l) = u y ^ (2 / l) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (hu₀ y)]
    congr 1
    ring
  have hrec : 1 / (1 / (1 - l)) = 1 - l := by simp
  rw [hrec, show 1 / (1 / l) = l by simp] at h
  simp only [hpow] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg
    (integral_nonneg fun y => Real.rpow_nonneg (hu₀ y) _) _))
  have hh := hK (1 / (1 - l)) hp.le
  rw [hrec, show 1 - (1 - l) = l by ring, Real.div_rpow hD.le hτ.le] at hh
  rwa [Real.rpow_neg hτ.le, ← div_eq_mul_inv]

/-- Internal (#100; C7). Squaring the spatial response norm retains a single
factor of the test energy. -/
private theorem roughJump_root_response_internal {I C G d E p : ℝ}
    (hI : 0 ≤ I) (hC : 0 ≤ C) (hG : 0 ≤ G) (hd : 0 ≤ d) (hE : 0 ≤ E) (hp : 0 < p)
    (h : I ≤ (C * G * d ^ (1 / p)) ^ p * E ^ (p / 2)) :
    I ^ (2 / p) ≤ C ^ 2 * G ^ 2 * d ^ (2 / p) * E := by
  refine (Real.rpow_le_rpow hI h (div_nonneg (by norm_num) hp.le)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (by positivity : 0 ≤ C * G * d ^ (1 / p)) _)
    (Real.rpow_nonneg hE _), ← Real.rpow_mul (by positivity : 0 ≤ C * G * d ^ (1 / p)),
    ← Real.rpow_mul hE, show p * (2 / p) = 2 by field_simp,
    show p / 2 * (2 / p) = 1 by field_simp, Real.rpow_one, Real.rpow_two,
    mul_pow, mul_pow, ← Real.rpow_two (d ^ (1 / p)), ← Real.rpow_mul hd,
    show 1 / p * 2 = 2 / p by ring]

/-- Internal (#100; C7). The incoming weighted energy uses an exponent of one third
and a uniform lower bound on the remaining lag. -/
private theorem roughJump_early_energy_internal {s T b A : ℝ} (hsT : s < T) (hb : 0 < b)
    (hA : 0 ≤ A) {J : ℝ → ℝ} (hJ : IntervalIntegrable J volume s T)
    (h : ∀ r ∈ Ioo s T, J r ≤ A * (T + b - r) ^ (-1 / 3 : ℝ)) :
    (∫ r in s..T, J r) ≤ A * ((T - s) * b ^ (-1 / 3 : ℝ)) := by
  calc
    _ ≤ ∫ _ in s..T, A * b ^ (-1 / 3 : ℝ) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hsT.le hJ
        (intervalIntegrable_const (c := A * b ^ (-1 / 3 : ℝ))) (fun r hr => (h r hr).trans ?_)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hb
        (by linarith [hr.2]) (by norm_num)) hA
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Internal (#100; C7). The outgoing weighted energy integrates the inverse
square root of the remaining lag. -/
private theorem roughJump_late_energy_internal {T b A : ℝ} (hb : 0 < b)
    {J : ℝ → ℝ} (hJ : IntervalIntegrable J volume T (T + b))
    (h : ∀ r ∈ Ioo T (T + b), J r ≤ A * (T + b - r) ^ (-1 / 2 : ℝ)) :
    (∫ r in T..(T + b), J r) ≤ A * (2 * b ^ (1 / 2 : ℝ)) := by
  have hT : T ≤ T + b := by linarith
  have hInt : IntervalIntegrable (fun r => (T + b - r) ^ (-1 / 2 : ℝ)) volume T (T + b) := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b)
      (by norm_num : (-1 : ℝ) < -(1 / 2))
    have hEq : T + b - b = T := add_sub_cancel_right T b
    simpa only [sub_zero, hEq, neg_div] using (h.comp_sub_left (T + b)).symm
  calc
    _ ≤ ∫ r in T..(T + b), A * (T + b - r) ^ (-1 / 2 : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hT hJ (hInt.const_mul _) h
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun r => r ^ (-1 / 2 : ℝ)) (T + b),
        sub_self, add_sub_cancel_left, integral_rpow (Or.inl (by norm_num))]
      congr 1
      norm_num
      ring

/-- Internal (#100; C7). A spatial response bound supplies the weighted energy
at a fixed time. The exponent is one third on the incoming slab and one half on the outgoing slab.
-/
private theorem roughJump_weighted_response_slice_internal {p : ℝ} (hp : 2 < p) :
    ∃ C > (0 : ℝ), ∀ {τ G d E : ℝ}, 0 < τ → τ ≤ 2 → 0 ≤ G → 0 ≤ d → 0 ≤ E →
      ∀ (x : Torus2) {u : Torus2 → ℝ}, Continuous u → (∀ y, 0 ≤ u y) →
      (∫ y, u y ^ p) ≤ (G * d ^ (1 / p)) ^ p * E ^ (p / 2) →
      (∫ y, torusHeatKernel τ (x - y) * u y ^ 2) ≤
        (C * G ^ 2 * d ^ (2 / p) * E) * τ ^ (-(2 / p)) := by
  obtain ⟨D, hD, hHeat⟩ := exists_torusHeatKernel_sub_integral_rpow_le
  have hp₀ : 0 < p := by linarith
  have hl : 0 < 2 / p := by positivity
  have hl' : 2 / p < 1 := (div_lt_iff₀ hp₀).2 (by simpa using hp)
  refine ⟨D ^ (2 / p), by positivity, ?_⟩
  intro τ G d E hτ hτ₂ hG hd hE x u hu hu₀ hLp
  have hRoot := roughJump_root_response_internal
    (integral_nonneg fun y => Real.rpow_nonneg (hu₀ y) _) zero_le_one hG hd hE hp₀
    (by simpa only [one_mul] using hLp)
  simp only [one_pow, one_mul] at hRoot
  have h := roughJump_heat_holder_internal hD hτ hl hl' x hu hu₀ (hHeat τ hτ hτ₂ x).2
  rw [show 2 / (2 / p) = p by field_simp] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hRoot (by positivity)).trans_eq (by ring))

/-- Internal (#100; C7). The response to a compactly supported incoming test
extends continuously through the zero-forcing portion of the slab. -/
theorem roughJump_incoming_response_cont_internal (S : YMHSetting n 𝔤 V)
    {s T c : ℝ} (hsT : s < T) (hsc : s < c)
    {Bm : ℝ → Torus2 → Conn} (hBm : IsYMFlowOn S (Ioc s T) Bm)
    (hInt : IntervalIntegrable (fun r => ⨆ y : Torus2, ‖curvature S (Bm r) y 0 1‖) volume s T)
    {qm : Kernel Conn}
    (hqm : IsCovHeatKernelCurv S S.bracket (T - s) (fun r => Bm (s + r)) qm)
    {h : ℝ × Torus2 → Conn}
    (hh : ContDiff ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => h (z.1, torusProj z.2)))
    (hcut : ∀ z : ℝ × Torus2, z.1 < c → h z = 0) :
    ContinuousOn (fun z : ℝ × Torus2 => ∫ r in s..z.1, ∫ y,
      qm (r - s) y (z.1 - s) z.2 (h (r, y))) (Icc s T ×ˢ univ) := by
  obtain ⟨m, hsm, hm⟩ := exists_between (lt_min hsc hsT)
  have hmc := hm.trans_le (min_le_left c T)
  have hmT := hm.trans_le (min_le_right c T)
  let u (z : ℝ × Torus2) := ∫ r in s..z.1, ∫ y, qm (r - s) y (z.1 - s) z.2 (h (r, y))
  have hu : ContinuousOn u (Icc m T ×ˢ univ) :=
    roughJump_continuousOn_slab_internal (isClassicalSolOn_duhamel_isCovHeatKernelCurv_of_Ioc
      S hsm hmT hBm hqm (h := fun r y => h (r, y)) hh.contDiffOn hInt).1.continuousOn
  have hz : ContinuousOn u (Icc s m ×ˢ univ) := by
    refine (continuousOn_const (c := (0 : Conn))).congr ?_
    intro z hz
    have hEq : u z = ∫ r in s..z.1, (0 : Conn) :=
      intervalIntegral.integral_congr_Ioo_of_le hz.1.1 (fun r hr => by
        simp [hcut (r, _) (hr.2.trans (hz.1.2.trans_lt hmc))])
    simpa using hEq
  apply (hz.union_of_isClosed hu (isClosed_Icc.prod isClosed_univ)
    (isClosed_Icc.prod isClosed_univ)).mono
  intro z hz
  rcases le_total z.1 m with h | h
  · exact Or.inl ⟨⟨hz.1.1, h⟩, hz.2⟩
  · exact Or.inr ⟨⟨h, hz.1.2⟩, hz.2⟩

/-- Internal (#100; C7). The preparatory loss bounds the real response growth
on every subinterval of the incoming slab. -/
private theorem roughJump_exp_growth_internal (S : YMHSetting n 𝔤 V) {T C₀ ϰ : ℝ}
    {B : ℝ → Torus2 → Conn} (hT : 0 < T) (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hC₀ : 5 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hLoss : lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ))) :
    let N := ‖S.bracket.toContinuousBilinearMap‖
    let F r := ⨆ y : Torus2, ‖curvature S (B r) y 0 1‖
    IntervalIntegrable F volume 0 T ∧ ∀ {s r : ℝ}, 0 ≤ s → s ≤ r → r ≤ T →
      Real.exp (2 * N * ∫ u in s..r, F u) ≤ T ^ (-deltaLossOf ϰ) := by
  intro N F
  obtain ⟨hInt, hg⟩ := roughJump_response_growth_internal S le_rfl hT hB hC₀ hLoss
  have h₀ (r : ℝ) : 0 ≤ F r := Real.iSup_nonneg fun _ => norm_nonneg _
  have hFull : Real.exp (2 * N * ∫ u in (0 : ℝ)..T, F u) ≤ T ^ (-deltaLossOf ϰ) := by
    let G := Real.exp (2 * N * ∫ u in (0 : ℝ)..T, F u)
    have hG : 1 ≤ G := Real.one_le_exp (mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hT.le fun r _ => h₀ r))
    have hSq : G ^ 2 ≤ T ^ (-deltaLossOf ϰ) := by
      apply (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hT.le _)).mp
      rw [ENNReal.ofReal_pow (Real.exp_pos _).le]
      exact (le_mul_of_one_le_right' le_self_add).trans hg
    exact (by nlinarith : G ≤ G ^ 2).trans hSq
  refine ⟨hInt, fun hs hsr hr => ?_⟩
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval hs hsr hr (Eventually.of_forall h₀) hInt)
    (by positivity))).trans hFull

/-- Internal (#100; C7). The incoming Duhamel response has a uniform spatial
moment with the first slab's preparatory loss. -/
theorem roughJump_incoming_response_bound_internal (p : ℝ) (hp : 2 ≤ p) :
    ∃ C > (0 : ℝ), ∀ (S : YMHSetting n 𝔤 V) {s T C₀ ϰ : ℝ} {B : ℝ → Torus2 → Conn}
      {q : Kernel Conn} {h : ℝ × Torus2 → Conn},
      0 ≤ s → s < T → T ≤ 2 →
      IsYMFlowOn S (Ioc 0 T) B → IsCovHeatKernelCurv S S.bracket T B q →
      5 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
      lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
      ContinuousOn h (Icc 0 T ×ˢ univ) → (∀ z : ℝ × Torus2, z.1 < s → h z = 0) →
      ∀ r ∈ Ioc s T,
      (∫ y, ‖∫ v in s..r, ∫ z, q v z r y (h (v, z))‖ ^ p) ≤
        (C * T ^ (-deltaLossOf ϰ) * r ^ (1 / p)) ^ p *
          (∫ v in s..T, ∫ z, ‖h (v, z)‖ ^ 2) ^ (p / 2) := by
  obtain ⟨C, hC, hh⟩ := exists_integral_norm_rpow_duhamel_isCovHeatKernelCurv_le
    (n := n) (𝔤 := 𝔤) (V := V) p hp
  refine ⟨C, hC, ?_⟩
  intro S s T C₀ ϰ B q h hs hsT hT₂ hB hq hC₀ hLoss hhc hzero r hr
  have hT := hs.trans_lt hsT
  have hr₀ := hs.trans_lt hr.1
  obtain ⟨hInt, hG⟩ := roughJump_exp_growth_internal S hT hB hC₀ hLoss
  have hK := hh S (T := T) (σ := T) (s := r) (h := fun v z => h (v, z))
    hB hq hT₂ hInt hT hr₀ hr.2 hhc
  rw [min_eq_left hr.2] at hK
  have hu (y : Torus2) : (∫ v in (0 : ℝ)..r, ∫ z, q v z r y (h (v, z))) =
      ∫ v in s..r, ∫ z, q v z r y (h (v, z)) :=
    roughJump_integral_trim_internal hs hr.1.le (fun v hv => by simp [hzero (v, _) hv.2])
  have hE : (∫ v in (0 : ℝ)..T, ∫ z, ‖h (v, z)‖ ^ 2) =
      ∫ v in s..T, ∫ z, ‖h (v, z)‖ ^ 2 :=
    roughJump_integral_trim_internal hs hsT.le (fun v hv => by simp [hzero (v, _) hv.2])
  simp_rw [hu, hE] at hK
  have hE₀ : 0 ≤ ∫ v in s..T, ∫ z, ‖h (v, z)‖ ^ 2 :=
    intervalIntegral.integral_nonneg hsT.le fun _ _ => integral_nonneg fun _ => sq_nonneg _
  refine hK.trans (mul_le_mul_of_nonneg_right ?_ (by positivity : 0 ≤ (∫ v in s..T,
    ∫ z, ‖h (v, z)‖ ^ 2) ^ (p / 2)))
  exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hG le_rfl hr₀.le hr.2) hC.le) (Real.rpow_nonneg hr₀.le _))
    (by linarith)

/-- Internal (#100; C7). The outgoing Duhamel response retains the incoming length
and has one preparatory loss from each background. -/
theorem roughJump_outgoing_response_bound_internal (p : ℝ) (hp : 2 ≤ p) :
    ∃ C > (0 : ℝ), ∀ (S : YMHSetting n 𝔤 V) {s T b C₀ ϰ : ℝ}
      {Bm Bp : ℝ → Torus2 → Conn} {qm qp Q : Kernel Conn}
      {Kp : ℝ → Torus2 → Torus2 → Conn →L[ℝ] Conn} {h : ℝ × Torus2 → Conn},
      0 ≤ s → s < T → 0 < b → T + b ≤ s + 2 →
      IsYMFlowOn S (Ioc 0 T) Bm → IsYMFlowOn S (Icc T (s + 2)) Bp →
      IsCovHeatKernelCurv S S.bracket (T - s) (fun r => Bm (s + r)) qm →
      IsCovHeatKernelCurv S S.bracket (s + 2 - T) (fun r => Bp (T + r)) qp →
      (∀ t ∈ Ioc T (s + 2), ∀ x y,
        Tendsto (fun r => qp r y (t - T) x) (𝓝[>] 0) (𝓝 (Kp t x y))) →
      (∀ r ∈ Ioo s T, ∀ y, ∀ t ∈ Ioc T (s + 2), ∀ x,
        Q r y t x = ∫ w, (Kp t x w).comp (qm (r - s) y (T - s) w)) →
      5 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
      lossFactor S C₀ ϰ T Bm ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
      lossFactor S C₀ ϰ b (fun r => Bp (T + r)) ≤ ENNReal.ofReal (b ^ (-deltaLossOf ϰ)) →
      ContinuousOn h (Icc s T ×ˢ univ) → ∀ r ∈ Ioc T (T + b),
      (∫ x, ‖∫ v in s..T, ∫ y, Q v y r x (h (v, y))‖ ^ p) ≤
        (C * (T ^ (-deltaLossOf ϰ) * b ^ (-deltaLossOf ϰ)) * T ^ (1 / p)) ^ p *
          (∫ v in s..T, ∫ y, ‖h (v, y)‖ ^ 2) ^ (p / 2) := by
  obtain ⟨C, hC, hL⟩ := exists_integral_norm_rpow_duhamel_jumpKernel_le_of_Ioc
    (n := n) (𝔤 := 𝔤) (V := V) p hp
  refine ⟨C, hC, ?_⟩
  intro S s T b C₀ ϰ Bm Bp qm qp Q Kp h hs hsT hb ht hBm hBp hqm hqp hKp hQ hC₀ hm hp' hhc r hr
  have hT := hs.trans_lt hsT
  have hBm' := hBm.mono (show Ioc s T ⊆ Ioc 0 T from fun _ hz => ⟨hs.trans_lt hz.1, hz.2⟩)
  have hBp' : IsYMFlowOn S (Ioc 0 b) (fun r => Bp (T + r)) :=
    (hBp.comp_const_add T).mono fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
  obtain ⟨hI, hM⟩ := roughJump_exp_growth_internal S hT hBm hC₀ hm
  obtain ⟨_, hP⟩ := roughJump_exp_growth_internal S hb hBp' hC₀ hp'
  have hInt := hI.mono_set (by
    rw [uIcc_of_le hsT.le, uIcc_of_le hT.le]; exact Icc_subset_Icc_left hs)
  have hEst := hL S (Q := Q) (h := fun v y => h (v, y)) hBm' hBp hInt hqm hqp hKp hQ
    hsT hr.1 (hr.2.trans ht) hhc
  let N := ‖S.bracket.toContinuousBilinearMap‖
  let X := ∫ v in s..T, ⨆ y : Torus2, ‖curvature S (Bm v) y 0 1‖
  let Y := ∫ v in T..r, ⨆ y : Torus2, ‖curvature S (Bp v) y 0 1‖
  have hy : (∫ v in 0..(r - T), ⨆ y : Torus2, ‖curvature S (Bp (T + v)) y 0 1‖) = Y := by
    simpa only [add_comm T, zero_add, sub_add_cancel] using
      (intervalIntegral.integral_comp_add_right (a := 0) (b := r - T)
        (fun v => ⨆ y : Torus2, ‖curvature S (Bp v) y 0 1‖) T)
  have hM' : Real.exp (2 * N * X) ≤ T ^ (-deltaLossOf ϰ) := hM hs hsT.le le_rfl
  have hP' : Real.exp (2 * N * Y) ≤ b ^ (-deltaLossOf ϰ) := by
    rw [← hy]
    exact hP le_rfl (sub_nonneg.mpr hr.1.le) (by linarith [hr.2])
  have hExp : Real.exp (2 * N * (X + Y)) ≤ T ^ (-deltaLossOf ϰ) * b ^ (-deltaLossOf ϰ) := by
    rw [mul_add, Real.exp_add]
    exact mul_le_mul hM' hP' (Real.exp_pos _).le (Real.rpow_nonneg hT.le _)
  have hE : 0 ≤ ∫ v in s..T, ∫ y, ‖h (v, y)‖ ^ 2 :=
    intervalIntegral.integral_nonneg hsT.le fun _ _ => integral_nonneg fun _ => sq_nonneg _
  refine hEst.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hE _))
  apply Real.rpow_le_rpow (by positivity) ?_ (by linarith)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hExp hC.le)
    (Real.rpow_le_rpow (sub_nonneg.mpr hsT.le) (sub_le_self T hs) (by positivity))
    (Real.rpow_nonneg (sub_nonneg.mpr hsT.le) _) (by positivity)

/-- Internal (#100; C7). The flat heat energy on a forward slab is nonnegative. -/
theorem roughJump_heatEnergy_nonneg_internal {u v t : ℝ} (huv : u ≤ v) (hvt : v ≤ t)
    (x : Torus2) (D : ℝ × Torus2 → ℝ) : 0 ≤ roughJump_heatEnergy_internal u v t x D := by
  rw [roughJump_heatEnergy_internal, intervalIntegral.integral_of_le huv,
    ← restrict_Ioo_eq_restrict_Ioc]
  exact setIntegral_nonneg measurableSet_Ioo fun r hr => integral_nonneg fun y =>
    mul_nonneg (torusHeatKernel_pos (sub_pos.mpr (hr.2.trans_le hvt)) _).le (sq_nonneg _)

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; C7). The early curvature correction, under the scalar heat
majorant, has the incoming dissipation coefficient. -/
theorem roughJump_early_dissipation_of_majorant_internal :
    ∃ C > (0 : ℝ), ∀ {s T b α E : ℝ}, 0 ≤ s → s < T → 0 < b → T + b ≤ s + 2 → 0 ≤ E →
      ∀ (x : Torus2) {D U : ℝ × Torus2 → ℝ},
      ContinuousOn D (Icc s T ×ˢ univ) → ContinuousOn U (Icc s T ×ˢ univ) →
      (∀ z, 0 ≤ D z) → (∀ z, 0 ≤ U z) →
      ∀ {J : ℝ × Torus2 → 𝔤} {A G : ℝ}, 0 ≤ A → 0 ≤ G →
      ContinuousOn J (Ioo s T ×ˢ univ) →
      (∀ z ∈ Ioo s T ×ˢ (univ : Set Torus2), ‖J z‖ ≤
        A * (torusHeatKernel (T + b - z.1) (x - z.2) * D z * U z)) →
      (∀ r ∈ Ioo s T, (∫ y, U (r, y) ^ (6 : ℝ)) ≤
        (G * T ^ (-α) * r ^ (1 / 6 : ℝ)) ^ (6 : ℝ) * E ^ (3 : ℝ)) →
      IntervalIntegrable (fun r => ∫ y, J (r, y)) volume s T ∧
      ‖∫ r in s..T, ∫ y, J (r, y)‖ ^ 2 ≤
        C * A ^ 2 * G ^ 2 * (T ^ (-2 * α + 4 / 3) * b ^ (-1 / 3 : ℝ)) *
          roughJump_heatEnergy_internal s T (T + b) x D * E := by
  obtain ⟨C, hC, hH⟩ := roughJump_weighted_response_slice_internal (p := 6) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro s T b α E hs hsT hb ht hE x D U hD hU hD₀ hU₀ J A G hA hG hJ hBound hLp
  have hT := hs.trans_lt hsT
  let B := C * (G * T ^ (-α)) ^ 2 * T ^ (1 / 3 : ℝ) * E
  obtain ⟨hJi, hUi, hSq⟩ := roughJump_heat_cauchy_internal hsT
    (by linarith : T ≤ T + b) x hD hU hD₀ hU₀ hJ hA hBound
  have hEnergy : roughJump_heatEnergy_internal s T (T + b) x U ≤
      B * (T * b ^ (-1 / 3 : ℝ)) := by
    have hB₀ : 0 ≤ B := by dsimp [B]; positivity
    refine (roughJump_early_energy_internal hsT hb hB₀ hUi
      (fun r hr => ?_)).trans ?_
    · have hr₀ := hs.trans_lt hr.1
      have hLag : 0 < T + b - r := by linarith [hr.2]
      have hUc := hU.comp_continuous ((continuous_const (y := r)).prodMk continuous_id)
        (fun y => ⟨Ioo_subset_Icc_self hr, mem_univ y⟩)
      have hLp' := hLp r hr
      have h := hH hLag (by linarith [hr.1]) (show 0 ≤ G * T ^ (-α) by positivity) hr₀.le hE
        x hUc (fun y => hU₀ (r, y)) (by norm_num at hLp' ⊢; exact hLp')
      norm_num at h
      rw [show (-(1 / 3) : ℝ) = -1 / 3 by ring] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hLag.le _))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hr₀.le hr.2.le (by norm_num)) (by positivity)) hE
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sub_le_self T hs)
        (Real.rpow_nonneg hb.le _)) (by dsimp [B]; positivity)
  have hWeight := roughJump_heatEnergy_nonneg_internal hsT.le (by linarith : T ≤ T + b) x D
  refine ⟨hJi, hSq.trans ((mul_le_mul_of_nonneg_left hEnergy (by positivity)).trans_eq ?_)⟩
  dsimp [B]
  rw [mul_pow, ← Real.rpow_mul_natCast hT.le,
    show -2 * α + 4 / 3 = (-α) * (2 : ℕ) + 1 / 3 + 1 by push_cast; ring,
    Real.rpow_add hT, Real.rpow_add hT, Real.rpow_one]
  ring

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; C7). The late curvature correction, under the scalar heat
majorant, has the outgoing dissipation coefficient. -/
theorem roughJump_late_dissipation_of_majorant_internal :
    ∃ C > (0 : ℝ), ∀ {s T b α E : ℝ}, 0 ≤ s → s < T → 0 < b → T + b ≤ s + 2 → 0 ≤ E →
      ∀ (x : Torus2) {D U : ℝ × Torus2 → ℝ},
      ContinuousOn D (Icc T (T + b) ×ˢ univ) → ContinuousOn U (Icc T (T + b) ×ˢ univ) →
      (∀ z, 0 ≤ D z) → (∀ z, 0 ≤ U z) →
      ∀ {J : ℝ × Torus2 → 𝔤} {A G : ℝ}, 0 ≤ A → 0 ≤ G →
      ContinuousOn J (Ioo T (T + b) ×ˢ univ) →
      (∀ z ∈ Ioo T (T + b) ×ˢ (univ : Set Torus2), ‖J z‖ ≤
        A * (torusHeatKernel (T + b - z.1) (x - z.2) * D z * U z)) →
      (∀ r ∈ Ioo T (T + b), (∫ y, U (r, y) ^ (4 : ℝ)) ≤
        (G * (T ^ (-α) * b ^ (-α)) * T ^ (1 / 4 : ℝ)) ^ (4 : ℝ) * E ^ (2 : ℝ)) →
      IntervalIntegrable (fun r => ∫ y, J (r, y)) volume T (T + b) ∧
      ‖∫ r in T..(T + b), ∫ y, J (r, y)‖ ^ 2 ≤
        C * A ^ 2 * G ^ 2 * (T ^ (-2 * α + 1 / 2) * b ^ (-2 * α + 1 / 2)) *
          roughJump_heatEnergy_internal T (T + b) (T + b) x D * E := by
  obtain ⟨C, hC, hH⟩ := roughJump_weighted_response_slice_internal (p := 4) (by norm_num)
  refine ⟨2 * C, by positivity, ?_⟩
  intro s T b α E hs hsT hb ht hE x D U hD hU hD₀ hU₀ J A G hA hG hJ hBound hLp
  have hT := hs.trans_lt hsT
  have hTb : T < T + b := by linarith
  let B := C * (G * (T ^ (-α) * b ^ (-α))) ^ 2 * T ^ (1 / 2 : ℝ) * E
  obtain ⟨hJi, hUi, hSq⟩ := roughJump_heat_cauchy_internal hTb le_rfl x hD hU hD₀ hU₀ hJ hA hBound
  have hEnergy : roughJump_heatEnergy_internal T (T + b) (T + b) x U ≤
      B * (2 * b ^ (1 / 2 : ℝ)) := by
    refine roughJump_late_energy_internal hb hUi (fun r hr => ?_)
    have hLag := sub_pos.mpr hr.2
    have hUc := hU.comp_continuous ((continuous_const (y := r)).prodMk continuous_id)
      (fun y => ⟨Ioo_subset_Icc_self hr, mem_univ y⟩)
    have hLp' := hLp r hr
    have h := hH hLag (by linarith [hr.1])
      (show 0 ≤ G * (T ^ (-α) * b ^ (-α)) by positivity) hT.le hE x hUc
      (fun y => hU₀ (r, y)) (by norm_num at hLp' ⊢; exact hLp')
    norm_num [B] at h ⊢
    exact h
  have hWeight := roughJump_heatEnergy_nonneg_internal hTb.le le_rfl x D
  refine ⟨hJi, hSq.trans ((mul_le_mul_of_nonneg_left hEnergy (by positivity)).trans_eq ?_)⟩
  dsimp [B]
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hT.le, ← Real.rpow_mul_natCast hb.le,
    show -2 * α = (-α) * (2 : ℕ) by push_cast; ring, Real.rpow_add hT, Real.rpow_add hb]
  ring

/-- Internal (#100; C7). Scalar gluing preserves continuity in the incoming
time and source on the open slab. -/
theorem roughJump_scalar_glue_cont_internal (S : YMHSetting n 𝔤 V)
    {s T : ℝ} {Bm : ℝ → Torus2 → Conn} {pm : Kernel 𝔤}
    (hpm : IsCovHeatKernel S.bracket (T - s) (fun r => Bm (s + r)) pm)
    {P : Torus2 → 𝔤 →L[ℝ] 𝔤} (hP : Continuous P) :
    ContinuousOn (fun z : ℝ × Torus2 => ∫ w, (P w).comp (pm (z.1 - s) z.2 (T - s) w))
      (Ioo s T ×ˢ univ) := by
  have hc := continuous_fundamentalSol_terminal_slice
    (show IsFundamentalSolOn _ _ pm from hpm) (le_rfl (a := T - s))
  let D := (Ioo s T ×ˢ (univ : Set Torus2)) ×ˢ (univ : Set Torus2)
  have hshift (z : D) : z.val.1.1 - s ∈ Ioo 0 (T - s) :=
    ⟨sub_pos.mpr z.property.1.1.1, sub_lt_sub_right z.property.1.1.2 s⟩
  have hD : ContinuousOn (fun z : (ℝ × Torus2) × Torus2 => pm (z.1.1 - s) z.1.2 (T - s) z.2)
      D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hc.comp (((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).sub
      continuous_const).subtype_mk hshift |>.prodMk
        ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)))
  exact continuousOn_integral_of_compact_support isCompact_univ
    ((hP.comp continuous_snd).continuousOn.clm_comp hD) (by simp)

/-- Internal (#100; C7). Scalar propagation of a bracket is dominated by the
flat heat weight times the product of the two input norms. -/
private theorem roughJump_scalar_bracket_bound_internal (S : YMHSetting n 𝔤 V)
    {P : 𝔤 →L[ℝ] 𝔤} {k d u : ℝ} (hk : 0 ≤ k) (hP : ‖P‖ ≤ k)
    {F U : 𝔤} (hF : ‖F‖ ≤ d) (hU : ‖U‖ ≤ u) :
    ‖P ((2 : ℝ) • S.bracket F U)‖ ≤ (2 * ‖S.bracket.toContinuousBilinearMap‖) * (k * d * u) := by
  have hd := (norm_nonneg _).trans hF
  have hbr := norm_nonneg S.bracket.toContinuousBilinearMap
  have hnorm := S.bracket.toContinuousBilinearMap.le_opNorm₂ F U
  change ‖S.bracket F U‖ ≤ ‖S.bracket.toContinuousBilinearMap‖ * ‖F‖ * ‖U‖ at hnorm
  calc
    _ ≤ ‖P‖ * ‖(2 : ℝ) • S.bracket F U‖ := P.le_opNorm _
    _ ≤ k * (2 * (‖S.bracket.toContinuousBilinearMap‖ * d * u)) := by
      have h₂ : ‖(2 : ℝ) • S.bracket F U‖ ≤
          2 * (‖S.bracket.toContinuousBilinearMap‖ * d * u) := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left (hnorm.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left hF hbr) hU (norm_nonneg _) (by positivity)))
          (by norm_num)
      exact mul_le_mul hP h₂ (norm_nonneg _) hk
    _ = _ := by ring

/-- Internal (#100; C7). The early bracket propagated through the scalar glue
has the first dissipation coefficient for the actual incoming response. -/
theorem roughJump_incoming_dissipation_row_internal :
    ∃ C > (0 : ℝ), ∀ (S : YMHSetting n 𝔤 V) {s T b C₀ ϰ : ℝ}
      {Bm Bp : ℝ → Torus2 → Conn} {q : Kernel Conn} {pm pp : Kernel 𝔤},
      0 ≤ s → s < T → T ≤ 2 → 0 < b → T + b ≤ s + 2 →
      IsYMFlowOn S (Ioc 0 T) Bm → IsYMFlowOn S (Icc T (s + 2)) Bp →
      IsCovHeatKernelCurv S S.bracket T Bm q →
      IsCovHeatKernel S.bracket (T - s) (fun r => Bm (s + r)) pm →
      IsCovHeatKernel S.bracket (s + 2 - T) (fun r => Bp (T + r)) pp →
      5 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
      lossFactor S C₀ ϰ T Bm ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
      ∀ (x : Torus2) {Pp : Torus2 → 𝔤 →L[ℝ] 𝔤},
      (∀ y, Tendsto (fun r => pp r y b x) (𝓝[>] 0) (𝓝 (Pp y))) →
      ∀ {h : ℝ × Torus2 → Conn},
      ContDiff ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => h (z.1, torusProj z.2)) →
      ∀ {c : ℝ}, s < c → (∀ z : ℝ × Torus2, z.1 < c → h z = 0) →
      ∀ (i : Fin 2) {F : ℝ × Torus2 → 𝔤}, ContinuousOn F (Ioo s T ×ˢ univ) →
      ∀ {D : ℝ × Torus2 → ℝ}, ContinuousOn D (Icc s T ×ˢ univ) → (∀ z, ‖F z‖ ≤ D z) →
      let Vh r y := ∫ v in s..r, ∫ z, q v z r y (h (v, z))
      let R r y := ∫ w, (Pp w).comp (pm (r - s) y (T - s) w)
      let J r y := R r y ((2 : ℝ) • S.bracket (F (r, y)) (Vh r y i))
      IntervalIntegrable (fun r => ∫ y, J r y) volume s T ∧
      ‖∫ r in s..T, ∫ y, J r y‖ ^ 2 ≤
        C * ‖S.bracket.toContinuousBilinearMap‖ ^ 2 *
          (T ^ (-2 * deltaLossOf ϰ + 4 / 3) * b ^ (-1 / 3 : ℝ)) *
          roughJump_heatEnergy_internal s T (T + b) x D * (∫ r in s..T, ∫ y, ‖h (r, y)‖ ^ 2) := by
  obtain ⟨C, hC, hEarly⟩ := roughJump_early_dissipation_of_majorant_internal
    (𝔤 := 𝔤)
  obtain ⟨G, hG, hLp⟩ := roughJump_incoming_response_bound_internal
    (n := n) (𝔤 := 𝔤) (V := V) 6 (by norm_num)
  refine ⟨4 * C * G ^ 2, by positivity, ?_⟩
  intro S s T b C₀ ϰ Bm Bp q pm pp hs hsT hT₂ hb ht hBm hBp hq hpm hpp hC₀ hLoss x Pp hPp
    h hh c hsc hcut i F hF D hD hDf Vh R J
  have hT := hs.trans_lt hsT
  have hBm' := hBm.mono (show Ioc s T ⊆ Ioc 0 T from fun _ hz => ⟨hs.trans_lt hz.1, hz.2⟩)
  have hq' := IsCovHeatKernelCurv.comp_const_add S S.bracket hs hq
  obtain ⟨hInt, _⟩ := roughJump_response_growth_internal S hs hsT hBm hC₀ hLoss
  have hu := roughJump_incoming_response_cont_internal S hsT hsc hBm' hInt hq' hh hcut
  have huc : ContinuousOn (fun z : ℝ × Torus2 => Vh z.1 z.2) (Icc s T ×ˢ univ) := by
    simpa only [Vh, add_sub_cancel] using hu
  have hhc : Continuous h := ((IsOpenQuotientMap.id (X := ℝ)).prodMap
    torusProj_isOpenQuotientMap).continuous_comp_iff.1 hh.continuous
  have hOut : IsYMFlowOn S (Icc 0 (s + 2 - T)) (fun r => Bp (T + r)) :=
    (hBp.comp_const_add T).mono fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hP := (continuous_and_norm_le_of_tendsto_isCovHeatKernel_sourceSlice S.bracket
    S.inner_bracket_left hpp hb (by linarith) (hOut.1.mono
      (prod_mono_left (Icc_subset_Icc_right (by linarith)))) hPp).1
  have hRc := roughJump_scalar_glue_cont_internal S hpm hP
  have hJc : ContinuousOn (fun z : ℝ × Torus2 => J z.1 z.2) (Ioo s T ×ˢ univ) := by
    let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
    exact hRc.clm_apply ((((S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
      hF).clm_apply (P.continuous.comp_continuousOn
        (huc.mono (prod_mono_left Ioo_subset_Icc_self)))).const_smul (2 : ℝ)))
  let E := ∫ r in s..T, ∫ y, ‖h (r, y)‖ ^ 2
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg hsT.le fun _ _ => integral_nonneg
    fun _ => sq_nonneg _
  have hBnd (z : ℝ × Torus2) (hz : z ∈ Ioo s T ×ˢ (univ : Set Torus2)) :
      ‖J z.1 z.2‖ ≤ (2 * ‖S.bracket.toContinuousBilinearMap‖) *
        (torusHeatKernel (T + b - z.1) (x - z.2) * D z * ‖Vh z.1 z.2‖) := by
    have ht' : T + b ∈ Ioc T (s + 2) := ⟨by linarith, ht⟩
    have hPp' (w : Torus2) : Tendsto (fun r => pp r w (T + b - T) x) (𝓝[>] 0) (𝓝 (Pp w)) := by
      simpa only [add_sub_cancel_left] using hPp w
    have hR := norm_integral_scalarJumpSlice_comp_isCovHeatKernel_le S hBm' hBp hpm hpp
      ht' hPp' hz.1 z.2
    exact roughJump_scalar_bracket_bound_internal S (torusHeatKernel_pos
      (by linarith [hz.1.2] : 0 < T + b - z.1) _).le hR (hDf z) (PiLp.norm_apply_le _ i)
  obtain ⟨hi, hEst⟩ := hEarly hs hsT hb ht hE x hD huc.norm
    (fun z => (norm_nonneg _).trans (hDf z)) (fun _ => norm_nonneg _)
    (by positivity : (0 : ℝ) ≤ 2 * ‖S.bracket.toContinuousBilinearMap‖) hG.le hJc hBnd
    (fun r hr => by
      simpa only [E, Vh, show (6 : ℝ) / 2 = 3 by norm_num] using
        hLp S hs hsT hT₂ hBm hq hC₀ hLoss hhc.continuousOn
        (fun z hz => hcut z (hz.trans hsc)) r (Ioo_subset_Ioc_self hr))
  exact ⟨hi, hEst.trans_eq (by ring)⟩

/-- Internal (#100; C7). The outgoing scalar bracket term has the second
dissipation coefficient for the glued response. -/
theorem roughJump_outgoing_dissipation_row_internal :
    ∃ C > (0 : ℝ), ∀ (S : YMHSetting n 𝔤 V) {s T b C₀ ϰ : ℝ}
      {Bm Bp : ℝ → Torus2 → Conn} {qm qp Q : Kernel Conn} {pp : Kernel 𝔤}
      {Kp : ℝ → Torus2 → Torus2 → Conn →L[ℝ] Conn} {h : ℝ × Torus2 → Conn},
      0 ≤ s → s < T → 0 < b → T + b ≤ s + 2 →
      IsYMFlowOn S (Ioc 0 T) Bm → IsYMFlowOn S (Icc T (s + 2)) Bp →
      IsCovHeatKernelCurv S S.bracket (T - s) (fun r => Bm (s + r)) qm →
      IsCovHeatKernelCurv S S.bracket (s + 2 - T) (fun r => Bp (T + r)) qp →
      IsCovHeatKernel S.bracket (s + 2 - T) (fun r => Bp (T + r)) pp →
      (∀ t ∈ Ioc T (s + 2), ∀ x y,
        Tendsto (fun r => qp r y (t - T) x) (𝓝[>] 0) (𝓝 (Kp t x y))) →
      (∀ r ∈ Ioo s T, ∀ y, ∀ t ∈ Ioc T (s + 2), ∀ x,
        Q r y t x = ∫ w, (Kp t x w).comp (qm (r - s) y (T - s) w)) →
      5 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
      lossFactor S C₀ ϰ T Bm ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
      lossFactor S C₀ ϰ b (fun r => Bp (T + r)) ≤ ENNReal.ofReal (b ^ (-deltaLossOf ϰ)) →
      ContinuousOn h (Icc s T ×ˢ univ) →
      ∀ (x : Torus2) (i : Fin 2) {u : ℝ × Torus2 → Conn},
      ContinuousOn u (Icc T (T + b) ×ˢ univ) →
      (∀ r ∈ Ioo T (T + b), ∀ y, u (r, y) = ∫ v in s..T, ∫ z, Q v z r y (h (v, z))) →
      let F (z : ℝ × Torus2) := covD S.bracket (Bp z.1) i
        (fun y => curvature S (Bp z.1) y 0 1) z.2
      let D (z : ℝ × Torus2) := ‖F z‖
      let J r y := pp (r - T) y b x ((2 : ℝ) • S.bracket (F (r, y)) (u (r, y) i))
      IntervalIntegrable (fun r => ∫ y, J r y) volume T (T + b) ∧
      ‖∫ r in T..(T + b), ∫ y, J r y‖ ^ 2 ≤
        C * ‖S.bracket.toContinuousBilinearMap‖ ^ 2 *
          (T ^ (-2 * deltaLossOf ϰ + 1 / 2) * b ^ (-2 * deltaLossOf ϰ + 1 / 2)) *
          roughJump_heatEnergy_internal T (T + b) (T + b) x D *
          (∫ r in s..T, ∫ y, ‖h (r, y)‖ ^ 2) := by
  obtain ⟨C, hC, hLate⟩ := roughJump_late_dissipation_of_majorant_internal (𝔤 := 𝔤)
  obtain ⟨G, hG, hLp⟩ := roughJump_outgoing_response_bound_internal
    (n := n) (𝔤 := 𝔤) (V := V) 4 (by norm_num)
  refine ⟨4 * C * G ^ 2, by positivity, ?_⟩
  intro S s T b C₀ ϰ Bm Bp qm qp Q pp Kp h hs hsT hb ht hBm hBp hqm hqp hpp hKp hQ hC₀
    hLoss hLoss' hh x i u hu hEq F D J
  have hTb : T < T + b := by linarith
  have hB := hBp.mono (Icc_subset_Icc_right ht)
  have hF : ContinuousOn F (Icc T (T + b) ×ˢ univ) := by
    apply roughJump_continuousOn_slab_internal
    have hCurv := Proofs.contDiffOn_curvature_torusLift S hTb (m := (⊤ : ℕ∞))
      (by simpa using hB.1) 0 1
    exact (Proofs.contDiffOn_covD_torusLift S.bracket hTb (m := (⊤ : ℕ∞)) hB.1
      (u := fun r y => curvature S (Bp r) y 0 1) (by simpa using hCurv) i).continuousOn
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hP : ContinuousOn (fun z : ℝ × Torus2 => pp (z.1 - T) z.2 b (torusProj ξ))
      (Ioo T (T + b) ×ˢ univ) := by
    apply roughJump_continuousOn_slab_internal
    exact hpp.1.continuousOn.comp
      (((continuous_fst.sub continuous_const).prodMk
        (continuous_snd.prodMk (continuous_const.prodMk continuous_const))).continuousOn)
      (fun z hz => show 0 < z.1 - T ∧ z.1 - T < b ∧ b ≤ s + 2 - T from
        ⟨sub_pos.mpr hz.1.1, by linarith [hz.1.2], by linarith⟩)
  have hJ : ContinuousOn (fun z : ℝ × Torus2 => J z.1 z.2) (Ioo T (T + b) ×ˢ univ) := by
    let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
    exact hP.clm_apply ((S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
      (hF.mono (prod_mono_left Ioo_subset_Icc_self))).clm_apply (P.continuous.comp_continuousOn
      (hu.mono (prod_mono_left Ioo_subset_Icc_self))) |>.const_smul (2 : ℝ))
  have hMaj (z : ℝ × Torus2) (hz : z ∈ Ioo T (T + b) ×ˢ (univ : Set Torus2)) :
      ‖J z.1 z.2‖ ≤ (2 * ‖S.bracket.toContinuousBilinearMap‖) *
        (torusHeatKernel (T + b - z.1) (torusProj ξ - z.2) * D z * ‖u z‖) := by
    have hhK := Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew S.bracket
      S.inner_bracket_left hpp (by linarith [hz.1.1] : 0 < z.1 - T)
      (by linarith [hz.1.2] : z.1 - T < b) (by linarith)
      (fun r hr => (contDiff_torusLift_slice hB.1 (show T + r ∈ Icc T (T + b) from
        ⟨by linarith [hz.1.1, hr.1], by linarith [hr.2]⟩)).of_le (by simp)) z.2 (torusProj ξ)
    rw [show b - (z.1 - T) = T + b - z.1 by ring] at hhK
    exact roughJump_scalar_bracket_bound_internal S
      (torusHeatKernel_pos (sub_pos.mpr hz.1.2) _).le hhK le_rfl (PiLp.norm_apply_le _ i)
  have hE : 0 ≤ ∫ r in s..T, ∫ y, ‖h (r, y)‖ ^ 2 :=
    intervalIntegral.integral_nonneg hsT.le fun _ _ => integral_nonneg fun _ => sq_nonneg _
  obtain ⟨hi, hEst⟩ := hLate hs hsT hb ht hE (torusProj ξ) hF.norm hu.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (by positivity : (0 : ℝ) ≤ 2 * ‖S.bracket.toContinuousBilinearMap‖) hG.le hJ hMaj
    (fun r hr => by
      simp_rw [hEq r hr]
      simpa only [show (4 : ℝ) / 2 = 2 by norm_num] using
        hLp S hs hsT hb ht hBm hBp hqm hqp hKp hQ hC₀ hLoss hLoss' hh r
          (Ioo_subset_Ioc_self hr))
  exact ⟨hi, hEst.trans_eq (by ring)⟩

end YangMillsGlobal

end
