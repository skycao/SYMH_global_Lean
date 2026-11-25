module

public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.IteratedCovariantKernelComparison

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.LocallyCompact
import YangMillsGlobal.Heat.BackwardWordEnergy
import YangMillsGlobal.Heat.CovariantIntegralCalculus
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCurvatureKernelComparison
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.ParametrixGaussianConvolution
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.SourceDerivativeTimeWeight
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-! # Curved heat Duhamel bounds on a smooth Yang–Mills background

Internal spatial `Lᵖ` and weighted Volterra estimates for the adjoint one-form kernel
of `Δ + 2F` (TeX L6357–6365 and the curved comparison in L6688–6698).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

-- Hölder in time and Tonelli, with a separate essential-supremum argument at infinity.
private theorem curvedHeat_integralLp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} [IsFiniteMeasure μ] {p W : ℝ≥0∞} (hp : 1 ≤ p)
    {g : ℝ → Torus2 → E}
    (hg : AEStronglyMeasurable (Function.uncurry g) (μ.prod volume))
    (hW : ∀ᵐ s ∂μ, eLpNorm (g s) p volume ≤ W) :
    eLpNorm (fun x => ∫ s, g s x ∂μ) p volume ≤ μ univ * W := by
  have hI : AEStronglyMeasurable (fun x => ∫ s, g s x ∂μ) volume :=
    hg.prod_swap.integral_prod_right'
  by_cases htop : p = ⊤
  · subst p
    have hmk : ∀ᵐ z ∂μ.prod volume, ‖hg.mk (Function.uncurry g) z‖ₑ ≤ W := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hg.stronglyMeasurable_mk.enorm
        measurable_const)).2
      filter_upwards [hg.prodMk_left, hW, Measure.ae_ae_of_ae_prod hg.ae_eq_mk] with s hs hWs heq
      change AEStronglyMeasurable (g s) volume at hs
      rw [eLpNorm_exponent_top hs] at hWs
      filter_upwards [heq, enorm_ae_le_eLpNormEssSup (g s) volume] with x hx hnorm
      change ‖Function.uncurry g (s, x)‖ₑ ≤ _ at hnorm
      rw [hx] at hnorm
      exact hnorm.trans hWs
    have hle : ∀ᵐ z ∂volume.prod μ, ‖g z.2 z.1‖ₑ ≤ W :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae (by
        filter_upwards [hg.ae_eq_mk, hmk] with z hz hnorm
        exact hz.symm ▸ hnorm)
    rw [eLpNorm_exponent_top hI]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [Measure.ae_ae_of_ae_prod hle] with x hx
    exact (enorm_integral_le_lintegral_enorm _).trans
      ((lintegral_mono_ae hx).trans_eq (by rw [lintegral_const, mul_comm]))
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  let r := p.toReal
  have hr : 1 ≤ r := by simpa [r] using ENNReal.toReal_mono htop hp
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hr' : 0 ≤ r - 1 := sub_nonneg.mpr hr
  have hpow {X : Type} [MeasurableSpace X] {ν : Measure X} {f : X → E}
      (hf : AEStronglyMeasurable f ν) :
      (eLpNorm f p ν) ^ r = ∫⁻ x, ‖f x‖ₑ ^ r ∂ν := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 htop hf, ← ENNReal.rpow_mul]
    change (∫⁻ x, ‖f x‖ₑ ^ r ∂ν) ^ (1 / r * r) = _
    rw [one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
  have hpt : ∀ᵐ x ∂(volume : Measure Torus2), ‖∫ s, g s x ∂μ‖ₑ ^ r ≤
      (∫⁻ s, ‖g s x‖ₑ ^ r ∂μ) * μ univ ^ (r - 1) := by
    filter_upwards [hg.prod_swap.prodMk_left] with x hx
    change AEStronglyMeasurable (fun s => g s x) μ at hx
    have hle := (enorm_integral_le_lintegral_enorm (g · x)).trans
      ((lintegral_enorm_le_eLpNorm_one (μ := μ)).trans
        (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hx))
    have h := ENNReal.rpow_le_rpow hle hr0.le
    simpa only [ENNReal.toReal_one, div_one, ← show r = p.toReal from rfl,
      ENNReal.mul_rpow_of_nonneg _ _ hr0.le, hpow hx, ← ENNReal.rpow_mul,
      show (1 - 1 / r) * r = r - 1 by field_simp] using h
  have hmeas : AEMeasurable (fun z : ℝ × Torus2 => ‖g z.1 z.2‖ₑ ^ r) (μ.prod volume) :=
    hg.enorm.pow_const r
  apply (ENNReal.rpow_le_rpow_iff hr0).mp
  rw [hpow hI, ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
  calc
    _ ≤ ∫⁻ x, (∫⁻ s, ‖g s x‖ₑ ^ r ∂μ) * μ univ ^ (r - 1) :=
      lintegral_mono_ae hpt
    _ = (∫⁻ s, ∫⁻ x, ‖g s x‖ₑ ^ r ∂volume ∂μ) * μ univ ^ (r - 1) := by
      rw [lintegral_mul_const'' _ hmeas.lintegral_prod_left',
        lintegral_lintegral_swap hmeas.prod_swap]
    _ ≤ (W ^ r * μ univ) * μ univ ^ (r - 1) := by
      apply mul_le_mul' ?_ le_rfl
      rw [← lintegral_const]
      apply lintegral_mono_ae
      filter_upwards [hg.prodMk_left, hW] with s hs hWs
      change AEStronglyMeasurable (g s) volume at hs
      rw [← hpow hs]
      exact ENNReal.rpow_le_rpow hWs hr0.le
    _ = _ := by
      have h := ENNReal.rpow_add_of_nonneg (x := μ univ) 1 (r - 1) zero_le_one hr'
      rw [show 1 + (r - 1) = r by ring, ENNReal.rpow_one] at h
      rw [mul_assoc, ← h, mul_comm]

private theorem curvedHeat_weighted_timeLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p W : ℝ≥0∞} (hp : 1 ≤ p) (hW : W ≠ ⊤) {t : ℝ} (ht : 0 < t)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Ioo 0 t)) (hwpos : ∀ s ∈ Ioo 0 t, 0 < w s)
    (hwi : IntervalIntegrable w volume 0 t) {g : ℝ → Torus2 → E}
    (hg : ContinuousOn (Function.uncurry g) (Ioo 0 t ×ˢ univ))
    (hbound : ∀ s ∈ Ioo 0 t, eLpNorm (g s) p volume ≤ ENNReal.ofReal (w s) * W) :
    (∀ᵐ x ∂(volume : Measure Torus2), IntervalIntegrable (fun s => g s x) volume 0 t) ∧
      eLpNorm (fun x => ∫ s in 0..t, g s x) p volume ≤
        ENNReal.ofReal (∫ s in 0..t, w s) * W := by
  let ν := (volume : Measure ℝ).restrict (Ioo 0 t)
  let μ := ν.withDensity (fun s => ENNReal.ofReal (w s))
  let f (s : ℝ) (x : Torus2) := (w s)⁻¹ • g s x
  have hwmeas : AEMeasurable (fun s => ENNReal.ofReal (w s)) ν :=
    ENNReal.continuous_ofReal.comp_continuousOn hw |>.aemeasurable measurableSet_Ioo
  have hν : ∀ᵐ s ∂ν, s ∈ Ioo 0 t := ae_restrict_mem measurableSet_Ioo
  have hμν : μ ≪ ν := withDensity_absolutelyContinuous _ _
  have hwi' := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp hwi
  have hmass : μ univ = ENNReal.ofReal (∫ s in 0..t, w s) := by
    dsimp only [μ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hwi' (hν.mono fun s hs => (hwpos s hs).le),
      intervalIntegral.integral_of_le ht.le, restrict_Ioo_eq_restrict_Ioc]
  let hμ : IsFiniteMeasure μ := ⟨by rw [hmass]; exact ENNReal.ofReal_lt_top⟩
  have hfcont : ContinuousOn (Function.uncurry f) (Ioo 0 t ×ˢ univ) := by
    have hwc : ContinuousOn (fun z : ℝ × Torus2 => w z.1) (Ioo 0 t ×ˢ univ) :=
      hw.comp continuous_fst.continuousOn (fun _ h => h.1)
    exact (hwc.inv₀ (fun z hz => (hwpos z.1 hz.1).ne')).smul hg
  have hf : AEStronglyMeasurable (Function.uncurry f) (μ.prod volume) := by
    have hνf : AEStronglyMeasurable (Function.uncurry f) (ν.prod volume) := by
      dsimp only [ν]
      rw [Measure.restrict_prod_eq_prod_univ]
      exact hfcont.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
    exact hνf.mono_ac (hμν.prod Measure.AbsolutelyContinuous.rfl)
  have hfbd : ∀ᵐ s ∂μ, eLpNorm (f s) p volume ≤ W := by
    filter_upwards [hμν.ae_le hν] with s hs
    have hws := hwpos s hs
    change eLpNorm ((w s)⁻¹ • g s) p volume ≤ W
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (inv_nonneg.mpr hws.le)]
    calc
      _ ≤ ENNReal.ofReal (w s)⁻¹ * (ENNReal.ofReal (w s) * W) :=
        mul_le_mul' le_rfl (hbound s hs)
      _ = W := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hws.le),
          inv_mul_cancel₀ hws.ne', ENNReal.ofReal_one, one_mul]
  have hprod : Integrable (Function.uncurry f) (μ.prod volume) := by
    apply (integrable_prod_iff hf).mpr
    let L := W * (volume : Measure Torus2) univ ^ (1 - 1 / p.toReal)
    have hL : L ≠ ⊤ := ENNReal.mul_ne_top hW
      (ENNReal.rpow_ne_top_of_nonneg (by
        by_cases hpt : p = ⊤
        · simp [hpt]
        · have h := ENNReal.toReal_mono hpt hp
          rw [ENNReal.toReal_one] at h
          exact sub_nonneg.mpr (div_le_one_of_le₀ h (by positivity))) (measure_ne_top _ _))
    have hLbd : ∀ᵐ s ∂μ, eLpNorm (f s) 1 volume ≤ L := by
      filter_upwards [hfbd, hf.prodMk_left] with s hs hfs
      exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hfs).trans (by
        rw [ENNReal.toReal_one, div_one]; exact mul_le_mul' hs le_rfl)
    refine ⟨?_, ?_⟩
    · filter_upwards [hLbd] with s hs
      exact memLp_one_iff_integrable.mp (hs.trans_lt (lt_top_iff_ne_top.mpr hL))
    · apply (integrable_const L.toReal).mono' hf.norm.integral_prod_right'
      filter_upwards [hLbd] with s hs
      exact (norm_integral_le_lintegral_norm _).trans
        (ENNReal.toReal_mono hL (by
          simp only [ofReal_norm, enorm_norm, Function.uncurry_apply_pair]
          exact lintegral_enorm_le_eLpNorm_one.trans hs))
  have hscale (x : Torus2) : (fun s => (ENNReal.ofReal (w s)).toReal • f s x) =ᵐ[ν]
      fun s => g s x := hν.mono fun s hs => by
    change (ENNReal.ofReal (w s)).toReal • ((w s)⁻¹ • g s x) = g s x
    rw [ENNReal.toReal_ofReal (hwpos s hs).le, smul_smul,
      mul_inv_cancel₀ (hwpos s hs).ne', one_smul]
  have hfin : ∀ᵐ s ∂ν, ENNReal.ofReal (w s) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  refine ⟨?_, ?_⟩
  · filter_upwards [hprod.prod_left_ae] with x hx
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le]
    exact ((integrable_withDensity_iff_integrable_smul₀' hwmeas hfin).mp hx).congr (hscale x)
  · have hEq : (fun x => ∫ s, f s x ∂μ) = (fun x => ∫ s in 0..t, g s x) := by
      funext x
      dsimp only [μ]
      rw [integral_withDensity_eq_integral_toReal_smul₀ hwmeas hfin,
        intervalIntegral.integral_of_le ht.le, ← restrict_Ioo_eq_restrict_Ioc]
      exact integral_congr_ae (hscale x)
    rw [← hEq, ← hmass]
    exact curvedHeat_integralLp_le hp hf hfbd

private theorem curvedHeat_timePower_le {α β s t : ℝ} (hα : α ≤ 1 / 2)
    (hs : 0 < s) (hst : s ≤ t) :
    s ^ (-(α / 2 + β)) ≤ t ^ (1 / 4 - α / 2) * s ^ (-(β + 1 / 4)) := by
  rw [show -(α / 2 + β) = (1 / 4 - α / 2) + -(β + 1 / 4) by ring, Real.rpow_add hs]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs.le hst (by linarith))
    (Real.rpow_nonneg hs.le _)

private theorem curvedHeat_power_timeLp {a β : ℝ} (ha : a < 1) (hβ : β < 3 / 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {p W : ℝ≥0∞}, 1 ≤ p → W ≠ ⊤ → ∀ {t α : ℝ}, 0 < t → α ≤ 1 / 2 →
      ∀ {g : ℝ → Torus2 → E}, ContinuousOn (Function.uncurry g) (Ioo 0 t ×ˢ univ) →
      (∀ s ∈ Ioo 0 t, eLpNorm (g s) p volume ≤
        ENNReal.ofReal (s ^ (-(α / 2 + β)) * (t - s) ^ (-a)) * W) →
      (∀ᵐ x ∂(volume : Measure Torus2), IntervalIntegrable (fun s => g s x) volume 0 t) ∧
        ENNReal.ofReal (t ^ (α / 2 + a)) * eLpNorm (fun x => ∫ s in 0..t, g s x) p volume ≤
          ENNReal.ofReal (C * t ^ (1 - β)) * W := by
  obtain ⟨C, hC, hvol⟩ := exists_volterraPower_integral ha (b := β + 1 / 4) (by linarith)
  refine ⟨C + 1, by positivity, ?_⟩
  intro E _ _ _ p W hp hW t α ht hα g hg hbd
  let w (s : ℝ) := t ^ (1 / 4 - α / 2) * (s ^ (-(β + 1 / 4)) * (t - s) ^ (-a))
  have hw : ContinuousOn w (Ioo 0 t) := by
    apply ContinuousOn.const_mul
    refine ContinuousOn.mul ?_ ?_
    · exact continuousOn_id.rpow_const (fun _ hs => Or.inl hs.1.ne')
    · exact (continuous_const.sub continuous_id).continuousOn.rpow_const
        (fun _ hs => Or.inl (sub_pos.mpr hs.2).ne')
  have hwpos (s : ℝ) (hs : s ∈ Ioo 0 t) : 0 < w s :=
    mul_pos (Real.rpow_pos_of_pos ht _) (mul_pos (Real.rpow_pos_of_pos hs.1 _)
      (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _))
  obtain ⟨hwi, hnorm⟩ := curvedHeat_weighted_timeLp hp hW ht hw hwpos
    ((hvol t ht).1.const_mul _) hg fun s hs => (hbd s hs).trans <| mul_le_mul' (by
      apply ENNReal.ofReal_le_ofReal
      dsimp only [w]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (curvedHeat_timePower_le hα hs.1 hs.2.le)
        (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)) le_rfl
  refine ⟨hwi, (mul_le_mul' le_rfl hnorm).trans ?_⟩
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  dsimp only [w]
  rw [intervalIntegral.integral_const_mul, (hvol t ht).2]
  calc
    _ = C * t ^ (1 - β) := by
      rw [show t ^ (α / 2 + a) * (t ^ (1 / 4 - α / 2) *
            (C * t ^ (1 - a - (β + 1 / 4)))) =
          C * ((t ^ (α / 2 + a) * t ^ (1 / 4 - α / 2)) * t ^ (1 - a - (β + 1 / 4))) by ring,
        ← Real.rpow_add ht, ← Real.rpow_add ht]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht.le _)

private theorem curvedHeat_gaussian_le_heat {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (x y : Torus2) :
    d⁻¹ * Real.exp (-(c * dist x y ^ 2 / d)) ≤
      (4 * Real.pi * (1 / (2 * c))) * torusHeatKernel ((1 / (2 * c)) * d) (x - y) := by
  let b := 1 / (2 * c)
  have hb : 0 < b := by dsimp [b]; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (gaussian_le_torusHeatKernel (mul_pos hb hd) (x - y)) (by positivity : 0 ≤ 4 * Real.pi * b))
  rw [← dist_eq_norm, show -(dist x y ^ 2) / (2 * (b * d)) = -(c * dist x y ^ 2 / d) by
    dsimp [b]; field_simp]
  rw [← mul_assoc]
  have h : (4 * Real.pi * b) * (4 * Real.pi * (b * d))⁻¹ = d⁻¹ := by
    field_simp [hd.ne', hb.ne', Real.pi_ne_zero]
  rw [h]

private theorem curvedHeat_sliceLp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r L : ℝ} (hr : 0 < r) (hL : 0 < L)
    {k : Torus2 → Torus2 → E →L[ℝ] E}
    (hk : Continuous (fun z : Torus2 × Torus2 => k z.1 z.2))
    (hbound : ∀ y x, ‖k y x‖ ≤ L * torusHeatKernel r (x - y))
    (f : C(Torus2, E)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => ∫ y, k y x (f y)) p volume ≤ ENNReal.ofReal L * eLpNorm f p volume := by
  let k' (y x : Torus2) := L⁻¹ • k y x
  have hk' : Continuous (fun z : Torus2 × Torus2 => k' z.1 z.2) :=
    (continuous_const : Continuous (fun _ : Torus2 × Torus2 => L⁻¹)).smul hk
  have hkle (y x : Torus2) : ‖k' y x‖ ≤ torusHeatKernel r (x - y) := by
    dsimp only [k']
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
    exact (mul_le_mul_of_nonneg_left (hbound y x) (inv_nonneg.mpr hL.le)).trans_eq (by
      rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul])
  have hEq : (fun x => ∫ y, k y x (f y)) = L • (fun x => ∫ y, k' y x (f y)) := by
    funext x
    simp only [k', smul_apply, integral_smul, Pi.smul_apply, smul_smul,
      mul_inv_cancel₀ hL.ne', one_smul]
  rw [hEq, eLpNorm_const_smul, Real.enorm_of_nonneg hL.le]
  exact mul_le_mul' le_rfl (eLpNorm_integral_le_of_norm_le_torusHeatKernel hr hk' hkle f hp)

private theorem curvedHeat_prefix_loss_le (S : YMHSetting n 𝔤 V) {C₀ s t t₀ T : ℝ}
    (hC₀ : 0 ≤ C₀) (hs : 0 ≤ s) (htt₀ : t ≤ t₀) (ht₀T : t₀ ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {j : ℕ} (hj : j ≤ 1) :
    gronwallFactor C₀ (fun r => curvature S (B r)) s t *
      (1 + curvNorm S B (fun r => curvature S (B r)) 0 t₀ j) ^ j ≤
        gronwallPertLoss S C₀ T B 1 := by
  let F := fun r => curvature S (B r)
  calc
    _ ≤ gronwallFactor C₀ F 0 T * (1 + curvNorm S B F 0 t₀ 1) :=
      mul_le_mul' (gronwallFactor_mono_interval hC₀ F hs (htt₀.trans ht₀T)) (by
        have hF := curvNorm_mono_k S B F 0 t₀ hj
        exact (pow_le_pow_right₀ le_self_add hj).trans (by simpa using add_le_add_right hF 1))
    _ ≤ gronwallPertLoss S C₀ T B 1 := by
      rw [gronwallPertLoss, pow_one]
      exact mul_le_mul' le_rfl (add_le_add_right
        ((curvNorm_mono_interval S B F le_rfl ht₀T 1).trans
          (curvNorm_mono_k S B F 0 T (by decide))) 1)

private theorem curvedHeat_terminal_word_eq
    (act : 𝔤 →ₗ[ℝ] OneFormVal 𝔤 →ₗ[ℝ] OneFormVal 𝔤)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (q : OperatorKernel (OneFormVal 𝔤))
    (T s t : ℝ) (y x : Torus2) (w : List (Fin 2)) :
    mixedKernelRow act B q T (w.map some) [] 0 s y t x =
      covariantDerivativeKernelWord act (B t) (q s y t) w x := by
  change spaceTimeDerivativeWord (kernelTerminalAction act) B T (q s y) (w.map some) t x = _
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simp only [List.map_cons, spaceTimeDerivativeWord, covariantDerivativeKernelWord]
    rw [funext ih]
    rfl

private theorem curvedHeat_contDiffOn_covD_parameter {P E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {D : Set P} (hD : IsOpen D) {m : ℕ∞ω} {u : P → Torus2 → E}
    {A : P → Torus2 → OneFormVal 𝔤}
    (hA : ContDiffOn ℝ m (fun z : P × (Fin 2 → ℝ) => A z.1 (torusProj z.2)) (D ×ˢ univ))
    (hu : ContDiffOn ℝ (m + 1) (fun z : P × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (D ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ m (fun z : P × (Fin 2 → ℝ) => covD act (A z.1) j (u z.1) (torusProj z.2))
      (D ×ˢ univ) := by
  let X := Fin 2 → ℝ
  let v : P × X := (0, Pi.single j 1)
  have hOpen : IsOpen (D ×ˢ (univ : Set X)) := hD.prod isOpen_univ
  have hPart : ContDiffOn ℝ m (fun z : P × X => torusPartial j (u z.1) (torusProj z.2))
      (D ×ˢ univ) := by
    apply ((ContinuousLinearMap.apply ℝ E v).contDiff.comp_contDiffOn
      (hu.fderiv_of_isOpen hOpen (m := m) le_rfl)).congr
    intro z hz
    have hU := ((hu.differentiableOn (by simp) z hz).differentiableAt
      (hOpen.mem_nhds hz)).hasFDerivAt
    have hSlice := hU.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
    change HasFDerivAt (u z.1 ∘ torusProj) _ z.2 at hSlice
    rw [torusPartial_torusProj hSlice.differentiableAt, hSlice.fderiv]
    rfl
  have hAj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hA
  exact hPart.add ((act.toContinuousBilinearMap.contDiff.comp_contDiffOn hAj).clm_apply
    (hu.of_le (by simp)))

private theorem curvedHeat_continuous_terminal_rows (S : YMHSetting n 𝔤 V)
    {t T : ℝ} (htT : t ≤ T) (ht : 0 < t) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) {q : OperatorKernel (OneFormVal 𝔤)}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (w : List (Fin 2)) :
    Continuous (fun z : Ioo (0 : ℝ) t × Torus2 × Torus2 =>
      covariantDerivativeKernelWord (oneFormAct S.bracket) (B t) (q z.1 z.2.1 t) w z.2.2) := by
  let X := Fin 2 → ℝ
  let D : Set (ℝ × X) := Ioo 0 t ×ˢ univ
  let act := oneFormAct S.bracket
  let R (z : (ℝ × X) × X) : ℝ × X × ℝ × X := (z.1.1, z.1.2, t, z.2)
  have hR : ContDiff ℝ (⊤ : ℕ∞) R :=
    (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk
      (contDiff_const.prodMk contDiff_snd))
  have hA : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : (ℝ × X) × X => B t (torusProj z.2)) (D ×ˢ univ) :=
    ((contDiff_torusLift_slice (f := B) hB.1 ⟨ht.le, htT⟩).comp contDiff_snd).contDiffOn
  have hw (v : List (Fin 2)) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : (ℝ × X) × X =>
        covariantDerivativeKernelWord act (B t) (q z.1.1 (torusProj z.1.2) t) v (torusProj z.2))
      (D ×ˢ univ) := by
    induction v with
    | nil => exact hq.1.comp hR.contDiffOn (fun _ hz => ⟨hz.1.1.1, hz.1.1.2, htT⟩)
    | cons j v ih =>
      exact curvedHeat_contDiffOn_covD_parameter (kernelTerminalAction act)
        (D := D) (m := (⊤ : ℕ∞)) (A := fun _ => B t)
        (u := fun z => covariantDerivativeKernelWord act (B t) (q z.1 (torusProj z.2) t) v)
        (isOpen_Ioo.prod isOpen_univ) hA (by simpa only [ENat.coe_top_add_one] using ih) j
  apply (IsOpenQuotientMap.id.prodMap
    (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap)).continuous_comp_iff.mp
  let Q (z : Ioo (0 : ℝ) t × X × X) : (ℝ × X) × X := ((z.1, z.2.1), z.2.2)
  have hQ : Continuous Q :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)
  exact (hw w).continuousOn.comp_continuous hQ (fun z =>
    ⟨⟨z.1.property, mem_univ _⟩, mem_univ _⟩)

private theorem curvedHeat_continuous_spatialIntegral {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {t : ℝ} {k : ℝ → Torus2 → Torus2 → E →L[ℝ] F}
    (hk : Continuous (fun z : Ioo (0 : ℝ) t × Torus2 × Torus2 => k z.1 z.2.1 z.2.2))
    {f : ℝ → Torus2 → E} (hf : ContinuousOn (Function.uncurry f) (Ioo 0 t ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × Torus2 => ∫ y, k z.1 y z.2 (f z.1 y)) (Ioo 0 t ×ˢ univ) := by
  have hc : Continuous (fun z : (Ioo (0 : ℝ) t × Torus2) × Torus2 => k z.1.1 z.2 z.1.2
      (f z.1.1 z.2)) := by
    apply Continuous.clm_apply
    · exact hk.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
    · exact hf.comp_continuous
        (((continuous_subtype_val.comp continuous_fst).comp continuous_fst).prodMk continuous_snd)
        (fun z => ⟨z.1.1.property, mem_univ _⟩)
  have hI : Continuous (fun z : Ioo (0 : ℝ) t × Torus2 => ∫ y, k z.1 y z.2 (f z.1 y)) := by
    let curvedHeatTimeLocallyCompact : LocallyCompactSpace (Ioo (0 : ℝ) t) :=
      isOpen_Ioo.locallyCompactSpace
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (s := univ) hc isCompact_univ
  rw [continuousOn_iff_continuous_domRestrict]
  exact hI.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk
    (fun z => z.property.1) |>.prodMk (continuous_snd.comp continuous_subtype_val))

/-- Internal. Spatial `Lᵖ` smoothing of a curved kernel at terminal order zero or one.
The curvature norm on the prefix ending at `t₀` is controlled by the full-horizon loss. -/
theorem eventually_exists_curvedHeat_terminal_sliceLp_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ j : ℕ, j ≤ 1 → ∃ C : ℝ, 0 < C ∧
      ∀ {s t t₀ T : ℝ}, 0 < s → s < t → t ≤ t₀ → t₀ ≤ T → t - s ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
      ∀ {q : OperatorKernel (OneFormVal 𝔤)}, IsCovHeatKernelCurv S S.bracket T B q →
      ∀ (w : List (Fin 2)), w.length = j →
      ∀ (f : C(Torus2, OneFormVal 𝔤)) {p : ℝ≥0∞},
      1 ≤ p →
      eLpNorm (fun x => ∫ y, covariantDerivativeKernelWord (oneFormAct S.bracket) (B t)
        (q s y t) w x (f y)) p volume ≤
          ENNReal.ofReal (C * (t - s) ^ (-(j : ℝ) / 2)) *
            gronwallPertLoss S C₀ T B 1 * eLpNorm f p volume := by
  filter_upwards [exists_isCovHeatKernelCurv_terminalWord_gaussian S] with C₀ h
  obtain ⟨hC₀, c, hc, h⟩ := h
  intro j hj
  obtain ⟨C, hC, hG⟩ := h j
  let b := 1 / (2 * c)
  have hb : 0 < b := by dsimp [b]; positivity
  let C' := C * (4 * Real.pi * b)
  have hC' : 0 < C' := by dsimp [C']; positivity
  refine ⟨C', hC', ?_⟩
  intro s t t₀ T hs hst htt₀ ht₀T hd₁ B hB q hq w hw f p hp
  let d := t - s
  have hd : 0 < d := sub_pos.mpr hst
  have ht := hs.trans hst
  have htT := htt₀.trans ht₀T
  have hB' : IsYMFlowOn S (Ioc 0 t₀) B := by
    have hsub : Ioc (0 : ℝ) t₀ ⊆ Icc 0 T := fun _ hz => ⟨hz.1.le, hz.2.trans ht₀T⟩
    exact ⟨hB.1.mono (prod_mono_left hsub), fun r hr => hB.2 r (interior_mono hsub hr)⟩
  have hq' := IsCovHeatKernelCurv.mono_horizon S S.bracket ht₀T hq
  let M := gronwallPertLoss S C₀ T B 1
  have hMfin : M ≠ ⊤ := ne_top_of_le_ne_top
    (gronwallPertLoss_ne_top_of_isYMFlowOn S (C₀ := C₀) (ht.trans_le htT) hB)
    (gronwallPertLoss_mono_k S C₀ T B (by decide))
  have hMpos : 0 < M.toReal := ENNReal.toReal_pos
    ((zero_lt_one.trans_le ((one_le_gronwallFactor hC₀ _ 0 T).trans
      (gronwallFactor_le_gronwallPertLoss S C₀ T B 1))).ne') hMfin
  let k (y x : Torus2) :=
    covariantDerivativeKernelWord (oneFormAct S.bracket) (B t) (q s y t) w x
  let L := C' * d ^ (-(j : ℝ) / 2) * M.toReal
  have hL : 0 < L := mul_pos (mul_pos hC' (Real.rpow_pos_of_pos hd _)) hMpos
  have hk : Continuous (fun z : Torus2 × Torus2 => k z.1 z.2) :=
    (curvedHeat_continuous_terminal_rows S htT ht hB hq w).comp
      (continuous_const.prodMk continuous_id : Continuous (fun z : Torus2 × Torus2 =>
        ((⟨s, ⟨hs, hst⟩⟩ : Ioo (0 : ℝ) t), z)))
  have hbd (y x : Torus2) : ‖k y x‖ ≤ L * torusHeatKernel (b * d) (x - y) := by
    have hrow := hG hB' hq' hs hst htt₀ hd₁ w hw y x
    rw [curvedHeat_terminal_word_eq, ← ofReal_norm] at hrow
    simp only [mixedLagGaussianBound, Nat.max_zero, Nat.add_zero, Nat.cast_zero,
      neg_zero, zero_div, Real.rpow_zero, one_mul] at hrow
    have hpow : d ^ (-((j : ℝ) + 2) / 2) = d ^ (-(j : ℝ) / 2) * d⁻¹ := by
      rw [show -((j : ℝ) + 2) / 2 = -(j : ℝ) / 2 + (-1) by ring,
        Real.rpow_add hd, Real.rpow_neg_one]
    have hpoint : d ^ (-((j : ℝ) + 2) / 2) * Real.exp (-(c * dist x y ^ 2 / d)) ≤
        d ^ (-(j : ℝ) / 2) * ((4 * Real.pi * b) * torusHeatKernel (b * d) (x - y)) := by
      rw [hpow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (curvedHeat_gaussian_le_heat hc hd x y)
        (Real.rpow_nonneg hd.le _)
    have h : ENNReal.ofReal ‖k y x‖ ≤ ENNReal.ofReal C * M *
        ENNReal.ofReal (d ^ (-(j : ℝ) / 2) * ((4 * Real.pi * b) *
          torusHeatKernel (b * d) (x - y))) :=
      hrow.trans <| mul_le_mul' (by
        rw [mul_assoc]
        exact mul_le_mul' le_rfl (curvedHeat_prefix_loss_le S hC₀ hs.le htt₀ ht₀T hj))
        (ENNReal.ofReal_le_ofReal hpoint)
    have hheat := (torusHeatKernel_pos (mul_pos hb hd) (x - y)).le
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL.le hheat)).mp
    calc
      _ ≤ _ := h
      _ = _ := by
        rw [ENNReal.ofReal_mul hL.le]
        dsimp only [L]
        rw [ENNReal.ofReal_mul (mul_nonneg hC'.le (Real.rpow_nonneg hd.le _)),
          ENNReal.ofReal_toReal hMfin, ENNReal.ofReal_mul hC'.le,
          ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]
        dsimp only [C']
        rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi * b)]
        ac_rfl
  have hLp := curvedHeat_sliceLp_le (mul_pos hb hd) hL hk hbd f hp
  have hL' : ENNReal.ofReal L = ENNReal.ofReal (C' * d ^ (-(j : ℝ) / 2)) * M := by
    dsimp only [L]
    rw [ENNReal.ofReal_mul (mul_nonneg hC'.le (Real.rpow_nonneg hd.le _)),
      ENNReal.ofReal_toReal hMfin]
  rw [hL'] at hLp
  exact hLp

/-- Internal. A terminal derivative of a positive-lag curved kernel integral is the integral
of the corresponding terminal kernel word. -/
theorem curvedHeat_terminalCovD_integral_eq (S : YMHSetting n 𝔤 V) {s t T : ℝ}
    (hs : 0 < s) (hst : s < t) (htT : t ≤ T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) {q : OperatorKernel (OneFormVal 𝔤)}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (f : C(Torus2, OneFormVal 𝔤))
    (i : Fin 2) (x : Torus2) :
    covD (oneFormAct S.bracket) (B t) i (fun z => ∫ y, q s y t z (f y)) x =
      ∫ y, covariantDerivativeKernelWord (oneFormAct S.bracket) (B t) (q s y t) [i] x (f y) := by
  let act := oneFormAct S.bracket
  let F (y z : Torus2) := q s y t z (f y)
  have ht := hs.trans hst
  have hA := contDiff_torusLift_slice (f := B) hB.1 ⟨ht.le, htT⟩
  have hK (y : Torus2) : ContDiff ℝ (⊤ : ℕ∞) (q s y t ∘ torusProj) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    exact hq.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
      (fun _ => ⟨hs, hst, htT⟩)
  have hEq (y z : Torus2) :
      covariantDerivativeKernelWord act (B t) (q s y t) [i] z (f y) =
        covD act (B t) i (F y) z :=
    covariantDerivativeKernelWord_apply_of_contDiff act hA (hK y) [i] z (f y)
  have hF : Continuous (fun z : Torus2 × Torus2 => F z.1 z.2) :=
    (continuous_fundamentalSol_spatial_pair_lp (show IsFundamentalSolOn _ _ _ from hq)
      hs hst htT).clm_apply (f.continuous.comp continuous_fst)
  have hD : Continuous (fun z : Torus2 × Torus2 => covD act (B t) i (F z.1) z.2) := by
    simp_rw [← hEq]
    exact ((curvedHeat_continuous_terminal_rows S htT ht hB hq [i]).comp
      (continuous_const.prodMk continuous_id : Continuous (fun z : Torus2 × Torus2 =>
        ((⟨s, ⟨hs, hst⟩⟩ : Ioo (0 : ℝ) t), z)))).clm_apply (f.continuous.comp continuous_fst)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨D, hD'⟩ := isCompact_univ.exists_bound_of_continuousOn hD.continuousOn
  rw [show (fun y => covariantDerivativeKernelWord act (B t) (q s y t) [i] x (f y)) =
      (fun y => covD act (B t) i (F y) x) from funext fun y => hEq y x]
  have hAc := continuous_of_continuous_comp_torusProj hA.continuous
  refine covD_integral_of_dominated act (B t) hAc i F (fun _ => C) (fun _ => D)
    (integrable_const _) (integrable_const _) ?_ ?_ ?_ ?_ x
  · intro z
    exact (hF.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · intro z
    exact (hD.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · exact ae_of_all _ fun y z => ⟨hC (y, z) (mem_univ _), hD' (y, z) (mem_univ _)⟩
  · apply ae_of_all _
    intro y
    let ev : (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) →L[ℝ] OneFormVal 𝔤 :=
      ContinuousLinearMap.apply ℝ _ (f y)
    change Differentiable ℝ (ev ∘ (q s y t ∘ torusProj))
    exact (ev.contDiff.comp (hK y)).differentiable (by simp)

/-- Internal. Weighted curved Duhamel estimate for a lower-order forcing of time order `β`.
The empty word gives the values. A singleton gives the integral of the terminal derivative. -/
theorem eventually_exists_curvedHeat_terminalDuhamelLp_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {β : ℝ}, β < 3 / 4 → ∀ j : ℕ, j ≤ 1 → ∃ C : ℝ, 0 < C ∧
      ∀ {t t₀ T : ℝ}, 0 < t → t ≤ t₀ → t₀ ≤ T → t ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
      ∀ {q : OperatorKernel (OneFormVal 𝔤)}, IsCovHeatKernelCurv S S.bracket T B q →
      ∀ (w : List (Fin 2)), w.length = j → ∀ {α : ℝ}, α ∈ Icc 0 (1 / 2) →
      ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {N : ℝ}, 0 ≤ N →
      ∀ {f : ℝ → Torus2 → OneFormVal 𝔤},
      ContinuousOn (Function.uncurry f) (Ioo 0 t ×ˢ univ) →
      (∀ s ∈ Ioo 0 t, eLpNorm (f s) p volume ≤ ENNReal.ofReal (N * s ^ (-(α / 2 + β)))) →
      let row (s : ℝ) (x : Torus2) :=
        ∫ y, covariantDerivativeKernelWord (oneFormAct S.bracket) (B t) (q s y t) w x (f s y)
      (∀ᵐ x ∂(volume : Measure Torus2), IntervalIntegrable (fun s => row s x) volume 0 t) ∧
        ENNReal.ofReal (t ^ (α / 2 + (j : ℝ) / 2)) *
            eLpNorm (fun x => ∫ s in 0..t, row s x) p volume ≤
          ENNReal.ofReal (C * t ^ (1 - β)) * gronwallPertLoss S C₀ T B 1 * ENNReal.ofReal N := by
  filter_upwards [eventually_exists_curvedHeat_terminal_sliceLp_le S] with C₀ h
  intro β hβ j hj
  obtain ⟨C₁, hC₁, hslice⟩ := h j hj
  have hj' : (j : ℝ) ≤ 1 := by exact_mod_cast hj
  obtain ⟨C₂, hC₂, htime⟩ := curvedHeat_power_timeLp (a := (j : ℝ) / 2) (by linarith) hβ
  refine ⟨C₂ * C₁, mul_pos hC₂ hC₁, ?_⟩
  intro t t₀ T ht htt₀ ht₀T ht₁ B hB q hq w hw α hα p hp N hN f hf hF row
  have htT := htt₀.trans ht₀T
  let M := gronwallPertLoss S C₀ T B 1
  have hMfin : M ≠ ⊤ := ne_top_of_le_ne_top
    (gronwallPertLoss_ne_top_of_isYMFlowOn S (C₀ := C₀) (ht.trans_le htT) hB)
    (gronwallPertLoss_mono_k S C₀ T B (by decide))
  let W := ENNReal.ofReal C₁ * M * ENNReal.ofReal N
  have hW : W ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMfin)
    ENNReal.ofReal_ne_top
  have hrow : ContinuousOn (Function.uncurry row) (Ioo 0 t ×ˢ univ) :=
    curvedHeat_continuous_spatialIntegral
      (k := fun s y x => covariantDerivativeKernelWord (oneFormAct S.bracket) (B t) (q s y t) w x)
      (curvedHeat_continuous_terminal_rows S htT ht hB hq w) hf
  obtain ⟨hI, hD⟩ := htime hp hW ht hα.2 hrow fun s hs => by
    let u : C(Torus2, OneFormVal 𝔤) := ⟨f s, hf.comp_continuous
      (continuous_const.prodMk continuous_id) (fun y => ⟨hs, mem_univ y⟩)⟩
    have h := hslice hs.1 hs.2 htt₀ ht₀T (by linarith [hs.1]) hB hq w hw u hp
    calc
      _ ≤ (ENNReal.ofReal (C₁ * (t - s) ^ (-(j : ℝ) / 2)) * M) *
          ENNReal.ofReal (N * s ^ (-(α / 2 + β))) := h.trans (mul_le_mul' le_rfl (hF s hs))
      _ = _ := by
        rw [ENNReal.ofReal_mul hC₁.le, ENNReal.ofReal_mul hN,
          ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _)]
        dsimp only [W]
        rw [show -((j : ℝ) / 2) = -(j : ℝ) / 2 by ring]
        ac_rfl
  refine ⟨hI, hD.trans_eq ?_⟩
  dsimp only [W, M]
  rw [mul_assoc C₂ C₁]
  simp only [ENNReal.ofReal_mul hC₂.le, ENNReal.ofReal_mul hC₁.le]
  ac_rfl

private theorem curvedHeat_source_timeLp {κ : ℝ} (hκ : κ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {p W : ℝ≥0∞}, 1 ≤ p → W ≠ ⊤ → ∀ {t α : ℝ}, 0 < t → α ≤ 1 / 2 →
      ∀ {g : ℝ → Torus2 → E}, ContinuousOn (Function.uncurry g) (Ioo 0 t ×ˢ univ) →
      (∀ s ∈ Ioo 0 t, eLpNorm (g s) p volume ≤
        ENNReal.ofReal (s ^ (-(α / 2 + κ / 2)) / Real.sqrt (min s (t - s))) * W) →
      (∀ᵐ x ∂(volume : Measure Torus2), IntervalIntegrable (fun s => g s x) volume 0 t) ∧
        ENNReal.ofReal (t ^ (α / 2)) * eLpNorm (fun x => ∫ s in 0..t, g s x) p volume ≤
          ENNReal.ofReal (C * t ^ ((1 - κ) / 2)) * W := by
  obtain ⟨C, hC, hvol⟩ :=
    exists_sourceTimeWeight_integral_le (a := κ / 2 + 1 / 4) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ p W hp hW t α ht hα g hg hbd
  let w (s : ℝ) := t ^ (1 / 4 - α / 2) * (s ^ (-(κ / 2 + 1 / 4)) / Real.sqrt (min s (t - s)))
  have hmin : Continuous (fun s : ℝ => Real.sqrt (min s (t - s))) :=
    Real.continuous_sqrt.comp (continuous_id.min (continuous_const.sub continuous_id))
  have hpos (s : ℝ) (hs : s ∈ Ioo 0 t) : 0 < Real.sqrt (min s (t - s)) :=
    Real.sqrt_pos.mpr (lt_min hs.1 (sub_pos.mpr hs.2))
  have hnum : ContinuousOn (fun s : ℝ => s ^ (-(κ / 2 + 1 / 4))) (Ioo 0 t) :=
    continuousOn_id.rpow_const (fun _ hs => Or.inl hs.1.ne')
  have hw : ContinuousOn w (Ioo 0 t) :=
    (hnum.div hmin.continuousOn (fun s hs => (hpos s hs).ne')).const_mul _
  have hwpos (s : ℝ) (hs : s ∈ Ioo 0 t) : 0 < w s :=
    mul_pos (Real.rpow_pos_of_pos ht _) (div_pos (Real.rpow_pos_of_pos hs.1 _) (hpos s hs))
  obtain ⟨hwi, hnorm⟩ := curvedHeat_weighted_timeLp hp hW ht hw hwpos
    ((hvol t ht).1.const_mul _) hg fun s hs => (hbd s hs).trans <| mul_le_mul' (by
      apply ENNReal.ofReal_le_ofReal
      dsimp only [w]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (curvedHeat_timePower_le hα hs.1 hs.2.le) (hpos s hs).le)
      le_rfl
  refine ⟨hwi, (mul_le_mul' le_rfl hnorm).trans ?_⟩
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  dsimp only [w]
  rw [intervalIntegral.integral_const_mul]
  calc
    _ ≤ t ^ (α / 2) * (t ^ (1 / 4 - α / 2) * (C * t ^ (1 / 2 - (κ / 2 + 1 / 4)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hvol t ht).2 (Real.rpow_nonneg ht.le _))
        (Real.rpow_nonneg ht.le _)
    _ = _ := by
      rw [show t ^ (α / 2) * (t ^ (1 / 4 - α / 2) * (C * t ^ (1 / 2 - (κ / 2 + 1 / 4)))) =
        C * ((t ^ (α / 2) * t ^ (1 / 4 - α / 2)) * t ^ (1 / 2 - (κ / 2 + 1 / 4))) by ring,
        ← Real.rpow_add ht, ← Real.rpow_add ht]
      congr 2
      ring

private theorem curvedHeat_continuous_source_rows (S : YMHSetting n 𝔤 V)
    {t T : ℝ} (htT : t ≤ T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) {q : OperatorKernel (OneFormVal 𝔤)}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (i : Fin 2) :
    Continuous (fun z : Ioo (0 : ℝ) t × Torus2 × Torus2 =>
      mixedKernelRow (oneFormAct S.bracket) B q T [] [i] 0 z.1 z.2.1 t z.2.2) := by
  let X := Fin 2 → ℝ
  let D : Set (ℝ × X) := Ioo 0 t ×ˢ univ
  let A (z : ℝ × X) := B z.1
  let u (z : ℝ × X) (y : Torus2) := q z.1 y t (torusProj z.2)
  let R (z : (ℝ × X) × X) : ℝ × X × ℝ × X := (z.1.1, z.2, t, z.1.2)
  have hR : ContDiff ℝ 1 R :=
    (contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.prodMk (contDiff_const.prodMk (contDiff_snd.comp contDiff_fst)))
  have hu : ContDiffOn ℝ 1 (fun z : (ℝ × X) × X => u z.1 (torusProj z.2)) (D ×ˢ univ) :=
    (hq.1.of_le (by simp)).comp hR.contDiffOn (fun _ hz => ⟨hz.1.1.1, hz.1.1.2, htT⟩)
  have hA : ContDiffOn ℝ 0 (fun z : (ℝ × X) × X => A z.1 (torusProj z.2)) (D ×ˢ univ) :=
    (hB.1.of_le (by simp)).comp
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun _ hz => ⟨⟨hz.1.1.1.le, hz.1.1.2.le.trans htT⟩, mem_univ _⟩)
  have h := curvedHeat_contDiffOn_covD_parameter (kernelSourceAction (oneFormAct S.bracket))
    (D := D) (m := 0) (A := A) (u := u) (isOpen_Ioo.prod isOpen_univ)
    hA (by simpa only [zero_add] using hu) i
  apply (IsOpenQuotientMap.id.prodMap
    (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap)).continuous_comp_iff.mp
  let Q (z : Ioo (0 : ℝ) t × X × X) : (ℝ × X) × X := ((z.1, z.2.2), z.2.1)
  have hQ : Continuous Q :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_snd.comp continuous_snd)).prodMk
      (continuous_fst.comp continuous_snd)
  exact h.continuousOn.comp_continuous hQ (fun z =>
    ⟨⟨z.1.property, mem_univ _⟩, mem_univ _⟩)

private theorem curvedHeat_continuous_covD_slice
    (act : 𝔤 →ₗ[ℝ] OneFormVal 𝔤 →ₗ[ℝ] OneFormVal 𝔤)
    {A u : Torus2 → OneFormVal 𝔤} (hA : Continuous A)
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (i : Fin 2) : Continuous (covD act A i u) := by
  have hAi := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.comp hA
  exact (continuous_torusPartial hu i).add ((act.toContinuousBilinearMap.continuous.comp hAi)
    |>.clm_apply (continuous_of_continuous_comp_torusProj hu.continuous))

private theorem curvedHeat_source_ibp (S : YMHSetting n 𝔤 V) {s t T : ℝ}
    (hs : 0 < s) (hst : s < t) (htT : t ≤ T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) {q : OperatorKernel (OneFormVal 𝔤)}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (i : Fin 2) (x : Torus2)
    {u : Torus2 → OneFormVal 𝔤} (hu : ContDiff ℝ 1 (u ∘ torusProj)) :
    (∫ y, q s y t x (covD (oneFormAct S.bracket) (B s) i u y)) =
      -∫ y, mixedKernelRow (oneFormAct S.bracket) B q T [] [i] 0 s y t x (u y) := by
  let act := oneFormAct S.bracket
  let k (y : Torus2) := mixedKernelRow act B q T [] [i] 0 s y t x
  have hB' : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (prod_mono_left Ioc_subset_Icc_self),
      fun r hr => hB.2 r (interior_mono Ioc_subset_Icc_self hr)⟩
  have hBs := contDiff_torusLift_slice (f := B)
    (hB.1.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞)))
    ⟨hs.le, hst.le.trans htT⟩
  have huc := continuous_of_continuous_comp_torusProj hu.continuous
  have hDc := curvedHeat_continuous_covD_slice act
    (continuous_of_continuous_comp_torusProj hBs.continuous) hu i
  have hqc := (continuous_fundamentalSol_spatial_pair_lp (show IsFundamentalSolOn _ _ _ from hq)
    hs hst htT).comp (continuous_id.prodMk (continuous_const (y := x)))
  have hkc := (curvedHeat_continuous_source_rows S htT hB hq i).comp
    ((continuous_const (y := (⟨s, ⟨hs, hst⟩⟩ : Ioo (0 : ℝ) t))).prodMk
      (continuous_id.prodMk (continuous_const (y := x))))
  have hIq : Integrable (fun y => q s y t x (covD act (B s) i u y)) volume :=
    (hqc.clm_apply hDc).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hIk : Integrable (fun y => k y (u y)) volume :=
    (hkc.clm_apply huc).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hqSmooth : ContDiff ℝ 1 ((fun y => q s y t x) ∘ torusProj) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    exact (hq.1.of_le (by simp)).comp_contDiff
      (contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)))
      (fun _ => ⟨hs, hst, htT⟩)
  apply ext_inner_left ℝ
  intro v
  let adj := (ContinuousLinearMap.apply ℝ (OneFormVal 𝔤) v).comp
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
  have hAdj : ContDiff ℝ 1 ((fun y => (q s y t x).adjoint v) ∘ torusProj) :=
    adj.contDiff.comp hqSmooth
  have hibp := integral_inner_covD_eq_neg_of_skew act
    (oneFormAct_skew S.bracket S.inner_bracket_left) hBs hAdj hu i
  have heq (y : Torus2) : (k y).adjoint v =
      covD act (B s) i (fun z => (q s z t x).adjoint v) y :=
    adjoint_mixedKernelRow_sourceWord act (oneFormAct_skew S.bracket S.inner_bracket_left)
      hB'.1 hq.1 hs hst htT [i] y x v
  change (innerSL ℝ v) (∫ y, q s y t x (covD act (B s) i u y)) =
    (innerSL ℝ v) (-∫ y, k y (u y))
  rw [map_neg, ← (innerSL ℝ v).integral_comp_comm hIq, ← (innerSL ℝ v).integral_comp_comm hIk]
  have hleft (y : Torus2) : (innerSL ℝ v) (q s y t x (covD act (B s) i u y)) =
      inner ℝ ((q s y t x).adjoint v) (covD act (B s) i u y) := by
    change inner ℝ v (q s y t x (covD act (B s) i u y)) = _
    rw [ContinuousLinearMap.adjoint_inner_left]
  have hright (y : Torus2) : (innerSL ℝ v) (k y (u y)) =
      inner ℝ (covD act (B s) i (fun z => (q s z t x).adjoint v) y) (u y) := by
    change inner ℝ v (k y (u y)) = _
    rw [← ContinuousLinearMap.adjoint_inner_left, heq]
  simp_rw [hleft, hright]
  rw [hibp, neg_neg]

private theorem curvedHeat_source_sliceLp_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C : ℝ, 0 < C ∧
      ∀ {s t t₀ T : ℝ}, 0 < s → s < t → t ≤ t₀ → t₀ ≤ T → t - s ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
      ∀ {q : OperatorKernel (OneFormVal 𝔤)}, IsCovHeatKernelCurv S S.bracket T B q →
      ∀ (i : Fin 2) (f : C(Torus2, OneFormVal 𝔤)) {p : ℝ≥0∞}, 1 ≤ p →
      eLpNorm (fun x => ∫ y, mixedKernelRow (oneFormAct S.bracket) B q T [] [i] 0 s y t x (f y))
          p volume ≤
        ENNReal.ofReal (C / Real.sqrt (min s (t - s))) *
          gronwallPertLoss S C₀ T B 1 * eLpNorm f p volume := by
  filter_upwards [exists_isCovHeatKernelCurv_sourceWord_gaussian S] with C₀ h
  obtain ⟨hC₀, c, hc, h⟩ := h
  obtain ⟨C, hC, hG⟩ := h 1
  let b := 1 / (2 * c)
  have hb : 0 < b := by dsimp [b]; positivity
  let C' := C * (4 * Real.pi * b)
  have hC' : 0 < C' := by dsimp [C']; positivity
  refine ⟨C', hC', ?_⟩
  intro s t t₀ T hs hst htt₀ ht₀T hd₁ B hB q hq i f p hp
  let d := t - s
  have hd : 0 < d := sub_pos.mpr hst
  have htT := htt₀.trans ht₀T
  have hm : 0 < min s d := lt_min hs hd
  have hmin := Real.sqrt_pos.mpr hm
  have hB' : IsYMFlowOn S (Ioc 0 t₀) B := by
    have hsub : Ioc (0 : ℝ) t₀ ⊆ Icc 0 T := fun _ hz => ⟨hz.1.le, hz.2.trans ht₀T⟩
    exact ⟨hB.1.mono (prod_mono_left hsub), fun r hr => hB.2 r (interior_mono hsub hr)⟩
  have hq' := IsCovHeatKernelCurv.mono_horizon S S.bracket ht₀T hq
  let M := gronwallPertLoss S C₀ T B 1
  have hMfin : M ≠ ⊤ := ne_top_of_le_ne_top
    (gronwallPertLoss_ne_top_of_isYMFlowOn S (C₀ := C₀) (hs.trans (hst.trans_le htT)) hB)
    (gronwallPertLoss_mono_k S C₀ T B (by decide))
  have hMpos : 0 < M.toReal := ENNReal.toReal_pos
    ((zero_lt_one.trans_le ((one_le_gronwallFactor hC₀ _ 0 T).trans
      (gronwallFactor_le_gronwallPertLoss S C₀ T B 1))).ne') hMfin
  let k (y x : Torus2) := mixedKernelRow (oneFormAct S.bracket) B q T [] [i] 0 s y t x
  let L := (C' / Real.sqrt (min s d)) * M.toReal
  have hL : 0 < L := mul_pos (div_pos hC' hmin) hMpos
  have hk : Continuous (fun z : Torus2 × Torus2 => k z.1 z.2) :=
    (curvedHeat_continuous_source_rows S htT hB hq i).comp
      (continuous_const.prodMk continuous_id : Continuous (fun z : Torus2 × Torus2 =>
        ((⟨s, ⟨hs, hst⟩⟩ : Ioo (0 : ℝ) t), z)))
  have hL' : ENNReal.ofReal L = ENNReal.ofReal (C' / Real.sqrt (min s d)) * M := by
    dsimp only [L]
    rw [ENNReal.ofReal_mul (div_nonneg hC'.le hmin.le), ENNReal.ofReal_toReal hMfin]
  have hbd (y x : Torus2) : ‖k y x‖ ≤ L * torusHeatKernel (b * d) (x - y) := by
    have hrow := hG hB' hq' hs hst htt₀ hd₁ [i] rfl y x
    rw [← ofReal_norm] at hrow
    have hpoint : d⁻¹ * Real.exp (-(c * dist x y ^ 2 / d)) ≤
        (4 * Real.pi * b) * torusHeatKernel (b * d) (x - y) :=
      curvedHeat_gaussian_le_heat hc hd x y
    have hroot : (min s d) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (min s d))⁻¹ := by
      rw [Real.rpow_neg hm.le, Real.sqrt_eq_rpow]
    have hkEq : k y x = mixedKernelRow (oneFormAct S.bracket) B q t₀ [] [i] 0 s y t x := rfl
    have hrow' : ENNReal.ofReal ‖k y x‖ ≤ ENNReal.ofReal C *
        (gronwallFactor C₀ (fun r => curvature S (B r)) s t *
          (1 + curvNorm S B (fun r => curvature S (B r)) 0 t₀ 1) ^ 1) *
        ENNReal.ofReal ((Real.sqrt (min s d))⁻¹ *
          (d⁻¹ * Real.exp (-(c * dist x y ^ 2 / d)))) := by
      simpa only [hkEq, mixedLagGaussianBound, Nat.zero_max, Nat.zero_add, Nat.cast_one,
        Nat.cast_zero, zero_add, show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, neg_div,
        ← (show d = t - s from rfl), hroot, mul_assoc] using hrow
    have hheat := (torusHeatKernel_pos (mul_pos hb hd) (x - y)).le
    have hinv := inv_nonneg.mpr hmin.le
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL.le hheat)).mp
    calc
      _ ≤ ENNReal.ofReal C * M * ENNReal.ofReal ((Real.sqrt (min s d))⁻¹ *
          ((4 * Real.pi * b) * torusHeatKernel (b * d) (x - y))) :=
        hrow'.trans (mul_le_mul' (mul_le_mul' le_rfl
          (curvedHeat_prefix_loss_le S hC₀ hs.le htt₀ ht₀T (j := 1) le_rfl))
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpoint hinv)))
      _ = _ := by
        rw [ENNReal.ofReal_mul hL.le, hL', div_eq_mul_inv,
          ENNReal.ofReal_mul hC'.le, ENNReal.ofReal_mul hinv]
        dsimp only [C']
        rw [ENNReal.ofReal_mul hC.le]
        simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi * b)]
        ac_rfl
  have hLp := curvedHeat_sliceLp_le (mul_pos hb hd) hL hk hbd f hp
  rwa [hL'] at hLp

/-- Internal. Weighted curved Duhamel bound for a covariant source divergence in direction
`i`, with the derivative transferred to the kernel using covariant integration by parts. -/
theorem eventually_exists_curvedHeat_sourceDuhamelLp_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ : ℝ}, κ < 1 / 2 → ∃ C : ℝ, 0 < C ∧
      ∀ {t t₀ T : ℝ}, 0 < t → t ≤ t₀ → t₀ ≤ T → t ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
      ∀ {q : OperatorKernel (OneFormVal 𝔤)}, IsCovHeatKernelCurv S S.bracket T B q →
      ∀ (i : Fin 2) {α : ℝ}, α ∈ Icc 0 (1 / 2) →
      ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {N : ℝ}, 0 ≤ N →
      ∀ {f : ℝ → Torus2 → OneFormVal 𝔤},
      ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
        (Ioo 0 t ×ˢ univ) →
      (∀ s ∈ Ioo 0 t, eLpNorm (f s) p volume ≤
        ENNReal.ofReal (N * s ^ (-(α / 2 + κ / 2)))) →
      let row (s : ℝ) (x : Torus2) :=
        ∫ y, q s y t x (covD (oneFormAct S.bracket) (B s) i (f s) y)
      (∀ᵐ x ∂(volume : Measure Torus2), IntervalIntegrable (fun s => row s x) volume 0 t) ∧
        ENNReal.ofReal (t ^ (α / 2)) * eLpNorm (fun x => ∫ s in 0..t, row s x) p volume ≤
          ENNReal.ofReal (C * t ^ ((1 - κ) / 2)) *
            gronwallPertLoss S C₀ T B 1 * ENNReal.ofReal N := by
  filter_upwards [curvedHeat_source_sliceLp_le S] with C₀ h
  intro κ hκ
  obtain ⟨C₂, hC₂, htime⟩ := curvedHeat_source_timeLp hκ
  obtain ⟨C₁, hC₁, hslice⟩ := h
  refine ⟨C₂ * C₁, mul_pos hC₂ hC₁, ?_⟩
  intro t t₀ T ht htt₀ ht₀T ht₁ B hB q hq i α hα p hp N hN f hf hF row
  have htT := htt₀.trans ht₀T
  let M := gronwallPertLoss S C₀ T B 1
  have hMfin : M ≠ ⊤ := ne_top_of_le_ne_top
    (gronwallPertLoss_ne_top_of_isYMFlowOn S (C₀ := C₀) (ht.trans_le htT) hB)
    (gronwallPertLoss_mono_k S C₀ T B (by decide))
  let W := ENNReal.ofReal C₁ * M * ENNReal.ofReal N
  have hW : W ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMfin)
    ENNReal.ofReal_ne_top
  let k (s : ℝ) (y x : Torus2) := mixedKernelRow (oneFormAct S.bracket) B q T [] [i] 0 s y t x
  let g (s : ℝ) (x : Torus2) := ∫ y, k s y x (f s y)
  have hf' : ContinuousOn (Function.uncurry f) (Ioo 0 t ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_torusLift_slab hf.continuousOn).comp
      ((continuous_fst.comp continuous_subtype_val).subtype_mk
        (fun z => z.property.1) |>.prodMk (continuous_snd.comp continuous_subtype_val))
  have hg : ContinuousOn (Function.uncurry g) (Ioo 0 t ×ˢ univ) :=
    curvedHeat_continuous_spatialIntegral (k := k)
      (curvedHeat_continuous_source_rows S htT hB hq i) hf'
  obtain ⟨hI, hD⟩ := htime hp hW ht hα.2 hg fun s hs => by
    let u : C(Torus2, OneFormVal 𝔤) := ⟨f s, hf'.comp_continuous
      (continuous_const.prodMk continuous_id) (fun y => ⟨hs, mem_univ y⟩)⟩
    have h := hslice hs.1 hs.2 htt₀ ht₀T (by linarith [hs.1]) hB hq i u hp
    calc
      _ ≤ (ENNReal.ofReal (C₁ / Real.sqrt (min s (t - s))) * M) *
          ENNReal.ofReal (N * s ^ (-(α / 2 + κ / 2))) := h.trans (mul_le_mul' le_rfl (hF s hs))
      _ = _ := by
        simp only [W, div_eq_mul_inv, ENNReal.ofReal_mul hC₁.le, ENNReal.ofReal_mul hN,
          ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _)]
        ac_rfl
  have heq (x : Torus2) : (fun s => row s x) =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 t)]
      fun s => -g s x := (ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
    curvedHeat_source_ibp S hs.1 hs.2 htT hB hq i x (contDiff_torusLift_slice hf hs)
  refine ⟨?_, ?_⟩
  · filter_upwards [hI] with x hx
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le] at hx ⊢
    exact hx.neg.congr (heq x).symm
  · have hEq : (fun x => ∫ s in 0..t, row s x) = fun x => -(∫ s in 0..t, g s x) := by
      funext x
      rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le ht.le,
        intervalIntegral.integral_of_le ht.le, ← restrict_Ioo_eq_restrict_Ioc]
      exact integral_congr_ae (heq x)
    rw [hEq, show (fun x => -(∫ s in 0..t, g s x)) = -(fun x => ∫ s in 0..t, g s x) from rfl,
      eLpNorm_neg]
    refine hD.trans_eq ?_
    dsimp only [W, M]
    rw [mul_assoc C₂ C₁]
    simp only [ENNReal.ofReal_mul hC₂.le, ENNReal.ofReal_mul hC₁.le]
    ac_rfl

/-- Internal. Weighted curved Duhamel bound for the sum of the two source divergence
directions, with a single curvature loss for both. -/
theorem eventually_exists_curvedHeat_divergenceDuhamelLp_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ : ℝ}, κ < 1 / 2 → ∃ C : ℝ, 0 < C ∧
      ∀ {t t₀ T : ℝ}, 0 < t → t ≤ t₀ → t₀ ≤ T → t ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
      ∀ {q : OperatorKernel (OneFormVal 𝔤)}, IsCovHeatKernelCurv S S.bracket T B q →
      ∀ {α : ℝ}, α ∈ Icc 0 (1 / 2) → ∀ {p : ℝ≥0∞}, 1 ≤ p →
      ∀ {N : Fin 2 → ℝ}, (∀ i, 0 ≤ N i) → ∀ {f : Fin 2 → ℝ → Torus2 → OneFormVal 𝔤},
      (∀ i, ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => f i z.1 (torusProj z.2))
        (Ioo 0 t ×ˢ univ)) →
      (∀ i, ∀ s ∈ Ioo 0 t, eLpNorm (f i s) p volume ≤
        ENNReal.ofReal (N i * s ^ (-(α / 2 + κ / 2)))) →
      let row (s : ℝ) (x : Torus2) :=
        ∫ y, q s y t x (∑ i : Fin 2, covD (oneFormAct S.bracket) (B s) i (f i s) y)
      (∀ᵐ x ∂(volume : Measure Torus2), IntervalIntegrable (fun s => row s x) volume 0 t) ∧
        ENNReal.ofReal (t ^ (α / 2)) * eLpNorm (fun x => ∫ s in 0..t, row s x) p volume ≤
          ENNReal.ofReal (C * t ^ ((1 - κ) / 2)) *
            gronwallPertLoss S C₀ T B 1 * ENNReal.ofReal (N 0 + N 1) := by
  filter_upwards [eventually_exists_curvedHeat_sourceDuhamelLp_le S] with C₀ h
  intro κ hκ
  obtain ⟨C, hC, hdir⟩ := h hκ
  refine ⟨C, hC, ?_⟩
  intro t t₀ T ht htt₀ ht₀T ht₁ B hB q hq α hα p hp N hN f hf hF row
  let act := oneFormAct S.bracket
  let J (i : Fin 2) (s : ℝ) (x : Torus2) := ∫ y, q s y t x (covD act (B s) i (f i s) y)
  let U (i : Fin 2) (x : Torus2) := ∫ s in 0..t, J i s x
  have hd (i : Fin 2) := hdir ht htt₀ ht₀T ht₁ hB hq i hα hp (hN i) (hf i) (hF i)
  have hEq (x : Torus2) : EqOn (row · x) (fun s => J 0 s x + J 1 s x) (Ioo 0 t) := by
    intro s hs
    have hA := contDiff_torusLift_slice (f := B)
      (hB.1.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞)))
      ⟨hs.1.le, hs.2.le.trans (htt₀.trans ht₀T)⟩
    have hqC : Continuous (fun y => q s y t x) :=
      (continuous_fundamentalSol_spatial_pair_lp (show IsFundamentalSolOn _ _ _ from hq)
        hs.1 hs.2 (htt₀.trans ht₀T)).comp (continuous_id.prodMk continuous_const)
    have hI (i : Fin 2) : Integrable (fun y => q s y t x (covD act (B s) i (f i s) y)) volume := by
      have hfs := contDiff_torusLift_slice (hf i) hs
      have hD := curvedHeat_continuous_covD_slice act
        (continuous_of_continuous_comp_torusProj hA.continuous) hfs i
      exact (hqC.clm_apply hD).integrable_of_hasCompactSupport (.of_compactSpace _)
    change (∫ y, q s y t x (∑ i : Fin 2, covD act (B s) i (f i s) y)) = _
    simp only [Fin.sum_univ_two, map_add]
    exact integral_add (hI 0) (hI 1)
  have hU : (fun x => ∫ s in 0..t, row s x) =ᵐ[(volume : Measure Torus2)] U 0 + U 1 := by
    filter_upwards [(hd 0).1, (hd 1).1] with x h₀ h₁
    exact (intervalIntegral.integral_congr_Ioo_of_le ht.le (hEq x)).trans
      (intervalIntegral.integral_add h₀ h₁)
  refine ⟨?_, ?_⟩
  · filter_upwards [(hd 0).1, (hd 1).1] with x h₀ h₁
    apply (h₀.add h₁).congr_uIoo
    rw [uIoo_of_le ht.le]
    exact (hEq x).symm
  · rw [eLpNorm_congr_ae hU]
    apply (mul_le_mul' le_rfl (eLpNorm_add_le hp)).trans
    rw [mul_add, ENNReal.ofReal_add (hN 0) (hN 1), mul_add]
    exact add_le_add (hd 0).2 (hd 1).2

end YangMillsGlobal.Proofs

end
