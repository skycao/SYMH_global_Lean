/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Stochastic.JumpKernel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.CurvaturePropagationKernelPairing
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.Stochastic.RefinedFluctuations
import YangMillsGlobal.Stochastic.RefinedUhBound
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-!
# Section 10 estimates for L² Duhamel forcing

Internal helpers for issue #107, from `Yang-Mills_Global.tex` L12522–12527.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem integrableOn_sq_jumpTimeWeight {p s m : ℝ} (hp : 0 < p) (hms : m ≤ s) :
    IntegrableOn (fun t => ((s - t) ^ (1 / p - 1 / 2)) ^ (2 : ℕ)) (Ioc 0 m) := by
  have he : -1 < 2 / p - 1 := by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hp]
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := s - 0) (b := s - m) he)
    |>.comp_sub_left s
  have hi' : IntegrableOn (fun t => (s - t) ^ (2 / p - 1)) (Ioc 0 m) := by
    simpa only [sub_sub_cancel] using hi.1
  refine hi'.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
  change (s - t) ^ (2 / p - 1) = ((s - t) ^ (1 / p - 1 / 2)) ^ (2 : ℕ)
  rw [← Real.rpow_mul_natCast (sub_nonneg.mpr (ht.2.trans hms))]
  congr 1
  push_cast
  ring

/-- Internal (L12429–12434 and L12522–12527). The continuous-forcing
post-jump estimate on a possibly singular pre-jump flow. Follow
`exists_integral_norm_rpow_duhamel_jumpKernel_le`, using
`norm_jumpKernel_le_of_Ioc` and `intervalIntegral.integral_mono_interval` with
the supplied integrable curvature supremum. Apply the existing spatial
smoothing estimate, time Hölder and the interval-integral Minkowski bound. -/
theorem exists_integral_norm_rpow_duhamel_jumpKernel_le_of_Ioc (p : ℝ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {a σ s : ℝ}
      {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤}
      {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {h : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc a σ) Bm → IsYMFlowOn S (Icc σ (a + 2)) Bp →
      IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) volume a σ →
      IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm →
      IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp →
      (∀ t ∈ Ioc σ (a + 2), ∀ x z,
        Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z))) →
      (∀ r ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
        Q r y t x = ∫ z, (Kp t x z).comp (qm (r - a) y (σ - a) z)) →
      a < σ → σ < s → s ≤ a + 2 →
      ContinuousOn (fun z : ℝ × Torus2 => h z.1 z.2) (Icc a σ ×ˢ univ) →
        (∫ x, ‖∫ r in a..σ, ∫ y, Q r y s x (h r y)‖ ^ p) ≤
          (C * Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
              ((∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
                ∫ r in σ..s, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖)) *
            (σ - a) ^ (1 / p)) ^ p *
          (∫ r in a..σ, ∫ y, ‖h r y‖ ^ 2) ^ (p / 2) := by
  obtain ⟨C, hC, hSpatial⟩ := exists_integral_norm_rpow_integral_le_of_norm_le_mul_torusHeatKernel
  have hp₀ : 0 < p := by linarith
  refine ⟨C * Real.sqrt (p / 2), mul_pos hC (Real.sqrt_pos.2 (by positivity)), ?_⟩
  intro S a σ s Bm Bp qm qp Kp Q h hBm hBp hCurv hqm hqp hKp hQ haσ hσs hs₂ hh
  let m := σ - a
  let μ := volume.restrict (Ioc (0 : ℝ) m)
  let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
  let M (r : ℝ) := ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖
  let P (r : ℝ) := ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖
  let G := Real.exp (L * ((∫ r in a..σ, M r) + ∫ r in σ..s, P r))
  let F (t : ℝ) (x : Torus2) := ∫ y, Q (a + t) y s x (h (a + t) y)
  let E₂ (t : ℝ) := ∫ y, ‖h (a + t) y‖ ^ 2
  let g (t : ℝ) := Real.sqrt (E₂ t)
  let w (t : ℝ) := (m - t) ^ (1 / p - 1 / 2)
  let N (t : ℝ) := (∫ x, ‖F t x‖ ^ p) ^ (1 / p)
  have hm : 0 ≤ m := sub_nonneg.mpr haσ.le
  have hs : s ∈ Ioc σ (a + 2) := ⟨hσs, hs₂⟩
  have hG : 0 < G := Real.exp_pos _
  have hShift (t : ℝ) (ht : t ∈ Ioo 0 m) : a + t ∈ Ioo a σ :=
    ⟨by linarith [ht.1], by dsimp [m] at ht; linarith [ht.2]⟩
  have hh' : ContinuousOn (fun z : ℝ × Torus2 => h (a + z.1) z.2) (Icc 0 m ×ˢ univ) := by
    apply hh.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
    intro z hz
    change (a + z.1, z.2) ∈ Icc a σ ×ˢ univ
    exact ⟨⟨by linarith [hz.1.1], by dsimp [m] at hz; linarith [hz.1.2]⟩, hz.2⟩
  have hBp' : IsYMFlowOn S (Icc 0 (a + 2 - σ)) (fun t => Bp (σ + t)) :=
    (hBp.comp_const_add σ).mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hKc : Continuous (fun z : Torus2 × Torus2 => Kp s z.1 z.2) := by
    have hK' (b : ℝ) (hb : b ∈ Ioc 0 (a + 2 - σ)) (x z : Torus2) :
        Tendsto (fun r => qp r z b x) (𝓝[>] 0) (𝓝 (Kp (σ + b) x z)) := by
      simpa only [add_sub_cancel_left] using
        hKp (σ + b) ⟨by linarith [hb.1], by linarith [hb.2]⟩ x z
    simpa only [add_sub_cancel] using continuous_of_tendsto_isCovHeatKernelCurv_sourceSlice
      S hBp' hqp hK' (sub_pos.mpr hσs) (sub_le_sub_right hs₂ σ)
  have hPre : ContinuousOn (fun z : (ℝ × Torus2) × Torus2 => qm z.1.1 z.2 m z.1.2)
      ((Ioo 0 m ×ˢ univ) ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_fundamentalSol_terminal_slice hqm (le_refl m)).comp
      (f := fun z : ((Ioo (0 : ℝ) m ×ˢ (univ : Set Torus2)) ×ˢ (univ : Set Torus2)) =>
        (⟨z.val.1.1, z.property.1.1⟩, z.val.2, z.val.1.2)) (by fun_prop)
  have hQc : ContinuousOn (fun z : (ℝ × Torus2) × Torus2 => Q (a + z.1.1) z.2 s z.1.2)
      ((Ioo 0 m ×ˢ univ) ×ˢ univ) := by
    refine (continuousOn_integral_of_compact_support (μ := (volume : Measure Torus2)) (k := univ)
      (f := fun (z : (ℝ × Torus2) × Torus2) v => (Kp s z.1.2 v).comp (qm z.1.1 z.2 m v))
      isCompact_univ ?_ (by simp)).congr ?_
    · exact (hKc.comp (((continuous_snd.comp continuous_fst).comp continuous_fst).prodMk
          continuous_snd)).continuousOn.clm_comp
        (hPre.comp ((((continuous_fst.comp continuous_fst).comp continuous_fst).prodMk
          continuous_snd).prodMk (continuous_snd.comp continuous_fst)).continuousOn
          (fun z hz => ⟨⟨hz.1.1.1, trivial⟩, trivial⟩))
    · intro z hz
      simpa only [add_sub_cancel_left] using hQ _ (hShift _ hz.1.1) z.2 s hs z.1.2
  have hFc : ContinuousOn (Function.uncurry F) (Ioo 0 m ×ˢ univ) := by
    apply continuousOn_integral_of_compact_support isCompact_univ _ (by simp)
    exact hQc.clm_apply (hh'.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun z hz => ⟨Ioo_subset_Icc_self hz.1.1, trivial⟩))
  have hμ : μ = volume.restrict (Ioo 0 m) := (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm
  have hF : AEStronglyMeasurable (Function.uncurry F) (μ.prod volume) := by
    rw [hμ, Measure.restrict_prod_eq_prod_univ]
    exact hFc.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have hGood : ∀ᵐ t ∂μ, t ∈ Ioo 0 m := hμ ▸ ae_restrict_mem measurableSet_Ioo
  have hslice : ∀ᵐ t ∂μ, Integrable (fun x => ‖F t x‖ ^ p) := hGood.mono fun t ht => by
    have hc := hFc.comp_continuous ((continuous_const (y := t)).prodMk continuous_id)
      (fun x => ⟨ht, mem_univ x⟩)
    exact ((Real.continuous_rpow_const hp₀.le).comp hc.norm).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hE : ContinuousOn E₂ (Icc 0 m) :=
    continuousOn_integral_of_compact_support isCompact_univ (hh'.norm.pow 2) (by simp)
  have hE₀ (t : ℝ) : 0 ≤ E₂ t := integral_nonneg fun _ => sq_nonneg _
  have hgSq (t : ℝ) : g t ^ 2 = E₂ t := Real.sq_sqrt (hE₀ t)
  have hEInt : Integrable E₂ μ := (hE.intervalIntegrable_of_Icc hm).1
  have hg₂ : Integrable (fun t => g t ^ 2) μ := by
    rwa [show (fun t => g t ^ 2) = E₂ from funext hgSq]
  have hw₂ : Integrable (fun t => w t ^ 2) μ := integrableOn_sq_jumpTimeWeight hp₀ (le_refl m)
  have hw₀ : ∀ᵐ t ∂μ, 0 ≤ w t := hGood.mono fun _ ht =>
    Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _
  have hwMeas : AEStronglyMeasurable w μ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hw₂.aestronglyMeasurable).congr
      (hw₀.mono fun _ ht => Real.sqrt_sq ht)
  have hgMeas : AEStronglyMeasurable g μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hEInt.aestronglyMeasurable
  have hwg : Integrable (fun t => w t * g t) μ :=
    memLp_one_iff_integrable.1
      (((memLp_two_iff_integrable_sq hwMeas).2 hw₂).mul
        ((memLp_two_iff_integrable_sq hgMeas).2 hg₂))
  have hN₀ (t : ℝ) : 0 ≤ N t :=
    Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _
  have hNMeas : AEStronglyMeasurable N μ :=
    (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p)).comp_aestronglyMeasurable
      ((Real.continuous_rpow_const hp₀.le).comp_aestronglyMeasurable hF.norm).integral_prod_right'
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hCG : 0 ≤ C * G := mul_nonneg hC.le hG.le
  have hbound (t : ℝ) (ht : t ∈ Ioo 0 m) : N t ≤ C * G * (w t * g t) := by
    have hr := hShift t ht
    have hlag := sub_pos.mpr (hr.2.trans hσs)
    have hGrow : (∫ r in a + t..σ, M r) ≤ ∫ r in a..σ, M r :=
      intervalIntegral.integral_mono_interval hr.1.le hr.2.le le_rfl
        (ae_of_all _ fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hCurv
    have hdom (x y : Torus2) : ‖Q (a + t) y s x‖ ≤ G * torusHeatKernel (s - (a + t)) (x - y) :=
      (norm_jumpKernel_le_of_Ioc S hBm hBp hqm hqp hKp hQ hr hs y x).trans
        (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add hGrow le_rfl) hL))
          (torusHeatKernel_pos hlag _).le)
    have hk := (continuous_jumpKernel_field S hBp hqm hqp hKp hQ hr hs).1.comp continuous_swap
    have hht : Continuous (h (a + t)) :=
      hh'.comp_continuous ((continuous_const (y := t)).prodMk continuous_id)
        (fun y => ⟨Ioo_subset_Icc_self ht, mem_univ y⟩)
    have hLp : MemLp (h (a + t)) 2 :=
      (memLp_two_iff_integrable_sq_norm hht.aestronglyMeasurable).2
        ((hht.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    have hsp := hSpatial p hp hlag (by linarith [hr.1] : s - (a + t) ≤ 2) hG.le hk hdom hLp
    have hExp : 1 / p - 1 / 2 ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hp₀).2 (by linarith))
    have hwle : (s - (a + t)) ^ (1 / p - 1 / 2) ≤ w t :=
      Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht.2) (by dsimp [m]; linarith) hExp
    have hCGw : 0 ≤ C * G * w t := mul_nonneg hCG (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
    have hsp' : (∫ x, ‖F t x‖ ^ p) ≤ (C * G * w t) ^ p * E₂ t ^ (p / 2) :=
      hsp.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (mul_nonneg hCG (Real.rpow_nonneg hlag.le _))
          (mul_le_mul_of_nonneg_left hwle hCG) hp₀.le)
        (Real.rpow_nonneg (hE₀ t) _))
    have hb := Real.rpow_le_rpow
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) hsp' (by positivity : 0 ≤ 1 / p)
    rw [Real.mul_rpow (Real.rpow_nonneg hCGw _) (Real.rpow_nonneg (hE₀ t) _),
      ← Real.rpow_mul hCGw, mul_one_div_cancel hp₀.ne',
      Real.rpow_one, ← Real.rpow_mul (hE₀ t),
      show p / 2 * (1 / p) = 1 / 2 by field_simp, ← Real.sqrt_eq_rpow] at hb
    exact (show N t ≤ C * G * w t * g t from hb).trans_eq (mul_assoc _ _ _)
  have hmajor := hwg.const_mul (C * G)
  have hNInt : Integrable N μ := hmajor.mono' hNMeas
    (hGood.mono fun t ht => by simpa only [Real.norm_of_nonneg (hN₀ t)] using hbound t ht)
  have hMink := integral_norm_rpow_intervalIntegral_le (by linarith : 1 ≤ p) hm hF hslice hNInt
  have hTime := intervalIntegral_rpow_sub_mul_le_sqrt hp hm (le_refl m) (g := g)
    (ae_of_all μ fun t => Real.sqrt_nonneg (E₂ t)) hg₂
  let U := ∫ x, ‖∫ t in (0 : ℝ)..m, F t x‖ ^ p
  let W := ∫ t in (0 : ℝ)..m, E₂ t
  let D := (C * Real.sqrt (p / 2)) * G * m ^ (1 / p)
  have hFinal : U ^ (1 / p) ≤ D * Real.sqrt W := calc
    _ ≤ ∫ t in (0 : ℝ)..m, N t := hMink
    _ ≤ C * G * ∫ t in (0 : ℝ)..m, w t * g t := by
      simp only [intervalIntegral.integral_of_le hm, ← integral_const_mul]
      exact integral_mono_ae hNInt hmajor (hGood.mono hbound)
    _ ≤ C * G * (Real.sqrt (p / 2) * m ^ (1 / p) * Real.sqrt W) := by
      simp only [hgSq] at hTime
      exact mul_le_mul_of_nonneg_left hTime (by positivity)
    _ = _ := by dsimp only [D]; ring
  have hU : 0 ≤ U := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hW : 0 ≤ W := intervalIntegral.integral_nonneg hm (fun t _ => hE₀ t)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hpFinal := Real.rpow_le_rpow (Real.rpow_nonneg hU _) hFinal hp₀.le
  rw [← Real.rpow_mul hU, one_div_mul_cancel hp₀.ne', Real.rpow_one,
    Real.mul_rpow hD (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hW,
    show 1 / 2 * p = p / 2 by ring] at hpFinal
  have hDuhamel (x : Torus2) :
      (∫ t in (0 : ℝ)..m, F t x) = (∫ r in a..σ, ∫ y, Q r y s x (h r y)) := by
    simpa only [F, m, add_zero, add_sub_cancel] using
      (intervalIntegral.integral_comp_add_left (a := 0) (b := m)
        (fun r => ∫ y, Q r y s x (h r y)) a)
  have hEnergy : W = (∫ r in a..σ, ∫ y, ‖h r y‖ ^ 2) := by
    simpa only [W, E₂, m, add_zero, add_sub_cancel] using
      (intervalIntegral.integral_comp_add_left (a := 0) (b := m)
        (fun r => ∫ y, ‖h r y‖ ^ 2) a)
  simpa only [U, hDuhamel, hEnergy, D, G, L, M, P, m] using hpFinal

/-- Internal (L12488–12491 and L12522–12527). For a.e. input time the
spatial forcing belongs to L² by the Tonelli argument of
`ae_memLp_two_section_of_memLp_prod`, hence to
L¹ on the finite torus. Each positive-gap spatial kernel is continuous and
bounded on the torus. No bound at the initial face is needed. -/
theorem ae_integrable_duhamel_kernel_slice_of_memLp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b σ : ℝ} (hbσ : b ≤ σ)
    {k : ℝ → Torus2 → Torus2 → E →L[ℝ] E}
    (hk : ∀ r ∈ Ioo a b, ∀ x, Continuous (fun y => k r y x))
    {h : ℝ → Torus2 → E}
    (hh : MemLp (Function.uncurry h) 2 ((volume.restrict (Ioc a σ)).prod volume)) :
    ∀ x, ∀ᵐ r ∂(volume.restrict (Ioo a b)), Integrable (fun y => k r y x (h r y)) := by
  have hs : Ioo a b ⊆ Ioc a σ := fun _ hr => ⟨hr.1, hr.2.le.trans hbσ⟩
  have hSq := (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh
  intro x
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hSq.prod_right_ae,
    ae_restrict_of_ae_restrict_of_subset hs hh.aestronglyMeasurable.prodMk_left,
    ae_restrict_mem measurableSet_Ioo] with r hrSq hrMeas hr
  have hLp : MemLp (h r) 2 := (memLp_two_iff_integrable_sq_norm hrMeas).2 hrSq
  have hK := hk r hr x
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  refine ((hLp.integrable (by norm_num)).norm.const_mul M).mono'
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hK.aestronglyMeasurable.prodMk hrMeas)) ?_
  exact ae_of_all _ fun y => ((k r y x).le_opNorm (h r y)).trans
    (mul_le_mul_of_nonneg_right (hM y (mem_univ y)) (norm_nonneg _))

/-- Joint measurability in the order `((r, y), x)`, with the forcing on the first factor. -/
private theorem aestronglyMeasurable_duhamel_kernel_integrand
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {k : ℝ → Torus2 → Torus2 → E →L[ℝ] E}
    (hk : ContinuousOn (fun z : (ℝ × Torus2) × Torus2 => k z.1.1 z.2 z.1.2)
      ((Ioo a b ×ˢ univ) ×ˢ univ))
    {h : ℝ → Torus2 → E}
    (hh : AEStronglyMeasurable (Function.uncurry h)
      ((volume.restrict (Ioo a b)).prod volume)) :
    AEStronglyMeasurable (fun z : (ℝ × Torus2) × Torus2 => k z.1.1 z.1.2 z.2 (h z.1.1 z.1.2))
      (((volume.restrict (Ioo a b)).prod volume).prod volume) := by
  have hSwap : Continuous (fun z : (ℝ × Torus2) × Torus2 => ((z.1.1, z.2), z.1.2)) :=
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
      (continuous_snd.comp continuous_fst)
  have hKc : ContinuousOn (fun z : (ℝ × Torus2) × Torus2 => k z.1.1 z.1.2 z.2)
      ((Ioo a b ×ˢ univ) ×ˢ univ) :=
    hk.comp' hSwap.continuousOn (fun _ hz => ⟨⟨hz.1.1, trivial⟩, trivial⟩)
  have hK : AEStronglyMeasurable (fun z : (ℝ × Torus2) × Torus2 => k z.1.1 z.1.2 z.2)
      (((volume.restrict (Ioo a b)).prod volume).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ]
    exact hKc.aestronglyMeasurable
      ((measurableSet_Ioo.prod MeasurableSet.univ).prod MeasurableSet.univ)
  exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    (hK.prodMk hh.comp_fst)

/-- The heat kernel has mass one in the output variable, giving a joint L¹ bound. -/
private theorem lintegral_norm_duhamel_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b s G : ℝ} (hbs : b ≤ s) (hG : 0 ≤ G)
    {k : ℝ → Torus2 → Torus2 → E →L[ℝ] E}
    (hdom : ∀ r ∈ Ioo a b, ∀ y x, ‖k r y x‖ ≤ G * torusHeatKernel (s - r) (x - y))
    {h : ℝ → Torus2 → E}
    (hh : AEStronglyMeasurable (Function.uncurry h)
      ((volume.restrict (Ioo a b)).prod volume))
    (hK : AEStronglyMeasurable
      (fun z : (ℝ × Torus2) × Torus2 => k z.1.1 z.1.2 z.2 (h z.1.1 z.1.2))
      (((volume.restrict (Ioo a b)).prod volume).prod volume)) :
    (∫⁻ z : (ℝ × Torus2) × Torus2, ‖k z.1.1 z.1.2 z.2 (h z.1.1 z.1.2)‖ₑ
      ∂(((volume.restrict (Ioo a b)).prod volume).prod volume)) ≤
      ENNReal.ofReal G *
        (∫⁻ z : ℝ × Torus2, ‖h z.1 z.2‖ₑ ∂((volume.restrict (Ioo a b)).prod volume)) := by
  rw [lintegral_prod _ hK.enorm]
  calc
    _ ≤ ∫⁻ z : ℝ × Torus2, ENNReal.ofReal G * ‖h z.1 z.2‖ₑ
        ∂((volume.restrict (Ioo a b)).prod volume) := by
      apply lintegral_mono_ae
      have hmem : ∀ᵐ z : ℝ × Torus2 ∂((volume.restrict (Ioo a b)).prod volume),
          z.1 ∈ Ioo a b :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [hmem] with z hz
      have hlag := sub_pos.mpr (hz.2.trans_le hbs)
      have hheat : (∫⁻ x : Torus2, ENNReal.ofReal (torusHeatKernel (s - z.1) x)) = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((continuous_torusHeatKernel hlag).integrable_of_hasCompactSupport (.of_compactSpace _))
          (ae_of_all _ fun x => (torusHeatKernel_pos hlag x).le),
          integral_torusHeatKernel hlag, ENNReal.ofReal_one]
      calc
        _ ≤ ∫⁻ x : Torus2, ENNReal.ofReal (torusHeatKernel (s - z.1) (x - z.2)) *
            (ENNReal.ofReal G * ‖h z.1 z.2‖ₑ) := by
          apply lintegral_mono
          intro x
          change ‖k z.1 z.2 x (h z.1 z.2)‖ₑ ≤
            ENNReal.ofReal (torusHeatKernel (s - z.1) (x - z.2)) *
              (ENNReal.ofReal G * ‖h z.1 z.2‖ₑ)
          rw [← ofReal_norm (k z.1 z.2 x (h z.1 z.2)), ← ofReal_norm (h z.1 z.2),
            ← ENNReal.ofReal_mul hG, ← ENNReal.ofReal_mul (torusHeatKernel_pos hlag _).le]
          apply ENNReal.ofReal_le_ofReal
          rw [← mul_assoc, mul_comm (torusHeatKernel _ _) G]
          exact ((k z.1 z.2 x).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hdom z.1 hz z.2 x) (norm_nonneg _))
        _ = _ := by
          rw [lintegral_mul_const' _ (fun x => ENNReal.ofReal (torusHeatKernel (s - z.1) (x - z.2)))
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top),
            lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (torusHeatKernel (s - z.1) x))
              z.2, hheat, one_mul]
    _ = _ := lintegral_const_mul'' _ hh.enorm

/-- Internal (L12488–12491 and L12522–12527). Gaussian domination gives an
integrable majorant in the joint variables for L² input. Use heat mass one,
`MeasureTheory.lintegral_prod`, `integrable_prod_iff`, and the a.e. spatial
sections to conclude time integrability for a.e. output point. The kernel
need only be continuous on the open integration slab. -/
theorem ae_intervalIntegrable_duhamel_kernel_of_memLp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b s σ G : ℝ} (hab : a < b) (hbs : b ≤ s) (hbσ : b ≤ σ) (hG : 0 ≤ G)
    {k : ℝ → Torus2 → Torus2 → E →L[ℝ] E}
    (hk : ContinuousOn (fun z : (ℝ × Torus2) × Torus2 => k z.1.1 z.2 z.1.2)
      ((Ioo a b ×ˢ univ) ×ˢ univ))
    (hdom : ∀ r ∈ Ioo a b, ∀ y x, ‖k r y x‖ ≤ G * torusHeatKernel (s - r) (x - y))
    {h : ℝ → Torus2 → E}
    (hh : MemLp (Function.uncurry h) 2 ((volume.restrict (Ioc a σ)).prod volume)) :
    ∀ᵐ x, IntervalIntegrable (fun r => ∫ y, k r y x (h r y)) volume a b := by
  have hs : Ioo a b ⊆ Ioc a σ := fun _ hr => ⟨hr.1, hr.2.le.trans hbσ⟩
  have hOpen := hh.mono_measure (Measure.prod_mono (Measure.restrict_mono hs le_rfl) le_rfl)
  have hhInt := hOpen.integrable (by norm_num)
  have hK := aestronglyMeasurable_duhamel_kernel_integrand hk hOpen.aestronglyMeasurable
  have hInt : Integrable
      (fun z : (ℝ × Torus2) × Torus2 => k z.1.1 z.1.2 z.2 (h z.1.1 z.1.2))
      (((volume.restrict (Ioo a b)).prod volume).prod volume) :=
    ⟨hK, (lintegral_norm_duhamel_le hbs hG hdom hOpen.aestronglyMeasurable hK).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hhInt.hasFiniteIntegral)⟩
  filter_upwards [hInt.swap.prod_right_ae] with x hx
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hx.integral_prod_left

/-- Joint measurability gives measurability of the two integrals. The heat kernel's
mass in the output variable gives the L¹ bound. -/
private theorem l2c_duhamel_measurable_and_eLpNorm_one_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b s G : ℝ} (hab : a < b) (hbs : b ≤ s) (hG : 0 ≤ G)
    {k : ℝ → Torus2 → Torus2 → E →L[ℝ] E}
    (hk : ContinuousOn (fun z : (ℝ × Torus2) × Torus2 => k z.1.1 z.2 z.1.2)
      ((Ioo a b ×ˢ univ) ×ˢ univ))
    (hdom : ∀ r ∈ Ioo a b, ∀ y x, ‖k r y x‖ ≤ G * torusHeatKernel (s - r) (x - y))
    {f : ℝ → Torus2 → E}
    (hf : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Ioo a b)).prod volume)) :
    AEStronglyMeasurable (fun x => ∫ r in a..b, ∫ y, k r y x (f r y)) volume ∧
      eLpNorm (fun x => ∫ r in a..b, ∫ y, k r y x (f r y)) 1 volume ≤
        ENNReal.ofReal G * eLpNorm (Function.uncurry f) 1
          ((volume.restrict (Ioo a b)).prod volume) := by
  let ν : Measure ℝ := volume.restrict (Ioo a b)
  let τ : Measure Torus2 := volume
  let Φ (z : Torus2 × (ℝ × Torus2)) := k z.2.1 z.2.2 z.1 (f z.2.1 z.2.2)
  have hJoint := aestronglyMeasurable_duhamel_kernel_integrand hk hf
  have hΦ : AEStronglyMeasurable Φ (τ.prod (ν.prod τ)) :=
    hJoint.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
  have hAssoc := hΦ.comp_quasiMeasurePreserving
    (measurePreserving_prodAssoc τ ν τ).quasiMeasurePreserving
  have hU : AEStronglyMeasurable (fun x => ∫ r, ∫ y, k r y x (f r y) ∂τ ∂ν) τ :=
    hAssoc.integral_prod_right'.integral_prod_right'
  simp_rw [intervalIntegral.integral_of_le hab.le,
    ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
  refine ⟨hU, ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm hU, eLpNorm_one_eq_lintegral_enorm hf]
  calc
    _ ≤ ∫⁻ x, ∫⁻ z, ‖Φ (x, z)‖ₑ ∂(ν.prod τ) ∂τ := by
      apply lintegral_mono_ae
      filter_upwards [hΦ.prodMk_left] with x hx
      rw [lintegral_prod _ hx.enorm]
      exact (enorm_integral_le_lintegral_enorm _).trans
        (lintegral_mono fun _ => enorm_integral_le_lintegral_enorm _)
    _ = ∫⁻ z, ∫⁻ x, ‖Φ (x, z)‖ₑ ∂τ ∂(ν.prod τ) :=
      lintegral_lintegral_swap hΦ.enorm
    _ = ∫⁻ z : (ℝ × Torus2) × Torus2, ‖Φ (z.2, z.1)‖ₑ ∂((ν.prod τ).prod τ) :=
      (lintegral_prod _ hJoint.enorm).symm
    _ ≤ _ := lintegral_norm_duhamel_le hbs hG hdom hf hJoint

/-- Internal (L12522–12527). Transfer the real continuous-test estimate
to arbitrary L² forcing. Use `MemLp.exists_boundedContinuous_eLpNorm_sub_le`
on the finite slab product, linearity on the a.e. integrability set, and
Gaussian domination with mass one for L¹ convergence of the outputs. Pass
to an a.e. convergent subsequence and use
`Lp.eLpNorm_lim_le_liminf_eLpNorm`. Continuous-test outputs are measurable
and bounded by heat mass one and the sup norm of the test. This justifies
turning their real integrals into Lᵖ bounds. -/
theorem eLpNorm_duhamel_kernel_le_of_continuous_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b s σ G C p : ℝ} (hab : a < b) (hbs : b ≤ s) (hbσ : b ≤ σ)
    (hG : 0 ≤ G) (hC : 0 ≤ C) (hp : 2 ≤ p)
    {k : ℝ → Torus2 → Torus2 → E →L[ℝ] E}
    (hk : ContinuousOn (fun z : (ℝ × Torus2) × Torus2 => k z.1.1 z.2 z.1.2)
      ((Ioo a b ×ˢ univ) ×ˢ univ))
    (hdom : ∀ r ∈ Ioo a b, ∀ y x, ‖k r y x‖ ≤ G * torusHeatKernel (s - r) (x - y))
    (hcont : ∀ f : ℝ → Torus2 → E,
      Continuous (Function.uncurry f) →
      (∫ x, ‖∫ r in a..b, ∫ y, k r y x (f r y)‖ ^ p) ≤
        (C * G * (b - a) ^ (1 / p)) ^ p * (∫ r in a..σ, ∫ y, ‖f r y‖ ^ 2) ^ (p / 2))
    {h : ℝ → Torus2 → E}
    (hh : MemLp (Function.uncurry h) 2 ((volume.restrict (Ioc a σ)).prod volume)) :
    ENNReal.ofReal ((b - a) ^ (-(1 / p))) *
        eLpNorm (fun x => ∫ r in a..b, ∫ y, k r y x (h r y)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C * G) *
        eLpNorm (Function.uncurry h) 2 ((volume.restrict (Ioc a σ)).prod volume) := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let μ := (volume.restrict (Ioc a σ)).prod (volume : Measure Torus2)
  let μb := (volume.restrict (Ioo a b)).prod (volume : Measure Torus2)
  let U (f : ℝ → Torus2 → E) (x : Torus2) := ∫ r in a..b, ∫ y, k r y x (f r y)
  have hμb : μb ≤ μ :=
    Measure.prod_mono
      (Measure.restrict_mono_set volume fun _ hr => ⟨hr.1, hr.2.le.trans hbσ⟩) le_rfl
  have hU {f : ℝ → Torus2 → E} (hf : MemLp (Function.uncurry f) 2 μ) :
      AEStronglyMeasurable (U f) volume ∧
        eLpNorm (U f) 1 volume ≤ ENNReal.ofReal G * eLpNorm (Function.uncurry f) 1 μ :=
    let hs := l2c_duhamel_measurable_and_eLpNorm_one_le hab hbs hG hk hdom
      (hf.aestronglyMeasurable.mono_measure hμb)
    ⟨hs.1, hs.2.trans (mul_le_mul_right (eLpNorm_mono_measure _ hμb) _)⟩
  have hkSlice (r : ℝ) (hr : r ∈ Ioo a b) (x : Torus2) :
      Continuous (fun y => k r y x) :=
    hk.comp_continuous ((continuous_const (y := (r, x))).prodMk continuous_id)
      (fun _ => ⟨⟨hr, trivial⟩, trivial⟩)
  have hsub {f g : ℝ → Torus2 → E} (hf : MemLp (Function.uncurry f) 2 μ)
      (hg : MemLp (Function.uncurry g) 2 μ) : U (f - g) =ᵐ[volume] U f - U g := by
    filter_upwards [ae_intervalIntegrable_duhamel_kernel_of_memLp hab hbs hbσ hG hk hdom hf,
      ae_intervalIntegrable_duhamel_kernel_of_memLp hab hbs hbσ hG hk hdom hg] with x hfx hgx
    change U (f - g) x = U f x - U g x
    rw [← intervalIntegral.integral_sub hfx hgx]
    simp only [U, intervalIntegral.integral_of_le hab.le,
      ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
    apply integral_congr_ae
    filter_upwards [ae_integrable_duhamel_kernel_slice_of_memLp hbσ hkSlice hf x,
      ae_integrable_duhamel_kernel_slice_of_memLp hbσ hkSlice hg x] with r hfr hgr
    simpa only [Pi.sub_apply, map_sub] using integral_sub hfr hgr
  have hp0 : 0 < p := by linarith
  let A := C * G * (b - a) ^ (1 / p)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have htest (F : BoundedContinuousFunction (ℝ × Torus2) E) (hF : MemLp F 2 μ) :
      eLpNorm (U (fun r y => F (r, y))) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal A * eLpNorm F 2 μ := by
    let f (r : ℝ) (y : Torus2) := F (r, y)
    -- The heat mass in the input variable makes the continuous-test output bounded.
    have hUf : MemLp (U f) (ENNReal.ofReal p) volume := by
      refine MemLp.of_bound (hU (f := f) hF).1 (G * ‖F‖ * (b - a)) (ae_of_all _ fun x => ?_)
      have hrow (r : ℝ) (hr : r ∈ Ioo a b) : ‖∫ y, k r y x (f r y)‖ ≤ G * ‖F‖ := by
        have ht := sub_pos.mpr (hr.2.trans_le hbs)
        have hK := (continuous_torusHeatKernel ht).comp
          ((continuous_const (y := x)).sub continuous_id)
        calc
          _ ≤ ∫ y, (G * ‖F‖) * torusHeatKernel (s - r) (x - y) := by
            apply norm_integral_le_of_norm_le
              ((hK.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _))
            refine ae_of_all _ fun y => ((k r y x).le_opNorm _).trans ?_
            rw [mul_right_comm]
            exact mul_le_mul (hdom r hr y x) (F.norm_coe_le_norm (r, y))
              (norm_nonneg _) (mul_nonneg hG (torusHeatKernel_pos ht _).le)
          _ = _ := by
            have heven (y : Torus2) : torusHeatKernel (s - r) (x - y) =
                torusHeatKernel (s - r) (y - x) := by
              rw [← neg_sub y x, torusHeatKernel_neg ht]
            simp_rw [integral_const_mul, heven]
            rw [integral_sub_right_eq_self (μ := volume) (torusHeatKernel (s - r)) x,
              integral_torusHeatKernel ht, mul_one]
      simp only [U, intervalIntegral.integral_of_le hab.le,
        ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
      simpa [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] using
        norm_integral_le_of_norm_le_const (μ := (volume : Measure ℝ).restrict (Ioo a b))
          ((ae_restrict_mem measurableSet_Ioo).mono hrow)
    have hsq := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
    have hinput : (∫ z, ‖F z‖ ^ (2 : ℝ) ∂μ) = ∫ r in a..σ, ∫ y, ‖f r y‖ ^ 2 := by
      simp only [Real.rpow_two, intervalIntegral.integral_of_le (hab.le.trans hbσ)]
      exact integral_prod _ hsq
    have hn := hcont f F.continuous
    change (∫ x, ‖U f x‖ ^ p) ≤ A ^ p * (∫ r in a..σ, ∫ y, ‖f r y‖ ^ 2) ^ (p / 2) at hn
    have hnonneg : 0 ≤ ∫ r in a..σ, ∫ y, ‖f r y‖ ^ 2 :=
      intervalIntegral.integral_nonneg (hab.le.trans hbσ)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    change eLpNorm (U f) _ _ ≤ _
    rw [hUf.eLpNorm_eq_integral_rpow_norm (by positivity) ENNReal.ofReal_ne_top,
      hF.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofNat, hinput, ← ENNReal.ofReal_mul hA]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (A ^ p * (∫ r in a..σ, ∫ y, ‖f r y‖ ^ 2) ^ (p / 2)) ^ p⁻¹ :=
        Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hn (by positivity)
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hA,
          ← Real.rpow_mul hnonneg, mul_inv_cancel₀ hp0.ne', Real.rpow_one]
        congr 1
        congr 1
        field_simp
  let δ (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / ((j : ℝ) + 1))
  have hδ (j : ℕ) : δ j ≠ 0 := by dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose F hFdist hF using fun j => hh.exists_boundedContinuous_eLpNorm_sub_le
    ENNReal.ofNat_ne_top (hδ j)
  let f (j : ℕ) (r : ℝ) (y : Torus2) := F j (r, y)
  have hf (j : ℕ) : MemLp (Function.uncurry (f j)) 2 μ := hF j
  let M : ℝ≥0∞ := μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hM : M ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg
    · norm_num
    · exact measure_ne_top _ _
  have hdist (j : ℕ) : eLpNorm (U (f j) - U h) 1 volume ≤ ENNReal.ofReal G * (δ j * M) := by
    rw [eLpNorm_sub_comm _ (U h), ← eLpNorm_congr_ae (hsub hh (hf j))]
    refine (hU (f := h - f j) (hh.sub (hf j))).2.trans (mul_le_mul_right ?_ _)
    exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
      (hh.sub (hf j)).aestronglyMeasurable).trans (mul_le_mul_left (hFdist j) M)
  have hconv : Tendsto (fun j => eLpNorm (U (f j) - U h) 1 volume) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun _ => zero_le) hdist
    simpa only [zero_mul, mul_zero] using
      ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const hδlim (Or.inr hM))
        (Or.inr ENNReal.ofReal_ne_top : 0 * M ≠ 0 ∨ ENNReal.ofReal G ≠ ⊤)
  -- Use an a.e. convergent subsequence of the outputs to pass the Lᵖ estimate to the limit.
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hconv).exists_seq_tendsto_ae
  have hbound (j : ℕ) : eLpNorm (U (f j)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal A * (eLpNorm (Function.uncurry h) 2 μ + δ j) := by
    refine (htest (F j) (hF j)).trans (mul_le_mul_right ?_ _)
    calc
      _ = eLpNorm (Function.uncurry h + -(Function.uncurry h - ⇑(F j))) 2 μ := by
        congr 1
        abel
      _ ≤ _ := (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
        (by rw [eLpNorm_neg]; exact add_le_add_right (hFdist j) _)
  have hlim : Tendsto (fun j => ENNReal.ofReal A *
      (eLpNorm (Function.uncurry h) 2 μ + δ (ns j))) atTop
      (𝓝 (ENNReal.ofReal A * eLpNorm (Function.uncurry h) 2 μ)) := by
    simpa only [add_zero, Function.comp_apply] using
      ENNReal.Tendsto.const_mul (tendsto_const_nhds.add (hδlim.comp hns.tendsto_atTop))
        (Or.inr ENNReal.ofReal_ne_top : _ ∨ ENNReal.ofReal A ≠ ⊤)
  have hfinal := (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun j => (hU (hf (ns j))).1) (U h) (hU hh).1 hae
      (p := ENNReal.ofReal p)).trans
    ((liminf_le_liminf (Eventually.of_forall fun j => hbound (ns j))).trans_eq hlim.liminf_eq)
  change _ * eLpNorm (U h) _ _ ≤ ENNReal.ofReal (C * G) * eLpNorm (Function.uncurry h) 2 μ
  have hscale : ENNReal.ofReal ((b - a) ^ (-(1 / p))) * ENNReal.ofReal A =
      ENNReal.ofReal (C * G) := by
    rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg (sub_nonneg.mpr hab.le)]
    dsimp only [A]
    rw [mul_comm (C * G) _, ← mul_assoc,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos (sub_pos.mpr hab) (1 / p)).ne', one_mul]
  simpa only [← mul_assoc, hscale] using mul_le_mul_right hfinal
    (ENNReal.ofReal ((b - a) ^ (-(1 / p))))

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (L12522–12527). Tonelli on the restricted product identifies
the frozen iterated mass with the squared joint L² norm. -/
theorem memLp_and_eLpNorm_two_eq_one_of_iterated_lintegral
    {a σ : ℝ} {h : ℝ → Torus2 → OneFormVal 𝔤}
    (hh : AEStronglyMeasurable (fun z : ℝ × Torus2 => h z.1 z.2)
      ((volume.restrict (Ioc a σ)).prod volume))
    (hmass : (∫⁻ r in Ioc a σ, ∫⁻ y, ‖h r y‖ₑ ^ 2) = 1) :
    MemLp (Function.uncurry h) 2 ((volume.restrict (Ioc a σ)).prod volume) ∧
      eLpNorm (Function.uncurry h) 2 ((volume.restrict (Ioc a σ)).prod volume) = 1 := by
  have hmass' :
      (∫⁻ z, ‖h z.1 z.2‖ₑ ^ (2 : ℕ) ∂((volume.restrict (Ioc a σ)).prod volume)) = 1 := by
    rw [lintegral_prod _ (hh.enorm.pow_const 2)]
    exact hmass
  have hnorm :
      eLpNorm (Function.uncurry h) 2 ((volume.restrict (Ioc a σ)).prod volume) = 1 := by
    change eLpNorm (fun z : ℝ × Torus2 => h z.1 z.2) 2 _ = 1
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞)) (by norm_num) (by simp) hh]
    norm_num [ENNReal.rpow_natCast, hmass']
  exact ⟨lt_of_eq_of_lt hnorm ENNReal.one_lt_top, hnorm⟩

private theorem continuousOn_curvatureKernel_terminal
    {S : YMHSetting n 𝔤 V} {B : ℝ → Torus2 → OneFormVal 𝔤} {a s T : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hs : s - a ≤ T) :
    ContinuousOn (fun z : (ℝ × Torus2) × Torus2 => q (z.1.1 - a) z.2 (s - a) z.1.2)
      ((Ioo a s ×ˢ univ) ×ˢ univ) := by
  let P : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ) → (ℝ × Torus2) × Torus2 :=
    Prod.map (Prod.map id torusProj) torusProj
  have hP : IsOpenQuotientMap P :=
    (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).prodMap
      torusProj_isOpenQuotientMap
  rw [continuousOn_iff_continuous_domRestrict]
  apply (hP.restrictPreimage ((Ioo a s ×ˢ univ) ×ˢ univ)).continuous_comp_iff.mp
  let R (z : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ)) :
      ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) := (z.1.1 - a, z.2, s - a, z.1.2)
  have hR : Continuous R := ((continuous_fst.comp continuous_fst).sub continuous_const).prodMk
    (continuous_snd.prodMk (continuous_const.prodMk (continuous_snd.comp continuous_fst)))
  exact hq.1.continuousOn.comp_continuous (hR.comp continuous_subtype_val)
    (fun z => ⟨sub_pos.mpr z.property.1.1.1, sub_lt_sub_right z.property.1.1.2 a, hs⟩)

private theorem continuousOn_jumpKernel_terminal
    (S : YMHSetting n 𝔤 V) {a σ s : ℝ}
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤}
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    (hQ : ∀ r ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q r y t x = ∫ z, (Kp t x z).comp (qm (r - a) y (σ - a) z))
    (hs : s ∈ Ioc σ (a + 2)) :
    ContinuousOn (fun z : (ℝ × Torus2) × Torus2 => Q z.1.1 z.2 s z.1.2)
      ((Ioo a σ ×ˢ univ) ×ˢ univ) := by
  have hBp' : IsYMFlowOn S (Icc 0 (a + 2 - σ)) (fun t => Bp (σ + t)) :=
    (hBp.comp_const_add σ).mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hKc : Continuous (fun z : Torus2 × Torus2 => Kp s z.1 z.2) := by
    have hK' (b : ℝ) (hb : b ∈ Ioc 0 (a + 2 - σ)) (x z : Torus2) :
        Tendsto (fun r => qp r z b x) (𝓝[>] 0) (𝓝 (Kp (σ + b) x z)) := by
      simpa only [add_sub_cancel_left] using
        hKp (σ + b) ⟨by linarith [hb.1], by linarith [hb.2]⟩ x z
    simpa only [add_sub_cancel] using continuous_of_tendsto_isCovHeatKernelCurv_sourceSlice
      S hBp' hqp hK' (sub_pos.mpr hs.1) (sub_le_sub_right hs.2 σ)
  have hPre := continuousOn_curvatureKernel_terminal hqm (le_refl (σ - a))
  refine (continuousOn_integral_of_compact_support (μ := (volume : Measure Torus2)) (k := univ)
    (f := fun (z : (ℝ × Torus2) × Torus2) v =>
      (Kp s z.1.2 v).comp (qm (z.1.1 - a) z.2 (σ - a) v))
    isCompact_univ ?_ (by simp)).congr ?_
  · exact (hKc.comp (((continuous_snd.comp continuous_fst).comp continuous_fst).prodMk
      continuous_snd)).continuousOn.clm_comp
      (hPre.comp ((((continuous_fst.comp continuous_fst).comp continuous_fst).prodMk
        continuous_snd).prodMk (continuous_snd.comp continuous_fst)).continuousOn
        (fun z hz => ⟨⟨hz.1.1.1, trivial⟩, trivial⟩))
  · exact fun z hz => hQ z.1.1 hz.1.1 z.2 s hs z.1.2

private theorem intervalIntegral_add_left_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (a b : ℝ) :
    (∫ r in (0 : ℝ)..b - a, f (a + r)) = ∫ r in a..b, f r := by
  simpa only [add_zero, add_sub_cancel] using
    (intervalIntegral.integral_comp_add_left (a := 0) (b := b - a) f a)

/-- Internal (L12429–12434 and L12522–12527). Assemble the continuous
estimates and the L² extension on each terminal slice. Before the jump,
restrict the translated kernel to horizon `s - a`. After the jump, use
`exists_jumpKernel_data` and the propagation formula with
`exists_integral_norm_rpow_duhamel_jumpKernel_le_of_Ioc`. The common
Gronwall bound comes from `ofReal_exp_jump_le_gronwallFactor`. -/
theorem exists_eLpNorm_duhamel_jump_le_of_memLp (S : YMHSetting n 𝔤 V) (p : ℝ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a σ t κ : ℝ}
      {B Bm : ℝ → Torus2 → OneFormVal 𝔤}
      {qm Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {h : ℝ → Torus2 → OneFormVal 𝔤},
      a < σ → t ≤ a + 2 →
      IsYMFlowOn S (Ioc a σ) Bm → (∀ r ∈ Ioo a σ, Bm r = B r) →
      IsYMFlowOn S (Icc σ (a + 2)) B →
      twoFormL1LinfNorm (fun r => curvature S (B r)) a t ≠ ⊤ →
      IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm →
      0 < κ → κ ≤ 2 →
      (∀ r ∈ Ioo a σ, ∀ y v, ∃ u₀ : TestDual (OneFormVal 𝔤),
        IsRepresentedBy u₀ (fun z => qm (r - a) y (σ - a) z v) ∧
        IsCovHeatPropagationCurv S S.bracket κ (a + 2 - σ) (fun τ => B (σ + τ)) u₀
          (fun τ x => Q r y (σ + τ) x v)) →
      MemLp (Function.uncurry h) 2 ((volume.restrict (Ioc a σ)).prod volume) →
      ∀ s ∈ Ioc a t,
        let b := min s σ
        let k := fun r y x => if s ≤ σ then qm (r - a) y (s - a) x else Q r y s x
        (∀ x, ∀ᵐ r ∂(volume.restrict (Ioo a b)), Integrable (fun y => k r y x (h r y))) ∧
        (∀ᵐ x, IntervalIntegrable (fun r => ∫ y, k r y x (h r y)) volume a b) ∧
        ENNReal.ofReal ((b - a) ^ (-(1 / p))) *
            eLpNorm (fun x => ∫ r in a..b, ∫ y, k r y x (h r y)) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C *
            gronwallFactor (2 * ‖S.bracket.toContinuousBilinearMap‖)
              (fun r => curvature S (B r)) a t *
            eLpNorm (Function.uncurry h) 2 ((volume.restrict (Ioc a σ)).prod volume) := by
  obtain ⟨Cm, hCm, hpre⟩ := exists_integral_norm_rpow_duhamel_isCovHeatKernelCurv_le
    (n := n) (𝔤 := 𝔤) (V := V) p hp
  obtain ⟨Cp, hCp, hpost⟩ := exists_integral_norm_rpow_duhamel_jumpKernel_le_of_Ioc
    (n := n) (𝔤 := 𝔤) (V := V) p hp
  refine ⟨max Cm Cp, hCm.trans_le (le_max_left _ _), ?_⟩
  intro a σ t κ B Bm qm Q h haσ ht hBm hBmB hB hH hqm hκ hκ₂ hprop hh s hs
  let c := 2 * ‖S.bracket.toContinuousBilinearMap‖
  let F := fun r => curvature S (B r)
  let Fm := fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖
  let Fp := fun r => ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have finish {b G C : ℝ} (hab : a < b) (hbs : b ≤ s) (hbσ : b ≤ σ)
      (hG : 0 ≤ G) (hC : 0 ≤ C) (hCmax : C ≤ max Cm Cp)
      (hGr : ENNReal.ofReal G ≤ gronwallFactor c F a t)
      {k : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      (hk : ContinuousOn (fun z : (ℝ × Torus2) × Torus2 => k z.1.1 z.2 z.1.2)
        ((Ioo a b ×ˢ univ) ×ˢ univ))
      (hdom : ∀ r ∈ Ioo a b, ∀ y x, ‖k r y x‖ ≤ G * torusHeatKernel (s - r) (x - y))
      (hcont : ∀ f : ℝ → Torus2 → OneFormVal 𝔤, Continuous (Function.uncurry f) →
        (∫ x, ‖∫ r in a..b, ∫ y, k r y x (f r y)‖ ^ p) ≤
          (C * G * (b - a) ^ (1 / p)) ^ p *
            (∫ r in a..σ, ∫ y, ‖f r y‖ ^ 2) ^ (p / 2)) :
      (∀ x, ∀ᵐ r ∂(volume.restrict (Ioo a b)), Integrable (fun y => k r y x (h r y))) ∧
      (∀ᵐ x, IntervalIntegrable (fun r => ∫ y, k r y x (h r y)) volume a b) ∧
      ENNReal.ofReal ((b - a) ^ (-(1 / p))) *
          eLpNorm (fun x => ∫ r in a..b, ∫ y, k r y x (h r y)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (max Cm Cp) * gronwallFactor c F a t *
          eLpNorm (Function.uncurry h) 2 ((volume.restrict (Ioc a σ)).prod volume) := by
    refine ⟨ae_integrable_duhamel_kernel_slice_of_memLp hbσ (fun r hr x => ?_) hh,
      ae_intervalIntegrable_duhamel_kernel_of_memLp hab hbs hbσ hG hk hdom hh, ?_⟩
    · exact hk.comp_continuous ((continuous_const (y := (r, x))).prodMk continuous_id)
        (fun _ => ⟨⟨hr, trivial⟩, trivial⟩)
    · refine (eLpNorm_duhamel_kernel_le_of_continuous_bound
        hab hbs hbσ hG hC hp hk hdom hcont hh).trans ?_
      rw [ENNReal.ofReal_mul hC]
      exact mul_le_mul_of_nonneg_right (mul_le_mul' (ENNReal.ofReal_le_ofReal hCmax) hGr) zero_le
  by_cases hss : s ≤ σ
  · let G := Real.exp (c * ∫ r in a..s, Fm r)
    have hBmS : IsYMFlowOn S (Ioc a s) Bm := hBm.mono fun _ hr => ⟨hr.1, hr.2.trans hss⟩
    have hint : IntervalIntegrable Fm volume a s :=
      intervalIntegrable_iSup_curvature01_of_twoFormL1LinfNorm_ne_top S hs.1.le hs.2 hBmS
        (fun r hr => hBmB r ⟨hr.1, hr.2.trans_le hss⟩) hH
    have hBm' : IsYMFlowOn S (Ioc 0 (s - a)) (fun r => Bm (a + r)) :=
      (hBmS.comp_const_add a).mono fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hqm' := IsCovHeatKernelCurv.mono_horizon S S.bracket (sub_le_sub_right hss a) hqm
    have hint' : IntervalIntegrable (fun r => Fm (a + r)) volume 0 (s - a) := by
      simpa only [sub_self] using hint.comp_add_left a
    have hGr : ENNReal.ofReal G ≤ gronwallFactor c F a t := by
      simpa only [G, Fm, F, intervalIntegral.integral_same, add_zero] using
        ofReal_exp_jump_le_gronwallFactor S hc hs.1.le le_rfl hs.2
          (fun r hr => hBmB r ⟨hr.1, hr.2.trans_le hss⟩)
    have hk := continuousOn_curvatureKernel_terminal hqm' (le_refl (s - a))
    simp only [min_eq_left hss, ite_eq_left hss]
    refine finish hs.1 le_rfl hss (Real.exp_pos _).le hCm.le (le_max_left _ _) hGr hk ?_ ?_
    · intro r hr y x
      have hlag := sub_pos.mpr hr.2
      have hqbound := Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hBm' hqm'
        (sub_pos.mpr hr.1) (sub_lt_sub_right hr.2 a) le_rfl y x
      change _ ≤ Real.exp (c * ∫ u in (r - a)..(s - a), Fm (a + u)) *
        torusHeatKernel ((s - a) - (r - a)) (x - y) at hqbound
      rw [intervalIntegral.integral_comp_add_left, add_sub_cancel, add_sub_cancel,
        sub_sub_sub_cancel_right] at hqbound
      refine hqbound.trans (mul_le_mul_of_nonneg_right ?_ (torusHeatKernel_pos hlag _).le)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval hr.1.le hr.2.le le_rfl
          (ae_of_all _ fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hint) hc)
    · intro f hf
      let f' := fun r y => f (a + r) y
      have hf' : Continuous (Function.uncurry f') :=
        hf.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)
      have htest := hpre S hBm' hqm' (by linarith [hs.2] : s - a ≤ 2)
        hint' (sub_pos.mpr haσ) (sub_pos.mpr hs.1) le_rfl hf'.continuousOn
      have hinner (x : Torus2) :
          (∫ r in (0 : ℝ)..s - a, ∫ y, qm r y (s - a) x (f' r y)) =
            ∫ r in a..s, ∫ y, qm (r - a) y (s - a) x (f r y) := by
        simpa only [f', add_sub_cancel_left] using
          intervalIntegral_add_left_zero (fun r => ∫ y, qm (r - a) y (s - a) x (f r y)) a s
      rw [min_eq_left (sub_le_sub_right hss a)] at htest
      simpa only [hinner, f', Fm, G, c,
        intervalIntegral_add_left_zero (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) a s,
        intervalIntegral_add_left_zero (fun r => ∫ y, ‖f r y‖ ^ 2) a σ] using htest
  · have hσs : σ < s := lt_of_not_ge hss
    have hs₂ := hs.2.trans ht
    have hs' : s ∈ Ioc σ (a + 2) := ⟨hσs, hs₂⟩
    have hint : IntervalIntegrable Fm volume a σ :=
      intervalIntegrable_iSup_curvature01_of_twoFormL1LinfNorm_ne_top S haσ.le
        (hσs.le.trans hs.2) hBm hBmB hH
    obtain ⟨qp, hqp, Kp, hKp⟩ := exists_jumpKernel_data S (hσs.trans_le hs₂) hB
    have hQ := jumpKernel_eq_integral_comp_of_isCovHeatPropagationCurv S hB hqm hqp hKp hκ hκ₂ hprop
    let G := Real.exp (c * ((∫ r in a..σ, Fm r) + ∫ r in σ..s, Fp r))
    have hGr : ENNReal.ofReal G ≤ gronwallFactor c F a t :=
      ofReal_exp_jump_le_gronwallFactor S hc haσ.le hσs.le hs.2 hBmB
    have hk := continuousOn_jumpKernel_terminal S hB hqm hqp hKp hQ hs'
    simp only [min_eq_right hσs.le, ite_eq_right hss]
    refine finish haσ hσs.le le_rfl (Real.exp_pos _).le hCp.le (le_max_right _ _) hGr hk ?_ ?_
    · intro r hr y x
      have hlag := sub_pos.mpr (hr.2.trans hσs)
      refine (norm_jumpKernel_le_of_Ioc S hBm hB hqm hqp hKp hQ hr hs' y x).trans
        (mul_le_mul_of_nonneg_right ?_ (torusHeatKernel_pos hlag _).le)
      have hmono : (∫ u in r..σ, Fm u) ≤ ∫ u in a..σ, Fm u :=
        intervalIntegral.integral_mono_interval hr.1.le hr.2.le le_rfl
          (ae_of_all _ fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hint
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add hmono le_rfl) hc)
    · intro f hf
      exact hpost S hBm hB hint hqm hqp hKp hQ haσ hσs hs₂ hf.continuousOn

end YangMillsGlobal

end
