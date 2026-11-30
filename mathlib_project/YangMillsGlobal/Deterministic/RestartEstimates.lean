/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import YangMillsGlobal.Deterministic.System
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Setting.TorusProj
public import YangMillsGlobal.Heat.CovariantGradientLocalization
public import YangMillsGlobal.Heat.HigherCovariantKernelGradients
public import YangMillsGlobal.Heat.TerminalForcedEnergy
public import YangMillsGlobal.YMFlow.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Deterministic.ConnectionTerminalWords
import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Heat.BackwardKernelEquation
import YangMillsGlobal.Heat.CovariantIntegralCalculus
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CovariantRoughPropagation
import YangMillsGlobal.Heat.CovariantSchauder
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.Monotonicity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeL1Smoothing
import YangMillsGlobal.Heat.RoughStartScalarDomination
import YangMillsGlobal.Heat.RoughStartScalarRestart
import YangMillsGlobal.Heat.RoughStartSpatialSmoothing
import YangMillsGlobal.Heat.ScalarTerminalCurvatureControl
import YangMillsGlobal.Heat.SourceDerivativeDuhamelLpBound
import YangMillsGlobal.Heat.TerminalForcedWordEstimates
import YangMillsGlobal.LocalTheory.CurvaturePointwise
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison
import YangMillsGlobal.YMFlow.RoughComparison
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Smoothing of the large Higgs field

Internal helpers for #103 using the large Higgs equation and Bochner identity in
`Yang-Mills_Global.tex` L6739–6760 and the smoothing estimate in L7032–7045, and the first- and
second-order covariant smoothing of scalar covariant heat solutions behind
`eq:rlinhiggsdet-estimate` (L6837–6841).
The second-order terminal curvature control is bounded by the shared curvature norm.
The module also gives zero-data terminal word bounds (L6894–6915, L7059–7063),
subadditivity of the linear Higgs norm (L6841–6844), and the L⁴ transport bound (L7150–7156).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem shifted_rpow_bochner_nonpos {p ε f G H : ℝ}
    (hp : 1 ≤ p) (hε : 0 < ε) (hf : 0 ≤ f) (hG : 0 ≤ G)
    (hH₀ : 0 ≤ H) (hH : H ≤ 4 * f * G) :
    -(p / 2 - 1) * (f + ε) ^ (p / 2 - 1 - 1) * H -
      (f + ε) ^ (p / 2 - 1) * (2 * G + 2 * f ^ 2) ≤ 0 := by
  have hpos : 0 < f + ε := add_pos_of_nonneg_of_pos hf hε
  have hw : 0 ≤ (f + ε) ^ (p / 2 - 1 - 1) := Real.rpow_nonneg hpos.le _
  by_cases hp₂ : p ≤ 2
  · have hcoeff : 0 ≤ -(p / 2 - 1) := by linarith
    have hreact : 0 ≤ (f + ε) ^ (p / 2 - 1) * (2 * f ^ 2) := by positivity
    calc
      _ ≤ -(p / 2 - 1) * (f + ε) ^ (p / 2 - 1 - 1) * (4 * f * G) -
          (f + ε) ^ (p / 2 - 1) * (2 * G) := by
        have h := mul_le_mul_of_nonneg_left hH (mul_nonneg hcoeff hw)
        rw [mul_add]
        linarith only [h, hreact]
      _ = -(2 * (f + ε) ^ (p / 2 - 1 - 1) * G * (ε + (p - 1) * f)) := by
        have hwstep : (f + ε) ^ (p / 2 - 1) = (f + ε) ^ (p / 2 - 1 - 1) * (f + ε) := by
          rw [← Real.rpow_add_one hpos.ne', show p / 2 - 1 - 1 + 1 = p / 2 - 1 by ring]
        rw [hwstep]
        ring
      _ ≤ 0 := neg_nonpos.mpr
        (mul_nonneg (mul_nonneg (by positivity) hG)
          (add_nonneg hε.le (mul_nonneg (sub_nonneg.mpr hp) hf)))
  · have hcoeff : -(p / 2 - 1) ≤ 0 := by linarith
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hcoeff hw) hH₀).trans (by positivity))

/-- Internal pointwise heat subsolution inequality for the regularized Higgs norm power
from the Bochner identity (L6753–6760, L7043–7045). -/
theorem higgsDetLarge_deriv_rpow_sub_flatLap_nonpos (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {d : Torus2 → 𝔤} {u : ℝ → Torus2 → V} {t p ε : ℝ}
    (hp : 1 ≤ p) (hε : 0 < ε)
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u t ∘ torusProj)) (x : Torus2)
    (hd : HasDerivAt (fun s => u s x)
      (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A (u t) x
        + S.ρStar (d x) (u t x) - ‖u t x‖ ^ 2 • u t x) t) :
    deriv (fun s => (‖u s x‖ ^ 2 + ε) ^ (p / 2)) t -
      flatLap (fun y => (‖u t y‖ ^ 2 + ε) ^ (p / 2)) x ≤ 0 := by
  let f : ℝ := ‖u t x‖ ^ 2
  let G : ℝ := ∑ j : Fin 2,
    ‖covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j (u t) x‖ ^ 2
  let H : ℝ := ∑ j : Fin 2, (torusPartial j (fun y => ‖u t y‖ ^ 2) x) ^ 2
  let L : ℝ := flatLap (fun y => ‖u t y‖ ^ 2) x
  have hf : 0 ≤ f := sq_nonneg _
  have hp₀ : 0 < p := by linarith
  have hpos : 0 < f + ε := add_pos_of_nonneg_of_pos hf hε
  have hD := ((higgsDetLarge_hasDerivAt_norm_sq S hA hu x hd).add_const ε).rpow_const
    (p := p / 2) (Or.inl hpos.ne')
  change HasDerivAt (fun s => (‖u s x‖ ^ 2 + ε) ^ (p / 2))
    ((L - 2 * G - 2 * ‖u t x‖ ^ 4) * (p / 2) * (f + ε) ^ (p / 2 - 1)) t at hD
  rw [show ‖u t x‖ ^ 4 = f ^ 2 by dsimp [f]; ring] at hD
  have hL := flatLap_rpow_norm_sq_add_eq hu hp₀.ne' hpos
  rw [flatLap_div_const] at hL
  change flatLap (fun y => (‖u t y‖ ^ 2 + ε) ^ (p / 2)) x / p =
    (p - 2) / 4 * (f + ε) ^ ((p - 4) / 2) * H +
      (f + ε) ^ ((p - 2) / 2) / 2 * L at hL
  rw [hD.deriv, (div_eq_iff hp₀.ne').mp hL,
    show (p - 4) / 2 = p / 2 - 1 - 1 by ring, show (p - 2) / 2 = p / 2 - 1 by ring]
  have hbound : H ≤ 4 * f * G := by
    dsimp only [H, G]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => sq_torusPartial_norm_sq_le_covD S
      (A := A) (hu.of_le one_le_two) j x
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ = p / 2 * (-(p / 2 - 1) * (f + ε) ^ (p / 2 - 1 - 1) * H -
        (f + ε) ^ (p / 2 - 1) * (2 * G + 2 * f ^ 2)) := by ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (shifted_rpow_bochner_nonpos hp hε hf hG hH hbound)

private theorem continuous_slab_time_deriv {P : ℝ → Torus2 → ℝ} {a b : ℝ}
    (hab : a < b)
    (hP : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => P q.1 (torusProj q.2)) (Icc a b ×ˢ univ)) :
    Continuous (fun p : Icc a b × Torus2 =>
      derivWithin (fun r => P r p.2) (Icc a b) p.1) := by
  let D := Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))
  let e : ℝ × (Fin 2 → ℝ) := (1, 0)
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hDiff := hP.fderivWithin hD (m := 0) (by norm_num)
  refine continuous_torusLift_slab (f := fun r y => derivWithin (fun s => P s y) (Icc a b) r)
    (((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp_contDiffOn hDiff).continuousOn.congr ?_)
  rintro ⟨r, ξ⟩ h
  have he : HasDerivAt (fun s : ℝ => (s, ξ)) e r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r ξ)
  have hmap : MapsTo (fun s : ℝ => (s, ξ)) (Icc a b) D := fun _ ht => ⟨ht, mem_univ ξ⟩
  have hcomp := (hP.differentiableOn (by norm_num) (r, ξ) h).hasFDerivWithinAt
    |>.comp_hasDerivWithinAt r he.hasDerivWithinAt hmap
  exact hcomp.derivWithin (uniqueDiffOn_Icc hab r h.1)

private theorem continuous_slab_laplacian {P : ℝ → Torus2 → ℝ} {a b : ℝ}
    (hab : a < b)
    (hP : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => P q.1 (torusProj q.2)) (Icc a b ×ˢ univ)) :
    Continuous (fun p : Icc a b × Torus2 => flatLap (P p.1) p.2) := by
  unfold flatLap
  refine continuous_finsetSum _ fun j _ => ?_
  have h₁ := contDiffOn_torusPartial_lift (f := P) hab (m := 1)
    (by simpa only [one_add_one_eq_two] using hP) j
  have h₂ := contDiffOn_torusPartial_lift (f := fun r => torusPartial j (P r)) hab (m := 0)
    (by simpa only [zero_add] using h₁) j
  exact continuous_torusLift_slab (f := fun r => torusPartial j (torusPartial j (P r)))
    h₂.continuousOn

private theorem slab_hasDerivAt_continuousMap {P D : ℝ → C(Torus2, ℝ)} {a b : ℝ}
    (hP : ContinuousOn P (Icc a b)) (hD : Continuous D)
    (hd : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => P s x) (D r x) r)
    {r : ℝ} (hr : r ∈ Ioo a b) :
    HasDerivAt P (D r) r := by
  -- The primitive of the continuous derivative is differentiable in the sup norm.
  have hp := intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable a r)
    hD.aestronglyMeasurable.stronglyMeasurableAtFilter hD.continuousAt
  refine (hp.const_add (P a)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  ext x
  let ev : C(Torus2, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  have hc := ev.continuous.comp_continuousOn (hP.mono (Icc_subset_Icc_right ht.2.le))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hc
    (fun q hq => hd q ⟨hq.1, hq.2.trans ht.2⟩ x)
    ((ev.continuous.comp hD).intervalIntegrable a t)
  change (∫ q in a..t, ev (D q)) = P t x - P a x at hi
  rw [ev.intervalIntegral_comp_comm (hD.intervalIntegrable a t)] at hi
  change P t x = P a x + ev (∫ q in a..t, D q)
  rw [hi]
  ring

private theorem le_integral_torusHeatKernel_mul_of_subsolution {a b : ℝ} (hab : a < b)
    {P : ℝ → Torus2 → ℝ}
    (hP : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => P q.1 (torusProj q.2)) (Icc a b ×ˢ univ))
    (hsub : ∀ r ∈ Ioo a b, ∀ y, deriv (fun s => P s y) r - flatLap (P r) y ≤ 0)
    (x : Torus2) :
    P b x ≤ ∫ y, torusHeatKernel (b - a) (x - y) * P a y := by
  let I := Icc a b
  let v (r : ℝ) (y : Torus2) := derivWithin (fun s => P s y) I r
  have hp := continuous_torusLift_slab (f := P) hP.continuousOn
  have hv : Continuous (fun p : I × Torus2 => v p.1 p.2) :=
    continuous_slab_time_deriv hab (hP.of_le one_le_two)
  have hΔ : Continuous (fun p : I × Torus2 => flatLap (P p.1) p.2) :=
    continuous_slab_laplacian hab hP
  let W : C(I, C(Torus2, ℝ)) := (⟨_, hp⟩ : C(I × Torus2, ℝ)).curry
  let D : C(I, C(Torus2, ℝ)) := (⟨_, hv⟩ : C(I × Torus2, ℝ)).curry
  let R : C(I, C(Torus2, ℝ)) := (⟨_, hv.sub hΔ⟩ : C(I × Torus2, ℝ)).curry
  let w := IccExtend hab.le W
  let d := IccExtend hab.le D
  let F := IccExtend hab.le R
  have hw : Continuous w := W.continuous.Icc_extend'
  have hd : Continuous d := D.continuous.Icc_extend'
  have hF : Continuous F := R.continuous.Icc_extend'
  have wval {r : ℝ} (hr : r ∈ I) : (w r : Torus2 → ℝ) = P r := by
    rw [show w = IccExtend hab.le W from rfl, IccExtend_of_mem _ _ hr]
    rfl
  have dval {r : ℝ} (hr : r ∈ I) (y : Torus2) : d r y = v r y := by
    rw [show d = IccExtend hab.le D from rfl, IccExtend_of_mem _ _ hr]
    rfl
  have Fval {r : ℝ} (hr : r ∈ I) (y : Torus2) : F r y = v r y - flatLap (P r) y := by
    rw [show F = IccExtend hab.le R from rfl, IccExtend_of_mem _ _ hr]
    rfl
  have hPd (r : ℝ) (hr : r ∈ Ioo a b) (y : Torus2) :
      HasDerivAt (fun s => P s y) (v r y) r := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    have hs : ContDiffOn ℝ 2 (fun s => P s (torusProj ξ)) I :=
      hP.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ ht => ⟨ht, mem_univ _⟩)
    exact (hs.differentiableOn (by norm_num) r (Ioo_subset_Icc_self hr)).hasDerivWithinAt
      |>.hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hwd (r : ℝ) (hr : r ∈ Ioo a b) (y : Torus2) :
      HasDerivAt (fun s => w s y) (d r y) r := by
    rw [dval (Ioo_subset_Icc_self hr)]
    refine (hPd r hr y).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    exact congrFun (wval (Ioo_subset_Icc_self hs)) y
  have hsol := flatHeatEvolution_duhamel (a := a) (t := b)
    (u := w) (v := d) (F := F) hab.le hw.continuousOn hF.continuousOn
    (fun r hr => slab_hasDerivAt_continuousMap hw.continuousOn hd hwd hr)
    (fun r hr => by
      rw [wval (Ioo_subset_Icc_self hr)]
      exact contDiff_torusLift_slice (f := P) hP (Ioo_subset_Icc_self hr))
    (fun r hr y => by
      have hr' := Ioo_subset_Icc_self hr
      change d r y = flatLap (w r) y + F r y
      rw [wval hr', dval hr', Fval hr', add_sub_cancel])
  let ev : C(Torus2, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  have hInt := intervalIntegrable_flatHeatEvolution_delay (t := b)
    (hF.continuousOn : ContinuousOn F (uIcc a b))
  have hX := congrArg (fun f : C(Torus2, ℝ) => f x) hsol
  change w b x = flatHeatEvolution (Real.toNNReal (b - a)) (w a) x +
    ev (∫ r in a..b, flatHeatEvolution (Real.toNNReal (b - r)) (F r)) at hX
  rw [← ev.intervalIntegral_comp_comm hInt] at hX
  change w b x = flatHeatEvolution (Real.toNNReal (b - a)) (w a) x +
    ∫ r in a..b, flatHeatEvolution (Real.toNNReal (b - r)) (F r) x at hX
  have hkernel (s : ℝ) (hs : 0 < s) (g : C(Torus2, ℝ)) :
      flatHeatEvolution (Real.toNNReal s) g x = ∫ y, torusHeatKernel s (x - y) * g y := by
    rw [flatHeatEvolution_apply_pos_kernel_sub (by rwa [Real.coe_toNNReal _ hs.le]),
      Real.coe_toNNReal _ hs.le]
    rfl
  have hc : ContinuousOn (fun r => flatHeatEvolution (Real.toNNReal (b - r)) (F r) x) I :=
    ev.continuous.comp_continuousOn (continuousOn_flatHeatEvolution_delay hF.continuousOn b)
  have hi : (∫ r in a..b, flatHeatEvolution (Real.toNNReal (b - r)) (F r) x) ≤ 0 := by
    simpa only [intervalIntegral.integral_const, smul_zero] using
      (intervalIntegral.integral_mono_on_of_le_Ioo hab.le
        (hc.intervalIntegrable_of_Icc (μ := volume) hab.le) (intervalIntegrable_const (c := 0))
        (fun r hr => by
          have hbr : 0 < b - r := sub_pos.mpr hr.2
          rw [hkernel _ hbr]
          apply integral_nonpos
          intro y
          change torusHeatKernel (b - r) (x - y) * F r y ≤ 0
          rw [Fval (Ioo_subset_Icc_self hr) y, ← (hPd r hr y).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (torusHeatKernel_pos hbr _).le (hsub r hr y)))
  have hcmp : w b x ≤ flatHeatEvolution (Real.toNNReal (b - a)) (w a) x := by
    linarith only [hX, hi]
  rw [hkernel _ (sub_pos.mpr hab), wval (right_mem_Icc.mpr hab.le),
    wval (left_mem_Icc.mpr hab.le)] at hcmp
  exact hcmp

private theorem integral_torusHeatKernel_mul_le {s K : ℝ} (hs : 0 < s)
    (hK : ∀ z, ‖torusHeatKernel s z‖ ≤ K) {f : Torus2 → ℝ}
    (hf : Continuous f) (hf₀ : ∀ y, 0 ≤ f y) (x : Torus2) :
    (∫ y, torusHeatKernel s (x - y) * f y) ≤ K * ∫ y, f y := by
  have hk : Continuous (fun y : Torus2 => torusHeatKernel s (x - y)) :=
    (continuous_torusHeatKernel hs).comp (continuous_const.sub continuous_id)
  rw [← integral_const_mul]
  exact integral_mono (integrable_torus_of_continuous (hk.mul hf))
    (integrable_torus_of_continuous (continuous_const.mul hf))
    (fun y => mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hK (x - y))) (hf₀ y))

/-- Internal `L^r → L^∞` smoothing of the large Higgs field, the second estimate of
`lemma:shiggsdet-L-infty` (L7038–7040): for `T ≤ 1`, `t ^ (1 / r) * ‖u t x‖ ≲ ‖u 0‖_{L^r}` with a
constant depending only on `r`. `(‖u‖² + ε) ^ (r / 2)` is a pointwise flat heat subsolution
(Bochner identity and `sq_torusPartial_norm_sq_le_covD`); compare it with the flat heat kernel on
`[t / 2, t]`, bound the kernel by `C (t / 2)⁻¹`, let `ε → 0`, and use
`higgsDetLarge_integral_rpow_le_initial_of_one_le`; the endpoint `t = T` follows by continuity. -/
theorem higgsDetLarge_rpow_mul_norm_le (S : YMHSetting n 𝔤 V) {r : ℝ} (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (A : ℝ → Torus2 → OneFormVal 𝔤) (d : ℝ → Torus2 → 𝔤)
      (u : ℝ → Torus2 → V), T ≤ 1 →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => A q.1 (torusProj q.2))
        (Ioo 0 T ×ˢ univ) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
        (Ioo 0 T ×ˢ univ) →
      (∀ t ∈ Ioo 0 T, ∀ x : Torus2, HasDerivAt (fun s => u s x)
        (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A t) (u t) x
          + S.ρStar (d t x) (u t x) - ‖u t x‖ ^ 2 • u t x) t) →
      ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2)) (Icc 0 T ×ˢ univ) →
      ∀ t ∈ Icc 0 T, ∀ x : Torus2,
        t ^ (1 / r) * ‖u t x‖ ≤ C * (∫ y, ‖u 0 y‖ ^ r) ^ (1 / r) := by
  obtain ⟨K, hK, hkernel⟩ := exists_norm_torusHeatKernel_le_small
  have hK₂ : 0 ≤ 2 * K := by positivity
  have hr₀ : 0 < r := by linarith
  have hrinv : 0 < 1 / r := by positivity
  have hrhalf : 0 ≤ r / 2 := by positivity
  refine ⟨(2 * K) ^ (1 / r), Real.rpow_nonneg hK₂ _, ?_⟩
  intro T A d u hT hA hu heq hc t ht x
  let J : ℝ := ∫ y, ‖u 0 y‖ ^ r
  have hJ : 0 ≤ J := integral_nonneg fun _ => by positivity
  change t ^ (1 / r) * ‖u t x‖ ≤ (2 * K) ^ (1 / r) * J ^ (1 / r)
  by_cases ht₀ : t = 0
  · rw [ht₀, Real.zero_rpow hrinv.ne', zero_mul]
    positivity
  have hT₀ : 0 < T := (lt_of_le_of_ne ht.1 (Ne.symm ht₀)).trans_le ht.2
  have hbound (s : ℝ) (hs : s ∈ Ioo 0 T) :
      s ^ (1 / r) * ‖u s x‖ ≤ (2 * K) ^ (1 / r) * J ^ (1 / r) := by
    have hmid : s / 2 ∈ Ioo 0 T := ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩
    have hab : s / 2 < s := by linarith [hs.1]
    have hdelay : s / 2 ≤ 1 := by linarith [hs.1, hs.2]
    have hslab : Icc (s / 2) s ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioo 0 T ×ˢ univ :=
      fun _ hq => ⟨⟨hmid.1.trans_le hq.1.1, hq.1.2.trans_lt hs.2⟩, hq.2⟩
    have hA₁ := hA.of_le (m := 1) (by simp)
    have hu₂ := hu.of_le (m := 2) (by simp)
    have hslice : Continuous (u (s / 2)) :=
      continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hu₂ hmid).continuous
    have hsquare (a : ℝ) (ha : 0 ≤ a) : (a ^ 2) ^ (r / 2) = a ^ r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
      congr 1
      push_cast
      ring
    -- Square the parameter so the regularized integral is continuous on all of ℝ.
    let F (ε : ℝ) := ∫ y, (‖u (s / 2) y‖ ^ 2 + ε ^ 2) ^ (r / 2)
    have hF : Continuous F := by
      have hcont : Continuous (fun q : ℝ × Torus2 =>
          (‖u (s / 2) q.2‖ ^ 2 + q.1 ^ 2) ^ (r / 2)) :=
        (((hslice.comp continuous_snd).norm.pow 2).add (continuous_fst.pow 2)).rpow_const
          (fun _ => Or.inr hrhalf)
      simpa only [F, setIntegral_univ] using continuous_parametric_integral_of_continuous
        (μ := (volume : Measure Torus2)) (s := univ) hcont isCompact_univ
    have hreg (ε : ℝ) (hε : 0 < ε) : ‖u s x‖ ^ r ≤ K * (s / 2)⁻¹ * F ε := by
      have hε₂ : 0 < ε ^ 2 := sq_pos_of_pos hε
      let P (a : ℝ) (y : Torus2) := (‖u a y‖ ^ 2 + ε ^ 2) ^ (r / 2)
      have hP : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => P q.1 (torusProj q.2))
          (Icc (s / 2) s ×ˢ univ) :=
        (((hu₂.mono hslab).norm_sq ℝ).add contDiffOn_const).rpow_const_of_ne (fun q _ =>
          (add_pos_of_nonneg_of_pos (sq_nonneg ‖u q.1 (torusProj q.2)‖) hε₂).ne')
      have hsub (a : ℝ) (ha : a ∈ Ioo (s / 2) s) (y : Torus2) :
          deriv (fun v => P v y) a - flatLap (P a) y ≤ 0 := by
        have haT : a ∈ Ioo 0 T := ⟨hmid.1.trans ha.1, ha.2.trans hs.2⟩
        exact higgsDetLarge_deriv_rpow_sub_flatLap_nonpos S hr hε₂
          (contDiff_torusLift_slice hA₁ haT) (contDiff_torusLift_slice hu₂ haT) y (heq a haT y)
      have hcmp := le_integral_torusHeatKernel_mul_of_subsolution hab hP hsub x
      rw [show s - s / 2 = s / 2 by ring] at hcmp
      calc
        ‖u s x‖ ^ r = (‖u s x‖ ^ 2) ^ (r / 2) := (hsquare _ (norm_nonneg _)).symm
        _ ≤ P s x := Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_right hε₂.le) hrhalf
        _ ≤ ∫ y, torusHeatKernel (s / 2) (x - y) * P (s / 2) y := hcmp
        _ ≤ K * (s / 2)⁻¹ * F ε :=
          integral_torusHeatKernel_mul_le hmid.1 (hkernel _ hmid.1 hdelay)
            ((hslice.norm.pow 2 |>.add continuous_const).rpow_const (fun _ => Or.inr hrhalf))
            (fun _ => by dsimp [P]; positivity) x
    have hlim : ‖u s x‖ ^ r ≤ K * (s / 2)⁻¹ * F 0 := by
      apply ge_of_tendsto ((hF.const_mul (K * (s / 2)⁻¹)).continuousAt (x := 0)).continuousWithinAt
        (x := 𝓝[>] (0 : ℝ))
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact hreg ε hε
    have hF₀ : F 0 = ∫ y, ‖u (s / 2) y‖ ^ r := by
      simp only [F, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, hsquare _ (norm_nonneg _)]
    have hcontract : F 0 ≤ J := by
      rw [hF₀]
      exact higgsDetLarge_integral_rpow_le_initial_of_one_le S hr hA hu heq hc
        (s / 2) (Ioo_subset_Icc_self hmid)
    have hscale : s * ‖u s x‖ ^ r ≤ (2 * K) * J := calc
      _ ≤ s * (K * (s / 2)⁻¹ * F 0) := mul_le_mul_of_nonneg_left hlim hs.1.le
      _ = (2 * K) * F 0 := by field_simp [hs.1.ne']
      _ ≤ (2 * K) * J := mul_le_mul_of_nonneg_left hcontract hK₂
    have hroot := Real.rpow_le_rpow (mul_nonneg hs.1.le (Real.rpow_nonneg (norm_nonneg _) r))
      hscale hrinv.le
    rw [Real.mul_rpow hs.1.le (Real.rpow_nonneg (norm_nonneg _) r),
      Real.mul_rpow hK₂ hJ, one_div r, Real.rpow_rpow_inv (norm_nonneg _) hr₀.ne',
      ← one_div r] at hroot
    exact hroot
  have htime : ContinuousOn (fun s => u s x) (Icc 0 T) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    exact hc.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs => ⟨hs, mem_univ ξ⟩)
  have hweight : ContinuousOn (fun s => s ^ (1 / r) * ‖u s x‖) (Icc 0 T) :=
    (Real.continuous_rpow_const hrinv.le).continuousOn.mul htime.norm
  have hclosure := closure_Ioo hT₀.ne
  exact le_on_closure hbound (hclosure.symm ▸ hweight) continuousOn_const (hclosure.symm ▸ ht)

/-- Internal (L6837–6841, the `j = 1` part of `eq:rlinhiggsdet-estimate` and of the `N_{h_lin}`
bound at L6899–6901): a classical solution of the scalar covariant heat equation on `(0, T]`
gains one covariant derivative from `t/2` to `t`. Represent `v t` through the kernel from time
`t/2` (`Proofs.integral_covHeatKernel_apply_classical_eq`, `Heat/BackwardKernelEquation`; kernel
from `existsUnique_isCovHeatKernel_of_liftedEvolution`), then
`exists_norm_covariantGradient_integral_covHeatKernel_le` (`Heat/CovariantSchauder.lean`); the
same route as the private step in `IsInitialClassFlow.exists_scalarPropagation_covHolderNorm_lt_top`
(`InvNorm/GaugeInvNormWitnessExistence.lean`). -/
theorem exists_norm_covariantGradient_le_of_covHeat :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B → ∀ {v : ℝ → Torus2 → V},
      IsClassicalSolOn (fun r => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B r))
        (Ioc 0 T) v →
      ∀ t ∈ Ioc 0 T, t ≤ 2 → ∀ x : Torus2,
        Real.sqrt t *
            ‖covariantGradient ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) (v t) x‖ ≤
          C * (1 + 2 * ‖((ContinuousLinearMap.coeLM ℝ).comp S.ρStar).toContinuousBilinearMap‖ *
            Real.sqrt (weightedCurvature01L2Sq S B (t / 2) t)) * ⨆ y : Torus2, ‖v (t / 2) y‖ := by
  obtain ⟨C, hC, hEstimate⟩ :=
    exists_norm_covariantGradient_integral_covHeatKernel_le (n := n) (𝔤 := 𝔤) (V := V) (E := V)
  refine ⟨Real.sqrt 2 * C, mul_pos (Real.sqrt_pos.2 (by norm_num)) hC, ?_⟩
  intro S T B hB v hv t ht ht₂ x
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  let s := t / 2
  have hs : 0 < s := half_pos ht.1
  have hst : s < t := half_lt_self ht.1
  have hsT : s ∈ Ioc 0 T := ⟨hs, hst.le.trans ht.2⟩
  have hSlab : Icc s T ⊆ Ioc 0 T := fun _ hr => ⟨hs.trans_le hr.1, hr.2⟩
  have hvSlab : IsClassicalSolOn (fun r => covLap act (B r)) (Icc s T) v :=
    ⟨hv.1.mono (prod_mono_left hSlab), fun r hr => hv.2 r (interior_mono hSlab hr)⟩
  obtain ⟨p, hp⟩ := (existsUnique_isCovHeatKernel_of_liftedEvolution S
    (ht.1.trans_le ht.2) hB).1
  let g : C(Torus2, V) := ⟨v s, continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hv.1 hsT).continuous⟩
  have hRep : (fun z : Torus2 => ∫ y, p s y t z (g y)) = v t := by
    funext z
    exact Proofs.integral_covHeatKernel_apply_classical_eq act S.inner_rhoStar_left
      hp le_rfl hs hst ht.2 (hB.1.mono (prod_mono_left hSlab)) hvSlab z
  have hLag : t - s = s := by dsimp only [s]; ring
  have hLag₁ : t - s ≤ 1 := by
    rw [hLag]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by simpa using ht₂)
  have hGrad := hEstimate S act S.ρStar_act S.inner_rhoStar_left hB hp hs hst ht.2 hLag₁ g x
  have hg : ‖g‖ = ⨆ y : Torus2, ‖v s y‖ := ContinuousMap.norm_eq_iSup_norm g
  rw [hRep, hLag, hg] at hGrad
  have hSqrt : Real.sqrt t = Real.sqrt 2 * Real.sqrt s := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show 2 * s = t by dsimp only [s]; ring]
  rw [hSqrt, mul_assoc, mul_comm (Real.sqrt s)]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left ((le_div_iff₀ (Real.sqrt_pos.2 hs)).mp hGrad) (Real.sqrt_nonneg 2)

/-- Joint differentiability on the lift is preserved with a loss of one derivative
when the covariant derivative acts in the terminal coordinate. -/
private theorem contDiff_covD_terminal_lift {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V) {A : Torus2 → OneFormVal 𝔤}
    {m : ℕ∞ω} {F : P → Torus2 → V}
    (hA : ContDiff ℝ m (A ∘ torusProj))
    (hF : ContDiff ℝ (m + 1) (fun q : P × (Fin 2 → ℝ) => F q.1 (torusProj q.2)))
    (j : Fin 2) :
    ContDiff ℝ m (fun q : P × (Fin 2 → ℝ) => covD act A j (F q.1) (torusProj q.2)) := by
  let direction : P × (Fin 2 → ℝ) := (0, Pi.single j 1)
  let L := ContinuousLinearMap.apply ℝ V direction
  have hPartial : ContDiff ℝ m
      (fun q : P × (Fin 2 → ℝ) => torusPartial j (F q.1) (torusProj q.2)) := by
    have hEq : (fun q : P × (Fin 2 → ℝ) => torusPartial j (F q.1) (torusProj q.2)) =
        L ∘ fderiv ℝ (fun q : P × (Fin 2 → ℝ) => F q.1 (torusProj q.2)) := by
      funext q
      have hJoint := (hF.differentiable (by simp) q).hasFDerivAt
      have hSlice := hJoint.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
      change HasFDerivAt (F q.1 ∘ torusProj) _ q.2 at hSlice
      rw [torusPartial_torusProj hSlice.differentiableAt, hSlice.fderiv]
      rfl
    rw [hEq]
    exact L.contDiff.comp (hF.fderiv_right le_rfl)
  have hAj : ContDiff ℝ m (fun q : P × (Fin 2 → ℝ) => A (torusProj q.2) j) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hA).comp contDiff_snd
  exact hPartial.add
    ((act.toContinuousBilinearMap.contDiff.comp hAj).clm_apply (hF.of_le (by simp)))

/-- Joint continuity on the compact pair of tori gives uniform bounds for
differentiation under the integral in the terminal variable. -/
private theorem covD_integral_of_continuous_terminal_pair
    (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V) (A : Torus2 → OneFormVal 𝔤) (hA : Continuous A)
    (j : Fin 2) {F : Torus2 → Torus2 → V}
    (hF : Continuous (fun q : Torus2 × Torus2 => F q.1 q.2))
    (hD : Continuous (fun q : Torus2 × Torus2 => covD act A j (F q.1) q.2))
    (hDiff : ∀ y, Differentiable ℝ (F y ∘ torusProj)) (x : Torus2) :
    covD act A j (fun z => ∫ y, F y z) x = ∫ y, covD act A j (F y) x := by
  have hCompact : IsCompact (univ : Set (Torus2 × Torus2)) := isCompact_univ
  obtain ⟨C, hC⟩ := hCompact.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨D, hD'⟩ := hCompact.exists_bound_of_continuousOn hD.continuousOn
  refine covD_integral_of_dominated act A hA j F (fun _ => C) (fun _ => D)
    (integrable_const _) (integrable_const _) ?_ ?_ ?_ (ae_of_all _ hDiff) x
  · intro z
    exact (hF.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · intro z
    exact (hD.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · exact ae_of_all _ fun y z => ⟨hC (y, z) (mem_univ _), hD' (y, z) (mem_univ _)⟩

/-- Both ordered terminal covariant derivatives pass through a positive-lag kernel integral. -/
private theorem covariantHessian_integral_covHeatKernel
    (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V) {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ 1 (B t ∘ torusProj))
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel act T B p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (g : C(Torus2, V)) (x : Torus2) :
    covariantHessian act (B t) (fun z => ∫ y, p s y t z (g y)) x =
      ∫ y, covariantHessian act (B t) (fun z => p s y t z (g y)) x := by
  let X := Fin 2 → ℝ
  let K (a : X × V) (z : Torus2) := p s (torusProj a.1) t z a.2
  let F (y z : Torus2) := p s y t z (g y)
  have hp' : IsFundamentalSolOn (fun r => covLap act (B r)) T p := hp
  have hK : ContDiff ℝ 2 (fun q : (X × V) × X => K q.1 (torusProj q.2)) := by
    have hSmooth : ContDiff ℝ 2 (fun q : (X × V) × X =>
        p s (torusProj q.1.1) t (torusProj q.2)) :=
      (hp'.1.comp_contDiff
        (contDiff_const.prodMk ((contDiff_fst.comp contDiff_fst).prodMk
          (contDiff_const.prodMk contDiff_snd)))
        (fun _ => ⟨hs, hst, ht⟩)).of_le (by simp)
    exact hSmooth.clm_apply (contDiff_snd.comp contDiff_fst)
  have hK₁ (i : Fin 2) : ContDiff ℝ 1 (fun q : (X × V) × X =>
      covD act (B t) i (K q.1) (torusProj q.2)) :=
    contDiff_covD_terminal_lift act hA (by simpa only [one_add_one_eq_two] using hK) i
  let lift (q : X × X) : (X × V) × X := ((q.1, g (torusProj q.1)), q.2)
  have hlift : Continuous lift :=
    (continuous_fst.prodMk (g.continuous.comp
      (torusProj_isOpenQuotientMap.continuous.comp continuous_fst))).prodMk continuous_snd
  have hquot := torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap
  have hF : Continuous (fun q : Torus2 × Torus2 => F q.1 q.2) :=
    hquot.continuous_comp_iff.mp (hK.continuous.comp hlift)
  have hD (i : Fin 2) : Continuous (fun q : Torus2 × Torus2 => covD act (B t) i (F q.1) q.2) :=
    hquot.continuous_comp_iff.mp ((hK₁ i).continuous.comp hlift)
  have hH (i j : Fin 2) : Continuous (fun q : Torus2 × Torus2 =>
      covariantHessian act (B t) (F q.1) q.2 i j) := by
    have hK₂ := contDiff_covD_terminal_lift act (m := 0)
      (F := fun a => covD act (B t) i (K a)) (hA.of_le (by simp))
      (by simpa only [zero_add] using hK₁ i) j
    exact hquot.continuous_comp_iff.mp (hK₂.continuous.comp hlift)
  have hSlice (y : Torus2) : ContDiff ℝ 2 (F y ∘ torusProj) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    exact hK.comp (contDiff_const.prodMk contDiff_id :
      ContDiff ℝ 2 (fun z : X => ((η, g (torusProj η)), z)))
  have hAc := continuous_of_continuous_comp_torusProj hA.continuous
  have hFirst (i : Fin 2) :
      covD act (B t) i (fun z => ∫ y, F y z) = fun z => ∫ y, covD act (B t) i (F y) z :=
    funext (covD_integral_of_continuous_terminal_pair act (B t) hAc i hF (hD i)
      (fun y => (hSlice y).differentiable (by simp)))
  have hInt : Integrable (fun y => covariantHessian act (B t) (F y) x) := by
    apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => OneFormVal V)).comp
    apply continuous_pi
    intro i
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => V)).comp
    exact continuous_pi fun j => (hH i j).comp (continuous_id.prodMk continuous_const)
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  let P : OneFormVal (OneFormVal V) →L[ℝ] V :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => V) j).comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => OneFormVal V) i)
  change covariantHessian act (B t) (fun z => ∫ y, F y z) x i j =
    P (∫ y, covariantHessian act (B t) (F y) x)
  rw [← P.integral_comp_comm hInt, Proofs.covariantHessian_apply, hFirst i]
  exact covD_integral_of_continuous_terminal_pair act (B t) hAc j
    (F := fun y => covD act (B t) i (F y)) (hD i)
    (by simpa only [Proofs.covariantHessian_apply] using hH i j)
    (fun y => (contDiff_covD_comp_torusProj act hA
      (by simpa only [one_add_one_eq_two] using hSlice y) i).differentiable (by simp)) x

/-- Internal (L6837–6841, the `j = 2` part of `eq:rlinhiggsdet-estimate`: "the heat kernel
estimate is used to estimate the second derivatives"): the same gain of two covariant
derivatives, from `exists_norm_covariantHessian_isCovHeatKernel_le_gaussian`
(`Heat/HigherCovariantKernelGradients.lean`), the Gaussian integral
`integral_exp_neg_dist_sq_le` (`YMFlow/RoughBackgroundCovariantSmoothing.lean`) and an interchange
of the two terminal derivatives with the kernel integral (to be proved; only a private one-form
analogue exists, in `YMFlow/RoughBackgroundCovariantComparison.lean`). The comparison of
`secondTerminalCurvatureControlSq` with `(1 + 𝓕_{t₀,1})²` is a separate step (report, Q5).
The interchange is now proved in this file (private `covariantHessian_integral_covHeatKernel`). -/
theorem exists_norm_covariantHessian_le_of_covHeat :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B → ∀ {v : ℝ → Torus2 → V},
      IsClassicalSolOn (fun r => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B r))
        (Ioc 0 T) v →
      ∀ t ∈ Ioc 0 T, t ≤ 2 → ∀ x : Torus2,
        t * ‖covariantHessian ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) (v t) x‖ ≤
          C * (1 + secondTerminalCurvatureControlSq S
              ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B (t / 2) t) *
            ⨆ y : Torus2, ‖v (t / 2) y‖ := by
  obtain ⟨C, hC, hEstimate⟩ :=
    Proofs.exists_norm_covariantHessian_isCovHeatKernel_le_gaussian
      (n := n) (𝔨 := 𝔤) (V := V) (E := V)
  refine ⟨64 * Real.pi * C, by positivity, ?_⟩
  intro S T B hB v hv t ht ht₂ x
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  let s := t / 2
  let d := t - s
  have hs : 0 < s := half_pos ht.1
  have hst : s < t := half_lt_self ht.1
  have hd : 0 < d := sub_pos.mpr hst
  have hsT : s ∈ Ioc 0 T := ⟨hs, hst.le.trans ht.2⟩
  have hSlab : Icc s T ⊆ Ioc 0 T := fun _ hr => ⟨hs.trans_le hr.1, hr.2⟩
  have hvSlab : IsClassicalSolOn (fun r => covLap act (B r)) (Icc s T) v :=
    ⟨hv.1.mono (prod_mono_left hSlab), fun r hr => hv.2 r (interior_mono hSlab hr)⟩
  obtain ⟨p, hp⟩ := (existsUnique_isCovHeatKernel_of_liftedEvolution S
    (ht.1.trans_le ht.2) hB).1
  let g : C(Torus2, V) := ⟨v s, continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hv.1 hsT).continuous⟩
  have hRep : (fun z : Torus2 => ∫ y, p s y t z (g y)) = v t := by
    funext z
    exact Proofs.integral_covHeatKernel_apply_classical_eq act S.inner_rhoStar_left
      hp le_rfl hs hst ht.2 (hB.1.mono (prod_mono_left hSlab)) hvSlab z
  have hA : ContDiff ℝ 1 (B t ∘ torusProj) :=
    contDiff_torusLift_slice (hB.1.of_le (by simp)) ht
  have hLag : d = s := by dsimp only [d, s]; ring
  have hLag₁ : t - s ≤ 1 := by
    change d ≤ 1
    rw [hLag]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by simpa using ht₂)
  let M := 1 + secondTerminalCurvatureControlSq S act B s t
  let D := C * M * ‖g‖ / d ^ 2
  let η (y : Torus2) := Real.exp (-dist x y ^ 2 / (16 * d))
  have hCurv : 0 ≤ weightedCurvature01L2Sq S B s t :=
    intervalIntegral.integral_nonneg hst.le fun _ hr =>
      mul_nonneg (sub_nonneg.mpr hr.1) (sq_nonneg _)
  have hM : 0 ≤ M := by dsimp only [M, secondTerminalCurvatureControlSq]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hη : Continuous η :=
    Real.continuous_exp.comp (((continuous_const.dist continuous_id).pow 2).neg.div_const _)
  let H (y : Torus2) := covariantHessian act (B t) (fun z => p s y t z (g y)) x
  have hPoint (y : Torus2) : ‖H y‖ ≤ D * η y := by
    refine (hEstimate S act S.ρStar_act S.inner_rhoStar_left hB hp hs hst ht.2 hLag₁
      y x (g y)).trans ?_
    change C * M * ‖g y‖ * η y / d ^ 2 ≤ D * η y
    rw [show D * η y = C * M * ‖g‖ * η y / d ^ 2 by dsimp only [D]; ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm y) (mul_nonneg hC.le hM))
        (Real.exp_nonneg _)) (sq_nonneg d)
  have hNorm : ‖∫ y, H y‖ ≤ D * (32 * Real.pi * d) := calc
    _ ≤ ∫ y, D * η y :=
      norm_integral_le_of_norm_le
        ((hη.const_mul D).integrable_of_hasCompactSupport (.of_compactSpace _))
        (ae_of_all _ hPoint)
    _ = D * ∫ y, η y := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_exp_neg_dist_sq_le hd x) hD
  have hg : ‖g‖ = ⨆ y : Torus2, ‖v s y‖ := ContinuousMap.norm_eq_iSup_norm g
  change t * ‖covariantHessian act (B t) (v t) x‖ ≤ 64 * Real.pi * C * M * _
  rw [← hRep, covariantHessian_integral_covHeatKernel act hA hp hs hst ht.2 g x, ← hg]
  calc
    _ ≤ t * (D * (32 * Real.pi * d)) := mul_le_mul_of_nonneg_left hNorm ht.1.le
    _ = _ := by
      have htLag : t = 2 * d := by rw [hLag]; dsimp only [s]; ring
      rw [htLag]
      dsimp only [D]
      field_simp [hd.ne']
      ring

section CurvatureControlTransfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (L6837–6841, `eq:rlinhiggsdet-estimate`, with `def:Fnorm` L1476–1486 on
`I = [s, t]`, `k = 1`; author decision on #103, Q5: keep the printed `1 + (𝓕_{t₀,1})²` and
transfer the internal control). For a Yang–Mills flow on `(0, T]` and `0 < s < t ≤ T`, the
squared curvature control of the second-order terminal smoothing is bounded by the shared curvature
norm:
`1 + secondTerminalCurvatureControlSq S act B s t ≤ 2 max(1, 2‖act‖)² (1 + 𝓕_{[s,t],1}(F_B))²`
in `ℝ≥0∞`. Route: `secondTerminalCurvatureControlSq = (2‖act‖)² X + W²` with
`X = weightedCurvature01L2Sq S B s t = ∫_s^t (r − s) sup|F₀₁|²` and
`W = weightedCurvatureGradient01L1 S act B s t`; both are `≥ 0`.
* `ofReal √X ≤ 𝓕_{[s,t],1}`: `X` is the `j = 0` `L²` summand of `curvNorm`
  (`ofReal_sqrt_integral_eq_lintegral_rpow_half`, `Heat/CurvatureNormTransfers`;
  `twoFormNorm_curvature_eq_norm`), with the real supremum of a continuous function on 𝕋².
* `ofReal W ≤ ofReal (2‖act‖) 𝓕_{[s,t],1}`: `ofReal_weightedCurvatureGradient01L1_le_curvNorm`
  (`Heat/CurvatureNormTransfer` L364), its measurability hypothesis by
  `aemeasurable_weightedTwoFormSup_of_continuousOn` (`B` is smooth on `[s, t] × 𝕋²`, `s > 0`),
  as in `ofReal_one_add_weightedCurvatureGradient01L1_sq_le_curvNorm`.
* `1 + c² X + W² ≤ 1 + 2 c² 𝓕² ≤ 2 max(1, c²) (1 + 𝓕)²`.
Consumers: `exists_norm_covariantHessian_le_of_covHeat` (this file) at `s = t/2`, then
`curvNorm_mono_interval` to pass to `[0, t₀]`. -/
theorem ofReal_one_add_secondTerminalCurvatureControlSq_le_curvNorm (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    ENNReal.ofReal (1 + secondTerminalCurvatureControlSq S act B s t) ≤
      ENNReal.ofReal (2 * max 1 (2 * ‖act.toContinuousBilinearMap‖) ^ 2) *
        (1 + curvNorm S B (fun r => curvature S (B r)) s t 1) ^ 2 := by
  let X := weightedCurvature01L2Sq S B s t
  let W := weightedCurvatureGradient01L1 S act B s t
  let F := curvNorm S B (fun r => curvature S (B r)) s t 1
  let c := 2 * ‖act.toContinuousBilinearMap‖
  have hc : 0 ≤ c := mul_nonneg zero_le_two (ContinuousLinearMap.opNorm_nonneg _)
  have hX : 0 ≤ X := intervalIntegral.integral_nonneg hst.le fun _ hr =>
    mul_nonneg (sub_nonneg.mpr hr.1) (sq_nonneg _)
  have hW : 0 ≤ W := intervalIntegral.integral_nonneg hst.le fun _ _ =>
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hc (Real.iSup_nonneg fun _ => norm_nonneg _))
  let P (r : ℝ) := weightedTwoFormSup S B (fun u => curvature S (B u)) [] (1 / 2) s r
  let J := ∫⁻ r in Icc s t, P r ^ (2 : ℝ)
  have hIntegral : ENNReal.ofReal X ≤ J := by
    refine (ofReal_intervalIntegral_le_lintegral hst.le
      (fun _ hr => mul_nonneg (sub_nonneg.mpr hr.1.le) (sq_nonneg _))).trans ?_
    refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
    let M := ⨆ x : Torus2, ‖curvature S (B r) x 0 1‖
    have hPoint : ENNReal.ofReal (Real.sqrt (r - s) * M) ≤ P r := by
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]
      exact mul_le_mul' le_rfl (ofReal_iSup_norm_curvature01_le_iSup_twoFormNorm S (B r))
    have hSq : (r - s) * M ^ 2 = (Real.sqrt (r - s) * M) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hr.1)]
    change ENNReal.ofReal ((r - s) * M ^ 2) ≤ P r ^ (2 : ℝ)
    rw [hSq, ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _)
      (Real.iSup_nonneg fun _ => norm_nonneg _)), ENNReal.rpow_two]
    exact pow_le_pow_left' hPoint 2
  have hLp : J ^ (1 / 2 : ℝ) ≤ F := by
    refine le_trans ?_ (curvNorm_mono_k S B _ s t (Nat.zero_le 1))
    simp only [J, P, curvNorm, Finset.sum_range_one, covariantDerivativeWords, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_zero, zero_add, zero_div]
    exact le_self_add
  have hXF : ENNReal.ofReal X ≤ F ^ 2 := calc
    _ ≤ J := hIntegral
    _ = (J ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    _ ≤ _ := pow_le_pow_left' hLp 2
  have hMeas : AEMeasurable (fun r => weightedTwoFormSup S B (fun u => curvature S (B u))
      [0] (1 / 2) s r) (volume.restrict (Icc s t)) := by
    have hSlab : Icc s t ⊆ Ioc 0 T := fun _ hr => ⟨hs.trans_le hr.1, hr.2.trans ht⟩
    have hSmooth : ContDiffOn ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
        (Icc s t ×ˢ univ) :=
      (hB.1.mono (Set.prod_mono hSlab subset_rfl)).of_le (by simp)
    apply aemeasurable_weightedTwoFormSup_of_continuousOn
    intro x
    change ContinuousOn (fun r =>
      twoFormNorm (covDTwoForm S.bracket (B r) 0 (curvature S (B r)) x)) (Icc s t)
    simp_rw [twoFormNorm_covDTwoForm_curvature_eq_norm]
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    let R : ℝ → Torus2 → 𝔤 := fun r y => curvature S (B r) y 0 1
    have hR := Proofs.contDiffOn_curvature_torusLift S hst (m := 1)
      (by simpa only [one_add_one_eq_two] using hSmooth) 0 1
    have hD := Proofs.contDiffOn_covD_torusLift (u := R) S.bracket hst (m := 0)
      (hSmooth.of_le (by simp)) (by simpa only [zero_add] using hR) 0
    exact (hD.continuousOn.comp (continuous_id.prodMk (continuous_const (y := ξ))).continuousOn
      (fun r (hr : r ∈ Icc s t) => ⟨hr, mem_univ _⟩)).norm
  have hWF : ENNReal.ofReal W ≤ ENNReal.ofReal c * F :=
    ofReal_weightedCurvatureGradient01L1_le_curvNorm S act B hst.le hMeas
  let C := ENNReal.ofReal ((max 1 c) ^ 2)
  have hC₁ : 1 ≤ C := by
    have h : (1 : ℝ) ^ 2 ≤ (max 1 c) ^ 2 := pow_le_pow_left₀ zero_le_one (le_max_left 1 c) 2
    simpa only [one_pow, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h
  have hC₂ : ENNReal.ofReal c ^ 2 ≤ C := by
    rw [← ENNReal.ofReal_pow hc]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hc (le_max_right 1 c) 2)
  have hQ : 1 + F ^ 2 ≤ (1 + F) ^ 2 := by
    rw [add_sq', one_pow]
    exact le_self_add
  have hWsq : ENNReal.ofReal W ^ 2 ≤ C * F ^ 2 := calc
    _ ≤ (ENNReal.ofReal c * F) ^ 2 := pow_le_pow_left' hWF 2
    _ = ENNReal.ofReal c ^ 2 * F ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul' hC₂ le_rfl
  change ENNReal.ofReal (1 + (c ^ 2 * X + W ^ 2)) ≤
    ENNReal.ofReal (2 * (max 1 c) ^ 2) * (1 + F) ^ 2
  rw [ENNReal.ofReal_add zero_le_one (add_nonneg (mul_nonneg (sq_nonneg c) hX) (sq_nonneg W)),
    ENNReal.ofReal_add (mul_nonneg (sq_nonneg c) hX) (sq_nonneg W), ENNReal.ofReal_one,
    ENNReal.ofReal_mul (sq_nonneg c), ENNReal.ofReal_pow hc, ENNReal.ofReal_pow hW,
    ← add_assoc]
  calc
    _ ≤ (C + C * F ^ 2) + C * F ^ 2 :=
      add_le_add (add_le_add hC₁ (mul_le_mul' hC₂ hXF)) hWsq
    _ = C * (1 + F ^ 2) + C * F ^ 2 := by rw [mul_add, mul_one]
    _ ≤ C * (1 + F) ^ 2 + C * (1 + F) ^ 2 :=
      add_le_add (mul_le_mul' le_rfl hQ) (mul_le_mul' le_rfl (le_add_self.trans hQ))
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_assoc, two_mul]

end CurvatureControlTransfer

open scoped ENNReal

/-- Internal (L2540–2545, L6828–6835). Pointwise-supremum version of the running
weighted norm for the given scalar propagations. Sum the space-time suprema of
the ordered words at each order. On smooth positive-time slabs these suprema
give the essential suprema. Use `Frozen/CurvNorm/CovariantDerivativeWords.lean:11`
and `Frozen/CurvNorm/CovariantDerivativeWord.lean:15` for the ordered words. -/
@[expose] noncomputable def deterministicLinearHiggsNorm (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T κ : ℝ) (v : ℝ → Torus2 → V) : ℝ≥0∞ :=
  ⨆ j : Fin 3, ((covariantDerivativeWords (j : ℕ)).map (fun w =>
    ⨆ t ∈ Ioc (0 : ℝ) T, ENNReal.ofReal (t ^ ((((j : ℕ) : ℝ) + κ) / 2)) *
      (⨆ x : Torus2, ‖covariantDerivativeWord
        ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) (v t) w x‖ₑ))).sum

private theorem deterministicLinearHiggsNorm_le_of_word_bounds (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T κ : ℝ) (v : ℝ → Torus2 → V) (M : ℝ≥0∞)
    (h : ∀ (j : Fin 3) (w : List (Fin 2)), w.length = j →
      ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
        ENNReal.ofReal (t ^ (((j : ℕ) + κ) / 2) * ‖covariantDerivativeWord
          ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) (v t) w x‖) ≤ M) :
    deterministicLinearHiggsNorm S B T κ v ≤ 4 * M := by
  unfold deterministicLinearHiggsNorm
  refine iSup_le fun j => (List.sum_le_sum (g := fun _ => M) fun w hw => ?_).trans ?_
  · refine iSup_le fun t => iSup_le fun ht => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    simpa only [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm] using
      h j w (Proofs.mem_covariantDerivativeWords_iff.mp hw) t ht x
  · have hLength : (covariantDerivativeWords (j : ℕ)).length ≤ 4 := by
      fin_cases j <;> decide
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    exact mul_le_mul' (by exact_mod_cast hLength) le_rfl

private theorem exists_weighted_scalar_restart_word_le (S : YMHSetting n 𝔤 V) (k : ℕ)
    (hk : k ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B → ∀ {v₀ : TestDual V} {v : ℝ → Torus2 → V},
      IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v →
      ∀ t ∈ Ioc 0 T, t ≤ 2 → ∀ w : List (Fin 2), w.length = k → ∀ x : Torus2,
        ENNReal.ofReal (t ^ (((k : ℝ) + κ) / 2) * ‖covariantDerivativeWord
          ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) (v t) w x‖) ≤
          ENNReal.ofReal C * (1 + curvNorm S B (fun r => curvature S (B r)) 0 T 1 ^ k) *
            ENNReal.ofReal (t ^ (κ / 2) * ⨆ y : Torus2, ‖v (t / 2) y‖) := by
  obtain ⟨C, hC, hE⟩ := exists_norm_covariantDerivativeWord_isCovHeatPropagation_le_half
    (n := n) (𝔤 := 𝔤) (V := V) k
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  let c := 4 * ‖act.toContinuousBilinearMap‖
  let D := max 1 (c ^ k)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hD : 0 < D := one_pos.trans_le (le_max_left _ _)
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  intro κ T B hB v₀ v hv t ht ht₂ w hw x
  let N := scalarTerminalWordCurvatureControl S act B (t / 2) t k
  let F := curvNorm S B (fun r => curvature S (B r)) 0 T 1
  have hs := half_pos ht.1
  have hst := half_lt_self ht.1
  have hN : 0 ≤ N := (Proofs.exists_terminal_window_scalarWordCurvatureRate_le
    S act hB hs hst ht.2 k).1
  have hControl := ofReal_scalarTerminalWordCurvatureControl_le_curvNorm_of_isYMFlowOn
    S act hB hs hst ht.2 k
  have hGain : 1 + ENNReal.ofReal N ^ k ≤ ENNReal.ofReal D * (1 + F ^ k) := by
    have hQ := (curvNorm_mono_interval S B (fun r => curvature S (B r)) hs.le ht.2
      (k - 1)).trans (curvNorm_mono_k S B _ 0 T (show k - 1 ≤ 1 by omega))
    have hPow := pow_le_pow_left' (hControl.trans (mul_le_mul' le_rfl hQ)) k
    rw [mul_pow, ← ENNReal.ofReal_pow hc] at hPow
    rw [mul_add, mul_one, ← ENNReal.ofReal_one]
    exact add_le_add (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      (hPow.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl))
  have hPow : t ^ (((k : ℝ) + κ) / 2) = t ^ (κ / 2) * Real.sqrt t ^ k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.1.le, ← Real.rpow_add ht.1]
    congr 1
    ring
  have hReal := mul_le_mul_of_nonneg_left (hE S hB hv t ht ht₂ w hw x)
    (Real.rpow_nonneg ht.1.le (κ / 2))
  change t ^ (κ / 2) * (Real.sqrt t ^ k * _) ≤
    t ^ (κ / 2) * (C * (1 + N ^ k) * _) at hReal
  rw [← mul_assoc, ← hPow] at hReal
  rw [show t ^ (κ / 2) * (C * (1 + N ^ k) * (⨆ y : Torus2, ‖v (t / 2) y‖)) =
    C * ((1 + N ^ k) * (t ^ (κ / 2) * ⨆ y : Torus2, ‖v (t / 2) y‖)) by ring] at hReal
  have h := ENNReal.ofReal_le_ofReal hReal
  rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul (add_nonneg zero_le_one (pow_nonneg hN _)),
    ENNReal.ofReal_add zero_le_one (pow_nonneg hN _), ENNReal.ofReal_one,
    ENNReal.ofReal_pow hN] at h
  refine h.trans ?_
  simp only [ENNReal.ofReal_mul hC.le, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [← mul_assoc (ENNReal.ofReal D)]
  exact mul_le_mul' hGain le_rfl


/-- Internal (L6837–6841). Use the trace of the given propagation to obtain
little Hölder membership. Uniqueness on positive times
(`Heat/CovariantRoughPropagation.lean:151`) identifies the infimum in
`Frozen/Initial/CovHolderNorm.lean:29`, by the congruence pattern in
`YMFlow/RoughBackgroundCovariantComparison.lean:911,923`. Use
`Frozen/Initial/CovHolderNormOf.lean:25` at orders zero and one (the cap is
inactive for T ≤ 1). Bound each first derivative separately before summing
the two space-time suprema. Restart at t/2 for order two using
`Heat/RoughStartScalarRestart.lean:262`. Transfer the squared loss by
`Heat/ScalarTerminalCurvatureControl.lean:246` and
`Heat/CurvatureNormTransfer.lean:170` before summing the four words. -/
theorem exists_deterministicLinearHiggsNorm_rough_le (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ T : ℝ}, 0 < κ → κ < 1 / 2 → 0 < T → T ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
        (∃ D : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
          t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ D) →
        ∀ {v₀ : TestDual V} {v : ℝ → Torus2 → V},
          IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v →
          deterministicLinearHiggsNorm S B T κ v ≤
            ENNReal.ofReal C * (1 + curvNorm S B (fun t => curvature S (B t)) 0 T 1 ^ 2) *
              covHolderNorm ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ (-κ) T B v₀ := by
  obtain ⟨C, hC, hRestart⟩ := exists_weighted_scalar_restart_word_le S 2 le_rfl
  let d := (2 : ℝ) ^ (1 / 4 : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨4 * (1 + C * d), by positivity, ?_⟩
  intro κ T hκ hκ' hT hT₁ B hB hDF v₀ v hv
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  let H := covHolderNormOf (fun s i => covD act (B s) i) (-κ) T v
  let F := curvNorm S B (fun r => curvature S (B r)) 0 T 1
  have hv₀ : v₀ ∈ negHolderSpace (-κ) := by
    obtain ⟨w, hw, hw₀, -⟩ := hv.2.1
    rw [← hw₀]
    exact hw.1 0 ⟨le_rfl, hT.le⟩
  obtain ⟨-, -, huniq⟩ :=
    exists_isCovHeatPropagation_with_estimate_of_roughEvolution S hκ hκ' hT hB hDF hv₀
  have hNorm : covHolderNorm act κ (-κ) T B v₀ = H := by
    unfold covHolderNorm
    refine le_antisymm (iInf_le_of_le v (iInf_le_of_le hv le_rfl)) ?_
    exact le_iInf fun u => le_iInf fun hu => (covHolderNormOf_congr_Ioc _ _ _ (huniq v u hv hu)).le
  have h₀ (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ENNReal.ofReal (t ^ (κ / 2)) * (⨆ x : Torus2, ‖v t x‖ₑ) ≤ H := by
    have hCap := Real.rpow_le_one ht.1.le (ht.2.trans hT₁) (by positivity : 0 ≤ κ / 2)
    have h : ENNReal.ofReal (min (t ^ (-(-κ) / 2)) 1) * (⨆ x : Torus2, ‖v t x‖ₑ) ≤ H := by
      refine le_trans ?_ (le_max_left _ _)
      exact le_iSup_of_le t (by rw [iSup_pos ht])
    simpa only [neg_neg, min_eq_left hCap] using h
  have h₁ (t : ℝ) (ht : t ∈ Ioc 0 T) (i : Fin 2) (x : Torus2) :
      ENNReal.ofReal (t ^ ((1 + κ) / 2) * ‖covD act (B t) i (v t) x‖) ≤ H := by
    have hCap := Real.rpow_le_one ht.1.le (ht.2.trans hT₁) (by positivity : 0 ≤ (1 + κ) / 2)
    have h : ENNReal.ofReal (min (t ^ ((-(-κ) + 1) / 2)) 1) *
        (∑ j : Fin 2, ⨆ y : Torus2, ‖covD act (B t) j (v t) y‖ₑ) ≤ H := by
      refine le_trans ?_ (le_max_right _ _)
      exact le_iSup_of_le t (by rw [iSup_pos ht])
    rw [neg_neg, add_comm κ 1, min_eq_left hCap] at h
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm]
    refine le_trans (mul_le_mul' le_rfl ?_) h
    exact (le_iSup (fun y => ‖covD act (B t) i (v t) y‖ₑ) x).trans
      (Finset.single_le_sum (f := fun j => ⨆ y : Torus2, ‖covD act (B t) j (v t) y‖ₑ)
        (fun _ _ => zero_le) (Finset.mem_univ i))
  have hData (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ENNReal.ofReal (t ^ (κ / 2) * (⨆ y : Torus2, ‖v (t / 2) y‖)) ≤ ENNReal.ofReal d * H := by
    have hs := half_pos ht.1
    have hSplit : t ^ (κ / 2) = (2 : ℝ) ^ (κ / 2) * (t / 2) ^ (κ / 2) := by
      rw [← Real.mul_rpow (by norm_num) hs.le, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hSplit, mul_assoc, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_
    · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    · refine (mul_le_mul' le_rfl (ofReal_iSup_le_iSup_ofReal _)).trans ?_
      simpa only [ofReal_norm] using h₀ (t / 2) ⟨hs, (half_lt_self ht.1).le.trans ht.2⟩
  let M := ENNReal.ofReal (1 + C * d) * (1 + F ^ 2) * H
  have hCoeff : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + C * d) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (mul_nonneg hC.le hd.le))
  have hHM : H ≤ M := by
    simpa only [one_mul] using
      (mul_le_mul' (mul_le_mul' hCoeff (le_self_add : (1 : ℝ≥0∞) ≤ 1 + F ^ 2)) le_rfl :
        (1 : ℝ≥0∞) * 1 * H ≤ M)
  have hFinal : 4 * M = ENNReal.ofReal (4 * (1 + C * d)) * (1 + F ^ 2) * H := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    simp only [M, mul_assoc]
  rw [hNorm, ← hFinal]
  refine deterministicLinearHiggsNorm_le_of_word_bounds S B T κ v M ?_
  intro j w hw t ht x
  fin_cases j
  · have hw₀ : w = [] := List.length_eq_zero_iff.mp hw
    subst w
    simpa only [Fin.val_zero, Nat.cast_zero, zero_add, covariantDerivativeWord,
      ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm] using
      (mul_le_mul' le_rfl (le_iSup (fun y => ‖v t y‖ₑ) x)).trans ((h₀ t ht).trans hHM)
  · obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hw
    simpa only [Fin.val_mk, Nat.cast_one, covariantDerivativeWord] using (h₁ t ht i x).trans hHM
  · refine (hRestart hB hv t ht (by linarith [ht.2]) w hw x).trans ?_
    refine (mul_le_mul' le_rfl (hData t ht)).trans ?_
    rw [show ENNReal.ofReal C * (1 + F ^ 2) * (ENNReal.ofReal d * H) =
        ENNReal.ofReal (C * d) * (1 + F ^ 2) * H by rw [ENNReal.ofReal_mul hC.le]; ac_rfl]
    exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one))
      le_rfl) le_rfl

/-- Internal (L6894–6901). Take orders zero, one and two in
`Heat/RoughStartSpatialSmoothing.lean:40`. Enlarge the restarted curvature
norm using `Heat/CurvatureNormTransfer.lean:170` and its order monotonicity.
Convert the initial integral to the Lʳ norm by `MemLp` and use
κ/2 − 1/r ≥ 0 to bound the remaining time power by its value at T. The
constant stays uniform in the background and its weighted divergence bound
by the proof of `Heat/RoughStartScalarLp.lean:144`. -/
theorem exists_deterministicLinearHiggsNorm_regular_le (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ T r : ℝ}, 0 < κ → κ < 1 / 2 → 0 < T → T ≤ 1 →
      1 ≤ r → 1 / r ≤ κ / 2 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
        (∃ D : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
          t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ D) →
        ∀ {f : Torus2 → V}, MemLp f (ENNReal.ofReal r) →
          ∀ {v₀ : TestDual V}, IsRepresentedBy v₀ f →
            ∀ {v : ℝ → Torus2 → V},
              IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v →
              deterministicLinearHiggsNorm S B T κ v ≤
                ENNReal.ofReal (C * T ^ (κ / 2 - 1 / r)) *
                  (1 + curvNorm S B (fun t => curvature S (B t)) 0 T 1) ^ 2 *
                  eLpNorm f (ENNReal.ofReal r) volume := by
  obtain ⟨A, hA, hFlat⟩ := exists_integral_torusHeatKernel_smul_norm_le_rpow
  have hA₀ := zero_lt_one.trans_le hA
  choose C hC hRestart using fun j : Fin 3 =>
    exists_weighted_scalar_restart_word_le S j (by omega)
  let D := ∑ j : Fin 3, C j
  have hCD (j : Fin 3) : C j ≤ D := Finset.single_le_sum
    (fun i _ => (hC i).le) (Finset.mem_univ j)
  have hD : 0 < D := (hC 0).trans_le (hCD 0)
  refine ⟨16 * D * A, by positivity, ?_⟩
  intro κ T r hκ hκ' hT hT₁ hr hκr B hB hDF f hf v₀ hrep v hv
  let I : ℝ := (∫ y, ‖f y‖ ^ r) ^ (1 / r)
  let F := curvNorm S B (fun r => curvature S (B r)) 0 T 1
  have hI : 0 ≤ I := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  have hp : 1 ≤ ENNReal.ofReal r := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr
  have hr₀ := zero_lt_one.trans_le hr
  have hLp : eLpNorm f (ENNReal.ofReal r) volume = ENNReal.ofReal I := by
    rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hr₀)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr₀.le, ← one_div]
  let P := T ^ (κ / 2 - 1 / r)
  have hP : 0 ≤ P := Real.rpow_nonneg hT.le _
  let M := ENNReal.ofReal (4 * D * A * P) * (1 + F) ^ 2 * ENNReal.ofReal I
  have hFinal : 4 * M = ENNReal.ofReal (16 * D * A * P) * (1 + F) ^ 2 * ENNReal.ofReal I := by
    have h : 16 * D * A * P = 4 * (4 * D * A * P) := by ring
    rw [h, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    simp only [M, mul_assoc]
  rw [hLp, ← hFinal]
  refine deterministicLinearHiggsNorm_le_of_word_bounds S B T κ v M ?_
  intro j w hw t ht x
  have hs : t / 2 ∈ Ioc 0 T := ⟨half_pos ht.1, (half_lt_self ht.1).le.trans ht.2⟩
  have hSup : (⨆ y : Torus2, ‖v (t / 2) y‖) ≤ A * (t / 2) ^ (-(1 / r)) * I := by
    refine ciSup_le fun y => ?_
    exact (norm_le_torusHeatKernel_convolution_of_isCovHeatPropagation_of_integrable
      S hκ hκ' hT hB hDF (hf.integrable hp) hrep hv hs y).trans
      (hFlat hr hs.1 (hs.2.trans hT₁) hf y)
  have hTwo : (2 : ℝ) ^ (1 / r) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      ((div_le_one hr₀).2 hr)
  have hTime : t ^ (κ / 2) * (t / 2) ^ (-(1 / r)) ≤ 2 * P := by
    rw [Real.div_rpow ht.1.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, ← mul_assoc, ← Real.rpow_add ht.1, ← sub_eq_add_neg]
    exact mul_le_mul (Real.rpow_le_rpow ht.1.le ht.2 (sub_nonneg.mpr hκr))
      hTwo (Real.rpow_nonneg (by norm_num) _) hP |>.trans_eq (mul_comm P 2)
  have hData : t ^ (κ / 2) * (⨆ y : Torus2, ‖v (t / 2) y‖) ≤ 2 * A * P * I := calc
    _ ≤ t ^ (κ / 2) * (A * (t / 2) ^ (-(1 / r)) * I) :=
      mul_le_mul_of_nonneg_left hSup (Real.rpow_nonneg ht.1.le _)
    _ = A * (t ^ (κ / 2) * (t / 2) ^ (-(1 / r))) * I := by ring
    _ ≤ A * (2 * P) * I := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hTime hA₀.le) hI
    _ = _ := by ring
  have hGain : 1 + F ^ (j : ℕ) ≤ 2 * (1 + F) ^ 2 := by
    rw [two_mul]
    exact add_le_add (one_le_pow₀ le_self_add) ((pow_le_pow_left' le_add_self _).trans
      (pow_le_pow_right' le_self_add (show (j : ℕ) ≤ 2 by omega)))
  refine (hRestart j hB hv t ht (by linarith [ht.2]) w hw x).trans ?_
  refine (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (hCD j)) hGain)
    (ENNReal.ofReal_le_ofReal hData)).trans_eq ?_
  have h : 4 * D * A * P = D * 2 * (2 * A * P) := by ring
  dsimp only [M]
  rw [h, ENNReal.ofReal_mul (show 0 ≤ D * 2 by positivity), ENNReal.ofReal_mul hD.le,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_mul (show 0 ≤ 2 * A * P by positivity)]
  simp only [mul_assoc]
  rw [mul_left_comm ((1 + F) ^ 2) (ENNReal.ofReal (2 * (A * P)))]

open Proofs (terminalForcingNorm) in
/-- Internal, TeX L6894–6915 and L7059–7063. Take the terminal component of the
scalar forced word estimate and enlarge the curvature and forcing bounds in order. -/
theorem exists_scalar_zeroData_terminal_words_le (S : YMHSetting n 𝔤 V) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a b : ℝ}, 0 ≤ a → a < b →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {u G : ℝ → Torus2 → V},
      IsYMFlowOn S (Icc a b) B →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => G q.1 (torusProj q.2))
        (Icc a b ×ˢ univ) →
      let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
      IsClassicalSolOn (fun t f x => covLap act (B t) f x + G t x) (Icc a b) u →
      u a = 0 →
      ∀ m : ℕ, m ∈ ({1, 2} : Finset ℕ) → ∀ k : ℕ, k ≤ m → ∀ x : Torus2,
        ENNReal.ofReal ((b - a) ^ ((k : ℝ) / 2) *
          ((covariantDerivativeWords k).map fun w =>
            ‖covariantDerivativeWord act (B b) (u b) w x‖).sum) ≤
          ENNReal.ofReal K *
            (1 + curvNorm S B (fun t => curvature S (B t)) a b (m - 1)) ^ m *
            terminalForcingNorm act B G a b m := by
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  choose C hC hWords using fun j : Fin 3 =>
    Proofs.exists_terminal_flatHeatRow_forced_covariantWord_le S act S.ρStar_act
      S.inner_rhoStar_left j (by omega)
  let D := ∑ j : Fin 3, C j
  have hCD (j : Fin 3) : C j ≤ D := Finset.single_le_sum
    (fun i _ => (hC i).le) (Finset.mem_univ j)
  have hD : 0 < D := (hC 0).trans_le (hCD 0)
  refine ⟨2 * D, by positivity, ?_⟩
  intro a b ha hab B u G hB hG act' hu hzero m hm k hkm x
  have hm₂ : m ≤ 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  let j : Fin 3 := ⟨k, by omega⟩
  let F (l : ℕ) := curvNorm S B (fun t => curvature S (B t)) a b l
  have hF : F (k - 1) ≤ F (m - 1) :=
    curvNorm_mono_k S B _ a b (by omega)
  have hGain : 1 + F (k - 1) ^ k ≤ 2 * (1 + F (m - 1)) ^ m := by
    rw [two_mul]
    exact add_le_add (one_le_pow₀ le_self_add) ((pow_le_pow_left' (hF.trans le_add_self) k).trans
      (pow_le_pow_right' le_self_add hkm))
  refine ((hWords j ha hab hB hG hu hzero x).2).trans ?_
  have hForce : terminalForcingNorm act B G a b k ≤ terminalForcingNorm act B G a b m :=
    Proofs.terminalForcingNorm_mono_right_internal act B G le_rfl hkm
  refine (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (hCD j)) hGain) hForce).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    mul_comm (2 : ℝ≥0∞) (ENNReal.ofReal D), ← mul_assoc (ENNReal.ofReal D) (2 : ℝ≥0∞)]

/-- Internal, TeX L6841–6844. Apply additivity of smooth covariant words and the
triangle inequality in each of the three orders of the linear Higgs norm. -/
theorem deterministicLinearHiggsNorm_add_le (S : YMHSetting n 𝔤 V) {T κ : ℝ}
    (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤} {u v : ℝ → Torus2 → V}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ))
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => v q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ)) :
    deterministicLinearHiggsNorm S B T κ (u + v) ≤
      deterministicLinearHiggsNorm S B T κ u + deterministicLinearHiggsNorm S B T κ v := by
  let _ := hT
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  have hAdd (t : ℝ) (ht : t ∈ Ioc 0 T) (w : List (Fin 2)) :
      covariantDerivativeWord act (B t) ((u + v) t) w =
        covariantDerivativeWord act (B t) (u t) w + covariantDerivativeWord act (B t) (v t) w := by
    have hBt := contDiff_torusLift_slice hB.1 ht
    have hSmooth {f : Torus2 → V} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj))
        (l : List (Fin 2)) :
        ContDiff ℝ (⊤ : ℕ∞) (covariantDerivativeWord act (B t) f l ∘ torusProj) := by
      induction l with
      | nil => exact hf
      | cons i l ih =>
        exact contDiff_covD_comp_torusProj act hBt (by simpa using ih) i
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [covariantDerivativeWord, ih]
      exact funext (Proofs.covD_add_of_differentiable act (B t)
        ((hSmooth (contDiff_torusLift_slice hu ht) w).differentiable (by simp))
        ((hSmooth (contDiff_torusLift_slice hv ht) w).differentiable (by simp)) i)
  let W (f : ℝ → Torus2 → V) (j : Fin 3) (w : List (Fin 2)) :=
    ⨆ t ∈ Ioc (0 : ℝ) T, ENNReal.ofReal (t ^ ((((j : ℕ) : ℝ) + κ) / 2)) *
      (⨆ x : Torus2, ‖covariantDerivativeWord act (B t) (f t) w x‖ₑ)
  have hTerm (f : ℝ → Torus2 → V) (j : Fin 3) (w : List (Fin 2))
      (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      ENNReal.ofReal (t ^ ((((j : ℕ) : ℝ) + κ) / 2)) *
        ‖covariantDerivativeWord act (B t) (f t) w x‖ₑ ≤ W f j w :=
    (mul_le_mul_of_nonneg_left
      (le_iSup (fun y => ‖covariantDerivativeWord act (B t) (f t) w y‖ₑ) x) zero_le).trans
      (le_iSup_of_le t (le_iSup_of_le ht le_rfl))
  have hW (j : Fin 3) (w : List (Fin 2)) : W (u + v) j w ≤ W u j w + W v j w := by
    refine iSup_le fun t => iSup_le fun ht => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    rw [hAdd t ht w, Pi.add_apply]
    refine (mul_le_mul_of_nonneg_left (enorm_add_le _ _) zero_le).trans ?_
    rw [mul_add]
    exact add_le_add (hTerm u j w t ht x) (hTerm v j w t ht x)
  change (⨆ j : Fin 3, ((covariantDerivativeWords (j : ℕ)).map (W (u + v) j)).sum) ≤
    (⨆ j : Fin 3, ((covariantDerivativeWords (j : ℕ)).map (W u j)).sum) +
      (⨆ j : Fin 3, ((covariantDerivativeWords (j : ℕ)).map (W v j)).sum)
  refine iSup_le fun j =>
    (List.sum_le_sum (g := fun w => W u j w + W v j w) fun w _ => hW j w).trans ?_
  rw [List.sum_map_add]
  exact add_le_add (le_iSup (fun k : Fin 3 => ((covariantDerivativeWords k).map (W u k)).sum) j)
    (le_iSup (fun k : Fin 3 => ((covariantDerivativeWords k).map (W v k)).sum) j)

open scoped Interval in
/-- Internal, TeX L7150–7156. Integrate the source derivative with the L⁴ cutoff
bound at zero time weight, and use its strong L⁴ limit. -/
theorem exists_eLpNorm_four_regularHiggs_transport_le (S : YMHSetting n 𝔤 V) :
    ∃ K : ℝ, 0 < K ∧ ∀ {t T : ℝ}, 0 < t → t ≤ T → t ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
      let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}, IsCovHeatKernel act T B p →
      ∀ (i : Fin 2) {v : ℝ → Torus2 → V} {L : ℝ}, 0 ≤ L →
      ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => v q.1 (torusProj q.2))
        (Ioc 0 t ×ˢ univ) →
      (∀ s ∈ Ioo 0 t, eLpNorm (v s) 4 volume ≤ ENNReal.ofReal L) →
      let F := curvNorm S B (fun s => curvature S (B s)) 0 T 1
      F < ⊤ →
      ∃ Φ : Lp V 4 (volume : Measure Torus2),
        (⇑Φ =ᵐ[volume] fun x => ∫ s in (0 : ℝ)..t, ∫ y, p s y t x (covD act (B s) i (v s) y)) ∧
        ENNReal.ofReal ‖Φ‖ ≤ ENNReal.ofReal (K * L * Real.sqrt t) * (1 + F) ∧
        Tendsto (fun a => eLpNorm (fun x =>
          (∫ s in a..t, ∫ y, p s y t x (covD act (B s) i (v s) y)) - Φ x) 4 volume)
          (𝓝[>] 0) (𝓝 0) := by
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  obtain ⟨C₀, hC₀, hControl⟩ := schauderSourceGradientControl_le_curvNorm S act
  obtain ⟨C, hC, hIntegral⟩ := Proofs.exists_lp_limit_sourceDerivativeDuhamel_eq_integral
    (n := n) (𝔤 := 𝔤) (E := V) (V := V) (α := 0) (κ := 0) (by norm_num)
  refine ⟨C * C₀, mul_pos hC hC₀, ?_⟩
  intro t T ht₀ ht ht₁ B hB act' p hp i v L hL hv hvLp F hF
  have hFcast : ENNReal.ofReal (1 + F.toReal) = 1 + F := by
    rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hF.ne]
  let A := C₀ * (1 + F.toReal)
  have hA : 0 ≤ A := mul_nonneg hC₀.le (add_nonneg zero_le_one ENNReal.toReal_nonneg)
  have hAcast : ENNReal.ofReal A = ENNReal.ofReal C₀ * (1 + F) := by
    dsimp only [A]
    rw [ENNReal.ofReal_mul hC₀.le, hFcast]
  let M := A ^ 2 - 1
  have hLoss (s : ℝ) (hs : s ∈ Ioo 0 t) :
      sourceCovariantGradientControlSq S act B s t ≤ M := by
    have h := hControl hB hs.1 hs.2 ht
    change _ ≤ ENNReal.ofReal C₀ * (1 + F) at h
    rw [← hAcast] at h
    have hSq := (Real.sqrt_le_iff.mp ((ENNReal.ofReal_le_ofReal_iff hA).mp h)).2
    dsimp only [M]
    linarith
  have hRoot : Real.sqrt (1 + M) = A := by
    rw [show 1 + M = A ^ 2 by dsimp only [M]; ring, Real.sqrt_sq hA]
  have hvLp' (s : ℝ) (hs : s ∈ Ioo 0 t) :
      eLpNorm (v s) 4 volume ≤ ENNReal.ofReal (L * s ^ (-((0 + 0) / 2 : ℝ))) := by
    simpa only [add_zero, zero_div, neg_zero, Real.rpow_zero, mul_one] using hvLp s hs
  obtain ⟨Φ, _, hAE, hNorm, hLim⟩ :=
    hIntegral S act S.ρStar_act S.inner_rhoStar_left hB hp ht₀ ht ht₁ i hL hv hvLp' hLoss
  refine ⟨Φ, hAE, ?_, hLim⟩
  simp only [zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul, sub_zero,
    ← Real.sqrt_eq_rpow, hRoot] at hNorm
  refine hNorm.trans_eq ?_
  rw [← hFcast, ← ENNReal.ofReal_mul (show 0 ≤ C * C₀ * L * Real.sqrt t by positivity)]
  congr 1
  dsimp only [A]
  ring

namespace Proofs

/-- Internal (L6894–6915, L7059–7063). Subtract a homogeneous positive-slab restart
and apply the closed-slab terminal words before taking the uniform zero-trace limit. -/
theorem exists_scalar_zeroTrace_terminal_words_le (S : YMHSetting n 𝔤 V) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {u G : ℝ → Torus2 → V},
      IsYMFlowOn S (Ioc 0 T) B →
      IsClassicalSolOn (fun t f x => covLap (higgsAct S) (B t) f x + G t x) (Ioc 0 T) u →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => G z.1 (torusProj z.2))
        (Ioc 0 T ×ˢ univ) →
      HasUniformZeroInitialTrace T u →
      curvNorm S B (fun t => curvature S (B t)) 0 T 1 < ⊤ →
      ∀ b ∈ Ioc 0 T, ∀ m : ℕ, m ∈ ({1, 2} : Finset ℕ) → ∀ k : ℕ, k ≤ m →
      ∀ x : Torus2,
        ENNReal.ofReal (b ^ ((k : ℝ) / 2) *
          deterministicForceJetSize (higgsAct S) (B b) (u b) x k) ≤
          ENNReal.ofReal K *
            (1 + curvNorm S B (fun t => curvature S (B t)) 0 T (m - 1)) ^ m *
            terminalForcingNorm (higgsAct S) B G 0 b m := by
  obtain ⟨K, hK, hForced⟩ := exists_scalar_zeroData_terminal_words_le S
  refine ⟨K, hK, ?_⟩
  intro T hT hT₁ B u G hB hu hG hTrace hCurv b hb m hm k hkm x
  let act := higgsAct S
  let F := fun t => curvature S (B t)
  let R := ENNReal.ofReal K * (1 + curvNorm S B F 0 T (m - 1)) ^ m *
    terminalForcingNorm act B G 0 b m
  let U (a : ℝ) := ⨆ y : Torus2, ‖u a y‖ₑ
  let p : ℝ := (k : ℝ) / 2
  obtain ⟨q, hq⟩ := (existsUnique_isCovHeatKernel_of_liftedEvolution S hT hB).1
  obtain ⟨C, _, hGaussian⟩ :=
    exists_ofReal_norm_covariantDerivativeKernelWord_isCovHeatKernel_le_curvNorm_gaussian S act k
  -- For a ≤ b / 2, the restart lag is at least b / 2.
  let M := ENNReal.ofReal C * (1 + curvNorm S B F 0 T 1 ^ k) *
    ENNReal.ofReal (1 / Real.sqrt (b / 2) ^ (k + 2))
  let J := ENNReal.ofReal (b ^ p) * ((covariantDerivativeWords k).length : ℝ≥0∞) *
    M * volume (univ : Set Torus2)
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.pow_ne_top hCurv.ne⟩))
    ENNReal.ofReal_ne_top
  have hJ : J ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)) hM) (measure_ne_top _ _)
  have hTrace' : Tendsto U (𝓝[Ioc 0 (b / 2)] (0 : ℝ)) (𝓝 0) :=
    hTrace.mono_left (nhdsWithin_mono _ (Ioc_subset_Ioc_right
      ((half_lt_self hb.1).le.trans hb.2)))
  have hLeft : Tendsto (fun a : ℝ => ENNReal.ofReal ((b - a) ^ p *
      deterministicForceJetSize act (B b) (u b) x k)) (𝓝[Ioc 0 (b / 2)] 0)
      (𝓝 (ENNReal.ofReal (b ^ p * deterministicForceJetSize act (B b) (u b) x k))) := by
    have hlag : ContinuousAt (fun a : ℝ => b - a) 0 := continuousAt_const.sub continuousAt_id
    have hweight := hlag.rpow_const (p := p) (Or.inl (by simpa using hb.1.ne'))
    simpa only [sub_zero] using ENNReal.tendsto_ofReal
      (hweight.mul_const (deterministicForceJetSize act (B b) (u b) x k)).continuousWithinAt
  have hRight : Tendsto (fun a => R + J * U a) (𝓝[Ioc 0 (b / 2)] 0) (𝓝 R) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := R)).add (ENNReal.Tendsto.const_mul hTrace' (Or.inr hJ))
  have : NeBot (𝓝[Ioc 0 (b / 2)] (0 : ℝ)) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioc (half_pos hb.1).ne]
    exact left_mem_Icc.mpr (half_pos hb.1).le
  refine le_of_tendsto_of_tendsto hLeft hRight (Filter.Eventually.mono self_mem_nhdsWithin ?_)
  intro a ha
  have hab : a < b := ha.2.trans_lt (half_lt_self hb.1)
  have hSub : Icc a b ⊆ Ioc 0 T := fun _ ht => ⟨ha.1.trans_le ht.1, ht.2.trans hb.2⟩
  have hSlab : IsYMFlowOn S (Icc a b) B :=
    ⟨hB.1.mono (prod_mono_left hSub), fun r hr => hB.2 r (interior_mono hSub hr)⟩
  have hInit := contDiff_torusLift_slice (f := u) hu.1 ⟨ha.1, hab.le.trans hb.2⟩
  obtain ⟨v, hv, hvInit, hvRep⟩ := hq.2 a ⟨ha.1, hab.trans_le hb.2⟩ (u a) hInit
  -- Subtract the homogeneous restart to obtain a forced solution with zero data at a.
  let w := u - v
  have hw : IsClassicalSolOn (fun r f y => covLap act (B r) f y + G r y) (Icc a b) w := by
    have hSubV : Icc a b ⊆ Icc a T := Icc_subset_Icc_right hb.2
    refine ⟨(hu.1.mono (prod_mono_left hSub)).sub (hv.1.mono (prod_mono_left hSubV)),
      fun r hr y => ?_⟩
    have hrU := hSub (interior_subset hr)
    have hrV := hSubV (interior_subset hr)
    change HasDerivAt (fun t => u t y - v t y) (covLap act (B r) (u r - v r) y + G r y) r
    rw [covLap_sub_of_contDiff act
      ((contDiff_torusLift_slice (f := B) hB.1 hrU).of_le (by simp))
      ((contDiff_torusLift_slice (f := u) hu.1 hrU).of_le (by simp))
      ((contDiff_torusLift_slice (f := v) hv.1 hrV).of_le (by simp)), Pi.sub_apply,
      sub_add_eq_add_sub]
    exact (hu.2 r (interior_mono hSub hr) y).sub (hv.2 r (interior_mono hSubV hr) y)
  have hw₀ : w a = 0 := by simp [w, hvInit]
  have hBoundW : ENNReal.ofReal ((b - a) ^ p * deterministicForceJetSize act (B b) (w b) x k)
      ≤ R := by
    refine (hForced ha.1.le hab hSlab (hG.mono (prod_mono_left hSub)) hw hw₀ m hm k hkm x).trans ?_
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left'
      (add_le_add le_rfl (curvNorm_mono_interval S B F ha.1.le hb.2 (m - 1))) m))
      (terminalForcingNorm_antitone_left_internal act B G ha.1.le m)
  have hBslice := contDiff_torusLift_slice (f := B) hB.1 hb
  have hUslice := contDiff_torusLift_slice (f := u) hu.1 hb
  have hVslice := contDiff_torusLift_slice (f := v) hv.1 ⟨hab.le, hb.2⟩
  have hqLift : ContDiff ℝ (⊤ : ℕ∞) (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      q a (torusProj z.1) b (torusProj z.2)) :=
    hq.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
      (fun _ => ⟨ha.1, hab, hb.2⟩)
  have hRep (l : List (Fin 2)) : covariantDerivativeWord act (B b) (v b) l x =
      ∫ y, covariantDerivativeKernelWord act (B b) (q a y b) l x (u a y) := by
    rw [funext (hvRep b ⟨hab, hb.2⟩), covariantDerivativeWord_integral_of_joint_contDiff act hBslice
      (F := fun y z => q a y b z (u a y)) (hqLift.clm_apply (hInit.comp contDiff_fst)) l x]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    exact (covariantDerivativeKernelWord_apply_of_contDiff act hBslice
      (hqLift.comp (contDiff_const.prodMk contDiff_id)) l x (u a (torusProj ξ))).symm
  have hm₂ : m ≤ 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  have hControl : curvNorm S B F a b (k - 1) ≤ curvNorm S B F 0 T 1 :=
    (curvNorm_mono_interval S B F ha.1.le hb.2 _).trans
      (curvNorm_mono_k S B F 0 T (by omega))
  have hVWord (l : List (Fin 2)) (hl : l ∈ covariantDerivativeWords k) :
      ‖covariantDerivativeWord act (B b) (v b) l x‖ₑ ≤
        M * U a * volume (univ : Set Torus2) := by
    rw [hRep l]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_const]
    refine lintegral_mono fun y => ?_
    let A := covariantDerivativeKernelWord act (B b) (q a y b) l x
    have hOp : ‖A (u a y)‖ₑ ≤ ‖A‖ₑ * ‖u a y‖ₑ := by
      simpa only [← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg A)] using
        ENNReal.ofReal_le_ofReal (A.le_opNorm (u a y))
    have hLag : b - a ≤ 1 := (sub_le_self _ ha.1.le).trans (hb.2.trans hT₁)
    have hGauss : Real.exp (-(dist x y) ^ 2 / (16 * (b - a))) /
        Real.sqrt (b - a) ^ (k + 2) ≤ 1 / Real.sqrt (b / 2) ^ (k + 2) := by
      have hExp := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg (dist x y))) (by positivity : 0 ≤ 16 * (b - a)))
      exact (div_le_div_of_nonneg_right hExp (by positivity)).trans
        (div_le_div_of_nonneg_left zero_le_one (pow_pos (Real.sqrt_pos.2 (half_pos hb.1)) _)
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith [ha.2])) _))
    have hKer := hGaussian S.ρStar_act S.inner_rhoStar_left hB hq ha.1 hab hb.2 hLag y x l
      (mem_covariantDerivativeWords_iff.mp hl)
    have hMaj : ‖A‖ₑ ≤ M := by
      rw [← ofReal_norm]
      exact hKer.trans (mul_le_mul' (mul_le_mul' le_rfl
        (add_le_add le_rfl (pow_le_pow_left' hControl k))) (ENNReal.ofReal_le_ofReal hGauss))
    exact hOp.trans (mul_le_mul' hMaj (le_iSup (fun y => ‖u a y‖ₑ) y))
  have hNonneg (f : Torus2 → V) : 0 ≤ deterministicForceJetSize act (B b) f x k := by
    exact List.sum_nonneg fun _ hz => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
      exact norm_nonneg _
  have hVJet : ENNReal.ofReal ((b - a) ^ p * deterministicForceJetSize act (B b) (v b) x k)
      ≤ J * U a := by
    have hSum (words : List (List (Fin 2))) :
        ENNReal.ofReal (words.map (fun l => ‖covariantDerivativeWord act (B b) (v b) l x‖)).sum =
          (words.map (fun l => ‖covariantDerivativeWord act (B b) (v b) l x‖ₑ)).sum := by
      induction words with
      | nil => simp
      | cons l ls ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ENNReal.ofReal_add (norm_nonneg _) (List.sum_nonneg fun _ hz => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
          exact norm_nonneg _), ih, ofReal_norm]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr hab.le) _),
      deterministicForceJetSize, hSum]
    calc
      _ ≤ ENNReal.ofReal (b ^ p) * ((covariantDerivativeWords k).map
          (fun _ => M * U a * volume (univ : Set Torus2))).sum := by
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
          (sub_nonneg.mpr hab.le) (sub_le_self _ ha.1.le) (by dsimp [p]; positivity)))
          (List.sum_le_sum hVWord)
      _ = _ := by simp only [J, List.map_const', List.sum_replicate, nsmul_eq_mul]; ac_rfl
  have hSmooth {f : Torus2 → V} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj))
      (l : List (Fin 2)) :
      ContDiff ℝ (⊤ : ℕ∞) (covariantDerivativeWord act (B b) f l ∘ torusProj) := by
    induction l with
    | nil => exact hf
    | cons i l ih => exact contDiff_covD_comp_torusProj act hBslice (by simpa using ih) i
  have hWordSub (l : List (Fin 2)) : covariantDerivativeWord act (B b) (w b) l =
      covariantDerivativeWord act (B b) (u b) l - covariantDerivativeWord act (B b) (v b) l := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [covariantDerivativeWord, ih]
      rw [covD_sub_of_contDiff act (B b) ((hSmooth hUslice l).of_le (by simp))
        ((hSmooth hVslice l).of_le (by simp))]
  have hJet : deterministicForceJetSize act (B b) (u b) x k ≤
      deterministicForceJetSize act (B b) (w b) x k +
        deterministicForceJetSize act (B b) (v b) x k := by
    unfold deterministicForceJetSize
    rw [← List.sum_map_add]
    refine List.sum_le_sum fun l _ => ?_
    rw [hWordSub, Pi.sub_apply]
    simpa only [add_comm] using norm_le_insert'
      (covariantDerivativeWord act (B b) (u b) l x) (covariantDerivativeWord act (B b) (v b) l x)
  have hWeight : 0 ≤ (b - a) ^ p := Real.rpow_nonneg (sub_nonneg.mpr hab.le) _
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hJet hWeight)).trans ?_
  rw [mul_add, ENNReal.ofReal_add (mul_nonneg hWeight (hNonneg _)) (mul_nonneg hWeight (hNonneg _))]
  exact add_le_add hBoundW hVJet

end Proofs

end YangMillsGlobal
