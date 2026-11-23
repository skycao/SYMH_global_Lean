module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Setting.TorusProj
public import YangMillsGlobal.Heat.CovariantGradientLocalization
public import YangMillsGlobal.Heat.HigherCovariantKernelGradients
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
import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Heat.BackwardKernelEquation
import YangMillsGlobal.Heat.CovariantIntegralCalculus
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CovariantSchauder
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.Monotonicity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeL1Smoothing
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Smoothing of the large Higgs field

Internal helpers for #103 using the large Higgs equation and Bochner identity in
`Yang-Mills_Global.tex` L6739–6760 and the smoothing estimate in L7032–7045, and the first- and
second-order covariant smoothing of scalar covariant heat solutions behind
`eq:rlinhiggsdet-estimate` (L6837–6841).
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

end YangMillsGlobal
