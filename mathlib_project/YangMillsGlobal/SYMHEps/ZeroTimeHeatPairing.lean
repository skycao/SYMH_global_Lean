/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import YangMillsGlobal.SYMHEps.Uniqueness
public import YangMillsGlobal.SYMHEps.AdjointHeatPairing
public import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import YangMillsGlobal.Frozen.SYMHEps.IsSYMHEpsSol
public import YangMillsGlobal.Gauge.GaugeActionApproximation
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.Heat.PositiveTimeParametrix
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import YangMillsGlobal.Heat.PositiveTimeEvolution
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import YangMillsGlobal.SYMHEps.CoefficientGrowth
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Analysis.Real.Sqrt

/-!
# Backward flat heat pairing near time zero

The reversed positive slab has an endpoint with zero heat lag. The pairing
extends continuously to that endpoint and its derivative has an integrable
majorant controlled by the same adjoint's energy and dissipation. Negative
Hölder smoothing estimates retain the trace difference of the actual
regularized Yang–Mills–Higgs solutions.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval InnerProductSpace NNReal Topology

namespace YangMillsGlobal

/-- The positive-lag flat heat evolution differentiates to its flat Laplacian. -/
theorem hasDerivAt_flatHeatEvolution_eq_flatLap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {d : ℝ} (hd : 0 < d)
    (f : C(Torus2, E)) (hf : ContDiff ℝ 2 (f ∘ torusProj)) (x : Torus2) :
    HasDerivAt (fun r => flatHeatEvolution (Real.toNNReal r) f x)
      (flatLap (flatHeatEvolution (Real.toNNReal d) f) x) d := by
  let δ := Real.toNNReal d
  have hδ : (δ : ℝ) = d := Real.coe_toNNReal _ hd.le
  have hδ' : (0 : ℝ) < δ := by rwa [hδ]
  have h₁ (j : Fin 2) (g : C(Torus2, E)) (hg : ContDiff ℝ 1 (g ∘ torusProj)) :
      torusPartial j (flatHeatEvolution δ g) =
        flatHeatEvolution δ ⟨torusPartial j g, continuous_torusPartial hg j⟩ := by
    funext y
    rw [flatHeatEvolution_torusPartial_eq j hδ' g hg,
      flatHeatEvolutionPartial_eq_torusPartial j hδ' g y]
  let g (j : Fin 2) : C(Torus2, E) :=
    ⟨torusPartial j f, continuous_torusPartial (hf.of_le one_le_two) j⟩
  let h (j : Fin 2) : C(Torus2, E) :=
    ⟨torusPartial j (torusPartial j f), continuous_torusPartial
      (contDiff_torusPartial_of_contDiff_two hf j) j⟩
  have h₂ (j : Fin 2) : torusPartial j (torusPartial j (flatHeatEvolution δ f)) x =
      flatHeatEvolution δ (h j) x := by
    rw [h₁ j f (hf.of_le one_le_two)]
    exact congrFun (h₁ j (g j) (contDiff_torusPartial_of_contDiff_two hf j)) x
  apply (hasDerivAt_flatHeatEvolution_time_eq_integral_laplacian hd f x hf).congr_deriv
  change _ = flatLap (flatHeatEvolution δ f) x
  simp only [flatLap, Finset.smul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [h₂ j, flatHeatEvolution_apply_pos_kernel_sub hδ', hδ]
    rfl
  · intro j _
    have hk : Continuous (fun z => torusHeatKernel d (x - z)) :=
      (continuous_torusHeatKernel hd).comp (continuous_const.sub continuous_id)
    exact (hk.smul (h j).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem backwardFlatHeat_slab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a c d : ℝ} (hd : d < -a) (φ : C(Torus2, E))
    (hφ : ContDiff ℝ 2 (φ ∘ torusProj)) :
    ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) =>
        flatHeatEvolution (Real.toNNReal (-q.1 - a)) φ (torusProj q.2)) (Icc c d ×ˢ univ) ∧
      ∀ r ∈ Ioo c d, ∀ x, HasDerivAt (fun s => flatHeatEvolution (Real.toNNReal (-s - a)) φ x)
        (-flatLap (flatHeatEvolution (Real.toNNReal (-r - a)) φ) x) r := by
  refine ⟨?_, fun r hr x => ?_⟩
  · have hAff : ContDiff ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => (-q.1 - a, q.2)) :=
      (contDiff_fst.neg.sub contDiff_const).prodMk contDiff_snd
    exact ((contDiffOn_flatHeatEvolution_positive φ).of_le (by simp)).comp hAff.contDiffOn
      (fun q hq => ⟨show 0 < -q.1 - a by linarith [hq.1.2], mem_univ _⟩)
  · have hpos : 0 < -r - a := by linarith [hr.2]
    have hlin : HasDerivAt (fun s : ℝ => -s - a) (-1) r := (hasDerivAt_id' r).neg.sub_const a
    simpa only [Function.comp_def, neg_one_smul] using
      (hasDerivAt_flatHeatEvolution_eq_flatLap hpos φ hφ x).scomp r hlin

open intervalIntegral in
/-- Endpoint bound from an integrable majorant of `|h'|`; no measurability of `h'` needed. -/
theorem abs_sub_le_integral_of_hasDerivAt_abs_le {a b : ℝ} (hab : a ≤ b) {h h' k : ℝ → ℝ}
    (hc : ContinuousOn h (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt h (h' s) s)
    (hk : IntegrableOn k (Icc a b)) (hbd : ∀ s ∈ Ioo a b, |h' s| ≤ k s) :
    |h b - h a| ≤ ∫ s in a..b, k s := by
  have h₁ : h b - h a ≤ ∫ s in a..b, k s :=
    sub_le_integral_of_hasDeriv_right_of_le hab hc (fun s hs => (hd s hs).hasDerivWithinAt) hk
      (fun s hs => (le_abs_self _).trans (hbd s hs))
  have h₂ : -h b - -h a ≤ ∫ s in a..b, k s :=
    sub_le_integral_of_hasDeriv_right_of_le hab hc.neg
      (fun s hs => (hd s hs).neg.hasDerivWithinAt) hk
      (fun s hs => (neg_le_abs _).trans (hbd s hs))
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂]

/-- The exact pairing derivative for a backward flat heat field.
An interior time can be checked on a shorter slab with positive lag at
both endpoints, while the pairing itself reaches the zero lag. -/
theorem hasDerivAt_flatHeatLag_pairing_divergenceFormAdjointOp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    {c d : ℝ} {P Q : ℝ → Fin 2 → Torus2 → E →L[ℝ] E}
    {R : ℝ → Torus2 → E →L[ℝ] E} {w : ℝ → Torus2 → E}
    (φ : C(Torus2, E)) (hφ : ContDiff ℝ 2 (φ ∘ torusProj))
    (hP : ∀ j, ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => P q.1 j (torusProj q.2))
      (Icc c d ×ˢ univ))
    (hQ : ∀ j, ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => Q q.1 j (torusProj q.2))
      (Icc c d ×ˢ univ))
    (hR : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => R q.1 (torusProj q.2)) (Icc c d ×ˢ univ))
    (hw : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => w q.1 (torusProj q.2)) (Icc c d ×ˢ univ))
    (hwt : ∀ r ∈ Ioo c d, ∀ x, HasDerivAt (fun s => w s x)
      (divergenceFormAdjointOp (P r) (Q r) (R r) (w r) x) r)
    {r : ℝ} (hr : r ∈ Ioo c d) :
    let u (s : ℝ) (x : Torus2) := flatHeatEvolution (Real.toNNReal (d - s)) φ x
    HasDerivAt (fun s => ∫ x, inner ℝ (u s x) (w s x))
      (∫ x, (inner ℝ (u r x) ((R r x).adjoint (w r x) -
        ∑ j, (P r j x).adjoint (torusPartial j (w r) x)) +
        ∑ j, inner ℝ (torusPartial j (u r) x) ((Q r j x).adjoint (w r x)))) r := by
  intro u
  let e := (r + d) / 2
  have hre : r < e := by dsimp only [e]; linarith only [hr.2]
  have hed : e < d := by dsimp only [e]; linarith only [hr.2]
  have hce : c < e := hr.1.trans hre
  have hcs : Icc c e ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc c d ×ˢ univ :=
    prod_mono (Icc_subset_Icc_right hed.le) Subset.rfl
  have hLag (s : ℝ) : -s - -d = d - s := by ring
  have hHeat := backwardFlatHeat_slab (a := -d) (c := c) (d := e)
    (by simpa only [neg_neg] using hed) φ hφ
  have hu : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Icc c e ×ˢ univ) := by
    simpa only [u, hLag] using hHeat.1
  have hut (s : ℝ) (hs : s ∈ Ioo c e) (x : Torus2) :
      HasDerivAt (fun v => u v x) (-flatLap (u s) x) s := by
    simpa only [u, hLag] using hHeat.2 s hs x
  exact hasDerivAt_integral_inner_backwardHeat_divergenceFormAdjointOp hce
    (P := P) (Q := Q) (R := R) (u := u) (v := w)
    (fun j => (hP j).mono hcs) (fun j => (hQ j).mono hcs) (hR.mono hcs)
    hu (hw.mono hcs) hut (fun s hs => hwt s ⟨hs.1, hs.2.trans hed⟩) ⟨hr.1, hre⟩

open MeasureTheory Set
open scoped NNReal InnerProductSpace

/-- Continuity of the heat-lagged pairing on a closed reversed slab; the lag
`d - r` vanishes at `r = d`. -/
theorem continuous_flatHeatLagPairing
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (φ : C(Torus2, E)) (a d : ℝ) (w : ℝ → Torus2 → E)
    (hw : Continuous (fun q : Icc a d × Torus2 => w q.1 q.2)) :
    Continuous (fun r : Icc a d =>
      ∫ x, inner ℝ (flatHeatEvolution (Real.toNNReal (d - r)) φ x) (w r x)) := by
  have hlag : Continuous (fun r : Icc a d => Real.toNNReal (d - (r : ℝ))) :=
    continuous_real_toNNReal.comp (continuous_const.sub continuous_subtype_val)
  have hheat : Continuous (fun r : Icc a d =>
      flatHeatEvolution (E := E) (Real.toNNReal (d - (r : ℝ))) φ) :=
    (continuous_flatHeatEvolution φ).comp hlag
  have hev : Continuous (fun q : Icc a d × Torus2 =>
      flatHeatEvolution (E := E) (Real.toNNReal (d - (q.1 : ℝ))) φ q.2) :=
    continuous_eval.comp ((hheat.comp continuous_fst).prodMk continuous_snd)
  have hf : Continuous (fun q : Icc a d × Torus2 =>
      inner ℝ (flatHeatEvolution (E := E) (Real.toNNReal (d - (q.1 : ℝ))) φ q.2)
        (w q.1 q.2)) :=
    hev.inner hw
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ)
    (f := fun (r : Icc a d) x =>
      inner ℝ (flatHeatEvolution (E := E) (Real.toNNReal (d - (r : ℝ))) φ x) (w r x))
    hf isCompact_univ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A pointwise estimate of the exact backward heat and adjoint pairing
density. The two first-order terms retain the derivatives of the
respective fields. -/
theorem abs_adjointHeatPairing_density_le
    (u v : E) (du dv : Fin 2 → E) (P Q : Fin 2 → E →L[ℝ] E) (R : E →L[ℝ] E)
    {L M : ℝ} (hP : ∀ j, ‖P j‖ ≤ L) (hQ : ∀ j, ‖Q j‖ ≤ L) (hR : ‖R‖ ≤ M) :
    |inner ℝ u (R.adjoint v - ∑ j, (P j).adjoint (dv j)) +
        ∑ j, inner ℝ (du j) ((Q j).adjoint v)| ≤
      ‖u‖ * (M * ‖v‖ + L * ∑ j, ‖dv j‖) + (∑ j, ‖du j‖) * L * ‖v‖ := by
  have hOp (A : E →L[ℝ] E) (w : E) {C : ℝ} (hA : ‖A‖ ≤ C) :
      ‖A.adjoint w‖ ≤ C * ‖w‖ := by
    calc
      ‖A.adjoint w‖ ≤ ‖A.adjoint‖ * ‖w‖ := A.adjoint.le_opNorm w
      _ ≤ _ := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  have hSum : ‖∑ j, (P j).adjoint (dv j)‖ ≤ L * ∑ j, ‖dv j‖ := by
    calc
      _ ≤ ∑ j, ‖(P j).adjoint (dv j)‖ := norm_sum_le _ _
      _ ≤ ∑ j, L * ‖dv j‖ := Finset.sum_le_sum fun j _ => hOp (P j) (dv j) (hP j)
      _ = _ := (Finset.mul_sum ..).symm
  have hFirst : |inner ℝ u (R.adjoint v - ∑ j, (P j).adjoint (dv j))| ≤
      ‖u‖ * (M * ‖v‖ + L * ∑ j, ‖dv j‖) := by
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (hOp R v hR) hSum)) (norm_nonneg _))
  have hSecond : |∑ j, inner ℝ (du j) ((Q j).adjoint v)| ≤ (∑ j, ‖du j‖) * L * ‖v‖ := by
    calc
      _ ≤ ∑ j, |inner ℝ (du j) ((Q j).adjoint v)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, ‖du j‖ * (L * ‖v‖) := by
        apply Finset.sum_le_sum
        intro j _
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hOp (Q j) v (hQ j)) (norm_nonneg _))
      _ = _ := by rw [← Finset.sum_mul, mul_assoc]
  exact (abs_add_le _ _).trans (add_le_add hFirst hSecond)

/-- The three lag powers in the time-zero pairing estimate. Young's
inequality absorbs the first derivative of the adjoint into the same
dissipation term that the reversed energy bound controls. -/
theorem abs_adjointHeatPairing_density_le_lagPowers
    (u v : E) (du dv : Fin 2 → E) (P Q : Fin 2 → E →L[ℝ] E) (R : E →L[ℝ] E)
    {r κ M C : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hu : ‖u‖ ≤ M * r ^ (-(κ / 2)))
    (hdu : ∀ j, ‖du j‖ ≤ M * r ^ (-((1 + κ) / 2)))
    (hP : ∀ j, ‖P j‖ ≤ C * r ^ (-(κ / 2)))
    (hQ : ∀ j, ‖Q j‖ ≤ C * r ^ (-(κ / 2)))
    (hR : ‖R‖ ≤ C * r ^ (-κ)) :
    |inner ℝ u (R.adjoint v - ∑ j, (P j).adjoint (dv j)) +
        ∑ j, inner ℝ (du j) ((Q j).adjoint v)| ≤
      M * C * ((r ^ (-(3 * κ / 2)) + 2 * r ^ (-((1 + 2 * κ) / 2))) *
        (1 + ‖v‖ ^ 2) + (r ^ (-(2 * κ)) + ∑ j, ‖dv j‖ ^ 2)) := by
  let a := r ^ (-(κ / 2))
  let b := r ^ (-((1 + κ) / 2))
  let c := r ^ (-κ)
  let d := r ^ (-(3 * κ / 2))
  let e := r ^ (-((1 + 2 * κ) / 2))
  let f := r ^ (-(2 * κ))
  let V := ‖v‖
  let G := ∑ j : Fin 2, ‖dv j‖
  let H := ∑ j : Fin 2, ‖dv j‖ ^ 2
  have ha : 0 ≤ a := Real.rpow_nonneg hr.le _
  have hC₀ : 0 ≤ C * a := mul_nonneg hC ha
  have hC₁ : 0 ≤ C * c := mul_nonneg hC (Real.rpow_nonneg hr.le _)
  have hV : 0 ≤ V := norm_nonneg _
  have hG : 0 ≤ G := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hDu : ∑ j, ‖du j‖ ≤ 2 * (M * b) := by
    rw [Fin.sum_univ_two, two_mul]
    exact add_le_add (hdu 0) (hdu 1)
  have h₀ : a * c = d := by
    dsimp only [a, c, d]
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have h₁ : b * a = e := by
    dsimp only [a, b, e]
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have h₂ : a * a = c := by
    dsimp only [a, c]
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have h₃ : c ^ 2 = f := by
    dsimp only [c, f]
    rw [pow_two, ← Real.rpow_add hr]
    congr 1
    ring
  have hYoung : c * G ≤ f + H := by
    have hY (x : ℝ) : 2 * (c * x) ≤ c ^ 2 + x ^ 2 := by
      nlinarith only [sq_nonneg (c - x)]
    dsimp only [G, H]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, mul_add, ← h₃]
    linarith only [hY ‖dv 0‖, hY ‖dv 1‖, sq_nonneg ‖dv 0‖, sq_nonneg ‖dv 1‖]
  have hV' : V ≤ 1 + V ^ 2 := by nlinarith only [sq_nonneg (V - 1 / 2)]
  have hRate : 0 ≤ d + 2 * e := add_nonneg (Real.rpow_nonneg hr.le _)
    (mul_nonneg zero_le_two (Real.rpow_nonneg hr.le _))
  calc
    _ ≤ ‖u‖ * ((C * c) * V + (C * a) * G) + (∑ j, ‖du j‖) * (C * a) * V :=
      abs_adjointHeatPairing_density_le u v du dv P Q R hP hQ hR
    _ ≤ (M * a) * ((C * c) * V + (C * a) * G) + (2 * (M * b)) * (C * a) * V :=
      add_le_add
        (mul_le_mul_of_nonneg_right hu (add_nonneg (mul_nonneg hC₁ hV) (mul_nonneg hC₀ hG)))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDu hC₀) hV)
    _ = M * C * (((a * c) + 2 * (b * a)) * V + (a * a) * G) := by ring
    _ = M * C * ((d + 2 * e) * V + c * G) := by rw [h₀, h₁, h₂]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hV' hRate) hYoung) (mul_nonneg hM hC)

/-- Integrate the backward-heat pairing density against a finite spatial
measure using the energy bound of the same adjoint slice. -/
theorem abs_integral_pairing_density_le_of_energy
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f V D : X → ℝ} (hf : Integrable f μ) (hV : Integrable V μ) (hD : Integrable D μ)
    {C a b M : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hEnergy : (∫ x, V x ∂μ) ≤ M)
    (hDensity : ∀ x, |f x| ≤ C * (a * (1 + V x) + b + D x)) :
    |∫ x, f x ∂μ| ≤ C * (a * (μ.real Set.univ + M) + b * μ.real Set.univ + ∫ x, D x ∂μ) := by
  have h₁ : Integrable (fun x => 1 + V x) μ := (integrable_const 1).add hV
  have h₂ : Integrable (fun x => a * (1 + V x)) μ := h₁.const_mul a
  have h₃ : Integrable (fun x => a * (1 + V x) + b) μ := h₂.add (integrable_const b)
  have h₄ : Integrable (fun x => C * (a * (1 + V x) + b + D x)) μ :=
    (h₃.add hD).const_mul C
  calc
    _ ≤ ∫ x, |f x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, C * (a * (1 + V x) + b + D x) ∂μ := integral_mono hf.abs h₄ hDensity
    _ = C * (a * (μ.real Set.univ + ∫ x, V x ∂μ) + b * μ.real Set.univ + ∫ x, D x ∂μ) := by
      rw [integral_const_mul, integral_add h₃ hD, integral_add h₂ (integrable_const b),
        integral_const_mul, integral_add (integrable_const 1) hV]
      simp only [integral_const, smul_eq_mul, mul_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hEnergy) ha)
        le_rfl) le_rfl) hC

/-- An integrable backward-heat singularity at the right endpoint has a
bound uniform over subintervals of the given maximum length. -/
theorem intervalIntegrable_and_integral_rightEndpoint_rpow_neg_le
    {c d T p : ℝ} (hcd : c ≤ d) (hT : d - c ≤ T) (hp : p < 1) :
    IntervalIntegrable (fun r : ℝ => (d - r) ^ (-p)) volume c d ∧
      (∫ r in c..d, (d - r) ^ (-p)) ≤ T ^ (1 - p) / (1 - p) := by
  have hp' : -1 < -p := neg_lt_neg hp
  have hInt : IntervalIntegrable (fun r : ℝ => r ^ (-p)) volume 0 (d - c) :=
    intervalIntegral.intervalIntegrable_rpow' hp'
  refine ⟨?_, ?_⟩
  · simpa only [sub_zero, sub_sub_cancel] using (hInt.comp_sub_left d).symm
  · have hShift := intervalIntegral.integral_comp_sub_left (a := c) (b := d)
      (fun r : ℝ => r ^ (-p)) d
    rw [sub_self] at hShift
    rw [hShift]
    exact (integral_rpow_neg_le (a := 0) (b := d - c) le_rfl hp).trans
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (sub_nonneg.2 hcd) hT
        (sub_nonneg.2 hp.le)) (sub_nonneg.2 hp.le))

/-- Integrate the three lag powers and the adjoint dissipation over the
same reversed slab. -/
theorem integral_adjointPairing_lagMajorant_le
    {c d T p q r C M ν E : ℝ} (hcd : c ≤ d) (hT : d - c ≤ T)
    (hp : p < 1) (hq : q < 1) (hr : r < 1)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hν : 0 ≤ ν)
    {D : ℝ → ℝ} (hD : IntervalIntegrable D volume c d) (hED : (∫ s in c..d, D s) ≤ E) :
    let J (e : ℝ) := T ^ (1 - e) / (1 - e)
    let G (s : ℝ) := C * (M * ((d - s) ^ (-p) + 2 * (d - s) ^ (-q)) +
      ν * (d - s) ^ (-r) + D s)
    IntervalIntegrable G volume c d ∧
      (∫ s in c..d, G s) ≤ C * (M * (J p + 2 * J q) + ν * J r + E) := by
  intro J G
  obtain ⟨hIp, hp'⟩ := intervalIntegrable_and_integral_rightEndpoint_rpow_neg_le hcd hT hp
  obtain ⟨hIq, hq'⟩ := intervalIntegrable_and_integral_rightEndpoint_rpow_neg_le hcd hT hq
  obtain ⟨hIr, hr'⟩ := intervalIntegrable_and_integral_rightEndpoint_rpow_neg_le hcd hT hr
  have hpq : IntervalIntegrable (fun s => (d - s) ^ (-p) + 2 * (d - s) ^ (-q))
      volume c d := hIp.add (hIq.const_mul 2)
  have hLeft : IntervalIntegrable
      (fun s => M * ((d - s) ^ (-p) + 2 * (d - s) ^ (-q)) + ν * (d - s) ^ (-r))
      volume c d := (hpq.const_mul M).add (hIr.const_mul ν)
  refine ⟨(hLeft.add hD).const_mul C, ?_⟩
  dsimp only [G, J]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hLeft hD,
    intervalIntegral.integral_add (hpq.const_mul M) (hIr.const_mul ν),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hIp (hIq.const_mul 2), intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add hp' (mul_le_mul_of_nonneg_left hq' zero_le_two)) hM)
      (mul_le_mul_of_nonneg_left hr' hν)) hED) hC

section PairingEstimate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- A backward flat heat pairing changes by at most the integral of its
weighted energy majorant over the reversed slab. -/
theorem abs_flatHeatLagPairing_sub_le_of_slab_energy
    {c d T κ η C H : ℝ} (hcd : c < d) (hT : d - c ≤ T) (hκ : κ < 1 / 2)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hH : 0 ≤ H)
    {P Q : ℝ → Fin 2 → Torus2 → E →L[ℝ] E} {R : ℝ → Torus2 → E →L[ℝ] E}
    {w : ℝ → Torus2 → E} (φ : C(Torus2, E)) (hφ : ContDiff ℝ 2 (φ ∘ torusProj))
    (hP : ∀ j, ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => P q.1 j (torusProj q.2))
      (Icc c d ×ˢ univ))
    (hQ : ∀ j, ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => Q q.1 j (torusProj q.2))
      (Icc c d ×ˢ univ))
    (hR : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => R q.1 (torusProj q.2)) (Icc c d ×ˢ univ))
    (hw : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => w q.1 (torusProj q.2)) (Icc c d ×ˢ univ))
    (hwt : ∀ r ∈ Ioo c d, ∀ x, HasDerivAt (fun s => w s x)
      (divergenceFormAdjointOp (P r) (Q r) (R r) (w r) x) r)
    (hEnergy : ∀ r ∈ Icc c d, (∫ x, ‖w r x‖ ^ 2) ≤ H)
    (hDissipation : (∫ r in c..d, ∫ x, ∑ j, ‖torusPartial j (w r) x‖ ^ 2) ≤ H)
    (hU : ∀ r ∈ Ioo c d, ∀ x, ‖flatHeatEvolution (Real.toNNReal (d - r)) φ x‖ ≤
      η * (d - r) ^ (-(κ / 2)))
    (hDU : ∀ r ∈ Ioo c d, ∀ j x, ‖torusPartial j (flatHeatEvolution (Real.toNNReal (d - r)) φ) x‖ ≤
      η * (d - r) ^ (-((1 + κ) / 2)))
    (hPnorm : ∀ r ∈ Ioo c d, ∀ j x, ‖P r j x‖ ≤ C * (d - r) ^ (-(κ / 2)))
    (hQnorm : ∀ r ∈ Ioo c d, ∀ j x, ‖Q r j x‖ ≤ C * (d - r) ^ (-(κ / 2)))
    (hRnorm : ∀ r ∈ Ioo c d, ∀ x, ‖R r x‖ ≤ C * (d - r) ^ (-κ)) :
    let ν := (volume : Measure Torus2).real univ
    let J (e : ℝ) := T ^ (1 - e) / (1 - e)
    |(∫ x, inner ℝ (φ x) (w d x)) -
      (∫ x, inner ℝ (flatHeatEvolution (Real.toNNReal (d - c)) φ x) (w c x))| ≤
      η * C * ((ν + H) * (J (3 * κ / 2) + 2 * J ((1 + 2 * κ) / 2)) + ν * J (2 * κ) + H) := by
  intro ν J
  let u (r : ℝ) (x : Torus2) := flatHeatEvolution (Real.toNNReal (d - r)) φ x
  let F (r : ℝ) := ∫ x, inner ℝ (u r x) (w r x)
  let density (r : ℝ) (x : Torus2) :=
    inner ℝ (u r x) ((R r x).adjoint (w r x) -
      ∑ j, (P r j x).adjoint (torusPartial j (w r) x)) +
      ∑ j, inner ℝ (torusPartial j (u r) x) ((Q r j x).adjoint (w r x))
  let D (r : ℝ) (x : Torus2) := ∑ j, ‖torusPartial j (w r) x‖ ^ 2
  have hwc := continuous_torusLift_slab (f := w) hw.continuousOn
  have hFc : ContinuousOn F (Icc c d) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_flatHeatLagPairing φ c d w hwc
  have hDiff (r : ℝ) (hr : r ∈ Ioo c d) : HasDerivAt F (∫ x, density r x) r :=
    hasDerivAt_flatHeatLag_pairing_divergenceFormAdjointOp φ hφ hP hQ hR hw hwt hr
  have hwDeriv (j : Fin 2) : Continuous (fun q : Icc c d × Torus2 =>
      torusPartial j (w q.1) q.2) := by
    have h := contDiffOn_torusPartial_lift (f := w) hcd (m := 1)
      (by simpa only [one_add_one_eq_two] using hw) j
    exact continuous_torusLift_slab (f := fun r => torusPartial j (w r)) h.continuousOn
  have hDc : Continuous (fun q : Icc c d × Torus2 => D q.1 q.2) :=
    continuous_finsetSum _ fun j _ => (hwDeriv j).norm.pow 2
  have hDI : IntervalIntegrable (fun r => ∫ x, D r x) volume c d := by
    apply ContinuousOn.intervalIntegrable_of_Icc hcd.le
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : Icc c d => ∫ x, D r x)
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (s := univ)
      (f := fun (r : Icc c d) x => D r x) hDc isCompact_univ
  have hν : 0 ≤ ν := ENNReal.toReal_nonneg
  obtain ⟨hI, hIntegral⟩ := integral_adjointPairing_lagMajorant_le hcd.le hT
    (p := 3 * κ / 2) (q := (1 + 2 * κ) / 2) (r := 2 * κ)
    (by linarith) (by linarith) (by linarith) (mul_nonneg hη hC)
    (add_nonneg hν hH) hν hDI hDissipation
  let G (r : ℝ) := η * C * ((ν + H) *
    ((d - r) ^ (-(3 * κ / 2)) + 2 * (d - r) ^ (-((1 + 2 * κ) / 2))) +
    ν * (d - r) ^ (-(2 * κ)) + ∫ x, D r x)
  have hGI : IntegrableOn G (Icc c d) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hcd.le).mp hI
  have hDensity (r : ℝ) (hr : r ∈ Ioo c d) : |∫ x, density r x| ≤ G r := by
    have hr' := Ioo_subset_Icc_self hr
    let r₀ : Icc c d := ⟨r, hr'⟩
    have hLag : 0 < d - r := sub_pos.mpr hr.2
    have hw₀ : Continuous (w r) := hwc.comp (continuous_const (y := r₀) |>.prodMk continuous_id)
    have hD₀ (j : Fin 2) : Continuous (torusPartial j (w r)) :=
      (hwDeriv j).comp (continuous_const (y := r₀) |>.prodMk continuous_id)
    have hP₀ (j : Fin 2) : Continuous (P r j) :=
      (continuous_torusLift_slab (f := fun s => P s j) (hP j)).comp
        (continuous_const (y := r₀) |>.prodMk continuous_id)
    have hQ₀ (j : Fin 2) : Continuous (Q r j) :=
      (continuous_torusLift_slab (f := fun s => Q s j) (hQ j).continuousOn).comp
        (continuous_const (y := r₀) |>.prodMk continuous_id)
    have hR₀ : Continuous (R r) :=
      (continuous_torusLift_slab hR).comp
        (continuous_const (y := r₀) |>.prodMk continuous_id)
    have hu₀ : Continuous (u r) := (flatHeatEvolution (Real.toNNReal (d - r)) φ).continuous
    have huDeriv (j : Fin 2) : Continuous (torusPartial j (u r)) := by
      have h : (0 : ℝ) < (Real.toNNReal (d - r) : ℝ≥0) := by
        rwa [Real.coe_toNNReal _ hLag.le]
      have hFunction : torusPartial j (u r) =
          ⇑(flatHeatEvolutionPartial j (d - r) φ) := by
        funext x
        simpa only [u, Real.coe_toNNReal _ hLag.le] using
          (flatHeatEvolutionPartial_eq_torusPartial j h φ x).symm
      rw [hFunction]
      exact (flatHeatEvolutionPartial j (d - r) φ).continuous
    let adj : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
      ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
    have hLeft : Continuous (fun x => (R r x).adjoint (w r x) -
        ∑ j, (P r j x).adjoint (torusPartial j (w r) x)) :=
      ((adj.continuous.comp hR₀).clm_apply hw₀).sub
        (continuous_finsetSum _ fun j _ => (adj.continuous.comp (hP₀ j)).clm_apply (hD₀ j))
    have hf : Continuous (density r) := (hu₀.inner hLeft).add
      (continuous_finsetSum _ fun j _ => (huDeriv j).inner
        ((adj.continuous.comp (hQ₀ j)).clm_apply hw₀))
    have hDcontinuous : Continuous (D r) :=
      hDc.comp (continuous_const (y := r₀) |>.prodMk continuous_id)
    have hDInt : Integrable (D r) volume :=
      hDcontinuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hEin : Integrable (fun x => ‖w r x‖ ^ 2) volume :=
      (hw₀.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let a := (d - r) ^ (-(3 * κ / 2)) + 2 * (d - r) ^ (-((1 + 2 * κ) / 2))
    let b := (d - r) ^ (-(2 * κ))
    have ha : 0 ≤ a := add_nonneg (Real.rpow_nonneg hLag.le _)
      (mul_nonneg zero_le_two (Real.rpow_nonneg hLag.le _))
    have hb (x : Torus2) : |density r x| ≤ η * C * (a * (1 + ‖w r x‖ ^ 2) + b + D r x) := by
      have hp := abs_adjointHeatPairing_density_le_lagPowers
        (u r x) (w r x) (fun j => torusPartial j (u r) x)
        (fun j => torusPartial j (w r) x) (fun j => P r j x) (fun j => Q r j x) (R r x)
        hLag hη hC (hU r hr x) (fun j => hDU r hr j x) (fun j => hPnorm r hr j x)
        (fun j => hQnorm r hr j x) (hRnorm r hr x)
      simpa only [density, D, a, b, add_assoc] using hp
    have h := abs_integral_pairing_density_le_of_energy
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      hEin hDInt (mul_nonneg hη hC) ha (hEnergy r hr') hb
    simpa only [G, ν, a, b, mul_comm a, mul_comm b] using h
  have hEnd := le_trans
    (abs_sub_le_integral_of_hasDerivAt_abs_le hcd.le hFc hDiff hGI hDensity) hIntegral
  simpa only [F, u, sub_self, Real.toNNReal_zero, flatHeatEvolution_zero,
    ContinuousLinearMap.id_apply] using hEnd

end PairingEstimate

section FlatHeatNegHolder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Public pointwise copy of the private `map_flatHeatEvolution`
(`Heat/PositiveTimeEvolutionKernelSmooth.lean`). -/
theorem flatHeatEvolution_clmComp_apply (L : E →L[ℝ] F) (r : ℝ≥0) (f : C(Torus2, E))
    (x : Torus2) :
    flatHeatEvolution r (⟨fun y => L (f y), L.continuous.comp f.continuous⟩ : C(Torus2, F)) x =
      L (flatHeatEvolution r f x) := by
  by_cases hr : (0 : ℝ) < r
  · have hI : Integrable (fun y => torusHeatKernel r (x - y) • f y) volume :=
      (((continuous_torusHeatKernel hr).comp (continuous_const.sub continuous_id)).smul
        f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [flatHeatEvolution_apply_pos_kernel_sub hr, flatHeatEvolution_apply_pos_kernel_sub hr,
      ← L.integral_comp_comm hI]
    simp only [map_smul, ContinuousMap.coe_mk]
  · have hr₀ : r = 0 := NNReal.eq (le_antisymm (le_of_not_gt hr) r.property)
    simp only [hr₀, flatHeatEvolution_zero, ContinuousLinearMap.id_apply, ContinuousMap.coe_mk]

/-- Negative Hölder smoothing of a represented datum at lag `m ∈ (0, 1]`. -/
theorem rpow_mul_norm_flatHeatEvolution_le_of_negHolderNorm_le {κ η m : ℝ} (hκ : 0 < κ)
    (hη : 0 ≤ η) (hm : m ∈ Ioc (0 : ℝ) 1) {Z : TestDual E} (hZ : IsDistribution Z)
    (hZη : negHolderNorm (-κ) Z ≤ ENNReal.ofReal η) {f : C(Torus2, E)}
    (hf : IsRepresentedBy Z f) (y : Torus2) :
    m ^ (κ / 2) * ‖flatHeatEvolution (Real.toNNReal m) f y‖ ≤ η := by
  have hle := (le_negHolderNorm_of_isDistribution (neg_lt_zero.mpr hκ) hZ hm y).trans hZη
  rw [← flatHeatEvolution_eq_heatFlow hm.1 f hf y, neg_neg, ← ofReal_norm,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hm.1.le _)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hη).mp hle

/-- Any positive lag, sup norm: split `σ = (σ − min σ 1) + min σ 1` and contract. -/
theorem min_rpow_mul_norm_flatHeatEvolution_le {κ η σ : ℝ} (hη : 0 ≤ η) (hσ : 0 < σ)
    {f : C(Torus2, E)}
    (hH : ∀ m ∈ Ioc (0 : ℝ) 1, ∀ y,
      m ^ (κ / 2) * ‖flatHeatEvolution (Real.toNNReal m) f y‖ ≤ η) :
    min σ 1 ^ (κ / 2) * ‖flatHeatEvolution (Real.toNNReal σ) f‖ ≤ η := by
  have hm : min σ 1 ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hσ one_pos, min_le_right _ _⟩
  have hp : 0 ≤ min σ 1 ^ (κ / 2) := Real.rpow_nonneg hm.1.le _
  have hg : min σ 1 ^ (κ / 2) * ‖flatHeatEvolution (Real.toNNReal (min σ 1)) f‖ ≤ η := by
    rw [← Real.norm_of_nonneg hp, ← norm_smul]
    refine (ContinuousMap.norm_le _ hη).mpr fun y => ?_
    rw [ContinuousMap.smul_apply, norm_smul, Real.norm_of_nonneg hp]
    exact hH _ hm y
  have hsplit : flatHeatEvolution (Real.toNNReal σ) f =
      flatHeatEvolution (Real.toNNReal (σ - min σ 1))
        (flatHeatEvolution (Real.toNNReal (min σ 1)) f) := by
    rw [← flatHeatEvolution_add,
      Real.toNNReal_add_toNNReal (sub_nonneg.mpr (min_le_left σ 1)) hm.1.le, sub_add_cancel]
  rw [hsplit]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hp) hg
  let g : C(Torus2, E) := flatHeatEvolution (Real.toNNReal (min σ 1)) f
  let lag : ℝ≥0 := Real.toNNReal (σ - min σ 1)
  have hop := (flatHeatEvolution (E := E) lag).le_opNorm g
  have hcontraction := mul_le_mul_of_nonneg_right
    (norm_flatHeatEvolution_le_one (E := E) lag) (norm_nonneg g)
  rw [one_mul] at hcontraction
  exact hop.trans hcontraction

theorem min_rpow_mul_norm_flatHeatEvolution_apply_le {κ η σ : ℝ} (hη : 0 ≤ η) (hσ : 0 < σ)
    {f : C(Torus2, E)}
    (hH : ∀ m ∈ Ioc (0 : ℝ) 1, ∀ y,
      m ^ (κ / 2) * ‖flatHeatEvolution (Real.toNNReal m) f y‖ ≤ η) (x : Torus2) :
    min σ 1 ^ (κ / 2) * ‖flatHeatEvolution (Real.toNNReal σ) f x‖ ≤ η :=
  (mul_le_mul_of_nonneg_left ((flatHeatEvolution _ f).norm_coe_le_norm x)
    (Real.rpow_nonneg (le_min hσ.le zero_le_one) _)).trans
    (min_rpow_mul_norm_flatHeatEvolution_le hη hσ hH)

private theorem rearrange_flatHeatDerivative_bound (p q c r g : ℝ) :
    p * q * (c * r * g) = c * (p * g) * (q * r) := by ring

/-- The derivative estimate follows from the semigroup split at half the lag. -/
theorem exists_mul_norm_torusPartial_flatHeatEvolution_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {κ η σ : ℝ}, 0 ≤ η → 0 < σ → ∀ {f : C(Torus2, E)},
      (∀ m ∈ Ioc (0 : ℝ) 1, ∀ y,
        m ^ (κ / 2) * ‖flatHeatEvolution (Real.toNNReal m) f y‖ ≤ η) →
      ∀ (j : Fin 2) (x : Torus2), min (σ / 2) 1 ^ (κ / 2) * (σ / 2) ^ (1 / 2 : ℝ) *
        ‖torusPartial j (flatHeatEvolution (Real.toNNReal σ) f) x‖ ≤ C * η := by
  choose C hC hD using fun j : Fin 2 => exists_norm_flatHeatEvolutionPartial_le (E := E) j
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i, ?_⟩
  intro κ η σ hη hσ f hH j x
  have hh : 0 < σ / 2 := half_pos hσ
  have hcoe : ((Real.toNNReal (σ / 2) : ℝ≥0) : ℝ) = σ / 2 := Real.coe_toNNReal _ hh.le
  have hhN : (0 : ℝ) < Real.toNNReal (σ / 2) := by rw [hcoe]; exact hh
  have hsplit : flatHeatEvolution (Real.toNNReal σ) f =
      flatHeatEvolution (Real.toNNReal (σ / 2))
        (flatHeatEvolution (Real.toNNReal (σ / 2)) f) := by
    rw [← flatHeatEvolution_add, Real.toNNReal_add_toNNReal hh.le hh.le, add_halves]
  rw [hsplit, ← flatHeatEvolutionPartial_eq_torusPartial j hhN, hcoe]
  have hG := min_rpow_mul_norm_flatHeatEvolution_le hη hh hH
  let g : C(Torus2, E) := flatHeatEvolution (Real.toNNReal (σ / 2)) f
  let D : C(Torus2, E) →L[ℝ] C(Torus2, E) := flatHeatEvolutionPartial j (σ / 2)
  have hd := hD j (σ / 2) hh
  have hg₀ : 0 ≤ ‖g‖ := norm_nonneg g
  have hop : ‖flatHeatEvolutionPartial j (σ / 2)
        (flatHeatEvolution (Real.toNNReal (σ / 2)) f) x‖ ≤
      C j * (σ / 2) ^ (-(1 / 2 : ℝ)) * ‖flatHeatEvolution (Real.toNNReal (σ / 2)) f‖ :=
    (ContinuousMap.norm_coe_le_norm (D g) x).trans
      ((D.le_opNorm g).trans (mul_le_mul_of_nonneg_right hd hg₀))
  have hq : (σ / 2) ^ (1 / 2 : ℝ) * (σ / 2) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero]
  have hp : 0 ≤ min (σ / 2) 1 ^ (κ / 2) := Real.rpow_nonneg (le_min hh.le zero_le_one) _
  have hq₀ : 0 ≤ (σ / 2) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hh.le _
  have hCj : C j ≤ ∑ i, C i := Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ j)
  calc min (σ / 2) 1 ^ (κ / 2) * (σ / 2) ^ (1 / 2 : ℝ) *
        ‖flatHeatEvolutionPartial j (σ / 2) (flatHeatEvolution (Real.toNNReal (σ / 2)) f) x‖
      ≤ min (σ / 2) 1 ^ (κ / 2) * (σ / 2) ^ (1 / 2 : ℝ) *
          (C j * (σ / 2) ^ (-(1 / 2 : ℝ)) * ‖flatHeatEvolution (Real.toNNReal (σ / 2)) f‖) :=
        mul_le_mul_of_nonneg_left hop (mul_nonneg hp hq₀)
    _ = C j * (min (σ / 2) 1 ^ (κ / 2) * ‖flatHeatEvolution (Real.toNNReal (σ / 2)) f‖) *
          ((σ / 2) ^ (1 / 2 : ℝ) * (σ / 2) ^ (-(1 / 2 : ℝ))) :=
        rearrange_flatHeatDerivative_bound _ _ _ _ _
    _ ≤ (∑ i, C i) * η := by
        rw [hq, mul_one]
        exact mul_le_mul hCj hG (mul_nonneg hp hg₀)
          (Finset.sum_nonneg fun i _ => hC i)

/-- Converting the `min σ 1` weight back to `σ` on a lag `σ ≤ T`. -/
theorem rpow_le_max_one_rpow_mul_min_rpow {κ σ T : ℝ} (hκ : 0 ≤ κ) (hσ : 0 < σ)
    (hσT : σ ≤ T) : σ ^ (κ / 2) ≤ max 1 T ^ (κ / 2) * min σ 1 ^ (κ / 2) := by
  have hk : 0 ≤ κ / 2 := div_nonneg hκ zero_le_two
  rcases le_total σ 1 with h | h
  · rw [min_eq_left h]
    exact le_mul_of_one_le_left (Real.rpow_nonneg hσ.le _)
      (Real.one_le_rpow (le_max_left _ _) hk)
  · rw [min_eq_right h, Real.one_rpow, mul_one]
    exact Real.rpow_le_rpow hσ.le (hσT.trans (le_max_right _ _)) hk

/-- Public copy of the private `negHolderNorm_sub_tendsto_of_sameTrace`
(`Heat/RoughPropagationUniqueness.lean`). -/
theorem tendsto_negHolderNorm_sub_of_sameTrace_zeroTime {κ T : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T)
    (W W' : ℝ → TestDual E) (hW : IsContNegHolderOn (-κ) (Icc 0 T) W)
    (hW' : IsContNegHolderOn (-κ) (Icc 0 T) W') (hEq : W 0 = W' 0) :
    Tendsto (fun s => negHolderNorm (-κ) (W s - W' s)) (𝓝[Ioc 0 T] 0) (𝓝 0) := by
  have hα := neg_lt_zero.mpr hκ
  have hZ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hMono : 𝓝[Ioc (0 : ℝ) T] 0 ≤ 𝓝[Icc 0 T] 0 := nhdsWithin_mono _ Ioc_subset_Icc_self
  have hAdd := ((hW.2 0 hZ).mono_left hMono).add ((hW'.2 0 hZ).mono_left hMono)
  simp only [zero_add] at hAdd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hAdd
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_mem_nhdsWithin (s := Ioc (0 : ℝ) T)] with s hs
  have hA := (hW.1 s (Ioc_subset_Icc_self hs)).1.sub (hW.1 0 hZ).1
  have hB := (hW'.1 s (Ioc_subset_Icc_self hs)).1.sub (hW'.1 0 hZ).1
  rw [show W s - W' s = (W s - W 0) + -(W' s - W' 0) by rw [hEq]; abel]
  exact (negHolderNorm_add_le_of_isDistribution hα hA hB.neg).trans_eq
    (by rw [negHolderNorm_neg])

end FlatHeatNegHolder

section SymhPairHeat

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable def symhPairToLp : OneFormVal 𝔤 × V →L[ℝ] WithLp 2 (OneFormVal 𝔤 × V) :=
  LinearMap.toContinuousLinearMap (WithLp.linearEquiv 2 ℝ (OneFormVal 𝔤 × V)).symm.toLinearMap

private noncomputable def symhPairField (fA : C(Torus2, OneFormVal 𝔤)) (fΦ : C(Torus2, V)) :
    C(Torus2, WithLp 2 (OneFormVal 𝔤 × V)) :=
  ⟨fun x => WithLp.toLp 2 (fA x, fΦ x),
    (symhPairToLp (𝔤 := 𝔤) (V := V)).continuous.comp (fA.continuous.prodMk fΦ.continuous)⟩

private theorem symhPair_toLp_eq_add (p : OneFormVal 𝔤) (q : V) :
    (WithLp.toLp 2 (p, q) : WithLp 2 (OneFormVal 𝔤 × V)) =
      symhPairToLp (ContinuousLinearMap.inl ℝ (OneFormVal 𝔤) V p) +
        symhPairToLp (ContinuousLinearMap.inr ℝ (OneFormVal 𝔤) V q) := by
  have h : symhPairToLp ((p, 0) : OneFormVal 𝔤 × V) + symhPairToLp (0, q) =
      symhPairToLp (p, q) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact h.symm

/-- Heat bound at lags in `(0, 1]` for the pair, from the two component trace bounds. -/
private theorem exists_rpow_mul_norm_flatHeatEvolution_symhPair_le :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {κ ηA ηΦ : ℝ}, 0 < κ → 0 ≤ ηA → 0 ≤ ηΦ →
      ∀ {ZA : TestDual (OneFormVal 𝔤)} {ZΦ : TestDual V} {fA : C(Torus2, OneFormVal 𝔤)}
        {fΦ : C(Torus2, V)}, IsDistribution ZA → IsDistribution ZΦ →
        negHolderNorm (-κ) ZA ≤ ENNReal.ofReal ηA → negHolderNorm (-κ) ZΦ ≤ ENNReal.ofReal ηΦ →
        IsRepresentedBy ZA fA → IsRepresentedBy ZΦ fΦ →
        ∀ m ∈ Ioc (0 : ℝ) 1, ∀ y : Torus2, m ^ (κ / 2) *
          ‖flatHeatEvolution (Real.toNNReal m) (symhPairField fA fΦ) y‖ ≤ c * (ηA + ηΦ) := by
  let L₁ : OneFormVal 𝔤 →L[ℝ] WithLp 2 (OneFormVal 𝔤 × V) :=
    (symhPairToLp (𝔤 := 𝔤) (V := V)).comp (ContinuousLinearMap.inl ℝ (OneFormVal 𝔤) V)
  let L₂ : V →L[ℝ] WithLp 2 (OneFormVal 𝔤 × V) :=
    (symhPairToLp (𝔤 := 𝔤) (V := V)).comp (ContinuousLinearMap.inr ℝ (OneFormVal 𝔤) V)
  refine ⟨max ‖L₁‖ ‖L₂‖, le_max_of_le_left (ContinuousLinearMap.opNorm_nonneg L₁), ?_⟩
  intro κ ηA ηΦ hκ hηA hηΦ ZA ZΦ fA fΦ hZA hZΦ hεA hεΦ hrA hrΦ m hm y
  have hsplit : symhPairField fA fΦ =
      (⟨fun x => L₁ (fA x), L₁.continuous.comp fA.continuous⟩ : C(Torus2, _)) +
        ⟨fun x => L₂ (fΦ x), L₂.continuous.comp fΦ.continuous⟩ :=
    ContinuousMap.ext fun x => symhPair_toLp_eq_add (fA x) (fΦ x)
  have hval : flatHeatEvolution (Real.toNNReal m) (symhPairField fA fΦ) y =
      L₁ (flatHeatEvolution (Real.toNNReal m) fA y) +
        L₂ (flatHeatEvolution (Real.toNNReal m) fΦ y) := by
    rw [hsplit, map_add, ContinuousMap.add_apply, flatHeatEvolution_clmComp_apply,
      flatHeatEvolution_clmComp_apply]
  have hp : 0 ≤ m ^ (κ / 2) := Real.rpow_nonneg hm.1.le _
  have hbA := rpow_mul_norm_flatHeatEvolution_le_of_negHolderNorm_le hκ hηA hm hZA hεA hrA y
  have hbΦ := rpow_mul_norm_flatHeatEvolution_le_of_negHolderNorm_le hκ hηΦ hm hZΦ hεΦ hrΦ y
  have hL₁ := le_max_left ‖L₁‖ ‖L₂‖
  have hL₂ := le_max_right ‖L₁‖ ‖L₂‖
  rw [hval]
  calc m ^ (κ / 2) * ‖L₁ (flatHeatEvolution (Real.toNNReal m) fA y) +
          L₂ (flatHeatEvolution (Real.toNNReal m) fΦ y)‖
      ≤ m ^ (κ / 2) * (‖L₁‖ * ‖flatHeatEvolution (Real.toNNReal m) fA y‖ +
          ‖L₂‖ * ‖flatHeatEvolution (Real.toNNReal m) fΦ y‖) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
          (add_le_add (L₁.le_opNorm _) (L₂.le_opNorm _))) hp
    _ = ‖L₁‖ * (m ^ (κ / 2) * ‖flatHeatEvolution (Real.toNNReal m) fA y‖) +
          ‖L₂‖ * (m ^ (κ / 2) * ‖flatHeatEvolution (Real.toNNReal m) fΦ y‖) := by ring
    _ ≤ max ‖L₁‖ ‖L₂‖ * ηA + max ‖L₁‖ ‖L₂‖ * ηΦ :=
        add_le_add
          (mul_le_mul hL₁ hbA
            (mul_nonneg hp (norm_nonneg (flatHeatEvolution (Real.toNNReal m) fA y)))
            ((ContinuousLinearMap.opNorm_nonneg L₁).trans hL₁))
          (mul_le_mul hL₂ hbΦ
            (mul_nonneg hp (norm_nonneg (flatHeatEvolution (Real.toNNReal m) fΦ y)))
            ((ContinuousLinearMap.opNorm_nonneg L₂).trans hL₂))
    _ = max ‖L₁‖ ‖L₂‖ * (ηA + ηΦ) := by ring

/-- Value and first-derivative bounds for the flat heat flow, at lag `τ − a`, of the exact
coupled difference `(A a − A' a, Φ a − Φ' a)`, linear in the negative Hölder norms of the two
actual trace differences at time `a`. The constant does not depend on `a`, `τ`, `x` or `η`.
Internal helper; not the source uniqueness result. -/
theorem exists_symhDiff_flatHeat_negHolder_bounds (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {Φ₀ : TestDual V} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {CA : 𝔤 →ₗ[ℝ] 𝔤} {CΦ : V →ₗ[ℝ] V} {ξε : ℝ → Torus2 → OneFormVal 𝔤} {ζε : ℝ → Torus2 → V}
    {A A' : ℝ → Torus2 → OneFormVal 𝔤} {Φ Φ' : ℝ → Torus2 → V} (hκ : 0 < κ)
    (h : IsSYMHEpsSol S κ T A₀ Φ₀ B CA CΦ ξε ζε A Φ)
    (h' : IsSYMHEpsSol S κ T A₀ Φ₀ B CA CΦ ξε ζε A' Φ')
    {aA aA' : ℝ → TestDual (OneFormVal 𝔤)} {aΦ aΦ' : ℝ → TestDual V}
    (haA : IsContNegHolderOn (-κ) (Icc 0 T) aA) (haA' : IsContNegHolderOn (-κ) (Icc 0 T) aA')
    (haΦ : IsContNegHolderOn (-κ) (Icc 0 T) aΦ) (haΦ' : IsContNegHolderOn (-κ) (Icc 0 T) aΦ')
    (hrA : ∀ t ∈ Ioc 0 T, IsRepresentedBy (aA t) (A t))
    (hrA' : ∀ t ∈ Ioc 0 T, IsRepresentedBy (aA' t) (A' t))
    (hrΦ : ∀ t ∈ Ioc 0 T, IsRepresentedBy (aΦ t) (Φ t))
    (hrΦ' : ∀ t ∈ Ioc 0 T, IsRepresentedBy (aΦ' t) (Φ' t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Ioc 0 T, ∀ {ηA ηΦ : ℝ}, 0 ≤ ηA → 0 ≤ ηΦ →
      negHolderNorm (-κ) (aA a - aA' a) ≤ ENNReal.ofReal ηA →
      negHolderNorm (-κ) (aΦ a - aΦ' a) ≤ ENNReal.ofReal ηΦ →
      ∀ φ : C(Torus2, WithLp 2 (OneFormVal 𝔤 × V)),
        (∀ x, φ x = WithLp.toLp 2 (A a x - A' a x, Φ a x - Φ' a x)) →
        ∀ τ, a < τ → ∀ x : Torus2,
          min (τ - a) 1 ^ (κ / 2) * ‖flatHeatEvolution (Real.toNNReal (τ - a)) φ x‖ ≤
              C * (ηA + ηΦ) ∧
            ∀ j : Fin 2, min ((τ - a) / 2) 1 ^ (κ / 2) * ((τ - a) / 2) ^ (1 / 2 : ℝ) *
                ‖torusPartial j (flatHeatEvolution (Real.toNNReal (τ - a)) φ) x‖ ≤
              C * (ηA + ηΦ) := by
  obtain ⟨c, hc, hH⟩ := exists_rpow_mul_norm_flatHeatEvolution_symhPair_le (𝔤 := 𝔤) (V := V)
  obtain ⟨D, hD, hDer⟩ :=
    exists_mul_norm_torusPartial_flatHeatEvolution_le (E := WithLp 2 (OneFormVal 𝔤 × V))
  refine ⟨(1 + D) * c, mul_nonneg (by linarith) hc, ?_⟩
  intro a ha ηA ηΦ hηA hηΦ hεA hεΦ φ hφ τ hτ x
  have haI : a ∈ Icc 0 T := Ioc_subset_Icc_self ha
  have cA := continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice h.2.1 ha).continuous
  have cA' :=
    continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice h'.2.1 ha).continuous
  have cΦ :=
    continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice h.2.2.1 ha).continuous
  have cΦ' :=
    continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice h'.2.2.1 ha).continuous
  let fA : C(Torus2, OneFormVal 𝔤) := ⟨fun x => A a x - A' a x, cA.sub cA'⟩
  let fΦ : C(Torus2, V) := ⟨fun x => Φ a x - Φ' a x, cΦ.sub cΦ'⟩
  have hφe : φ = symhPairField fA fΦ := ContinuousMap.ext fun x => hφ x
  have hRA : IsRepresentedBy (aA a - aA' a) fA :=
    (hrA a ha).sub (hrA' a ha) (integrable_of_continuous_torus cA)
      (integrable_of_continuous_torus cA')
  have hRΦ : IsRepresentedBy (aΦ a - aΦ' a) fΦ :=
    (hrΦ a ha).sub (hrΦ' a ha) (integrable_of_continuous_torus cΦ)
      (integrable_of_continuous_torus cΦ')
  have hHφ := hH hκ hηA hηΦ ((haA.1 a haI).1.sub (haA'.1 a haI).1)
    ((haΦ.1 a haI).1.sub (haΦ'.1 a haI).1) hεA hεΦ hRA hRΦ
  have hη : 0 ≤ c * (ηA + ηΦ) := mul_nonneg hc (add_nonneg hηA hηΦ)
  have hσ : 0 < τ - a := sub_pos.mpr hτ
  have hcC : c * (ηA + ηΦ) ≤ (1 + D) * c * (ηA + ηΦ) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hc (by linarith)) (add_nonneg hηA hηΦ)
  rw [hφe]
  refine ⟨(min_rpow_mul_norm_flatHeatEvolution_apply_le hη hσ hHφ x).trans hcC, fun j => ?_⟩
  refine (hDer hη hσ hHφ j x).trans ?_
  calc D * (c * (ηA + ηΦ)) = D * c * (ηA + ηΦ) := by ring
    _ ≤ (1 + D) * c * (ηA + ηΦ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hc)
        (add_nonneg hηA hηΦ)

end SymhPairHeat

/-- Unweight the value and spatial derivative bounds at a positive heat
lag. The full and half lags use the same upper time bound. -/
theorem heatLag_value_and_partial_le_rpow
    {κ σ T M v D : ℝ} (hκ : 0 ≤ κ) (hσ : 0 < σ) (hσT : σ ≤ T)
    (hv : 0 ≤ v) (hD : 0 ≤ D)
    (hV : min σ 1 ^ (κ / 2) * v ≤ M)
    (hP : min (σ / 2) 1 ^ (κ / 2) * (σ / 2) ^ (1 / 2 : ℝ) * D ≤ M) :
    v ≤ ((max 1 T) ^ (κ / 2) * M) * σ ^ (-(κ / 2)) ∧
      D ≤ ((max 1 T) ^ (κ / 2) * (2 : ℝ) ^ ((1 + κ) / 2) * M) *
        σ ^ (-((1 + κ) / 2)) := by
  let γ := κ / 2
  let β := (1 + κ) / 2
  let K := (max 1 T) ^ γ
  have hK : 0 ≤ K := Real.rpow_nonneg ((show (0 : ℝ) ≤ 1 by norm_num).trans (le_max_left _ _)) _
  have hHalf : 0 < σ / 2 := div_pos hσ zero_lt_two
  have hHalfT : σ / 2 ≤ T := (by linarith only [hσ] : σ / 2 ≤ σ).trans hσT
  have hUnweight {s l X A : ℝ} (hs : 0 < s) (h : s ^ l * X ≤ A) :
      X ≤ A * s ^ (-l) := by
    have hInv : s ^ (-l) * s ^ l = 1 := by
      rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]
    calc
      X = s ^ (-l) * (s ^ l * X) := by rw [← mul_assoc, hInv, one_mul]
      _ ≤ s ^ (-l) * A := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hs.le _)
      _ = _ := mul_comm _ _
  have hValue : σ ^ γ * v ≤ K * M := by
    calc
      _ ≤ (K * min σ 1 ^ γ) * v := mul_le_mul_of_nonneg_right
        (rpow_le_max_one_rpow_mul_min_rpow hκ hσ hσT) hv
      _ = K * (min σ 1 ^ γ * v) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hV hK
  have hPartial : (σ / 2) ^ β * D ≤ K * M := by
    have hβ : γ + 1 / 2 = β := by dsimp only [γ, β]; ring
    calc
      _ = ((σ / 2) ^ γ * (σ / 2) ^ (1 / 2 : ℝ)) * D := by rw [← Real.rpow_add hHalf, hβ]
      _ ≤ ((K * min (σ / 2) 1 ^ γ) * (σ / 2) ^ (1 / 2 : ℝ)) * D :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (rpow_le_max_one_rpow_mul_min_rpow hκ hHalf hHalfT) (Real.rpow_nonneg hHalf.le _)) hD
      _ = K * (min (σ / 2) 1 ^ γ * (σ / 2) ^ (1 / 2 : ℝ) * D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP hK
  refine ⟨hUnweight hσ hValue, (hUnweight hHalf hPartial).trans_eq ?_⟩
  rw [Real.div_rpow hσ.le (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
  ring

/-- The pointwise adjoint energy weight controls both first-order
coefficients and the reduced zeroth-order coefficient at the backward heat lag.
Here `t` is forward time and `r` is the elapsed lag since the positive cutoff. -/
theorem adjoint_coefficient_lag_bounds_of_energyWeight
    {κ K r t T Z : ℝ} {P Q : Fin 2 → ℝ}
    (hκ : 0 ≤ κ) (hK : 0 ≤ K) (hr : 0 < r) (hrt : r ≤ t) (htT : t ≤ T)
    (hP : ∀ j, 0 ≤ P j) (hQ : ∀ j, 0 ≤ Q j) (hZ : 0 ≤ Z)
    (hW : (1 / 2 : ℝ) * ∑ j, (P j + Q j) ^ 2 + Z ≤ K * (1 + t ^ (-κ))) :
    let L := K * (1 + T ^ κ)
    (∀ j, P j + Q j ≤ Real.sqrt (2 * L) * r ^ (-(κ / 2))) ∧ Z ≤ L * r ^ (-κ) := by
  intro L
  have ht : 0 < t := hr.trans_le hrt
  have hrT : r ≤ T := hrt.trans htT
  have hneg : t ^ (-κ) ≤ r ^ (-κ) :=
    Real.rpow_le_rpow_of_nonpos hr hrt (neg_nonpos.2 hκ)
  have hunit : 1 ≤ T ^ κ * r ^ (-κ) := by
    calc
      1 = r ^ κ * r ^ (-κ) := by rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr.le hrT hκ)
        (Real.rpow_nonneg hr.le _)
  have hMajor : K * (1 + t ^ (-κ)) ≤ L * r ^ (-κ) := by
    dsimp only [L]
    rw [mul_assoc, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left ((add_le_add hunit hneg).trans_eq (add_comm _ _)) hK
  have hN : 0 ≤ L := mul_nonneg hK (add_nonneg zero_le_one
    (Real.rpow_nonneg (hr.le.trans hrT) _))
  have hSum : 0 ≤ ∑ j, (P j + Q j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  refine ⟨fun j => ?_, by linarith only [hSum, hW.trans hMajor]⟩
  have hj : (P j + Q j) ^ 2 ≤ ∑ k, (P k + Q k) ^ 2 :=
    Finset.single_le_sum (f := fun k => (P k + Q k) ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  have hSq : (P j + Q j) ^ 2 ≤ (2 * L) * r ^ (-κ) := by
    have h := hW.trans hMajor
    linarith only [hj, h, hZ]
  calc
    P j + Q j = Real.sqrt ((P j + Q j) ^ 2) := (Real.sqrt_sq (add_nonneg (hP j) (hQ j))).symm
    _ ≤ Real.sqrt ((2 * L) * r ^ (-κ)) := Real.sqrt_le_sqrt hSq
    _ = Real.sqrt (2 * L) * r ^ (-(κ / 2)) := by
      rw [Real.sqrt_mul (mul_nonneg zero_le_two hN), Real.sqrt_eq_rpow (r ^ (-κ)),
        ← Real.rpow_mul hr.le]
      have hExp : -κ * (1 / 2 : ℝ) = -(κ / 2) := by ring
      rw [hExp]

end YangMillsGlobal

end
