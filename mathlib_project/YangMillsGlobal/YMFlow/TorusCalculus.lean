/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import YangMillsGlobal.Frozen.Setting.TorusPartial
public import YangMillsGlobal.Frozen.Setting.TorusProj

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Differentiation and integration on the two-torus
-/

public section

open MeasureTheory Set

namespace YangMillsGlobal

/-- The covering projection is an open quotient map. -/
theorem torusProj_isOpenQuotientMap : IsOpenQuotientMap torusProj :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

/-- Every point on the torus has a representative in the covering space. -/
theorem torusProj_surjective : Function.Surjective torusProj :=
  torusProj_isOpenQuotientMap.surjective

theorem continuous_of_continuous_comp_torusProj {E : Type*} [TopologicalSpace E]
    {h : Torus2 → E} (hh : Continuous (h ∘ torusProj)) : Continuous h :=
  torusProj_isOpenQuotientMap.continuous_comp_iff.mp hh

private theorem torusCalculus_translate (y : Fin 2 → ℝ) (j : Fin 2) (t : ℝ) :
    torusProj (y + t • Pi.single j 1) =
      torusProj y + Pi.single j (t : AddCircle (2 * Real.pi)) := by
  ext i
  by_cases hij : i = j
  · subst i
    simp [torusProj]
  · simp [torusProj, hij]

private theorem torusCalculus_hasDerivAt_line (y : Fin 2 → ℝ) (j : Fin 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => y + s • Pi.single j (1 : ℝ)) (Pi.single j 1) t := by
  simpa only [id, one_smul] using ((hasDerivAt_id t).smul_const (Pi.single j (1 : ℝ))).const_add y

theorem torusPartial_torusProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : Torus2 → E} {y : Fin 2 → ℝ} (hh : DifferentiableAt ℝ (h ∘ torusProj) y) (j : Fin 2) :
    torusPartial j h (torusProj y) = fderiv ℝ (h ∘ torusProj) y (Pi.single j 1) := by
  have hdiff : HasFDerivAt (h ∘ torusProj) (fderiv ℝ (h ∘ torusProj) y)
      (y + (0 : ℝ) • Pi.single j 1) := by simpa using hh.hasFDerivAt
  unfold torusPartial
  have hcurve : (fun t : ℝ => h (torusProj y + Pi.single j (↑t))) =
      (h ∘ torusProj) ∘ (fun t : ℝ => y + t • Pi.single j 1) := by
    funext t
    simp only [Function.comp_apply, torusCalculus_translate]
  rw [hcurve]
  exact (hdiff.comp_hasDerivAt 0 (torusCalculus_hasDerivAt_line y j 0)).deriv

/-- A continuous first derivative of the lift descends to a continuous partial derivative. -/
theorem continuous_torusPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : Torus2 → E} (hh : ContDiff ℝ 1 (h ∘ torusProj)) (j : Fin 2) :
    Continuous (torusPartial j h) := by
  apply continuous_of_continuous_comp_torusProj
  have heq : torusPartial j h ∘ torusProj =
      fun y => fderiv ℝ (h ∘ torusProj) y (Pi.single j 1) :=
    funext fun y => torusPartial_torusProj (hh.differentiable (by simp) y) j
  rw [heq]
  exact (hh.continuous_fderiv_apply (by simp)).comp
    (continuous_id.prodMk (continuous_const (y := Pi.single j 1)))

private theorem torusCalculus_integral_slice {h : Torus2 → ℝ}
    (hh : ContDiff ℝ 1 (h ∘ torusProj)) (j : Fin 2) (y : Fin 2 → ℝ) :
    ∫ z : AddCircle (2 * Real.pi), torusPartial j h (torusProj y + Pi.single j z) = 0 := by
  let F : ℝ → ℝ := fun t => h (torusProj (y + t • Pi.single j 1))
  let dF : ℝ → ℝ := fun t => torusPartial j h
    (torusProj y + Pi.single j (t : AddCircle (2 * Real.pi)))
  have hderiv (t : ℝ) : HasDerivAt F (dF t) t := by
    have hlift := hh.differentiable (by simp) (y + t • Pi.single j 1)
    have hcomp := hlift.hasFDerivAt.comp_hasDerivAt t (torusCalculus_hasDerivAt_line y j t)
    rw [← torusPartial_torusProj hlift j, torusCalculus_translate] at hcomp
    exact hcomp
  have hsingle : Continuous (fun t : ℝ =>
      (Pi.single j (t : AddCircle (2 * Real.pi)) : Torus2)) := by
    apply continuous_pi
    intro i
    by_cases hij : i = j
    · subst i
      simpa using AddCircle.continuous_mk' (2 * Real.pi)
    · simpa [hij] using (continuous_const (X := ℝ) (y := (0 : AddCircle (2 * Real.pi))))
  have hdF : Continuous dF := (continuous_torusPartial hh j).comp
    (continuous_const.add hsingle)
  rw [← AddCircle.intervalIntegral_preimage _ 0]
  change (∫ t in (0 : ℝ)..0 + 2 * Real.pi, dF t) = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hdF.intervalIntegrable _ _)]
  simp [F, torusCalculus_translate, AddCircle.coe_period]

theorem integral_torusPartial_eq_zero {h : Torus2 → ℝ} (hh : ContDiff ℝ 1 (h ∘ torusProj))
    (j : Fin 2) : ∫ x, torusPartial j h x = 0 := by
  let e := MeasurableEquiv.piFinTwo (fun _ => AddCircle (2 * Real.pi))
  have he : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinTwo (fun _ => AddCircle (2 * Real.pi))
  let g : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℝ :=
    fun z => torusPartial j h (e.symm z)
  have hgc : Continuous g :=
    (continuous_torusPartial hh j).comp (Homeomorph.piFinTwo _).symm.continuous
  have hg : Integrable g (volume.prod volume) :=
    hgc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have heq : (∫ x, torusPartial j h x) = ∫ z, g z ∂(volume.prod volume) := by
    simpa only [g, MeasurableEquiv.symm_apply_apply] using he.integral_comp' g
  rw [heq]
  fin_cases j
  · rw [integral_prod_symm _ hg]
    have hs (v : AddCircle (2 * Real.pi)) : (∫ u, g (u, v)) = 0 := by
      obtain ⟨b, hb⟩ := torusProj_surjective (![0, v] : Torus2)
      rw [← torusCalculus_integral_slice hh 0 b]
      apply integral_congr_ae
      filter_upwards [] with u
      change torusPartial 0 h (e.symm (u, v)) = torusPartial 0 h (torusProj b + Pi.single 0 u)
      apply congrArg (torusPartial 0 h)
      rw [hb]
      funext i
      fin_cases i <;> simp [e, MeasurableEquiv.piFinTwo, piFinTwoEquiv]
    simp [hs]
  · rw [integral_prod _ hg]
    have hs (u : AddCircle (2 * Real.pi)) : (∫ v, g (u, v)) = 0 := by
      obtain ⟨b, hb⟩ := torusProj_surjective (![u, 0] : Torus2)
      rw [← torusCalculus_integral_slice hh 1 b]
      apply integral_congr_ae
      filter_upwards [] with v
      change torusPartial 1 h (e.symm (u, v)) = torusPartial 1 h (torusProj b + Pi.single 1 v)
      apply congrArg (torusPartial 1 h)
      rw [hb]
      funext i
      fin_cases i <;> simp [e, MeasurableEquiv.piFinTwo, piFinTwoEquiv]
    simp [hs]

end YangMillsGlobal

end
