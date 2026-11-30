/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# The zero-action covariant heat kernel is the flat torus heat kernel

In §10 of `Yang-Mills_Global.tex`, this identifies the free scalar kernel in
`remark:curl_square_expectation_smoothB` (L12462–12468). Its spatial mass is one
in the energy identity displayed at L12464–12466.
-/

public section

namespace YangMillsGlobal

open MeasureTheory Set

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]

private theorem flatKernel_covD_zero (A : Torus2 → OneFormVal 𝔤) (j : Fin 2)
    (f : Torus2 → ℝ) : covD (0 : 𝔤 →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) A j f = torusPartial j f := by
  funext x
  simp only [covD, LinearMap.zero_apply, add_zero]

private theorem flatKernel_torusPartial_const (j : Fin 2) (c : ℝ) :
    torusPartial j (fun _ : Torus2 => c) = fun _ => 0 := by
  funext x
  simp [torusPartial]

private theorem flatKernel_isClassicalSolOn_one (I : Set ℝ) :
    IsClassicalSolOn (fun t => covLap (0 : 𝔤 →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
      ((fun _ _ => 0 : ℝ → Torus2 → OneFormVal 𝔤) t)) I (fun _ _ => (1 : ℝ)) := by
  refine ⟨contDiffOn_const, fun t _ x => ?_⟩
  simpa only [covLap, flatKernel_covD_zero, flatKernel_torusPartial_const,
    Finset.sum_const_zero] using hasDerivAt_const t (1 : ℝ)

variable [FiniteDimensional ℝ 𝔤]

/-- Mass one of the zero-action kernel on its positive-lag domain. -/
private theorem flatKernel_integral_apply_one_eq_one
    {p : ℝ → Torus2 → ℝ → Torus2 → ℝ →L[ℝ] ℝ}
    (hp : IsCovHeatKernel (0 : 𝔤 →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 2 (fun _ _ => 0) p)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ 2) (x : Torus2) :
    (∫ y, p s y t x 1) = 1 := by
  obtain ⟨u, hu, hu₀, huRep⟩ :=
    hp.2 s ⟨hs, hst.trans_le ht⟩ (fun _ => (1 : ℝ)) (contDiff_const (c := (1 : ℝ)))
  have hEq := eqOn_isClassicalSolOn_covLap (0 : 𝔤 →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
    (fun _ _ _ => by simp) (hst.trans_le ht) (B := fun _ _ => 0) contDiffOn_const
    hu (flatKernel_isClassicalSolOn_one (𝔤 := 𝔤) (Icc s 2)) hu₀
  have h1 := huRep t ⟨hst, ht⟩ x
  rw [hEq ⟨hst.le, ht⟩] at h1
  exact h1.symm

/-- Internal (flat kernel identification). On `0 < s < t ≤ 2`, a covariant heat kernel for the
zero action and zero background acts as the flat periodic heat kernel times the input. -/
theorem isCovHeatKernel_zero_apply_eq_torusHeatKernel_mul
    {p : ℝ → Torus2 → ℝ → Torus2 → ℝ →L[ℝ] ℝ}
    (hp : IsCovHeatKernel (0 : 𝔤 →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 2 (fun _ _ => 0) p)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ 2) (y x : Torus2) (v : ℝ) :
    p s y t x v = torusHeatKernel (t - s) (x - y) * v := by
  have hlag : 0 < t - s := sub_pos.mpr hst
  have ha : Continuous (fun z => p s z t x 1) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    let q (η : Fin 2 → ℝ) := (s, η, t, ξ)
    have hq : ContDiff ℝ (⊤ : ℕ∞) q :=
      contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
    have hslice : ContDiff ℝ (⊤ : ℕ∞) ((fun z => p s z t (torusProj ξ)) ∘ torusProj) :=
      contDiffOn_univ.mp (hp.1.comp hq.contDiffOn (fun _ _ => ⟨hs, hst, ht⟩))
    exact (continuous_of_continuous_comp_torusProj hslice.continuous).clm_apply
      continuous_const
  have hkc : Continuous (fun z => torusHeatKernel (t - s) (x - z)) :=
    (continuous_torusHeatKernel hlag).comp (continuous_const.sub continuous_id)
  have hbound (z : Torus2) : p s z t x 1 ≤ torusHeatKernel (t - s) (x - z) := by
    have h := Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew
      (0 : 𝔤 →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) (fun _ _ _ => by simp) hp hs hst ht
      (fun _ _ => contDiff_const) z x
    calc p s z t x 1 ≤ ‖p s z t x 1‖ := Real.le_norm_self _
      _ ≤ ‖p s z t x‖ * ‖(1 : ℝ)‖ := (p s z t x).le_opNorm 1
      _ ≤ torusHeatKernel (t - s) (x - z) := by simpa only [norm_one, mul_one] using h
  have hk_int : (∫ z, torusHeatKernel (t - s) (x - z)) = 1 := by
    have hsym : ∀ z : Torus2,
        torusHeatKernel (t - s) (x - z) = torusHeatKernel (t - s) (z - x) := by
      intro z
      calc
        _ = torusHeatKernel (t - s) (-(z - x)) :=
          congrArg (torusHeatKernel (t - s)) (neg_sub z x).symm
        _ = _ := torusHeatKernel_neg hlag _
    simp_rw [hsym]
    rw [integral_sub_right_eq_self (torusHeatKernel (t - s)) x, integral_torusHeatKernel hlag]
  have hgc : Continuous (fun z => torusHeatKernel (t - s) (x - z) - p s z t x 1) :=
    hkc.sub ha
  have hgi : (∫ z, (torusHeatKernel (t - s) (x - z) - p s z t x 1)) = 0 := by
    rw [integral_sub (hkc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (ha.integrable_of_hasCompactSupport (.of_compactSpace _)), hk_int,
      flatKernel_integral_apply_one_eq_one hp hs hst ht x, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun z => show 0 ≤ torusHeatKernel (t - s) (x - z) - p s z t x 1 from
      sub_nonneg.mpr (hbound z))
    (hgc.integrable_of_hasCompactSupport (.of_compactSpace _))).mp hgi
  have hy : torusHeatKernel (t - s) (x - y) - p s y t x 1 = 0 :=
    congrFun ((hgc.ae_eq_iff_eq (volume : Measure Torus2) continuous_zero).mp hae) y
  have h1 : p s y t x 1 = torusHeatKernel (t - s) (x - y) := (sub_eq_zero.mp hy).symm
  calc p s y t x v = p s y t x (v • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
    _ = v • p s y t x 1 := map_smul (p s y t x) v 1
    _ = torusHeatKernel (t - s) (x - y) * v := by rw [h1, smul_eq_mul, mul_comm]

/-- Internal (flat kernel identification).
Operator form of `isCovHeatKernel_zero_apply_eq_torusHeatKernel_mul`. -/
theorem isCovHeatKernel_zero_eq_torusHeatKernel_smul_id
    {p : ℝ → Torus2 → ℝ → Torus2 → ℝ →L[ℝ] ℝ}
    (hp : IsCovHeatKernel (0 : 𝔤 →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 2 (fun _ _ => 0) p)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ 2) (y x : Torus2) :
    p s y t x = torusHeatKernel (t - s) (x - y) • ContinuousLinearMap.id ℝ ℝ :=
  ContinuousLinearMap.ext fun v => by
    rw [isCovHeatKernel_zero_apply_eq_torusHeatKernel_mul hp hs hst ht y x v,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]

end YangMillsGlobal

end
