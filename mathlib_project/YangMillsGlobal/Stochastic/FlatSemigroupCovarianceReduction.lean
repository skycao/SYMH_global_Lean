/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.RhoEpsDyadicCutoffConvolution
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import YangMillsGlobal.Heat.PositiveTimeParametrix
import YangMillsGlobal.YMFlow.FlatHeat.Fourier
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.FlatHeat.TorusTranslation

/-! # The differentiated flat heat semigroup step (TeX L11823–11830)

Integrating out the intermediate point `z` uses the semigroup property of the
differentiated flat kernel. The change of variables `r ↦ t − r` turns the remaining
lag integral into the causal convolution `(ρ_ε ∗ χ_K)(t − s)`. -/

public section

open MeasureTheory Set
open scoped NNReal

namespace YangMillsGlobal

/-- Differentiated heat-kernel semigroup on the two-torus at positive times:
`∫ ∂ⱼ p_a(x − z) p_b(z − y) dz = ∂ⱼ p_{a+b}(x − y)`. -/
theorem integral_torusPartial_torusHeatKernel_sub_mul_torusHeatKernel_sub
    (j : Fin 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : Torus2) :
    (∫ z, torusPartial j (torusHeatKernel a) (x - z) * torusHeatKernel b (z - y)) =
      torusPartial j (torusHeatKernel (a + b)) (x - y) := by
  let g : C(Torus2, ℝ) :=
    ⟨fun z => torusHeatKernel b (z - y),
      (continuous_torusHeatKernel hb).comp (continuous_id.sub continuous_const)⟩
  let τ : ℝ≥0 := ⟨a, ha.le⟩
  have hτ : (0 : ℝ) < (τ : ℝ) := ha
  have hEvol : ⇑(flatHeatEvolution τ g) = fun w => torusHeatKernel (a + b) (w + -y) := by
    funext w
    rw [flatHeatEvolution_apply_pos_kernel_sub hτ, ← sub_eq_add_neg]
    change (∫ z, torusHeatKernel a (w - z) • torusHeatKernel b (z - y)) = _
    simp only [smul_eq_mul]
    rw [← integral_sub_left_eq_self
      (fun z => torusHeatKernel a (w - z) * torusHeatKernel b (z - y)) volume w]
    simp only [sub_sub_cancel, show ∀ z : Torus2, w - z - y = w - y - z from fun z => by abel]
    exact integral_torusHeatKernel_mul_sub ha hb (w - y)
  have hPartial := flatHeatEvolutionPartial_eq_torusPartial j hτ g x
  rw [flatHeatEvolutionPartial_apply_pos j hτ, hEvol,
    torusPartial_translate (torusHeatKernel (a + b)) (-y) x j, ← sub_eq_add_neg] at hPartial
  have htime : (τ : ℝ) = a := rfl
  have hkernel (z : Torus2) : g z = torusHeatKernel b (z - y) := rfl
  simpa only [smul_eq_mul, htime, hkernel] using hPartial

/-- The change of variables `r ↦ t − r` turns the lag integral into the causal
convolution `(ρ_ε ∗ χ_K)(t − s)`. -/
theorem intervalIntegral_dyadicCutoffN_sub_mul_rhoEps_sub (ρ χ : ℝ → ℝ) (ε K s t : ℝ) :
    (∫ r in s..t, dyadicCutoffN χ K (t - r) * rhoEps ρ ε (r - s)) =
      rhoEpsDyadicCutoffConv ρ ε χ K (t - s) := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun u => rhoEps ρ ε (t - s - u) * dyadicCutoffN χ K u) (a := s) (b := t) t
  rw [sub_self] at h
  change _ = ∫ r in (0 : ℝ)..(t - s), rhoEps ρ ε (t - s - r) * dyadicCutoffN χ K r
  rw [← h]
  refine intervalIntegral.integral_congr fun r _ => ?_
  show dyadicCutoffN χ K (t - r) * rhoEps ρ ε (r - s) =
    rhoEps ρ ε (t - s - (t - r)) * dyadicCutoffN χ K (t - r)
  rw [show t - s - (t - r) = r - s by ring, mul_comm]

/-- TeX L11823–11830 for one cutoff pair `(K, L)`: the unrenormalized fourfold
covariance, with causal times `s ∈ (0, t]` and `r ∈ (s, t]`, reduces exactly to the
twofold integral weighted by `(ρ_ε ∗ χ_K)(t − s) (ρ_ε χ_L)(t − s)`. -/
theorem integral_flatFourfoldCovariance_eq_twofold (ρ χ : ℝ → ℝ) (ε K L : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (x : Torus2) (k l : Fin 2) :
    (∫ s in (0 : ℝ)..t, ∫ y : Torus2, ∫ r in s..t, ∫ z : Torus2,
        dyadicCutoffN χ K (t - r) * rhoEps ρ ε (r - s) *
            (rhoEps ρ ε (t - s) * dyadicCutoffN χ L (t - s)) *
          (torusPartial k (torusHeatKernel (t - r)) (x - z) * torusHeatKernel (r - s) (z - y) *
            torusPartial l (torusHeatKernel (t - s)) (x - y))) =
      ∫ s in (0 : ℝ)..t, ∫ y : Torus2,
        rhoEpsDyadicCutoffConv ρ ε χ K (t - s) *
            (rhoEps ρ ε (t - s) * dyadicCutoffN χ L (t - s)) *
          (torusPartial k (torusHeatKernel (t - s)) (x - y) *
            torusPartial l (torusHeatKernel (t - s)) (x - y)) := by
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hst : s ≤ t := hs.2.le
  have hz : ∀ r ∈ Ioo s t, (∫ z : Torus2,
        dyadicCutoffN χ K (t - r) * rhoEps ρ ε (r - s) *
            (rhoEps ρ ε (t - s) * dyadicCutoffN χ L (t - s)) *
          (torusPartial k (torusHeatKernel (t - r)) (x - z) * torusHeatKernel (r - s) (z - y) *
            torusPartial l (torusHeatKernel (t - s)) (x - y))) =
      dyadicCutoffN χ K (t - r) * rhoEps ρ ε (r - s) *
        (rhoEps ρ ε (t - s) * dyadicCutoffN χ L (t - s) *
          (torusPartial k (torusHeatKernel (t - s)) (x - y) *
            torusPartial l (torusHeatKernel (t - s)) (x - y))) := by
    intro r hr
    have hsemi := integral_torusPartial_torusHeatKernel_sub_mul_torusHeatKernel_sub k
      (sub_pos.2 hr.2) (sub_pos.2 hr.1) x y
    rw [show t - r + (r - s) = t - s by ring] at hsemi
    rw [integral_const_mul, integral_mul_const, hsemi]
    ring
  calc (∫ r in s..t, ∫ z : Torus2,
        dyadicCutoffN χ K (t - r) * rhoEps ρ ε (r - s) *
            (rhoEps ρ ε (t - s) * dyadicCutoffN χ L (t - s)) *
          (torusPartial k (torusHeatKernel (t - r)) (x - z) * torusHeatKernel (r - s) (z - y) *
            torusPartial l (torusHeatKernel (t - s)) (x - y)))
      = ∫ r in s..t, dyadicCutoffN χ K (t - r) * rhoEps ρ ε (r - s) *
          (rhoEps ρ ε (t - s) * dyadicCutoffN χ L (t - s) *
            (torusPartial k (torusHeatKernel (t - s)) (x - y) *
              torusPartial l (torusHeatKernel (t - s)) (x - y))) := by
        rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun r hr => hz r hr
    _ = _ := by
        rw [intervalIntegral.integral_mul_const,
          intervalIntegral_dyadicCutoffN_sub_mul_rhoEps_sub]
        ring

end YangMillsGlobal

end
