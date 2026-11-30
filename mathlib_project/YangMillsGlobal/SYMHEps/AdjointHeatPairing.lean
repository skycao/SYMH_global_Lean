/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.SYMHEps.Uniqueness

import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The backward heat pairing for the time-reversed slab adjoint -/

public section

open MeasureTheory Set
open scoped ContDiff

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Exact time derivative of the spatial pairing of a backward heat field `u` (`∂ₛ u = −Δu`)
with a solution `v` of the reversed adjoint equation `∂ₛ v = L*ₛ v` on a closed slab. Both
Laplacians cancel, and the divergence `∂ⱼ(Qⱼ* v)` is moved onto `u`; no coefficient is
differentiated. -/
theorem hasDerivAt_integral_inner_backwardHeat_divergenceFormAdjointOp {c d : ℝ} (hcd : c < d)
    {P Q : ℝ → Fin 2 → Torus2 → E →L[ℝ] E} {R : ℝ → Torus2 → E →L[ℝ] E}
    {u v : ℝ → Torus2 → E}
    (hP : ∀ j, ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => P q.1 j (torusProj q.2))
      (Icc c d ×ˢ univ))
    (hQ : ∀ j, ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => Q q.1 j (torusProj q.2))
      (Icc c d ×ˢ univ))
    (hR : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => R q.1 (torusProj q.2))
      (Icc c d ×ˢ univ))
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Icc c d ×ˢ univ))
    (hv : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => v q.1 (torusProj q.2))
      (Icc c d ×ˢ univ))
    (hut : ∀ r ∈ Ioo c d, ∀ x, HasDerivAt (fun s => u s x) (-flatLap (u r) x) r)
    (hvt : ∀ r ∈ Ioo c d, ∀ x, HasDerivAt (fun s => v s x)
      (divergenceFormAdjointOp (P r) (Q r) (R r) (v r) x) r)
    {t : ℝ} (ht : t ∈ Ioo c d) :
    HasDerivAt (fun s => ∫ x, inner ℝ (u s x) (v s x))
      (∫ x, (inner ℝ (u t x) (ContinuousLinearMap.adjoint (R t x) (v t x) -
          ∑ j, ContinuousLinearMap.adjoint (P t j x) (torusPartial j (v t) x)) +
        ∑ j, inner ℝ (torusPartial j (u t) x)
          (ContinuousLinearMap.adjoint (Q t j x) (v t x)))) t := by
  have htI : t ∈ Icc c d := Ioo_subset_Icc_self ht
  have huC := continuous_torusLift_slab (f := u) hu.continuousOn
  have hvC := continuous_torusLift_slab (f := v) hv.continuousOn
  have hLapC : Continuous (fun q : Icc c d × Torus2 => flatLap (u q.1) q.2) := by
    have hPartial (j : Fin 2) :=
      contDiffOn_torusPartial_lift (f := u) hcd (m := 1)
        (by simpa only [one_add_one_eq_two] using hu) j
    unfold flatLap
    refine continuous_finsetSum _ fun j _ => ?_
    have h := contDiffOn_torusPartial_lift (f := fun r => torusPartial j (u r)) hcd (m := 0)
      (by simpa only [zero_add] using hPartial j) j
    exact continuous_torusLift_slab (f := fun r => torusPartial j (torusPartial j (u r)))
      h.continuousOn
  have hAdjC := continuous_divergenceFormAdjointOp_slab hcd hP hQ hR hv
  have hD := hasDerivAt_sliceIntegral_unique (f := fun s x => inner ℝ (u s x) (v s x))
    (df := fun s x => inner ℝ (u s x) (divergenceFormAdjointOp (P s) (Q s) (R s) (v s) x) +
      inner ℝ (-flatLap (u s) x) (v s x))
    (huC.inner hvC) ((huC.inner hAdjC).add (hLapC.neg.inner hvC))
    (fun r hr x => (hut r hr x).inner ℝ (hvt r hr x)) ht
  refine hD.congr_deriv ?_
  -- slice regularity at `t`
  have hu2 : ContDiff ℝ 2 (u t ∘ torusProj) := contDiff_torusLift_slice hu htI
  have hv2 : ContDiff ℝ 2 (v t ∘ torusProj) := contDiff_torusLift_slice hv htI
  have hu1 : ContDiff ℝ 1 (u t ∘ torusProj) := hu2.of_le (by simp)
  have hv1 : ContDiff ℝ 1 (v t ∘ torusProj) := hv2.of_le (by simp)
  have huc := continuous_of_continuous_comp_torusProj hu2.continuous
  have hvc := continuous_of_continuous_comp_torusProj hv2.continuous
  have hQt (j : Fin 2) : ContDiff ℝ 1 (Q t j ∘ torusProj) :=
    contDiff_torusLift_slice (f := fun s => Q s j) (hQ j) htI
  have hQc (j : Fin 2) := continuous_of_continuous_comp_torusProj (hQt j).continuous
  have hPc (j : Fin 2) : Continuous (P t j) :=
    (continuous_torusLift_slab (f := fun r => P r j) (hP j)).comp
      (continuous_const (y := (⟨t, htI⟩ : Icc c d)) |>.prodMk continuous_id)
  have hRc : Continuous (R t) :=
    (continuous_torusLift_slab (f := R) hR).comp
      (continuous_const (y := (⟨t, htI⟩ : Icc c d)) |>.prodMk continuous_id)
  let adjoint : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hAdj := adjoint.continuous
  have hQv (j : Fin 2) :
      ContDiff ℝ 1 ((fun z => ContinuousLinearMap.adjoint (Q t j z) (v t z)) ∘ torusProj) :=
    (adjoint.contDiff.comp (hQt j)).clm_apply hv1
  have hdu (j : Fin 2) := continuous_torusPartial hu1 j
  have hdv (j : Fin 2) := continuous_torusPartial hv1 j
  have hI {f : Torus2 → ℝ} (hf : Continuous f) : Integrable f volume :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  -- the target integrand and the three vanishing integration-by-parts blocks
  let G (x : Torus2) : ℝ :=
    inner ℝ (u t x) (ContinuousLinearMap.adjoint (R t x) (v t x) -
        ∑ j, ContinuousLinearMap.adjoint (P t j x) (torusPartial j (v t) x)) +
      ∑ j, inner ℝ (torusPartial j (u t) x) (ContinuousLinearMap.adjoint (Q t j x) (v t x))
  let Z₁ (j : Fin 2) (x : Torus2) : ℝ :=
    inner ℝ (u t x) (torusPartial j (torusPartial j (v t)) x) +
      inner ℝ (torusPartial j (u t) x) (torusPartial j (v t) x)
  let Z₂ (j : Fin 2) (x : Torus2) : ℝ :=
    inner ℝ (torusPartial j (u t) x) (torusPartial j (v t) x) +
      inner ℝ (torusPartial j (torusPartial j (u t)) x) (v t x)
  let Y (j : Fin 2) (x : Torus2) : ℝ :=
    inner ℝ (u t x)
        (torusPartial j (fun z => ContinuousLinearMap.adjoint (Q t j z) (v t z)) x) +
      inner ℝ (torusPartial j (u t) x) (ContinuousLinearMap.adjoint (Q t j x) (v t x))
  have hZ₁ (j : Fin 2) : ∫ x, Z₁ j x = 0 :=
    integral_inner_torusPartial_add_eq_zero_unique hu1
      (contDiff_torusPartial_of_contDiff_two hv2 j) j
  have hZ₂ (j : Fin 2) : ∫ x, Z₂ j x = 0 :=
    integral_inner_torusPartial_add_eq_zero_unique
      (contDiff_torusPartial_of_contDiff_two hu2 j) hv1 j
  have hY (j : Fin 2) : ∫ x, Y j x = 0 :=
    integral_inner_torusPartial_add_eq_zero_unique hu1 (hQv j) j
  have hGc : Continuous G :=
    (huc.inner (((hAdj.comp hRc).clm_apply hvc).sub
      (continuous_finsetSum _ fun j _ => (hAdj.comp (hPc j)).clm_apply (hdv j)))).add
      (continuous_finsetSum _ fun j _ => (hdu j).inner ((hAdj.comp (hQc j)).clm_apply hvc))
  have hZ₁c (j : Fin 2) : Continuous (Z₁ j) :=
    (huc.inner (continuous_torusPartial (contDiff_torusPartial_of_contDiff_two hv2 j) j)).add
      ((hdu j).inner (hdv j))
  have hZ₂c (j : Fin 2) : Continuous (Z₂ j) :=
    ((hdu j).inner (hdv j)).add
      ((continuous_torusPartial (contDiff_torusPartial_of_contDiff_two hu2 j) j).inner hvc)
  have hYc (j : Fin 2) : Continuous (Y j) :=
    (huc.inner (continuous_torusPartial (hQv j) j)).add
      ((hdu j).inner ((hAdj.comp (hQc j)).clm_apply hvc))
  have hPt (x : Torus2) :
      inner ℝ (u t x) (divergenceFormAdjointOp (P t) (Q t) (R t) (v t) x) +
          inner ℝ (-flatLap (u t) x) (v t x) =
        G x + (Z₁ 0 x + Z₁ 1 x) - (Z₂ 0 x + Z₂ 1 x) - (Y 0 x + Y 1 x) := by
    simp only [divergenceFormAdjointOp_apply, flatLap, G, Z₁, Z₂, Y, Fin.sum_univ_two,
      inner_add_right, inner_sub_right, inner_add_left, inner_neg_left]
    ring
  calc (∫ x, (inner ℝ (u t x) (divergenceFormAdjointOp (P t) (Q t) (R t) (v t) x) +
          inner ℝ (-flatLap (u t) x) (v t x)))
      = ∫ x, (G x + (Z₁ 0 x + Z₁ 1 x) - (Z₂ 0 x + Z₂ 1 x) - (Y 0 x + Y 1 x)) :=
        integral_congr_ae (Filter.Eventually.of_forall hPt)
    _ = ∫ x, G x := by
        have hZ₁s := hI ((hZ₁c 0).add (hZ₁c 1))
        have hZ₂s := hI ((hZ₂c 0).add (hZ₂c 1))
        have hYs := hI ((hYc 0).add (hYc 1))
        have hGZ := hI (hGc.add ((hZ₁c 0).add (hZ₁c 1)))
        have hGZZ := hI ((hGc.add ((hZ₁c 0).add (hZ₁c 1))).sub ((hZ₂c 0).add (hZ₂c 1)))
        have hSubY := integral_sub hGZZ hYs
        have hSubZ := integral_sub hGZ hZ₂s
        have hAddZ := integral_add (hI hGc) hZ₁s
        simp only [Pi.add_apply, Pi.sub_apply] at hSubY hSubZ hAddZ
        rw [hSubY, hSubZ, hAddZ,
          integral_add (hI (hZ₁c 0)) (hI (hZ₁c 1)), integral_add (hI (hZ₂c 0)) (hI (hZ₂c 1)),
          integral_add (hI (hYc 0)) (hI (hYc 1)), hZ₁ 0, hZ₁ 1, hZ₂ 0, hZ₂ 1, hY 0, hY 1]
        ring

end YangMillsGlobal

end
