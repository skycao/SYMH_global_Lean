/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.TorusCalculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Formal adjoints of parabolic operators on the torus

Periodic integration by parts gives the spatial adjoint of the flat Laplacian
and lower-order coefficients. Time reflection gives the smooth coefficients
used in the backward equation on a positive-time slab.
-/

public section

open MeasureTheory
open scoped BigOperators ContDiff

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem integral_inner_torusPartial_eq_neg {u v : Torus2 → E}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj)) (j : Fin 2) :
    ∫ x, inner ℝ (torusPartial j u x) (v x) =
      -∫ x, inner ℝ (u x) (torusPartial j v x) := by
  let pairing (x : Torus2) := inner ℝ (u x) (v x)
  have hp : ContDiff ℝ 1 (pairing ∘ torusProj) := hu.inner ℝ hv
  have hPartial (x : Torus2) :
      torusPartial j pairing x =
        inner ℝ (torusPartial j u x) (v x) + inner ℝ (u x) (torusPartial j v x) := by
    obtain ⟨y, rfl⟩ := torusProj_surjective x
    have hud := hu.differentiable (by simp) y
    have hvd := hv.differentiable (by simp) y
    rw [torusPartial_torusProj (hp.differentiable (by simp) y),
      torusPartial_torusProj hud, torusPartial_torusProj hvd]
    simpa only [pairing, Function.comp_def, add_comm] using
      fderiv_inner_apply ℝ hud hvd (Pi.single j 1)
  have huc := continuous_of_continuous_comp_torusProj hu.continuous
  have hvc := continuous_of_continuous_comp_torusProj hv.continuous
  have hLeft : Continuous (fun x => inner ℝ (torusPartial j u x) (v x)) :=
    (continuous_torusPartial hu j).inner hvc
  have hRight : Continuous (fun x => inner ℝ (u x) (torusPartial j v x)) :=
    huc.inner (continuous_torusPartial hv j)
  have hZero := integral_torusPartial_eq_zero hp j
  rw [show torusPartial j pairing = _ from funext hPartial,
    integral_add (hLeft.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hRight.integrable_of_hasCompactSupport (.of_compactSpace _))] at hZero
  exact eq_neg_of_add_eq_zero_left hZero

private noncomputable def adjointCLM : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
  ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap

omit [FiniteDimensional ℝ E] in
private theorem torusPartial_clm_apply {b : Torus2 → E →L[ℝ] E} {v : Torus2 → E}
    (hb : ContDiff ℝ 1 (b ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj)) (j : Fin 2)
    (x : Torus2) :
    torusPartial j (fun z => b z (v z)) x =
      (torusPartial j b x) (v x) + b x (torusPartial j v x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hbd := hb.differentiable (by simp) y
  have hvd := hv.differentiable (by simp) y
  have h := hbd.hasFDerivAt.clm_apply hvd.hasFDerivAt
  change HasFDerivAt ((fun z => b z (v z)) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv,
    torusPartial_torusProj hbd, torusPartial_torusProj hvd]
  simp only [add_apply, ContinuousLinearMap.comp_apply, Function.comp_apply]
  exact add_comm _ _

private theorem torusPartial_adjoint {b : Torus2 → E →L[ℝ] E}
    (hb : ContDiff ℝ 1 (b ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    torusPartial j (fun z => ContinuousLinearMap.adjoint (b z)) x =
      ContinuousLinearMap.adjoint (torusPartial j b x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hd := hb.differentiable (by simp) y
  have h := (adjointCLM (E := E)).hasFDerivAt.comp y hd.hasFDerivAt
  change HasFDerivAt ((fun z => ContinuousLinearMap.adjoint (b z)) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv, torusPartial_torusProj hd]
  rfl

/-- Formal adjoint of a real operator-valued first-order coefficient on the torus. -/
theorem integral_inner_clm_torusPartial_eq {b : Torus2 → E →L[ℝ] E} {u v : Torus2 → E}
    (hb : ContDiff ℝ 1 (b ∘ torusProj)) (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (hv : ContDiff ℝ 1 (v ∘ torusProj)) (j : Fin 2) :
    (∫ x, inner ℝ (b x (torusPartial j u x)) (v x)) =
      -∫ x, inner ℝ (u x) (ContinuousLinearMap.adjoint (torusPartial j b x) (v x) +
        ContinuousLinearMap.adjoint (b x) (torusPartial j v x)) := by
  let bAdj (x : Torus2) := ContinuousLinearMap.adjoint (b x)
  have hbAdj : ContDiff ℝ 1 (bAdj ∘ torusProj) :=
    (adjointCLM (E := E)).contDiff.comp hb
  have hProduct : ContDiff ℝ 1 ((fun z => bAdj z (v z)) ∘ torusProj) :=
    hbAdj.clm_apply hv
  simp_rw [← ContinuousLinearMap.adjoint_inner_right]
  rw [integral_inner_torusPartial_eq_neg hu hProduct j]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [torusPartial_clm_apply hbAdj hv j x, torusPartial_adjoint hb j x]

omit [FiniteDimensional ℝ E] in
private theorem torusPartial_contDiff_one {u : Torus2 → E}
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ 1 (torusPartial j u ∘ torusProj) := by
  have hDeriv : ContDiff ℝ 1 (fderiv ℝ (u ∘ torusProj)) :=
    hu.fderiv_right (by norm_num)
  have hPartial : torusPartial j u ∘ torusProj =
      (ContinuousLinearMap.apply ℝ E (Pi.single j 1)) ∘ fderiv ℝ (u ∘ torusProj) := by
    funext y
    exact torusPartial_torusProj ((hu.of_le (show (1 : ℕ∞ω) ≤ 2 by simp)).differentiable
      (by simp) y) j
  rw [hPartial]
  exact (ContinuousLinearMap.apply ℝ E (Pi.single j 1)).contDiff.comp hDeriv

omit [FiniteDimensional ℝ E] in
theorem integral_inner_torusPartial_torusPartial_eq {u v : Torus2 → E}
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (hv : ContDiff ℝ 2 (v ∘ torusProj)) (j : Fin 2) :
    (∫ x, inner ℝ (torusPartial j (torusPartial j u) x) (v x)) =
      ∫ x, inner ℝ (u x) (torusPartial j (torusPartial j v) x) := by
  rw [integral_inner_torusPartial_eq_neg (torusPartial_contDiff_one hu j)
      (hv.of_le (by simp)) j,
    integral_inner_torusPartial_eq_neg (hu.of_le (by simp))
      (torusPartial_contDiff_one hv j) j, neg_neg]

/-- Formal adjoint identity for the flat Laplacian with smooth lower-order coefficients. -/
theorem integral_inner_parabolicOperator_eq {b : Fin 2 → Torus2 → E →L[ℝ] E}
    {c : Torus2 → E →L[ℝ] E} {u v : Torus2 → E}
    (hb : ∀ j, ContDiff ℝ 1 (b j ∘ torusProj)) (hc : Continuous c)
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (hv : ContDiff ℝ 2 (v ∘ torusProj)) :
    (∫ x, inner ℝ ((∑ j, (torusPartial j (torusPartial j u) x +
        b j x (torusPartial j u x))) + c x (u x)) (v x)) =
      ∫ x, inner ℝ (u x) ((∑ j, (torusPartial j (torusPartial j v) x -
        (ContinuousLinearMap.adjoint (torusPartial j (b j) x) (v x) +
          ContinuousLinearMap.adjoint (b j x) (torusPartial j v x)))) +
        ContinuousLinearMap.adjoint (c x) (v x)) := by
  have hu₁ : ContDiff ℝ 1 (u ∘ torusProj) := hu.of_le (by simp)
  have hv₁ : ContDiff ℝ 1 (v ∘ torusProj) := hv.of_le (by simp)
  have huc := continuous_of_continuous_comp_torusProj hu.continuous
  have hvc := continuous_of_continuous_comp_torusProj hv.continuous
  let P (j : Fin 2) (x : Torus2) : ℝ := inner ℝ (torusPartial j (torusPartial j u) x) (v x)
  let Q (j : Fin 2) (x : Torus2) : ℝ := inner ℝ (b j x (torusPartial j u x)) (v x)
  let P' (j : Fin 2) (x : Torus2) : ℝ := inner ℝ (u x) (torusPartial j (torusPartial j v) x)
  let Q' (j : Fin 2) (x : Torus2) : ℝ := inner ℝ (u x)
    (ContinuousLinearMap.adjoint (torusPartial j (b j) x) (v x) +
      ContinuousLinearMap.adjoint (b j x) (torusPartial j v x))
  let C (x : Torus2) : ℝ := inner ℝ (u x) (ContinuousLinearMap.adjoint (c x) (v x))
  have hP (j : Fin 2) : Integrable (P j) volume := by
    have h : Continuous (P j) :=
      (continuous_torusPartial (torusPartial_contDiff_one hu j) j).inner hvc
    exact h.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hQ (j : Fin 2) : Integrable (Q j) volume := by
    have hbC := continuous_of_continuous_comp_torusProj (hb j).continuous
    have h : Continuous (Q j) := (hbC.clm_apply (continuous_torusPartial hu₁ j)).inner hvc
    exact h.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hP' (j : Fin 2) : Integrable (P' j) volume := by
    have h : Continuous (P' j) :=
      huc.inner (continuous_torusPartial (torusPartial_contDiff_one hv j) j)
    exact h.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hAdj := (adjointCLM (E := E)).continuous
  have hQ' (j : Fin 2) : Integrable (Q' j) volume := by
    have hcd := hAdj.comp (continuous_torusPartial (hb j) j)
    have hcb := hAdj.comp (continuous_of_continuous_comp_torusProj (hb j).continuous)
    have h : Continuous (Q' j) :=
      huc.inner ((hcd.clm_apply hvc).add (hcb.clm_apply (continuous_torusPartial hv₁ j)))
    exact h.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hC : Integrable C volume :=
    (huc.inner ((hAdj.comp hc).clm_apply hvc)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hPair (j : Fin 2) :
      (∫ x, P j x + Q j x) = ∫ x, P' j x - Q' j x := by
    rw [integral_add (hP j) (hQ j), integral_sub (hP' j) (hQ' j), sub_eq_add_neg]
    exact congrArg₂ (· + ·) (integral_inner_torusPartial_torusPartial_eq hu hv j)
      (integral_inner_clm_torusPartial_eq (hb j) hu₁ hv₁ j)
  have hLeft : Integrable (fun x => ∑ j, (P j x + Q j x)) volume :=
    integrable_finsetSum Finset.univ fun j _ => (hP j).add (hQ j)
  have hRight : Integrable (fun x => ∑ j, (P' j x - Q' j x)) volume :=
    integrable_finsetSum Finset.univ fun j _ => (hP' j).sub (hQ' j)
  have hCeq (x : Torus2) : inner ℝ (c x (u x)) (v x) = C x :=
    ((c x).adjoint_inner_right (u x) (v x)).symm
  simp_rw [inner_add_left, sum_inner, inner_add_left, inner_add_right, inner_sum, inner_sub_right,
    hCeq]
  change (∫ x, (∑ j, (P j x + Q j x)) + C x) = ∫ x, (∑ j, (P' j x - Q' j x)) + C x
  rw [integral_add hLeft hC, integral_add hRight hC,
    integral_finsetSum Finset.univ (f := fun j x => P j x + Q j x)
      (fun j _ => (hP j).add (hQ j)),
    integral_finsetSum Finset.univ (f := fun j x => P' j x - Q' j x)
      (fun j _ => (hP' j).sub (hQ' j))]
  exact congrArg (· + ∫ x, C x) (Finset.sum_congr rfl fun j _ => hPair j)

/-- Time reversal and the pointwise adjoint preserve the smooth coefficient on a slab. -/
theorem contDiffOn_adjoint_reverse {a b : ℝ} {m : ℕ∞ω}
    {B : ℝ → Torus2 → E →L[ℝ] E}
    (hB : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Set.Icc a b ×ˢ Set.univ)) :
    ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) =>
      ContinuousLinearMap.adjoint (B (-q.1) (torusProj q.2))) (Set.Icc (-b) (-a) ×ˢ Set.univ) := by
  let reverse (q : ℝ × (Fin 2 → ℝ)) := (-q.1, q.2)
  have hReverse : ContDiff ℝ m reverse :=
    contDiff_fst.neg.prodMk contDiff_snd
  have hMaps : Set.MapsTo reverse (Set.Icc (-b) (-a) ×ˢ Set.univ)
      (Set.Icc a b ×ˢ Set.univ) := by
    intro q hq
    exact ⟨⟨by simpa [reverse] using neg_le_neg hq.1.2,
      by simpa [reverse] using neg_le_neg hq.1.1⟩, Set.mem_univ _⟩
  have h := hB.comp hReverse.contDiffOn hMaps
  exact (adjointCLM (E := E)).contDiff.comp_contDiffOn h

end YangMillsGlobal

end
