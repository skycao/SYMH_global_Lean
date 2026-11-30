/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.FlatHeat.TorusTranslation
public import YangMillsGlobal.YMFlow.DeTurck.Persistence

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-! # Smooth spatial translation orbits of periodic fields -/

public section

open Set Filter
open scoped Topology

namespace YangMillsGlobal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem orbit_torusProj_add (a b : Fin 2 → ℝ) :
    torusProj (a + b) = torusProj a + torusProj b := by
  ext i
  simp [torusProj]

/-- Interchange the directional argument with the compact torus variable. -/
@[expose] def torusCurryDerivative :
    C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) →L[ℝ]
      (Fin 2 → ℝ) →L[ℝ] C(Torus2, E) :=
  (persistenceLiftBilinear (ContinuousLinearMap.apply ℝ E).flip).bilinearComp
    (ContinuousLinearMap.id ℝ _)
    (ContinuousLinearMap.const ℝ Torus2)

@[simp] theorem torusCurryDerivative_apply (D : C(Torus2, (Fin 2 → ℝ) →L[ℝ] E))
    (v : Fin 2 → ℝ) (x : Torus2) : torusCurryDerivative D v x = D x v := rfl

private theorem orbit_hasFDerivAt_of_pointwise (f : (Fin 2 → ℝ) → C(Torus2, E))
    (D : (Fin 2 → ℝ) → C(Torus2, (Fin 2 → ℝ) →L[ℝ] E)) (a : Fin 2 → ℝ)
    (hD : ContinuousAt D a)
    (hder : ∀ b x, HasFDerivAt (fun c => f c x) (D b x) b) :
    HasFDerivAt f (torusCurryDerivative (D a)) a := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hD (Metric.ball_mem_nhds (D a) hc))
  filter_upwards [Metric.ball_mem_nhds a hδ] with b hb
  apply (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).2
  intro x
  have hbound (r : Fin 2 → ℝ) (hr : r ∈ Metric.ball a δ) : ‖D r x - D a x‖ ≤ c := by
    calc
      _ ≤ ‖D r - D a‖ := by
        simpa only [ContinuousMap.sub_apply] using (D r - D a).norm_coe_le_norm x
      _ ≤ c := le_of_lt (by
        simpa only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using hball hr)
  have hmean := (convex_ball a δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun r (_ : r ∈ Metric.ball a δ) => (hder r x).hasFDerivWithinAt) hbound
    (Metric.mem_ball_self hδ) hb
  simpa only [ContinuousMap.sub_apply, torusCurryDerivative_apply] using hmean

private theorem orbit_continuous (f : C(Torus2, E)) :
    Continuous (fun a : Fin 2 → ℝ => torusTranslate (torusProj a) f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact f.continuous.comp (continuous_snd.add
    (torusProj_isOpenQuotientMap.continuous.comp continuous_fst))

private theorem orbit_spatialDerivative_lift {f : Torus2 → E}
    (hf : Differentiable ℝ (f ∘ torusProj)) :
    torusSpatialDerivative f ∘ torusProj = fderiv ℝ (f ∘ torusProj) :=
  funext fun y => torusSpatialDerivative_proj (hf y)

private theorem orbit_spatialDerivative_smooth {f : Torus2 → E}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) :
    ContDiff ℝ (⊤ : ℕ∞) (torusSpatialDerivative f ∘ torusProj) := by
  rw [orbit_spatialDerivative_lift (hf.differentiable (by simp))]
  exact hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)

private theorem orbit_hasFDerivAt_point (f : C(Torus2, E))
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) (a : Fin 2 → ℝ) (x : Torus2) :
    HasFDerivAt (fun b : Fin 2 → ℝ => torusTranslate (torusProj b) f x)
      (torusSpatialDerivative f (x + torusProj a)) a := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hd := ((hf.differentiable (by simp)) (y + a)).hasFDerivAt.comp a
    ((hasFDerivAt_id a).const_add y)
  rw [← torusSpatialDerivative_proj ((hf.differentiable (by simp)) (y + a)),
    orbit_torusProj_add] at hd
  have heq : (f ∘ torusProj) ∘ (fun b : Fin 2 → ℝ => y + b) =
      fun b : Fin 2 → ℝ => torusTranslate (torusProj b) f (torusProj y) := by
    funext b
    simp only [Function.comp_apply, orbit_torusProj_add, torusTranslate_apply]
  rw [heq] at hd
  simpa only [ContinuousLinearMap.comp_id] using hd

private theorem contDiff_torusTranslate_orbit_nat (m : ℕ) (f : C(Torus2, E))
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) :
    ContDiff ℝ m (fun a : Fin 2 → ℝ => torusTranslate (torusProj a) f) := by
  induction m generalizing E with
  | zero => exact contDiff_zero.mpr (orbit_continuous f)
  | succ m ih =>
    let df : C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) :=
      ⟨torusSpatialDerivative f, continuous_torusSpatialDerivative (hf.of_le (by simp))⟩
    have hdf : ContDiff ℝ (⊤ : ℕ∞) (df ∘ torusProj) := orbit_spatialDerivative_smooth hf
    have htrans : ContDiff ℝ m (fun a : Fin 2 → ℝ => torusTranslate (torusProj a) df) := ih df hdf
    have hD : ContDiff ℝ m
        (fun a : Fin 2 → ℝ => torusCurryDerivative (torusTranslate (torusProj a) df)) := by
      simpa only [Function.comp_def] using (torusCurryDerivative (E := E)).contDiff.comp htrans
    apply (contDiff_succ_iff_hasFDerivAt (n := m)).2
    refine ⟨_, hD, fun a => ?_⟩
    apply orbit_hasFDerivAt_of_pointwise _ _ a (orbit_continuous df).continuousAt
    intro b x
    exact orbit_hasFDerivAt_point f hf b x

/-- Spatial translation of a smooth periodic field is smooth in the uniform
norm, for any real normed coefficient space. -/
theorem contDiff_torusTranslate_orbit (f : C(Torus2, E))
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun a : Fin 2 → ℝ => torusTranslate (torusProj a) f) := by
  rw [contDiff_iff_forall_nat_le]
  intro m _
  exact contDiff_torusTranslate_orbit_nat m f hf

/-- The uniform derivative of the translation orbit is the translated spatial
derivative, with its directional argument curried outside the torus. -/
theorem hasFDerivAt_torusTranslate_orbit (f : C(Torus2, E))
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) (a : Fin 2 → ℝ) :
    HasFDerivAt (fun b : Fin 2 → ℝ => torusTranslate (torusProj b) f)
      (torusCurryDerivative (torusTranslate (torusProj a)
        ⟨torusSpatialDerivative f, continuous_torusSpatialDerivative (hf.of_le (by simp))⟩)) a := by
  apply orbit_hasFDerivAt_of_pointwise _ _ a
    (orbit_continuous ⟨torusSpatialDerivative f,
      continuous_torusSpatialDerivative (hf.of_le (by simp))⟩).continuousAt
  intro b x
  exact orbit_hasFDerivAt_point f hf b x

private theorem orbit_partial_lift {f : Torus2 → E}
    (hf : Differentiable ℝ (f ∘ torusProj)) (j : Fin 2) :
    torusPartial j f ∘ torusProj =
      fun y => fderiv ℝ (f ∘ torusProj) y (Pi.single j 1) :=
  funext fun y => torusPartial_torusProj (hf y) j

private theorem orbit_partial_smooth {f : Torus2 → E}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (torusPartial j f ∘ torusProj) := by
  rw [orbit_partial_lift (hf.differentiable (by simp))]
  exact (ContinuousLinearMap.apply ℝ E (Pi.single j 1)).contDiff.comp
    (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp))

private theorem orbit_mixed_spatialDerivative {f : Torus2 → E}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) (j : Fin 2) (x : Torus2)
    (w : Fin 2 → ℝ) :
    torusSpatialDerivative (torusPartial j f) x w =
      torusSpatialDerivative (torusSpatialDerivative f) x (Pi.single j 1) w := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hfd := hf.differentiable (by simp)
  have hdfd := (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
  have hpart := (orbit_partial_smooth hf j).differentiable (by simp)
  let L : ((Fin 2 → ℝ) →L[ℝ] E) →L[ℝ] E :=
    ContinuousLinearMap.apply ℝ E (Pi.single j 1)
  have hd := L.hasFDerivAt.comp y (hdfd y).hasFDerivAt
  have heq : (fun z => L (fderiv ℝ (f ∘ torusProj) z)) =
      torusPartial j f ∘ torusProj := (orbit_partial_lift hfd j).symm
  change HasFDerivAt (fun z => L (fderiv ℝ (f ∘ torusProj) z)) _ y at hd
  rw [heq] at hd
  rw [torusSpatialDerivative_proj (hpart y), hd.fderiv,
    torusSpatialDerivative_proj ((orbit_spatialDerivative_smooth hf).differentiable (by simp) y),
    orbit_spatialDerivative_lift hfd]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq w (Pi.single j 1)

private theorem orbit_hasFDerivAt_submodule {P Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (M : Submodule ℝ Z) (f : P → M) (D : P →L[ℝ] M) (a : P)
    (hd : HasFDerivAt (fun b => (f b).val) (M.subtypeL.comp D) a) :
    HasFDerivAt f D a := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hd ⊢
  intro c hc
  filter_upwards [hd hc] with b hb
  exact hb

local instance orbitJetGroup : NormedAddCommGroup (torusC1Submodule E) := inferInstance
local instance orbitJetSpace : NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1

private def orbitJetPartial (f : torusC1Submodule E)
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f.1.1 ∘ torusProj)) (j : Fin 2) : torusC1Submodule E :=
  torusFirstJet (torusPartial j f.1.1) ((orbit_partial_smooth hf j).of_le (by simp))

private theorem orbitJetPartial_value (f : torusC1Submodule E)
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f.1.1 ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    (orbitJetPartial f hf j).1.1 x = torusPartial j f.1.1 x := rfl

private theorem orbitJetPartial_deriv (f : torusC1Submodule E)
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f.1.1 ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    (orbitJetPartial f hf j).1.2 x = torusSpatialDerivative (torusPartial j f.1.1) x := rfl

private theorem orbit_jet_derivative (f : torusC1Submodule E) :
    (fun x => f.1.2 x) = torusSpatialDerivative f.1.1 := by
  funext x
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  rw [torusSpatialDerivative_proj (f.2 y).differentiableAt]
  exact (f.2 y).fderiv.symm

private def orbitJetDirection (f : torusC1Submodule E)
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f.1.1 ∘ torusProj)) (a : Fin 2 → ℝ) :
    (Fin 2 → ℝ) →L[ℝ] torusC1Submodule E :=
  ∑ j : Fin 2, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).smulRight
    (torusTranslateJet (torusProj a) (orbitJetPartial f hf j))

private theorem orbitJetDirection_value (f : torusC1Submodule E)
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f.1.1 ∘ torusProj)) (a v : Fin 2 → ℝ) (x : Torus2) :
    (orbitJetDirection f hf a v).1.1 x = torusSpatialDerivative f.1.1 (x + torusProj a) v := by
  simp [orbitJetDirection, Fin.sum_univ_two, torusTranslateJet_value, torusTranslate_apply,
    orbitJetPartial_value, torusSpatialDerivative]

private theorem orbitJetDirection_deriv (f : torusC1Submodule E)
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f.1.1 ∘ torusProj)) (a v w : Fin 2 → ℝ) (x : Torus2) :
    (orbitJetDirection f hf a v).1.2 x w =
      torusSpatialDerivative (torusSpatialDerivative f.1.1) (x + torusProj a) v w := by
  have hfirst : (orbitJetDirection f hf a v).1.2 x w =
      ∑ j : Fin 2, v j • torusSpatialDerivative (torusPartial j f.1.1)
        (x + torusProj a) w := by
    simp [orbitJetDirection, Fin.sum_univ_two, torusTranslateJet_deriv, torusTranslate_apply,
      orbitJetPartial_deriv]
  rw [hfirst]
  simp_rw [orbit_mixed_spatialDerivative hf]
  have hv : (∑ j : Fin 2, v j • Pi.single j (1 : ℝ)) = v := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = torusSpatialDerivative (torusSpatialDerivative f.1.1) (x + torusProj a)
        (∑ j : Fin 2, v j • Pi.single j 1) w := by
      simp only [map_sum, map_smul, sum_apply, smul_apply]
    _ = _ := by rw [hv]

private theorem orbitJet_hasFDerivAt (f : torusC1Submodule E)
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f.1.1 ∘ torusProj)) (a : Fin 2 → ℝ) :
    HasFDerivAt (fun b : Fin 2 → ℝ => torusTranslateJet (torusProj b) f)
      (orbitJetDirection f hf a) a := by
  have hdeq : (f.1.2 : Torus2 → (Fin 2 → ℝ) →L[ℝ] E) =
      torusSpatialDerivative f.1.1 := orbit_jet_derivative f
  have hdf : ContDiff ℝ (⊤ : ℕ∞) (f.1.2 ∘ torusProj) := by
    rw [hdeq]
    exact orbit_spatialDerivative_smooth hf
  have hd := (hasFDerivAt_torusTranslate_orbit f.1.1 hf a).prodMk
    (hasFDerivAt_torusTranslate_orbit f.1.2 hdf a)
  apply orbit_hasFDerivAt_submodule (torusC1Submodule E) _ (orbitJetDirection f hf a) a
  have heq : (fun b : Fin 2 → ℝ => (torusTranslateJet (torusProj b) f).val) =
      fun b => (torusTranslate (torusProj b) f.1.1, torusTranslate (torusProj b) f.1.2) := by
    funext b
    exact Prod.ext (torusTranslateJet_value _ _) (torusTranslateJet_deriv _ _)
  rw [heq]
  convert hd using 1
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · apply ContinuousMap.ext
    intro x
    exact orbitJetDirection_value f hf a v x
  · apply ContinuousMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro w
    change (orbitJetDirection f hf a v).1.2 x w =
      torusSpatialDerivative f.1.2 (x + torusProj a) v w
    rw [hdeq]
    exact orbitJetDirection_deriv f hf a v w x

private theorem contDiff_torusTranslateJet_orbit_nat (m : ℕ) (f : torusC1Submodule E)
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f.1.1 ∘ torusProj)) :
    ContDiff ℝ m (fun a : Fin 2 → ℝ => torusTranslateJet (torusProj a) f) := by
  induction m generalizing f with
  | zero =>
    apply contDiff_zero.mpr
    apply continuous_induced_rng.mpr
    have hpair := (orbit_continuous f.1.1).prodMk (orbit_continuous f.1.2)
    convert hpair using 1
    funext a
    exact Prod.ext (torusTranslateJet_value _ _) (torusTranslateJet_deriv _ _)
  | succ m ih =>
    have hpartial (j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞)
        ((orbitJetPartial f hf j).1.1 ∘ torusProj) := orbit_partial_smooth hf j
    have hterm (j : Fin 2) : ContDiff ℝ m (fun a : Fin 2 → ℝ =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).smulRight
          (torusTranslateJet (torusProj a) (orbitJetPartial f hf j))) := by
      let L : torusC1Submodule E →L[ℝ] (Fin 2 → ℝ) →L[ℝ] torusC1Submodule E :=
        (ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) (torusC1Submodule E))
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j)
      have hL (z : torusC1Submodule E) : L z =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).smulRight z := by
        apply ContinuousLinearMap.ext
        intro v
        simp [L]
      simpa only [Function.comp_def, hL] using
        L.contDiff.comp (ih (orbitJetPartial f hf j) (hpartial j))
    have hD : ContDiff ℝ m (orbitJetDirection f hf) := by
      unfold orbitJetDirection
      simp only [Fin.sum_univ_two]
      exact (hterm 0).add (hterm 1)
    exact (contDiff_succ_iff_hasFDerivAt (n := m)).2
      ⟨orbitJetDirection f hf, hD, orbitJet_hasFDerivAt f hf⟩

/-- A smooth periodic field has a smooth spatial translation orbit in the
periodic C¹ graph norm used by the fixed-point construction. -/
theorem contDiff_torusTranslateJet_orbit (f : torusC1Submodule E)
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f.1.1 ∘ torusProj)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun a : Fin 2 → ℝ => torusTranslateJet (torusProj a) f) := by
  rw [contDiff_iff_forall_nat_le]
  intro m _
  exact contDiff_torusTranslateJet_orbit_nat m f hf

end

end YangMillsGlobal

end
