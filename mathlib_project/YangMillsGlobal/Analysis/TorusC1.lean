/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.TorusCalculus
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # The periodic C¹ space on the two-torus -/

public section

open Filter
open scoped Topology

namespace YangMillsGlobal

/-- The spatial derivative assembled from the two periodic coordinate derivatives. -/
@[expose] noncomputable def torusSpatialDerivative {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Torus2 → E) (x : Torus2) :
    (Fin 2 → ℝ) →L[ℝ] E :=
  ∑ j : Fin 2, (ContinuousLinearMap.proj j).smulRight (torusPartial j f x)

theorem torusSpatialDerivative_torusProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Torus2 → E} {y : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ (f ∘ torusProj) y) :
    torusSpatialDerivative f (torusProj y) = fderiv ℝ (f ∘ torusProj) y := by
  apply ContinuousLinearMap.ext
  intro z
  have hz : (∑ j : Fin 2, z j • Pi.single j (1 : ℝ)) = z := by
    ext k
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  calc
    _ = ∑ j : Fin 2, z j • fderiv ℝ (f ∘ torusProj) y (Pi.single j 1) := by
      simp only [torusSpatialDerivative, sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, torusPartial_torusProj hf]
    _ = fderiv ℝ (f ∘ torusProj) y (∑ j : Fin 2, z j • Pi.single j (1 : ℝ)) := by
      rw [map_sum]
      simp only [map_smul]
    _ = _ := by rw [hz]
/-- A torus function and its Fréchet derivative, with the derivative identity on the lift. -/
@[expose] noncomputable def torusC1Submodule (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    Submodule ℝ (C(Torus2, E) × C(Torus2, (Fin 2 → ℝ) →L[ℝ] E)) where
  carrier := {p | ∀ x : Fin 2 → ℝ,
    HasFDerivAt (p.1 ∘ torusProj) (p.2 (torusProj x)) x}
  zero_mem' := by
    change ∀ x : Fin 2 → ℝ, HasFDerivAt (fun _ => (0 : E)) 0 x
    intro x
    exact hasFDerivAt_const (0 : E) x
  add_mem' := by
    intro f g hf hg
    change ∀ x : Fin 2 → ℝ, HasFDerivAt
      (fun y => f.1 (torusProj y) + g.1 (torusProj y))
      (f.2 (torusProj x) + g.2 (torusProj x)) x
    intro x
    exact (hf x).add (hg x)
  smul_mem' := by
    intro c f hf
    change ∀ x : Fin 2 → ℝ, HasFDerivAt
      (fun y => c • f.1 (torusProj y)) (c • f.2 (torusProj x)) x
    intro x
    exact (hf x).const_smul c

private theorem tendstoUniformly_comp_torusProj {F : Type*} [PseudoMetricSpace F]
    {u : ℕ → C(Torus2, F)} {v : C(Torus2, F)} (h : Tendsto u atTop (𝓝 v)) :
    TendstoUniformly (fun n => u n ∘ torusProj) (v ∘ torusProj) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn x
  exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (torusProj x)) (by rwa [dist_comm])

theorem isClosed_torusC1Submodule (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsClosed (torusC1Submodule E :
      Set (C(Torus2, E) × C(Torus2, (Fin 2 → ℝ) →L[ℝ] E))) := by
  apply IsSeqClosed.isClosed
  intro u p hu hp
  change ∀ x : Fin 2 → ℝ, HasFDerivAt (p.1 ∘ torusProj) (p.2 (torusProj x)) x
  have hfun := tendstoUniformly_comp_torusProj ((continuous_fst.tendsto p).comp hp)
  have hderiv := tendstoUniformly_comp_torusProj ((continuous_snd.tendsto p).comp hp)
  exact hasFDerivAt_of_tendstoUniformly hderiv (fun n => hu n) (fun x => hfun.tendsto_at x)

instance instCompleteSpaceTorusC1Submodule (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] : CompleteSpace (torusC1Submodule E) :=
  (isClosed_torusC1Submodule E).isComplete.completeSpace_coe

theorem torusPartial_eq_torusC1Submodule_snd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : torusC1Submodule E) (j : Fin 2) (x : Torus2) :
    torusPartial j f.1.1 x = f.1.2 x (Pi.single j 1) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hf : HasFDerivAt (f.1.1 ∘ torusProj) (f.1.2 (torusProj y)) y := f.2 y
  rw [torusPartial_torusProj hf.differentiableAt, hf.fderiv]

end YangMillsGlobal

end
