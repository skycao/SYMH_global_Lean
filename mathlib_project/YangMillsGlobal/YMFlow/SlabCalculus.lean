/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! # Joint differentiation up to the endpoints of a time slab -/

public section

open Set Filter
open scoped Topology

namespace YangMillsGlobal

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous velocity computed in the open interval gives the one-sided endpoint derivatives. -/
theorem hasDerivWithinAt_Icc_of_interior {a b : ℝ} (hab : a < b) {f g : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt f (g t) (Icc a b) t := by
  let L := (ContinuousLinearMap.smulRightL ℝ ℝ E) (1 : ℝ →L[ℝ] ℝ)
  change HasFDerivWithinAt f (L (g t)) (Icc a b) t
  rw [← closure_Ioo hab.ne]
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) (convex_Ioo a b) isOpen_Ioo
  · rw [closure_Ioo hab.ne]
    exact fun s hs => (hf s hs).mono Ioo_subset_Icc_self
  · apply (L.continuous.continuousAt.tendsto.comp
      ((hg t ht).mono Ioo_subset_Icc_self).tendsto).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs using (hd s hs).hasFDerivAt.fderiv.symm

/-- Continuous partial derivatives on the closed slab determine its joint derivative.
Only the interior time derivatives need to be computed. -/
theorem hasFDerivWithinAt_slab_of_partials {a b : ℝ} (hab : a < b)
    {f : ℝ × P → E} {v : ℝ × P → ℝ →L[ℝ] E} {D : ℝ × P → P →L[ℝ] E}
    (hf : ContinuousOn f (Icc a b ×ˢ univ))
    (hv : ContinuousOn v (Icc a b ×ˢ univ)) (hD : ContinuousOn D (Icc a b ×ˢ univ))
    (ht : ∀ z : ℝ × P, z.1 ∈ Ioo a b → HasFDerivAt (fun t => f (t,z.2)) (v z) z.1)
    (hx : ∀ z : ℝ × P, z.1 ∈ Ioo a b → HasFDerivAt (fun x => f (z.1,x)) (D z) z.2)
    {z : ℝ × P} (hz : z.1 ∈ Icc a b) :
    HasFDerivWithinAt f ((v z).coprod (D z)) (Icc a b ×ˢ univ) z := by
  let U := Ioo a b ×ˢ (univ : Set P)
  have hu : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have sub : U ⊆ Icc a b ×ˢ univ := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hcl : closure U = Icc a b ×ˢ univ := by
    rw [show U = Ioo a b ×ˢ (univ : Set P) from rfl, closure_prod_eq, closure_Ioo hab.ne,
      closure_univ]
  have hder (p : ℝ × P) (hp : p ∈ U) : HasFDerivAt f ((v p).coprod (D p)) p := by
    have hn := hu.mem_nhds hp
    exact (hasStrictFDerivAt_uncurry_coprod (f := Function.curry f)
      (f₁ := Function.curry v) (f₂ := Function.curry D)
      (Filter.mem_of_superset hn fun q hq => ht q hq.1)
      (Filter.mem_of_superset hn fun q hq => hx q hq.1)
      ((hv.mono sub).continuousAt hn) ((hD.mono sub).continuousAt hn)).hasFDerivAt
  rw [← hcl]
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun p hp => (hder p hp).differentiableAt.differentiableWithinAt)
    ((convex_Ioo a b).prod (convex_univ : Convex ℝ (univ : Set P))) hu
  · rw [hcl]
    exact fun p hp => (hf p hp).mono sub
  · apply (((hv.continuousLinearMapCoprod hD) z ⟨hz, mem_univ _⟩).mono sub).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with p hp using (hder p hp).fderiv.symm

theorem contDiffOn_slab_succ_of_partials {a b : ℝ} (hab : a < b) (m : ℕ)
    {f : ℝ × P → E} {v : ℝ × P → ℝ →L[ℝ] E} {D : ℝ × P → P →L[ℝ] E}
    (hf : ContinuousOn f (Icc a b ×ˢ univ))
    (hv : ContDiffOn ℝ m v (Icc a b ×ˢ univ))
    (hD : ContDiffOn ℝ m D (Icc a b ×ˢ univ))
    (ht : ∀ z : ℝ × P, z.1 ∈ Ioo a b → HasFDerivAt (fun t => f (t,z.2)) (v z) z.1)
    (hx : ∀ z : ℝ × P, z.1 ∈ Ioo a b → HasFDerivAt (fun x => f (z.1,x)) (D z) z.2) :
    ContDiffOn ℝ (m+1 : ℕ) f (Icc a b ×ˢ univ) := by
  have hd (z : ℝ × P) (hz : z ∈ Icc a b ×ˢ univ) :=
    hasFDerivWithinAt_slab_of_partials hab hf hv.continuousOn hD.continuousOn ht hx hz.1
  have hu : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set P)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hu]
  refine ⟨fun z hz => (hd z hz).differentiableWithinAt, by simp, ?_⟩
  have hc : ContDiffOn ℝ m (fun z => (v z).coprod (D z)) (Icc a b ×ˢ univ) := by
    simp only [← ContinuousLinearMap.comp_fst_add_comp_snd]
    exact (hv.clm_comp contDiffOn_const).add (hD.clm_comp contDiffOn_const)
  exact hc.congr fun z hz => (hd z hz).fderivWithin (hu z hz)

end YangMillsGlobal

end
