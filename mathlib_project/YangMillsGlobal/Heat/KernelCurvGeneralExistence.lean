/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeHigherTimeSpaceRegularity
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Curvature heat kernels for general skew actions

Existence and positive-lag uniqueness for the curvature-coupled heat equation of
`Yang-Mills_Global.tex` L4024–4040 (R-045 D5). The drift and corrected potential on positive
slabs give a divergence-form evolution with the prescribed curvature-coupled generator.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology Interval ContDiff

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem curvatureKernel_contDiffOn_of_closedSlabs {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {f : ℝ × (Fin 2 → ℝ) → F}
    (h : ∀ a, 0 < a → a < T → ContDiffOn ℝ ∞ f (Icc a T ×ˢ univ)) :
    ContDiffOn ℝ ∞ f (Ioc 0 T ×ˢ univ) := by
  intro p hp
  obtain ⟨a, ha, hap⟩ := exists_between hp.1.1
  let U : Set (ℝ × (Fin 2 → ℝ)) := {q | a < q.1}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hSub : (Ioc 0 T ×ˢ (univ : Set (Fin 2 → ℝ))) ∩ U ⊆ Icc a T ×ˢ univ :=
    fun _ hq => ⟨⟨hq.2.le, hq.1.1.2⟩, hq.1.2⟩
  have hp' : p ∈ Icc a T ×ˢ (univ : Set (Fin 2 → ℝ)) := ⟨⟨hap.le, hp.1.2⟩, hp.2⟩
  exact (contDiffWithinAt_inter (hU.mem_nhds hap)).mp
    ((h a ha (hap.trans_le hp.1.2) p hp').mono hSub)

/-- Internal (E1). TeX L1440–1465 (`kernel:def-kernels`), standing assumption L4024 (skew action).
General-action analogue of `existsUnique_isCovHeatKernelCurv_of_liftedEvolution`. -/
theorem exists_isCovHeatKernelCurv_and_unique_on_of_smooth_skewAction
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ)) :
    (∃ q, IsCovHeatKernelCurv S act T B q) ∧
      ∀ q q', IsCovHeatKernelCurv S act T B q → IsCovHeatKernelCurv S act T B q' →
        ∀ (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2), 0 < s → s < t → t ≤ T →
          q s y t x = q' s y t x := by
  let A : 𝔤 →L[ℝ] E →L[ℝ] E := act.toContinuousBilinearMap
  let D (j : Fin 2) (t : ℝ) := covLapCurvFirstOrder A (B t) j
  let d (t : ℝ) := covLapCurvZerothOrder S A (B t)
  let c (t : ℝ) (x : Torus2) := d t x - ∑ j, torusPartial j (D j t) x
  have hSlab {a : ℝ} (ha : 0 < a) :
      Icc a T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    Set.prod_mono (fun _ ht => ⟨ha.trans_le ht.1, ht.2⟩) Subset.rfl
  have hD (j : Fin 2) :
      ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => D j p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ) :=
    contDiffOn_covLapCurvFirstOrder_lift A hB j
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ) := by
    apply curvatureKernel_contDiffOn_of_closedSlabs
    intro a ha haT
    rw [contDiffOn_infty]
    intro k
    have hd := contDiffOn_covLapCurvZerothOrder_lift S A haT (m := (k : ℕ∞ω))
      (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp (hB.mono (hSlab ha))) k.succ)
    have hPartial (j : Fin 2) := contDiffOn_torusPartial_lift (f := D j) haT (m := (k : ℕ∞ω))
      (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp ((hD j).mono (hSlab ha))) k.succ) j
    simpa only [c, d, Fin.sum_univ_two] using hd.sub ((hPartial 0).add (hPartial 1))
  obtain ⟨q, hq⟩ := exists_isFundamentalSolOn_torusDivergenceHeatOperator D c hD hc
  refine ⟨⟨q, ?_⟩, ?_⟩
  · change IsFundamentalSolOn (fun t => covLapCurv S act (B t)) T q
    refine ⟨hq.1, ?_⟩
    intro s hs f hf
    obtain ⟨u, hu, hInitial, hIntegral⟩ := hq.2 s hs f hf
    refine ⟨u, ⟨hu.1, ?_⟩, hInitial, hIntegral⟩
    intro t ht x
    have htSlab : t ∈ Icc s T := interior_subset ht
    have htT : t ∈ Ioc 0 T := ⟨hs.1.trans_le htSlab.1, htSlab.2⟩
    have hBslice : ContDiff ℝ 1 (B t ∘ torusProj) :=
      contDiff_torusLift_slice (f := B) (hB.of_le (by simp)) htT
    have huslice : ContDiff ℝ 2 (u t ∘ torusProj) :=
      contDiff_torusLift_slice (f := u) (hu.1.of_le (by simp)) htSlab
    have hAct : (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap = act := by
      ext X v
      exact act.toContinuousBilinearMap_apply X v
    have hGenerator : covLapCurv S act (B t) (u t) x =
        torusDivergenceHeatOperator D c t (u t) x := by
      simpa only [hAct, torusDivergenceHeatOperator, c, D, d, sub_add_cancel,
        Finset.sum_add_distrib, add_assoc] using
        covLapCurv_eq_sum_torusPartial_add S A hBslice huslice x
    change HasDerivAt (fun r => u r x) (covLapCurv S act (B t) (u t) x) t
    rw [hGenerator]
    exact hu.2 t ht x
  · intro q q' hq hq' s y t x hs hst ht
    apply IsFundamentalSolOn.eqOn_of_classical_unique hq hq' _ s y t x hs hst ht
    intro r hr u v hu hv h0 z hz
    exact eqOn_isClassicalSolOn_covLapCurv S act hSkew hr.2
      (hB.mono (hSlab hr.1)) hu hv h0 ⟨hz.1.le, hz.2⟩

end YangMillsGlobal.Proofs

end
