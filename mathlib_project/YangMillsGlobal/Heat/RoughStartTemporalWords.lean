/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.Local.SpaceTimeDerivativeWord
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.IteratedCovariantKernelGradients

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.TangentCone.Real
import YangMillsGlobal.Heat.HigherCovariantCommutation

/-! # One outer time derivative of a covariant heat word -/

public section

open Filter Set
open scoped ContDiff Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔨 E V : Type*}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
/-- A space-time word with only spatial letters is the ordered spatial word. -/
theorem spaceTimeDerivativeWord_map_some
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔨)
    (T : ℝ) (v : ℝ → Torus2 → E) (w : List (Fin 2)) (t : ℝ) :
    spaceTimeDerivativeWord act B T v (w.map some) t =
      covariantDerivativeWord act (B t) (v t) w := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    simp only [List.map_cons, spaceTimeDerivativeWord, covariantDerivativeWord, ih]

private theorem continuousOn_scalarHeatWordForcing
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) {v : ℝ → Torus2 → E}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => v p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (w : List (Fin 2)) :
    ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      scalarHeatWordForcing S act (B p.1) (v p.1) w (torusProj p.2)) (Icc a b ×ˢ univ) := by
  have hEval (d : CovariantHeatContraction) :
      ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
        d.evaluate S act (B p.1) (v p.1) (torusProj p.2)) (Icc a b ×ˢ univ) := by
    unfold CovariantHeatContraction.evaluate curvatureContraction
    apply ContinuousOn.const_smul
    refine continuousOn_finsetSum _ fun j _ => ?_
    have hF := contDiffOn_curvature_torusLift S hab (m := (⊤ : ℕ∞))
      (by simpa using hB) d.row j
    have hC := (contDiffOn_covariantDerivativeWord S.bracket hab hB
      (u := fun r z => curvature S (B r) z d.row j) hF d.curvatureWord).continuousOn
    have hU := (contDiffOn_covariantDerivativeWord act hab hB hv
      (d.sectionOuter ++ j :: d.sectionInner)).continuousOn
    simpa only [Function.comp_def, LinearMap.toContinuousBilinearMap_apply] using
      (act.toContinuousBilinearMap.continuous.comp_continuousOn hC).clm_apply hU
  have hSum (terms : List CovariantHeatContraction) :
      ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
        (terms.map (fun d => d.evaluate S act (B p.1) (v p.1) (torusProj p.2))).sum)
        (Icc a b ×ˢ univ) := by
    induction terms with
    | nil => simpa only [List.map_nil, List.sum_nil] using
        (continuousOn_const : ContinuousOn (fun _ : ℝ × (Fin 2 → ℝ) => (0 : E)) _)
    | cons d ds ih =>
      exact ((hEval d).add ih).congr fun p _ => by
        simp only [List.map_cons, List.sum_cons, Pi.add_apply]
  exact hSum (scalarHeatCommutatorTerms w)

/-- On a forward Yang–Mills background, the outer time derivative of a spatial
word of a classical heat solution is the spatial Laplacian and curvature forcing
of that word (L3072–3098). At the terminal time this is the left derivative. -/
theorem spaceTimeDerivativeWord_cons_none_map_some_of_isClassicalSolOn
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {v : ℝ → Torus2 → E} (hv : IsClassicalSolOn (fun r => covLap act (B r)) (Ioc 0 T) v)
    (w : List (Fin 2)) {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    spaceTimeDerivativeWord act B T v (none :: w.map some) t x =
      covLap act (B t) (covariantDerivativeWord act (B t) (v t) w) x +
        scalarHeatWordForcing S act (B t) (v t) w x := by
  let a := t / 2
  have ha : 0 < a := half_pos ht.1
  have hat : a < t := half_lt_self ht.1
  have haT : a < T := hat.trans_le ht.2
  have hsub : Icc a T ⊆ Ioc (0 : ℝ) T := fun _ hs => ⟨ha.trans_le hs.1, hs.2⟩
  have hBslab := hB.1.mono (prod_mono_left hsub)
  have hvslab : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a T) v :=
    ⟨hv.1.mono (prod_mono_left hsub), fun r hr => hv.2 r (interior_mono hsub hr)⟩
  let u (r : ℝ) := covariantDerivativeWord act (B r) (v r) w x
  let F (r : ℝ) := covLap act (B r) (covariantDerivativeWord act (B r) (v r) w) x +
    scalarHeatWordForcing S act (B r) (v r) w x
  have hDeriv (r : ℝ) (hr : r ∈ Ioo a T) : HasDerivAt u (F r) r :=
    hasDerivAt_covariantDerivativeWord_evolution_of_isYMFlowOn
      S act hact ha haT le_rfl hB hvslab w hr x
  simp only [spaceTimeDerivativeWord, spaceTimeDerivativeWord_map_some]
  change derivWithin u (Ioc 0 T) t = F t
  apply HasDerivWithinAt.derivWithin _ (uniqueDiffOn_Ioc (0 : ℝ) T t ht)
  rcases ht.2.eq_or_lt with hEq | hlt
  · have hT : T ∈ Icc a T := ⟨haT.le, le_rfl⟩
    obtain ⟨ξ, hξ⟩ := torusProj_surjective x
    have hSlice : MapsTo (fun r : ℝ => (r, ξ)) (Icc a T)
        (Icc a T ×ˢ (univ : Set (Fin 2 → ℝ))) := fun _ hr => ⟨hr, mem_univ _⟩
    have hC : ContinuousOn u (Icc a T) := by
      simpa only [u, Function.comp_def, id_eq, hξ] using
        (contDiffOn_covariantDerivativeWord act haT hBslab hvslab.1 w).continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn hSlice
    have hLap :
        ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
          covLap act (B p.1) (covariantDerivativeWord act (B p.1) (v p.1) w)
            (torusProj p.2)) (Icc a T ×ˢ univ) := by
      unfold covLap
      refine continuousOn_finsetSum _ fun j _ => ?_
      simpa only [covariantDerivativeWord] using
        (contDiffOn_covariantDerivativeWord act haT hBslab hvslab.1
          (j :: j :: w)).continuousOn
    have hFC : ContinuousOn F (Icc a T) := by
      simpa only [F, Function.comp_def, id_eq, Pi.add_apply, hξ] using
        (hLap.add (continuousOn_scalarHeatWordForcing S act haT hBslab hvslab.1 w)).comp
          (continuous_id.prodMk continuous_const).continuousOn hSlice
    have hNear : Ioo a T ∈ 𝓝[<] T := Ioo_mem_nhdsLT haT
    have hLimit : Tendsto (fun r => deriv u r) (𝓝[<] T) (𝓝 (F T)) := by
      apply ((hFC T hT).mono_left (nhdsWithin_le_of_mem
        (mem_of_superset hNear Ioo_subset_Icc_self))).congr'
      filter_upwards [hNear] with r hr
      exact (hDeriv r hr).deriv.symm
    have hdt := hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun r hr => (hDeriv r hr).differentiableAt.differentiableWithinAt)
      ((hC T hT).mono Ioo_subset_Icc_self) hNear hLimit
    rw [hEq]
    exact hdt.mono fun _ hr => hr.2
  · exact (hDeriv t ⟨hat, hlt⟩).hasDerivWithinAt

end YangMillsGlobal.Proofs

end
