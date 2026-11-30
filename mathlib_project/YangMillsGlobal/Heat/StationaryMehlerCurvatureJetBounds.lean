/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.CovD

import Mathlib.Analysis.Calculus.TangentCone.Prod
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.LocalizedRayTransport
import YangMillsGlobal.YMFlow.RoughBackgroundRemainderRunningHessian

/-! # Uniform constants for the curvature variation in Mehler forcing -/

public section

open Filter Set
open scoped ContDiff Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A smooth closed Yang–Mills slab supplies the uniform curvature time and
covariant spatial derivative majorants used in the Mehler forcing bounds. -/
theorem exists_uniform_curvature01_timeDerivative_and_covD_bounds [FiniteDimensional ℝ 𝔤]
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) :
    ∃ b c : ℝ, 0 ≤ b ∧ 0 ≤ c ∧
      (∀ t ∈ Ioo 0 T, ∀ x, ‖deriv (fun r => curvature S (B r) x 0 1) t‖ ≤ b) ∧
      (∀ t ∈ Icc 0 T, ∀ x j,
        ‖covD S.bracket (B t) j (fun z => curvature S (B t) z 0 1) x‖ ≤ c) := by
  let U : Set (ℝ × (Fin 2 → ℝ)) := Icc 0 T ×ˢ univ
  let K : Set (ℝ × (Fin 2 → ℝ)) := Icc 0 T ×ˢ Icc (fun _ => -Real.pi) (fun _ => Real.pi)
  let F (z : ℝ × (Fin 2 → ℝ)) := curvature S (B z.1) (torusProj z.2) 0 1
  have hU : UniqueDiffOn ℝ U := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKU : K ⊆ U := prod_mono Subset.rfl (subset_univ _)
  have hF : ContDiffOn ℝ 1 F U := Proofs.contDiffOn_curvature_torusLift S hT (m := 1)
    (hB.1.of_le (by simp)) 0 1
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn
    ((hF.continuousOn_fderivWithin hU le_rfl).mono hKU)
  obtain ⟨_, hGc, _⟩ := continuousOn_curvatureJetNorms_of_isYMFlowOn S hT hB
  obtain ⟨_, hG, _⟩ := curvatureJet_norm_le_iSup_of_isYMFlowOn S hT hB
  obtain ⟨c, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn hGc
  refine ⟨max b 0, max c 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro t ht x
    let z := centredCellLift 0 x
    have hz : torusProj z = x := torusProj_centredCellLift 0 x
    have hCell : (t, z) ∈ K := by
      refine ⟨Ioo_subset_Icc_self ht, ?_⟩
      have hCoord (j : Fin 2) : z j ∈ Ico (0 - Real.pi) (0 - Real.pi + 2 * Real.pi) :=
        (AddCircle.equivIco (2 * Real.pi) (0 - Real.pi) (x j)).property
      constructor
      · intro j
        simpa only [zero_sub] using (hCoord j).1
      · intro j
        change z j ≤ Real.pi
        linarith [(hCoord j).2]
    have hNear : U ∈ 𝓝 (t, z) := mem_of_superset
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ z⟩)
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hF' : HasFDerivAt F (fderivWithin ℝ F U (t, z)) (t, z) :=
      ((hF.differentiableOn (by simp)) (t, z) ⟨Ioo_subset_Icc_self ht, mem_univ z⟩)
        |>.hasFDerivWithinAt
        |>.hasFDerivAt hNear
    have hLine : HasDerivAt (fun r => (r, z)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    rw [← hz]
    have hd : HasDerivAt (fun r => curvature S (B r) (torusProj z) 0 1)
        (fderivWithin ℝ F U (t, z) (1, 0)) t :=
      hF'.comp_hasDerivAt_of_eq t hLine rfl
    rw [hd.deriv]
    exact ((fderivWithin ℝ F U (t, z)).le_opNorm (1, 0)).trans
      (by simpa using (hb (t, z) hCell).trans (le_max_left b 0))
  · intro t ht x j
    exact (hG t ht x 0 1 j).trans ((Real.le_norm_self _).trans
      ((hc t ht).trans (le_max_left c 0)))

end YangMillsGlobal

end
