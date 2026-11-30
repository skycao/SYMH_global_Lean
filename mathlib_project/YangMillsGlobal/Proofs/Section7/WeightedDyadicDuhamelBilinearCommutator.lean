/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.IsParabolicC10On
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Local.IsYEquivariant
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.DuhamelBilinearCommutator
import YangMillsGlobal.LocalTheory.WeightedSchauderAssembly

/-!
# Provider for the frozen anchor `weighted_dyadicDuhamel_bilinear_commutator_le_v1`

This module proves `YangMillsGlobal.Proofs.Section7.weighted_dyadicDuhamel_bilinear_commutator_le`,
the exact statement of the frozen anchor
`YangMillsGlobal.Section7Draft.weighted_dyadicDuhamel_bilinear_commutator_le`
(`YangMillsGlobal/Frozen/Section7/WeightedDyadicDuhamelBilinearCommutator.lean`,
`kernel:lem-commutator-integral`, L8736–8742; A-025, R-040). The internal steps are tracked on #105:
the frozen-cutoff value and gradient bounds and the a priori bound on `G`
(`LocalTheory/FrozenCutoffDuhamel.lean`), followed by the integral identity and generic estimate
(`LocalTheory/DuhamelBilinearCommutator.lean`).

QUARANTINED while the anchor is `DRAFT_SORRY`: no module other than the frozen
anchor may import this module or mention its export.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs.Section7

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


theorem weighted_dyadicDuhamel_bilinear_commutator_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ ϰ η : ℝ, -2 < η → η ≤ 0 →
      ∀ Q : NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V, IsYEquivariant S Q →
      ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          {G H : ℝ → Torus2 → NoiseSpace 𝔤 V} {j : ℕ},
          0 < T → T ≤ 1 / 128 → IsYMFlowOn S (Ioc 0 T) B →
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
          lossFactor S C₀ ϰ T B < ⊤ →
          IsParabolicC10On (yAct S) B T G →
          ContinuousOn (Function.uncurry H) (Ioc 0 T ×ˢ univ) →
          (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖H t x‖ₑ) < ⊤ →
          ∀ p', IsCovHeatKernel (oneFormAct S.bracket) T B p' →
          let M : ℝ := (2 : ℝ) ^ j
          (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
            ENNReal.ofReal (t ^ (-η / 2)) *
              ‖dyadicDuhamel (yKernel p' p) χ M (fun s y => Q (G s y) (H s y)) t x -
                Q (G t x) (dyadicDuhamel (yKernel p' p) χ M H t x)‖ₑ) ≤
            ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
              (ENNReal.ofReal (M ^ (-4 : ℝ)) *
                (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
                  ENNReal.ofReal (t ^ (-η / 2)) *
                    ‖derivWithin (fun s => G s x) (Ioc 0 T) t -
                      covLap (yAct S) (B t) (G t) x‖ₑ) +
                ENNReal.ofReal (M ^ (-3 : ℝ)) * ∑ i : Fin 2,
                  (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
                    ENNReal.ofReal (t ^ (-η / 2)) * ‖covD (yAct S) (B t) i (G t) x‖ₑ)) *
              (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖H t x‖ₑ) :=
  by
    filter_upwards [eventually_ge_atTop 0] with C₀ hC₀ ϰ η hη hη₀ Q hQ χ hχ
    obtain ⟨hLie, hSkew⟩ := Proofs.yAct_bracket_and_skew S
    let Q₁ : NoiseSpace 𝔤 V →ₗ[ℝ] (NoiseSpace 𝔤 V →L[ℝ] NoiseSpace 𝔤 V) :=
      (LinearMap.toContinuousLinearMap :
        (NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V) ≃ₗ[ℝ] _).toLinearMap ∘ₗ Q
    let Qc : NoiseSpace 𝔤 V →L[ℝ] NoiseSpace 𝔤 V →L[ℝ] NoiseSpace 𝔤 V :=
      LinearMap.toContinuousLinearMap Q₁
    have hQc : ∀ u v, Qc u v = Q u v := fun _ _ => rfl
    obtain ⟨C, hC, h⟩ := Proofs.weighted_dyadicDuhamel_bilinear_commutator_core S (yAct S)
      (yAct S) (yAct S) hSkew hLie hSkew hSkew Qc
      (fun X u v => by simp only [hQc]; exact yAct_bilin_of_equivariant S Q hQ X u v)
      η hη hη₀ χ hχ
    refine ⟨C, hC, fun {T B p G H j} hT hT₁ hB hp hΛ hG hH hHb p' hp' => ?_⟩
    have hBd : ∀ t ∈ Ioo (0 : ℝ) T,
        Differentiable ℝ (fun ξ : Fin 2 → ℝ => B t (torusProj ξ)) := by
      intro t ht ξ
      have hn : Ioc (0 : ℝ) T ×ˢ (univ : Set (Fin 2 → ℝ)) ∈ 𝓝 (t, ξ) :=
        prod_mem_nhds (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Ioc_self) univ_mem
      have hd := ((hB.1.contDiffAt hn).differentiableAt (by simp))
      exact hd.comp ξ ((differentiableAt_const t).prodMk differentiableAt_id)
    have hY := Proofs.isCovHeatKernel_yKernel S hBd hp' hp
    exact h hC₀ hT hT₁ hB hY hY hΛ hG hH hHb

end YangMillsGlobal.Proofs.Section7

end
