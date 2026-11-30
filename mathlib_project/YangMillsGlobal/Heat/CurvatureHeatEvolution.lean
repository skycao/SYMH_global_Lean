/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.Heat.CovariantKernelExistence

/-! # Curvature evolution by the scalar covariant heat kernel -/

public section

open MeasureTheory Set

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The curvature of a smooth Yang–Mills flow on `[a, b]`, `0 < a < b`, is transported by any
adjoint-action scalar covariant heat kernel of the same background. -/
theorem curvature_eq_integral_isCovHeatKernel_bracket
    (S : YMHSetting n 𝔤 V) {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hbT : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a b) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤} (hp : IsCovHeatKernel S.bracket T B p)
    {t : ℝ} (ht : t ∈ Ioc a b) (x : Torus2) :
    curvature S (B t) x 0 1 = ∫ y, p a y t x (curvature S (B a) y 0 1) := by
  let F : ℝ → Torus2 → 𝔤 := fun r z => curvature S (B r) z 0 1
  have hFsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => F q.1 (torusProj q.2)) (Icc a b ×ˢ univ) :=
    contDiffOn_curvature S hab (m := (⊤ : ℕ∞)) (by simpa using hB.1)
  have hF : IsClassicalSolOn (fun r => covLap S.bracket (B r)) (Icc a b) F :=
    ⟨hFsmooth, fun r hr z => hB.hasDerivAt_curvature hr z⟩
  have hFa : ContDiff ℝ (⊤ : ℕ∞) (F a ∘ torusProj) :=
    contDiff_torusLift_slice (f := F) hFsmooth (left_mem_Icc.mpr hab.le)
  have hp' : IsFundamentalSolOn (fun r => covLap S.bracket (B r)) T p := hp
  obtain ⟨φ, hφ, hφa, hφrep⟩ := hp'.2 a ⟨ha, hab.trans_le hbT⟩ (F a) hFa
  have hφ' : IsClassicalSolOn (fun r => covLap S.bracket (B r)) (Icc a b) φ :=
    ⟨hφ.1.mono (prod_mono (Icc_subset_Icc_right hbT) Subset.rfl),
      fun r hr z => hφ.2 r (interior_mono (Icc_subset_Icc_right hbT) hr) z⟩
  have hEq := eqOn_isClassicalSolOn_covLap S.bracket S.inner_bracket_left hab hB.1 hF hφ'
    hφa.symm (Ioc_subset_Icc_self ht)
  calc F t x = φ t x := congrFun hEq x
    _ = ∫ y, p a y t x (F a y) := hφrep t ⟨ht.1, ht.2.trans hbT⟩ x

/-- The scalar covariant heat kernel of the smooth background represents its curvature
on every positive slab. -/
theorem exists_isCovHeatKernel_bracket_curvature_eq_integral
    (S : YMHSetting n 𝔤 V) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 b) B) :
    ∃ p, IsCovHeatKernel S.bracket b B p ∧
      ∀ t ∈ Ioc a b, ∀ x : Torus2,
        curvature S (B t) x 0 1 = ∫ y, p a y t x (curvature S (B a) y 0 1) := by
  obtain ⟨⟨p, hp⟩, -⟩ := exists_isCovHeatKernel_bracket_and_unique_on S hB
  have hSub : Icc a b ⊆ Ioc 0 b := fun r hr => ⟨ha.trans_le hr.1, hr.2⟩
  have hB' : IsYMFlowOn S (Icc a b) B :=
    ⟨hB.1.mono (prod_mono hSub Subset.rfl), fun r hr z => hB.2 r (interior_mono hSub hr) z⟩
  exact ⟨p, hp, fun t ht x =>
    curvature_eq_integral_isCovHeatKernel_bracket S ha hab le_rfl hB' hp ht x⟩

end YangMillsGlobal

end
