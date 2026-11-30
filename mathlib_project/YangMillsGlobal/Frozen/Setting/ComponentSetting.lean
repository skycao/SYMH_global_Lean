/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `componentSetting_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import YangMillsGlobal.Frozen.Heat.DiagBlockLin
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.WithRepresentation
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # componentSetting -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Keep the connection data of `R` and give `W`-valued one-forms the componentwise
orthogonal representation, the diagonal infinitesimal action, and zero mass. -/
@[expose] noncomputable def componentSetting (R : YMHSetting n 𝔤 W) :
    YMHSetting n 𝔤 (OneFormVal W) := by
  let diagonal : (W →L[ℝ] W) →ₐ[ℝ] (OneFormVal W →L[ℝ] OneFormVal W) :=
    { toFun := fun A => (diagBlockLin A.toLinearMap).toContinuousLinearMap
      map_one' := by
        ext u i
        rfl
      map_mul' A B := by
        ext u i
        rfl
      map_zero' := by
        ext u i
        rfl
      map_add' A B := by
        ext u i
        rfl
      commutes' r := by
        ext u i
        rfl }
  let componentRep : R.G →* (OneFormVal W ≃ₗᵢ[ℝ] OneFormVal W) :=
    { toFun := fun k => LinearIsometryEquiv.piLpCongrRight 2 (fun _ => R.ρ k)
      map_one' := by
        rw [map_one]
        ext u i
        rfl
      map_mul' := by
        intro k l
        ext u i
        change R.ρ (k * l) (u i) = _
        rw [map_mul]
        rfl }
  have hDiagonal : Continuous diagonal := diagonal.toLinearMap.continuous_of_finiteDimensional
  refine R.withRepresentation componentRep (hDiagonal.comp R.continuous_ρ)
    (diagonal.toLinearMap.comp R.ρStar) ?_
  intro X t k hk
  let completeW : CompleteSpace W := FiniteDimensional.complete ℝ W
  let completeOneForm : CompleteSpace (OneFormVal W) :=
    FiniteDimensional.complete ℝ (OneFormVal W)
  let rationalOperatorAlgebra : NormedAlgebra ℚ (W →L[ℝ] W) :=
    NormedAlgebra.restrictScalars ℚ ℝ (W →L[ℝ] W)
  let rationalOneFormAlgebra : Algebra ℚ (OneFormVal W →L[ℝ] OneFormVal W) :=
    (NormedAlgebra.restrictScalars ℚ ℝ (OneFormVal W →L[ℝ] OneFormVal W)).toAlgebra
  have hExp := NormedSpace.map_exp diagonal hDiagonal (t • R.ρStar X)
  rw [map_smul] at hExp
  exact (congrArg diagonal (R.ρ_exp X t k hk)).trans hExp

end YangMillsGlobal

end
