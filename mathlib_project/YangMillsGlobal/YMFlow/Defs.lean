/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn

/-!
# Flat and DeTurck operators for Yang–Mills flow
-/

public section

open Set

namespace YangMillsGlobal

/-- The coordinate Laplacian on the period-`2π` torus. -/
@[expose] noncomputable def flatLap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Torus2 → E) (x : Torus2) : E :=
  ∑ j : Fin 2, torusPartial j (torusPartial j u) x

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The ordinary spatial divergence of the coefficients of a connection. -/
@[expose] noncomputable def divFlat (A : Torus2 → OneFormVal 𝔤) (x : Torus2) : 𝔤 :=
  ∑ j : Fin 2, torusPartial j (fun y => A y j) x

/-- The polynomial part of the flat DeTurck equation for a connection. -/
@[expose] noncomputable def deturckNonlinear (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) : OneFormVal 𝔤 :=
  WithLp.toLp 2 fun i => ∑ j : Fin 2,
    ((2 : ℝ) • S.bracket (A x j) (torusPartial j (fun y => A y i) x) -
      S.bracket (A x j) (torusPartial i (fun y => A y j) x) +
      S.bracket (A x j) (S.bracket (A x j) (A x i)))

/-- The Yang–Mills flow vector field with the flat DeTurck gauge term. -/
@[expose] noncomputable def deturckRhs (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) : OneFormVal 𝔤 :=
  -covDivCurvature S A x + WithLp.toLp 2 (fun i => covD S.bracket A i (divFlat A) x)

/-- A spatial supremum bound for a connection and each first coordinate derivative. -/
@[expose] def ConnC1Bound (M : ℝ) (A : Torus2 → OneFormVal 𝔤) : Prop :=
  (∀ x, ‖A x‖ ≤ M) ∧ ∀ x j, ‖torusPartial j A x‖ ≤ M

/-- The smooth DeTurck evolution on a time set, with the equation at interior times. -/
@[expose] def IsDeTurckOn (S : YMHSetting n 𝔤 V) (I : Set ℝ)
    (U : ℝ → Torus2 → OneFormVal 𝔤) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => U q.1 (torusProj q.2)) (I ×ˢ univ) ∧
  ∀ t ∈ interior I, ∀ x : Torus2, HasDerivAt (fun s => U s x) (deturckRhs S (U t) x) t

end YangMillsGlobal

end
