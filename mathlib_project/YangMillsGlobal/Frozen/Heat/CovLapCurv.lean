/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `covLapCurv_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Heat.CovLapOneForm
public import YangMillsGlobal.Frozen.Heat.CurvAct
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.Curvature

/-!
# The operator Δ_A + 2F_A on one-forms (frozen)

Source: `Yang-Mills_Global.tex` L1443, L1448, L1450, L6232–6234.
Approval: `formalization/RULINGS.md#A-008`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The operator Δ_A ψ + 2 F_A ψ on E-valued one-forms (L1443, L1448, L1450), written Δ^F_A
here after the propagator notation e^{sΔ^F_A} (L6234), which solves ∂_t u = Δ^F_{B(t)} u for the
Yang–Mills flow B started at A (L6232; cf. L11625): Δ_A acts componentwise and F_A pointwise,
(Δ^F_A ψ)(x) = (Δ_A ψ)(x) + 2 F_A(x) ψ(x). -/
noncomputable def covLapCurv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤)
    (ψ : Torus2 → OneFormVal E) (x : Torus2) : OneFormVal E :=
  covLapOneForm act A ψ x + (2 : ℝ) • curvAct S act A x (ψ x)

end YangMillsGlobal

end
