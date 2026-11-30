/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `powerRowForcing_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Local.YInl
public import YangMillsGlobal.Frozen.Local.YInr
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Renorm.Bil
public import YangMillsGlobal.Frozen.Renorm.CasimirGG
public import YangMillsGlobal.Frozen.Renorm.CasimirGV
public import YangMillsGlobal.Frozen.Renorm.CasimirVG
public import YangMillsGlobal.Frozen.Section5.HiggsCube
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # powerRowForcing -/

public section

namespace YangMillsGlobal

open scoped TensorProduct

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- The function-level power forcing (L8154–8157 and L8186–8188) uses the total field
`u = Ψ ⊕ φ_lin + W ⊕ φ_W`, the deterministic field `s = S ⊕ h`, and `σ = σ²_{ρ,ε}`.
On `𝔤²` it is `[u_j,[u^j,u]] − [s_j,[s^j,s]] − σ Cov^𝔤_𝔤(u) + 𝐁(φ_u ⊗ u φ_u) −
𝐁(h ⊗ s h) − σ Cov^𝔤_V(u)`. On `V` it is
`u^j u_j φ_u − s^j s_j h − 2σ Cov^V_𝔤(φ_u) − |φ_u|²φ_u + (dim V + 2) σ φ_u + |h|²h`. -/
@[expose] noncomputable def powerRowForcing (S : YMHSetting n 𝔤 V) (σ : ℝ) (u s : ℝ → Torus2 → Y) :
    ℝ → Torus2 → Y := fun t x =>
  yInl (WithLp.toLp 2 (fun a : Fin 2 =>
      (∑ j : Fin 2, S.bracket ((u t x).fst j) (S.bracket ((u t x).fst j) ((u t x).fst a))) -
      (∑ j : Fin 2, S.bracket ((s t x).fst j) (S.bracket ((s t x).fst j) ((s t x).fst a))) -
      σ • casimirGG S (stdOrthonormalBasis ℝ 𝔤) ((u t x).fst a) +
      bil S ((u t x).snd ⊗ₜ[ℝ] S.ρStar ((u t x).fst a) (u t x).snd) -
      bil S ((s t x).snd ⊗ₜ[ℝ] S.ρStar ((s t x).fst a) (s t x).snd) -
      σ • casimirGV S (stdOrthonormalBasis ℝ V) ((u t x).fst a)) : OneFormVal 𝔤) +
    yInr ((∑ j : Fin 2, S.ρStar ((u t x).fst j) (S.ρStar ((u t x).fst j) (u t x).snd)) -
      (∑ j : Fin 2, S.ρStar ((s t x).fst j) (S.ρStar ((s t x).fst j) (s t x).snd)) -
      ((2 : ℝ) * σ) • casimirVG S (stdOrthonormalBasis ℝ 𝔤) (u t x).snd -
      higgsCube (u t x).snd + (((Module.finrank ℝ V : ℝ) + 2) * σ) • (u t x).snd +
      higgsCube (s t x).snd)

end YangMillsGlobal

end
