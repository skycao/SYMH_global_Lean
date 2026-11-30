/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `ymhSetting_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix

/-!
# Setting 1.1 (frozen)

Source: `Yang-Mills_Global.tex` L965–974 (`intro:assumption-setup`), with G a closed connected
subgroup of O(n) (R-012). Approval: `formalization/RULINGS.md#A-003`.
-/

@[expose] public section

namespace YangMillsGlobal

/-- Setting 1.1 (L965–974), with G a closed connected subgroup of O(n) (R-012).
`𝔤` carries the Ad-invariant inner product (ii); it is identified with the Lie algebra
{X : exp(tX) ∈ G ∀ t} of G through the injective linear map `ι`. `V` carries the orthogonal
representation `ρ` (iii) with derivative `ρStar`, and `mass` is the mass term (iv). -/
structure YMHSetting (n : ℕ) (𝔤 V : Type*)
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] where
  /-- (i) the gauge group G ≤ O(n). -/
  G : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)
  isClosed_G : IsClosed (G : Set (Matrix.orthogonalGroup (Fin n) ℝ))
  isConnected_G : IsConnected (G : Set (Matrix.orthogonalGroup (Fin n) ℝ))
  /-- (i) the Lie algebra 𝔤, embedded in the n × n matrices. -/
  ι : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ
  ι_injective : Function.Injective ι
  mem_range_ι : ∀ X : Matrix (Fin n) (Fin n) ℝ,
    X ∈ LinearMap.range ι ↔
      ∀ t : ℝ, ∃ g ∈ G, (g : Matrix (Fin n) (Fin n) ℝ) = NormedSpace.exp (t • X)
  /-- (i) the Lie bracket of 𝔤 (the matrix commutator). -/
  bracket : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤
  ι_bracket : ∀ X Y : 𝔤, ι (bracket X Y) = ι X * ι Y - ι Y * ι X
  /-- (ii) the inner product of 𝔤 is Ad-invariant: ⟨Ad_g X, Ad_g Y⟩ = ⟨X, Y⟩. -/
  inner_Ad : ∀ g ∈ G, ∀ X Y X' Y' : 𝔤,
    ι X' = (g : Matrix (Fin n) (Fin n) ℝ) * ι X * ((g⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) →
    ι Y' = (g : Matrix (Fin n) (Fin n) ℝ) * ι Y * ((g⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) →
    inner ℝ X' Y' = inner ℝ X Y
  /-- (iii) the orthogonal representation ρ : G → O(V). -/
  ρ : G →* (V ≃ₗᵢ[ℝ] V)
  continuous_ρ : Continuous fun g : G => ((ρ g : V ≃ₗᵢ[ℝ] V) : V →L[ℝ] V)
  /-- (iii) its derivative ρ_* : 𝔤 → End(V), characterized by ρ(exp(tX)) = exp(t ρ_*(X)). -/
  ρStar : 𝔤 →ₗ[ℝ] V →L[ℝ] V
  ρ_exp : ∀ (X : 𝔤) (t : ℝ) (g : G),
    ((g : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
        NormedSpace.exp (t • ι X) →
      ((ρ g : V ≃ₗᵢ[ℝ] V) : V →L[ℝ] V) = NormedSpace.exp (t • ρStar X)
  /-- (iv) the mass term: symmetric and G-invariant. -/
  mass : V →L[ℝ] V
  mass_symm : ∀ u v : V, inner ℝ (mass u) v = inner ℝ u (mass v)
  mass_invariant : ∀ (g : G) (Φ : V), inner ℝ (ρ g Φ) (mass (ρ g Φ)) = inner ℝ Φ (mass Φ)

end YangMillsGlobal

end
