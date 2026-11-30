/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isSYMHEpsSol_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Renorm.Bil
public import YangMillsGlobal.Frozen.Setting.CovDivCurvature
public import YangMillsGlobal.Frozen.SYMHEps.SymhEpsRhsConn
public import YangMillsGlobal.Frozen.SYMHEps.SymhEpsRhsHiggs

/-!
# Solutions of SYMH-ε (frozen)

Source: `Yang-Mills_Global.tex` L1705–1720 (`main:eq-SYMH-eps`, `main:eq-data-to-solution`);
R-014, R-028 (7)–(10). Uniqueness is the separate anchor `isSYMHEpsSol_unique_v1`.
Approval: `formalization/RULINGS.md#A-013`.
-/

@[expose] public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- (A, Φ) solves SYMH-ε on (0, T] with initial data (A₀, Φ₀), background `B`, renormalisation
constants `CA`, `CΦ` and forcings `ξε`, `ζε` (`main:eq-SYMH-eps`, L1705–1715), in the class of
R-028 (7): T > 0; A and Φ are C^∞ on (0, T] × 𝕋² (through the covering map) and solve the
equations at interior times; they extend to C⁰_t 𝒞^{−κ}_x maps on [0, T] with values A₀, Φ₀ at
time 0; and sup_{t ∈ (0,T]} t^{κ/2} ‖Φ(t)‖_{L^∞} < ∞, sup_{t ∈ (0,T]} ‖A(t) − B(t)‖_{L^∞} < ∞.
Uniqueness in this class is the separate theorem `isSYMHEpsSol_unique` (R-014). -/
def IsSYMHEpsSol (S : YMHSetting n 𝔤 V) (κ T : ℝ) (A₀ : TestDual (OneFormVal 𝔤))
    (Φ₀ : TestDual V) (B : ℝ → Torus2 → OneFormVal 𝔤) (CA : 𝔤 →ₗ[ℝ] 𝔤) (CΦ : V →ₗ[ℝ] V)
    (ξε : ℝ → Torus2 → OneFormVal 𝔤) (ζε : ℝ → Torus2 → V)
    (A : ℝ → Torus2 → OneFormVal 𝔤) (Φ : ℝ → Torus2 → V) : Prop :=
  0 < T ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => A q.1 (torusProj q.2))
      (Set.Ioc 0 T ×ˢ Set.univ) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => Φ q.1 (torusProj q.2))
      (Set.Ioc 0 T ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ x : Torus2,
      HasDerivAt (fun s => A s x) (symhEpsRhsConn S CA (A t) (B t) (Φ t) (ξε t) x) t ∧
        HasDerivAt (fun s => Φ s x) (symhEpsRhsHiggs S CΦ (A t) (B t) (Φ t) (ζε t) x) t) ∧
    (∃ a : ℝ → TestDual (OneFormVal 𝔤), IsContNegHolderOn (-κ) (Set.Icc 0 T) a ∧ a 0 = A₀ ∧
      ∀ t ∈ Set.Ioc 0 T, IsRepresentedBy (a t) (A t)) ∧
    (∃ φ : ℝ → TestDual V, IsContNegHolderOn (-κ) (Set.Icc 0 T) φ ∧ φ 0 = Φ₀ ∧
      ∀ t ∈ Set.Ioc 0 T, IsRepresentedBy (φ t) (Φ t)) ∧
    (∃ C : ℝ, ∀ t ∈ Set.Ioc 0 T, ∀ x : Torus2, t ^ (κ / 2) * ‖Φ t x‖ ≤ C) ∧
    ∃ C : ℝ, ∀ t ∈ Set.Ioc 0 T, ∀ x : Torus2, ‖A t x - B t x‖ ≤ C

end YangMillsGlobal

end
