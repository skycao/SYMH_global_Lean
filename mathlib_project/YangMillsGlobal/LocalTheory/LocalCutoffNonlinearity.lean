/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.LocalTheory.LocalMainCombined
public import YangMillsGlobal.Frozen.SYMHEps.IsSYMHEpsSol

/-!
# The cutoff nonlinearity and the mild identity of the cutoff solution

Internal vocabulary for recovering the SYMH-ε cutoff solution (L1692–1716) from a guarded fixed
point of the local map (L10594–10608, L10688–10697; finding F-§8-rec). `cutoffNonlinearity` is the
coordinate nonlinearity of the SYMH-ε system around the background `B` (L7696–7734), without the
linear part and the forcing. `CutoffMildIdentity` is its Duhamel form with the curved kernel `q`
for the connection and the Higgs kernel `p`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- Internal (L7696–7734). The coordinate nonlinearity of the SYMH-ε system around `B`: the
DeTurck force and the two Higgs currents with the connection counterterm, and the Higgs transport,
quadratic, cubic and counterterm terms. -/
noncomputable def cutoffNonlinearity (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (CA : 𝔤 →ₗ[ℝ] 𝔤) (CΦ : V →ₗ[ℝ] V)
    (U : ℝ → Torus2 → Y) (t : ℝ) (x : Torus2) : Y :=
  let C := fun y => (U t y).fst
  let Φ := fun y => (U t y).snd
  yInl (backgroundDeturckForce S (B t) C x +
    WithLp.toLp 2 (fun k => bil S (Φ x ⊗ₜ[ℝ] covD (higgsAct S) (B t) k Φ x)) +
    WithLp.toLp 2 (fun k => bil S (Φ x ⊗ₜ[ℝ] S.ρStar (C x k) (Φ x))) +
    WithLp.toLp 2 (fun k => CA (C x k))) +
  yInr ((∑ j : Fin 2, (2 : ℝ) • S.ρStar (C x j) (covD (higgsAct S) (B t) j Φ x)) +
    (∑ j : Fin 2, S.ρStar (C x j) (S.ρStar (C x j) (Φ x))) -
    ‖Φ x‖ ^ 2 • Φ x + CΦ (Φ x))

/-- Internal. The mild identity of the cutoff solution: on `(0, T]`, `U − L` is the Higgs
propagation `v` plus the Duhamel integral of the cutoff nonlinearity against `yKernel q p`, which
is integrable. -/
def CutoffMildIdentity (S : YMHSetting n 𝔤 V) (T : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (CA : 𝔤 →ₗ[ℝ] 𝔤) (CΦ : V →ₗ[ℝ] V)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V)
    (v : ℝ → Torus2 → V) (L U : ℝ → Torus2 → Y) : Prop :=
  ∀ t ∈ Ioc 0 T, ∀ x,
    let f := fun z : ℝ × Torus2 => yKernel q p z.1 z.2 t x
      (cutoffNonlinearity S B CA CΦ U z.1 z.2)
    IntegrableOn f (Ioo 0 t ×ˢ univ) ∧
      U t x - L t x = yInr (v t x) + ∫ z in Ioo 0 t ×ˢ univ, f z

end YangMillsGlobal.Proofs

end
