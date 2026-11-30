/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `global_hard_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Main.IsGlobalSYMHSol
public import YangMillsGlobal.Frozen.Main.IsSmoothRoughSplit
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.SmoothData.CovEnergy
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNorm
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNormCurv
import YangMillsGlobal.Proofs.Main.GlobalHard

/-!
# Hard global well-posedness and uniform-in-time estimates (frozen statement)

Source: `Yang-Mills_Global.tex` L2229–2249 (`thm:global_hard`), L2227, L2251; L13376–13389
(`defn:L_admissible`), L14134–14215, L14299–14310, L15366–15367. Rulings: R-027 (9), R-029,
R-030, R-031. Items (i)–(ii) are the shared predicate `IsGlobalSYMHSol` (anchor
`isGlobalSYMHSol_v1`), item (iii) is `IsSmoothRoughSplit` (anchor `isSmoothRoughSplit_v1`).
Approval: `formalization/RULINGS.md#A-016`.
-/

public section

open scoped Topology NNReal ENNReal
open Filter MeasureTheory

namespace YangMillsGlobal

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Hard global well-posedness and uniform-in-time estimates** (`thm:global_hard`,
L2229–2249). For every setting, with the parameter prefix of R-027 (9) (γ₀ > 2, γ₁ > 4 close to
their limits, ϰ > 0 small, some ε₀ ∈ (0, 10^{−10}], δ = δ_step > 0 small; κ = ϰ⁶⁴, r = ϰ^{−128},
γ₂ = 3), there are functions C(p) and C′(A₀, Φ₀, p) (R-031 (5), (6); L2227) such that: on every
probability space with a right-continuous and complete filtration and a 𝔤² ⊕ V-valued cylindrical
Wiener process, for all data A₀, Φ₀ ∈ 𝒞^{−κ} and every mollifier ρ ∈ 𝒫 (as `global_soft`, R-029),
there are (A, Φ), stopping times (t̃_m) forming a global solution (`IsGlobalSYMHSol`: items
(i)–(ii)) and parts Ã^±, Φ̃^± with smooth representatives splitting (A, Φ) at the t̃_m
(`IsSmoothRoughSplit`: item (iii)) such that, for every p ≥ 1 (R-031 (7)):
* 𝖤(Ã⁺(t̃_m), Φ̃⁺(t̃_m)) and the two rough-part norms are a.e.-measurable for each m ≥ 1
  (R-031 (4));
* (iv) sup_{m≥1} E[𝖤(Ã⁺(t̃_m), Φ̃⁺(t̃_m))^p] ≤ C′(A₀, Φ₀, p) and
  limsup_{m→∞} E[𝖤(Ã⁺(t̃_m), Φ̃⁺(t̃_m))^p] ≤ C(p);
* (v) sup_{m≥1} E‖Ã⁻(t̃_m)‖^p_{𝒞^{−κ}_{Ã⁺(t̃_m),F}} + sup_{m≥1} E‖Φ̃⁻(t̃_m)‖^p_{𝒞^{−κ}_{Ã⁺(t̃_m)}}
  ≤ C(p), with the global covariant Hölder norms of `defn:covariant_Holder_global` (R-030,
  R-031 (8)).
The horizon of these norms is (T^{(1)} ∧ T^{(2)})(Ã⁺(t̃_m), 0), where the L^r term drops out
(R-023 (1)), so γ₀ and r do not change them; r still enters through 𝖤, and the constants may depend
on all prefix parameters (L2227). -/
theorem global_hard (S : YMHSetting n 𝔤 V) :
    ∀ᶠ γ₀ in 𝓝[>] (2 : ℝ), ∀ᶠ γ₁ in 𝓝[>] (4 : ℝ), ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
    ∃ ε₀ : ℝ, (0 < ε₀ ∧ ε₀ ≤ 10 ^ (-10 : ℤ)) ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∃ (C : ℝ → ℝ) (C' : TestDual (OneFormVal 𝔤) → TestDual V → ℝ → ℝ),
      ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous]
        (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)), IsCylindricalWiener 𝓕 P W →
        (∀ s : Set Ω, P s = 0 → MeasurableSet[𝓕 0] s) →
      ∀ (A₀ : TestDual (OneFormVal 𝔤)) (Φ₀ : TestDual V),
        A₀ ∈ negHolderSpace (-kappaOf ϰ) → Φ₀ ∈ negHolderSpace (-kappaOf ϰ) →
      ∀ ρ ∈ mollifierClass,
      ∃ (A : Ω → ℝ → TestDual (OneFormVal 𝔤)) (Φ : Ω → ℝ → TestDual V)
        (τ : ℕ → Ω → WithTop ℝ≥0)
        (Asmooth Arough : Ω → ℝ → TestDual (OneFormVal 𝔤))
        (Φsmooth Φrough : Ω → ℝ → TestDual V)
        (fA : Ω → ℕ → Torus2 → OneFormVal 𝔤) (fΦ : Ω → ℕ → Torus2 → V),
        IsGlobalSYMHSol S (kappaOf ϰ) ρ 𝓕 P W A₀ Φ₀ A Φ τ ∧
        IsSmoothRoughSplit (kappaOf ϰ) 𝓕 P A Φ τ Asmooth Arough Φsmooth Φrough fA fΦ ∧
        ∀ p : ℝ, 1 ≤ p →
          (∀ m : ℕ, 1 ≤ m →
            AEMeasurable (fun ω => covEnergy S (rOf ϰ) γ₁ 3 (fA ω m) (fΦ ω m)) P ∧
            AEMeasurable (fun ω => globalCovHolderNormCurv S S.bracket (kappaOf ϰ)
              (-kappaOf ϰ) ε₀ δ (rOf ϰ) γ₀ (fA ω m) (Arough ω ((τ m ω).untopA : ℝ))) P ∧
            AEMeasurable (fun ω => globalCovHolderNorm S
              ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (kappaOf ϰ) (-kappaOf ϰ) ε₀ δ
              (rOf ϰ) γ₀ (fA ω m) (Φrough ω ((τ m ω).untopA : ℝ))) P) ∧
          (⨆ m ≥ 1, ∫⁻ ω, covEnergy S (rOf ϰ) γ₁ 3 (fA ω m) (fΦ ω m) ^ p ∂P) ≤
              ENNReal.ofReal (C' A₀ Φ₀ p) ∧
          limsup (fun m : ℕ => ∫⁻ ω, covEnergy S (rOf ϰ) γ₁ 3 (fA ω m) (fΦ ω m) ^ p ∂P)
              atTop ≤ ENNReal.ofReal (C p) ∧
          (⨆ m ≥ 1, ∫⁻ ω, globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ) ε₀ δ
              (rOf ϰ) γ₀ (fA ω m) (Arough ω ((τ m ω).untopA : ℝ)) ^ p ∂P) +
            (⨆ m ≥ 1, ∫⁻ ω, globalCovHolderNorm S ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
              (kappaOf ϰ) (-kappaOf ϰ) ε₀ δ (rOf ϰ) γ₀ (fA ω m)
              (Φrough ω ((τ m ω).untopA : ℝ)) ^ p ∂P) ≤
            ENNReal.ofReal (C p) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.global_hard S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
