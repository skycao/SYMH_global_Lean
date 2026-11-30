/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isGlobalSYMHSol_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Probability.Process.Stopping
public import YangMillsGlobal.Frozen.Analysis.IsLocBddNegHolder
public import YangMillsGlobal.Frozen.Analysis.IsRightLimitNegHolder
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionConn
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionHiggs
public import YangMillsGlobal.Frozen.Initial.InitialClass
public import YangMillsGlobal.Frozen.Main.IsSYMHLimitOn
public import YangMillsGlobal.Frozen.Noise.ShiftNoise

/-!
# Global solutions of SYMH: items (i)–(ii) of the main theorems (frozen)

Source: `Yang-Mills_Global.tex` L1940–1944 (`thm:global_soft` (i)–(ii)), L1958–1960 (remark:
left-continuity with right limits), L2229–2233 (`thm:global_hard` (i)–(ii)); R-008, R-018,
R-028 (10), R-029. Shared by both main theorems.
Approval: `formalization/RULINGS.md#A-014`.
-/

@[expose] public section

open scoped Topology NNReal
open Filter MeasureTheory

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The process (A, Φ) with stopping times (t_m) = `τ` is a global solution of SYMH in the sense
of items (i)–(ii) of the main theorems (`thm:global_soft`, L1940–1944; `thm:global_hard`,
L2229–2233; remark L1958–1960; R-008, R-018, R-028 (10), R-029), for the noise `W`, the
filtration `𝓕`, the mollifier ρ and the data (A₀, Φ₀):
* (A, Φ) is adapted: each tested value at time t is 𝓕_t-measurable;
* every t_m is an 𝓕-stopping time and t₀ = 0; almost surely, the t_m are finite, strictly
  increasing and unbounded;
* (A(0), Φ(0)) = (A₀, Φ₀);
* for every ω, the path is left-continuous on (0, ∞) and has right limits on [0, ∞), in 𝒞^{−κ};
* almost surely, A and Φ are in L^∞_{t,loc}𝒞^{−κ}_x;
* almost surely, for every m there are g_{m+1} ∈ 𝒢_{1−κ} and data (A⁺, Φ⁺) with
  (A⁺, Φ⁺) = g_{m+1}•(A(t_m), Φ(t_m)), (A⁺, Φ⁺) ∈ ℐ_{t_{m+1}−t_m}, (A⁺, Φ⁺) the right limit of
  (A, Φ) at t_m (item (ii)), and, on (t_m, t_{m+1}], (A, Φ) the limit of the SYMH-ε
  approximations started from (A⁺, Φ⁺) and driven by the noise shifted by t_m (item (i),
  `IsSYMHLimitOn`). -/
def IsGlobalSYMHSol {Ω : Type*} [mΩ : MeasurableSpace Ω] (S : YMHSetting n 𝔤 V) (κ : ℝ)
    (ρ : ℝ → ℝ) (𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)) (A₀ : TestDual (OneFormVal 𝔤)) (Φ₀ : TestDual V)
    (A : Ω → ℝ → TestDual (OneFormVal 𝔤)) (Φ : Ω → ℝ → TestDual V)
    (τ : ℕ → Ω → WithTop ℝ≥0) : Prop :=
  (∀ (t : ℝ≥0) (φ : testFunctions),
    Measurable[𝓕 t, borel (OneFormVal 𝔤)] (fun ω => A ω t φ) ∧
      Measurable[𝓕 t, borel V] (fun ω => Φ ω t φ)) ∧
  (∀ m, IsStoppingTime 𝓕 (τ m)) ∧ (∀ ω, τ 0 ω = 0) ∧
  (∀ᵐ ω ∂P, (∀ m, τ m ω ≠ ⊤ ∧ τ m ω < τ (m + 1) ω) ∧
    ∀ T : ℝ≥0, ∃ m, (T : WithTop ℝ≥0) ≤ τ m ω) ∧
  (∀ ω, A ω 0 = A₀ ∧ Φ ω 0 = Φ₀) ∧
  (∀ ω, ∀ t : ℝ, 0 < t →
    Tendsto (fun s => negHolderNorm (-κ) (A ω s - A ω t)) (𝓝[<] t) (𝓝 0) ∧
      Tendsto (fun s => negHolderNorm (-κ) (Φ ω s - Φ ω t)) (𝓝[<] t) (𝓝 0)) ∧
  (∀ ω, ∀ t : ℝ, 0 ≤ t →
    (∃ v, IsRightLimitNegHolder (-κ) (A ω) t v) ∧ ∃ v, IsRightLimitNegHolder (-κ) (Φ ω) t v) ∧
  (∀ᵐ ω ∂P, IsLocBddNegHolder (-κ) (A ω) ∧ IsLocBddNegHolder (-κ) (Φ ω)) ∧
  ∀ᵐ ω ∂P, ∀ (m : ℕ) (s s' : ℝ≥0), τ m ω = s → τ (m + 1) ω = s' →
    ∃ (g : Torus2 → S.G) (Ap : TestDual (OneFormVal 𝔤)) (Φp : TestDual V),
      IsGaugeActionConn S κ g (A ω s) Ap ∧ IsGaugeActionHiggs S κ g (Φ ω s) Φp ∧
      InitialClass S κ ((s' : ℝ) - s) Ap Φp ∧
      IsRightLimitNegHolder (-κ) (A ω) s Ap ∧ IsRightLimitNegHolder (-κ) (Φ ω) s Φp ∧
      IsSYMHLimitOn S κ ρ ((s' : ℝ) - s) Ap Φp (shiftNoise W (τ m) ω)
        (fun t => A ω ((s : ℝ) + t)) (fun t => Φ ω ((s : ℝ) + t))

end YangMillsGlobal

end
