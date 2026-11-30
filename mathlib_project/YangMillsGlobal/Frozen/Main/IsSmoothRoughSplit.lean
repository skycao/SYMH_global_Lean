/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isSmoothRoughSplit_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Probability.Process.Stopping
public import YangMillsGlobal.Frozen.Analysis.IsLocBddNegHolder
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.TorusProj

/-!
# Smooth and rough parts at the stopping times: item (iii) of `thm:global_hard` (frozen)

Source: `Yang-Mills_Global.tex` L2229–2235 (`thm:global_hard` (iii)), L13376–13389
(`defn:L_admissible`), L14190–14194; R-031 (1)–(4), (9).
Approval: `formalization/RULINGS.md#A-016`.
-/

@[expose] public section

open scoped Topology NNReal ENNReal
open Filter MeasureTheory

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The processes Ã⁺ = `Asmooth`, Ã⁻ = `Arough`, Φ̃⁺ = `Φsmooth`, Φ̃⁻ = `Φrough` split (A, Φ) into
smooth and rough parts at the stopping times t̃_m = `τ m`, m ≥ 1, in the sense of `thm:global_hard`
(L2229–2235; R-031 (1)–(4), (9)):
* almost surely, the four parts are in L^∞_{t,loc}𝒞^{−κ}_x (L2230);
* for m ≥ 1, the tested values of the four parts at t̃_m are 𝓕_{t̃_m}-measurable (R-031 (4), as
  in the construction, L14194; the value at the junk time `(τ m ω).untopA` on {t̃_m = ∞}, as
  `stoppedValue`). This clause is meaningful together with `IsGlobalSYMHSol`, which makes each
  t̃_m a stopping time (otherwise it is vacuous);
* almost surely, for every m ≥ 1, A(t̃_m) = Ã⁺(t̃_m) + Ã⁻(t̃_m) and Φ(t̃_m) = Φ̃⁺(t̃_m) + Φ̃⁻(t̃_m)
  (item (iii)), and the smooth parts at t̃_m are represented by the smooth functions `fA ω m`,
  `fΦ ω m` (`defn:L_admissible`: smooth parts are smooth), on which 𝖤 and the global norms are
  evaluated.
These smooth parts are not the right-limit data A(t_m+), called `Ap`, `Φp` in `IsGlobalSYMHSol`. -/
def IsSmoothRoughSplit {Ω : Type*} [mΩ : MeasurableSpace Ω] (κ : ℝ)
    (𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (A : Ω → ℝ → TestDual (OneFormVal 𝔤)) (Φ : Ω → ℝ → TestDual V)
    (τ : ℕ → Ω → WithTop ℝ≥0) (Asmooth Arough : Ω → ℝ → TestDual (OneFormVal 𝔤))
    (Φsmooth Φrough : Ω → ℝ → TestDual V) (fA : Ω → ℕ → Torus2 → OneFormVal 𝔤)
    (fΦ : Ω → ℕ → Torus2 → V) : Prop :=
  (∀ᵐ ω ∂P, IsLocBddNegHolder (-κ) (Asmooth ω) ∧ IsLocBddNegHolder (-κ) (Arough ω) ∧
    IsLocBddNegHolder (-κ) (Φsmooth ω) ∧ IsLocBddNegHolder (-κ) (Φrough ω)) ∧
  (∀ m : ℕ, 1 ≤ m → ∀ (hτ : IsStoppingTime 𝓕 (τ m)) (φ : testFunctions),
    Measurable[hτ.measurableSpace, borel (OneFormVal 𝔤)]
        (fun ω => Asmooth ω ((τ m ω).untopA : ℝ) φ) ∧
      Measurable[hτ.measurableSpace, borel (OneFormVal 𝔤)]
        (fun ω => Arough ω ((τ m ω).untopA : ℝ) φ) ∧
      Measurable[hτ.measurableSpace, borel V] (fun ω => Φsmooth ω ((τ m ω).untopA : ℝ) φ) ∧
      Measurable[hτ.measurableSpace, borel V] (fun ω => Φrough ω ((τ m ω).untopA : ℝ) φ)) ∧
  ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → ∀ s : ℝ≥0, τ m ω = s →
    A ω s = Asmooth ω s + Arough ω s ∧ Φ ω s = Φsmooth ω s + Φrough ω s ∧
    ContDiff ℝ (⊤ : ℕ∞) (fA ω m ∘ torusProj) ∧ ContDiff ℝ (⊤ : ℕ∞) (fΦ ω m ∘ torusProj) ∧
    IsRepresentedBy (Asmooth ω s) (fA ω m) ∧ IsRepresentedBy (Φsmooth ω s) (fΦ ω m)

end YangMillsGlobal

end
