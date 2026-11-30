/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isSYMHLimitOn_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Analysis.TendstoNegHolderUniformlyOn
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Renorm.RenormA
public import YangMillsGlobal.Frozen.Renorm.RenormPhi
public import YangMillsGlobal.Frozen.SYMHEps.IsNoiseApprox
public import YangMillsGlobal.Frozen.SYMHEps.IsSYMHEpsSol
public import YangMillsGlobal.Frozen.SYMHEps.NoiseConn
public import YangMillsGlobal.Frozen.SYMHEps.NoiseHiggs

/-!
# Item (i) of the main theorems on one interval (frozen)

Source: `Yang-Mills_Global.tex` L1943 (`thm:global_soft` (i)), L2232 (`thm:global_hard` (i)),
L1705–1720 (`main:eq-SYMH-eps`); R-008, R-028 (10), R-029.
Approval: `formalization/RULINGS.md#A-014`.
-/

@[expose] public section

open Filter

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Item (i) of the main theorems on one interval, written in shifted time (0, T]
(`thm:global_soft` (i), L1943; `main:eq-SYMH-eps`, L1705–1720; R-008, R-028 (10)): started from
the data (Ap, Φp), driven by the noise path `w` (the noise shifted to the start of the interval),
with mollifier ρ, (A, Φ) is the limit of the SYMH-ε approximations along ε = 2^{−k}. Precisely:
for every Yang–Mills flow B from Ap as in ℐ_T (`IsInitialClassFlow`) and every pair of covariant
heat kernels 𝔮_B = `qK`, 𝔭_B = `pK` for B, (a) for every k there are forcings ξ_{B,ε}, ζ_{B,ε}
with `IsNoiseApprox` at ε = 2^{−k}; and for every choice of such forcings for all k, (b) for
every k an SYMH-ε solution exists, and (c) every family of SYMH-ε solutions, read as
distributions, converges to (A, Φ) uniformly on (0, T] in the 𝒞^{−κ} norm as k → ∞. -/
def IsSYMHLimitOn (S : YMHSetting n 𝔤 V) (κ : ℝ) (ρ : ℝ → ℝ) (T : ℝ)
    (Ap : TestDual (OneFormVal 𝔤)) (Φp : TestDual V) (w : ℝ → TestDual (NoiseSpace 𝔤 V))
    (A : ℝ → TestDual (OneFormVal 𝔤)) (Φ : ℝ → TestDual V) : Prop :=
  ∀ B : ℝ → Torus2 → OneFormVal 𝔤, IsInitialClassFlow S κ T Ap B →
  ∀ qK : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤,
    IsCovHeatKernelCurv S S.bracket T B qK →
  ∀ pK : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V,
    IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B pK →
    (∀ k : ℕ, ∃ (ξε : ℝ → Torus2 → OneFormVal 𝔤) (ζε : ℝ → Torus2 → V),
      IsNoiseApprox ρ ((2 : ℝ) ^ (-(k : ℤ))) T qK (fun t => noiseConn (w t)) ξε ∧
        IsNoiseApprox ρ ((2 : ℝ) ^ (-(k : ℤ))) T pK (fun t => noiseHiggs (w t)) ζε) ∧
    ∀ (ξε : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (ζε : ℕ → ℝ → Torus2 → V),
      (∀ k : ℕ, IsNoiseApprox ρ ((2 : ℝ) ^ (-(k : ℤ))) T qK (fun t => noiseConn (w t)) (ξε k) ∧
        IsNoiseApprox ρ ((2 : ℝ) ^ (-(k : ℤ))) T pK (fun t => noiseHiggs (w t)) (ζε k)) →
      (∀ k : ℕ, ∃ (Aε : ℝ → Torus2 → OneFormVal 𝔤) (Φε : ℝ → Torus2 → V),
        IsSYMHEpsSol S κ T Ap Φp B (renormA S ρ ((2 : ℝ) ^ (-(k : ℤ))))
          (renormPhi S ρ ((2 : ℝ) ^ (-(k : ℤ)))) (ξε k) (ζε k) Aε Φε) ∧
      ∀ (Aε : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (Φε : ℕ → ℝ → Torus2 → V),
        (∀ k : ℕ, IsSYMHEpsSol S κ T Ap Φp B (renormA S ρ ((2 : ℝ) ^ (-(k : ℤ))))
          (renormPhi S ρ ((2 : ℝ) ^ (-(k : ℤ)))) (ξε k) (ζε k) (Aε k) (Φε k)) →
        ∀ (a : ℕ → ℝ → TestDual (OneFormVal 𝔤)) (φ : ℕ → ℝ → TestDual V),
          (∀ k : ℕ, ∀ t ∈ Set.Ioc 0 T,
            IsRepresentedBy (a k t) (Aε k t) ∧ IsRepresentedBy (φ k t) (Φε k t)) →
          TendstoNegHolderUniformlyOn (-κ) (Set.Ioc 0 T) a A atTop ∧
            TendstoNegHolderUniformlyOn (-κ) (Set.Ioc 0 T) φ Φ atTop

end YangMillsGlobal

end
