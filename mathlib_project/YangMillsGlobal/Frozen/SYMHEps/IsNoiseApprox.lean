/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isNoiseApprox_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Renorm.RhoEps
public import YangMillsGlobal.Frozen.SYMHEps.NoisePathIntegral

/-!
# The gauge-covariant noise approximations ξ_{B,ε}, ζ_{B,ε} (frozen)

Source: `Yang-Mills_Global.tex` L1692–1701
(`main:def-gauge covariant-approximation-space-time-white-noise`); R-028 (2)–(6).
Approval: `formalization/RULINGS.md#A-013`.
-/

@[expose] public section

open scoped Topology
open Filter

namespace YangMillsGlobal

/-- `ξε` is the gauge-covariant noise approximation on (0, T] built from the cutoff ρ, the
parameter ε, the kernel `q` and the noise path `w`
(`main:def-gauge covariant-approximation-space-time-white-noise`, L1692–1701; R-028 (2)–(6)):
for every t ∈ (0, T] and x ∈ 𝕋², ξε(t, x) is the limit as r ↓ 0 of the pathwise integral over
[r, t] of K(s, y) = ρ′_ε(t − s) q(s, y; t, x) against ∂_t w. Used with q = 𝔮_B and the 𝔤²-part
of the noise (ξ_{B,ε}), and with q = 𝔭_B and the V-part (ζ_{B,ε}). For ρ ∈ 𝒫, ρ′_ε(0) = 0, so
the term at s = t vanishes; the kernel is evaluated off its domain only at the single point s = t
of the integral. -/
def IsNoiseApprox {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ρ : ℝ → ℝ) (ε T : ℝ) (q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
    (w : ℝ → TestDual E) (ξε : ℝ → Torus2 → E) : Prop :=
  ∀ t ∈ Set.Ioc 0 T, ∀ x : Torus2,
    Tendsto (fun r => noisePathIntegral w (fun s y => deriv (rhoEps ρ ε) (t - s) • q s y t x) r t)
      (𝓝[>] 0) (𝓝 (ξε t x))

end YangMillsGlobal

end
