/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `largeHiggs_drops_and_deterministicDecrease_le_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Initial.CovHolderNormCurv
public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.DeterministicDecrease
public import YangMillsGlobal.Frozen.Section5.DeterministicHiggsOperator
public import YangMillsGlobal.Frozen.Section5.DeterministicSmallness
public import YangMillsGlobal.Frozen.Section5.HiggsCurrentForceNorm
public import YangMillsGlobal.Frozen.Section5.HiggsFourDissipation
public import YangMillsGlobal.Frozen.Section5.IsDeterministicBackground
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit
public import YangMillsGlobal.Frozen.Section5.IsLargeHiggs
public import YangMillsGlobal.Frozen.SmoothData.CovEnergy
import YangMillsGlobal.Proofs.Section5.LargeHiggsDecrease

/-!
# LargeHiggsDecrease

[S3] `pr:shiggsdet_decrease` (L6763–6775) and `e:Dec_lower_bound` (L7280–7287), with
`e:dec_defn` (L7267–7272). F2 applied: the dissipation density is integrable on (0, T].
Q4: `∃ c` stands before `∀ᶠ C₀`, so c = c(γ, p) is uniform in C₀ and ϰ (TeX "≳_γ", L6768;
C_{γ₂,r} at L7270); positivity is stated for all p ≥ 2.
Approval in `formalization/RULINGS.md#A-032`; interpretation `#R-048`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem largeHiggs_drops_and_deterministicDecrease_le (S : YMHSetting n 𝔤 V) :
    ∃ c : ℝ → ℝ → ℝ, (∀ γ p : ℝ, 0 < γ → 2 ≤ p → 0 < c γ p) ∧
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∃ c₁ ∈ Ioc (0 : ℝ) 1,
        ∀ {T : ℝ}, 0 < T → T ≤ 1 →
        ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
          {H h : ℝ → Torus2 → V} {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
          IsDeterministicBackground S κ T B₀ B → IsDeterministicSystemSol S T B C H H₀ →
          IsHiggsDataSplit r H₀ h₀ Hrough₀ → IsLargeHiggs S r T B C h₀ h → h 0 = h₀ →
          deterministicSmallness S C₀ κ r T B h₀ Hrough₀ ≤ ENNReal.ofReal c₁ →
          let N := fun (p t : ℝ) => (eLpNorm (h t) (ENNReal.ofReal p) volume).toReal
          (∀ γ p : ℝ, 0 < γ → 2 ≤ p → p ≤ r → 1 ≤ N r 0 →
            ∀ t ∈ Icc 0 T, c γ p * N p 0 ^ (γ + 2) * t ≤ N p 0 ^ γ - N p t ^ γ) ∧
          (IntegrableOn (fun s => ∫ x : Torus2, ‖h s x‖ ^ 2 *
              (∑ j : Fin 2, ‖covD (higgsAct S) ((B + C) s) j (h s) x‖ ^ 2)) (Ioc 0 T) ∧
            ∀ γ : ℝ, 4 ≤ γ → ∀ t ∈ Icc 0 T,
              γ * N 4 t ^ (γ - 4) * higgsFourDissipation S t (B + C) h ≤
                N 4 0 ^ γ - N 4 t ^ γ) ∧
          (∀ γ₁ : ℝ, 4 ≤ γ₁ →
            ∀ {Aplus : Torus2 → OneFormVal 𝔤} {Bplus : ℝ → Torus2 → OneFormVal 𝔤},
            IsSmoothYMFlowFrom S Aplus Bplus → ∀ t ∈ Icc 0 T,
              let D := deterministicDecrease S r γ₁ (c γ₁ 4) (c 3 r) t Bplus (B + C) h₀ h
              0 ≤ D ∧ D ≤ (covEnergy S r γ₁ 3 Aplus h₀).toReal -
                (covEnergy S r γ₁ 3 (Bplus t) (h t)).toReal) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section5.largeHiggs_drops_and_deterministicDecrease_le S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
