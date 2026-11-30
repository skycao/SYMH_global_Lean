/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `product_estimate_negative_regularity_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ThetaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Local.IsYEquivariant
public import YangMillsGlobal.Frozen.Local.NlBlockNorm
public import YangMillsGlobal.Frozen.Local.SolNorm
public import YangMillsGlobal.Frozen.Local.ModSolNorm
import YangMillsGlobal.Proofs.Section7.ProductEstimateNegativeRegularity

/-!
# ProductEstimateNegativeRegularity

Statement of `local:lem-product-negative-regularity` in `Yang-Mills_Global.tex` L8922–8934 (§7.3,
blockwise reading of the R-032 item 6 refinement). Approved in `formalization/RULINGS.md#A-024`;
interpretation `formalization/RULINGS.md#R-039`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

namespace Section7Draft

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)

theorem product_estimate_negative_regularity (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ α β γ η ν c ε : ℝ, -1 < α → α < 0 → -1 < α + η → α + η < 0 →
      0 < β → 0 < α + β → -1 < η → η ≤ ν → ν ≤ 0 →
      γ + ν - η < -1 + α - 2 / rOf ϰ → 0 < c → 0 < ε →
      ∀ (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y), IsYEquivariant S Q →
      ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {U W : ℕ → ℝ → Torus2 → Y},
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        IsCovHeatKernelCurv S S.bracket T B q →
        (∀ j : ℕ, lowDyadicScale T ≤ d j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / (d j) ^ 2 → U j t = 0) →
        (∀ j : ℕ, lowDyadicScale T ≤ d j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / (d j) ^ 2 → W j t = 0) →
        ∀ i : Fin 2,
          let K := yKernel q p
          let θ := thetaOf ϰ
          ∀ sector : Set (ℕ × ℕ),
            (sector = univ ∨
              sector = {v | d v.1 ≤ (d v.2) ^ (1 - θ)} ∨
              sector = {v | ¬ (d v.1 ≤ (d v.2) ^ (1 - θ)) ∧
                ¬ (d v.2 ≤ (d v.1) ^ (1 - θ))} ∨
              sector = {v | d v.2 ≤ (d v.1) ^ (1 - θ)}) →
            let Pairs := {v : ℕ × ℕ //
              lowDyadicScale T ≤ d v.1 ∧ lowDyadicScale T ≤ d v.2 ∧ v ∈ sector}
            let F := fun (v : Pairs) t =>
              covD (yAct S) (B t) i (fun x => Q (U v.1.1 t x) (W v.1.2 t x))
            let X := modSolNorm (yAct S) B ϰ T α U
            let Z := solNorm (yAct S) B T β η W
            let R := ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
              ENNReal.ofReal (T ^ ((2 * α + β - γ - ν + η - 1) / 2)) *
              ENNReal.ofReal (T ^ (-(1 / rOf ϰ) - ε)) * X * Z
            solNorm (yAct S) B T (γ + 2) ν
                (fun k t x => ∑' v : Pairs, dyadicDuhamel K χ (d k) (F v) t x) ≤ R ∧
            (R ≠ ⊤ → ∀ k : ℕ, lowDyadicScale T ≤ d k →
              (∀ v : Pairs, nlBlockNorm (yAct S) B K χ T γ ν (d k) (F v) ≠ ⊤) ∧
              (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
                Summable fun v : Pairs => ‖dyadicDuhamel K χ (d k) (F v) t x‖)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section7.product_estimate_negative_regularity S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Section7Draft

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
