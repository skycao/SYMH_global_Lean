/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Frozen.Renorm.RhoEps
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicKernel
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Local.ParabolicOrder
public import YangMillsGlobal.Frozen.Local.SpaceTimeDerivativeWord

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Positivity
import YangMillsGlobal.Heat.MixedDerivativeBounds
import YangMillsGlobal.LocalTheory.SchauderInterfaces
import YangMillsGlobal.LocalTheory.SpaceTimeWordCalculus

/-!
# Provider for the frozen anchor `qB_mixed_all_derivatives_with_s_v1`

This module proves the anchor via `YangMillsGlobal.Proofs.Section7.qB_mixed_all_derivatives_with_s`.
The source is `Yang-Mills_Global.tex` L8441–8459.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs.Section7

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
/-- TeX L8218–8234 and L8440–8458. The direct sum stays smooth because its block maps are
continuous linear. -/
private theorem yKernel_isPositiveGapSmooth
    {q : OperatorKernel (OneFormVal 𝔤)} {p : OperatorKernel V} {T : ℝ}
    (hq : IsPositiveGapSmooth q T) (hp : IsPositiveGapSmooth p T) :
    IsPositiveGapSmooth (yKernel q p) T := by
  let P := WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V
  let D := ContinuousLinearMap.prodMapL ℝ (OneFormVal 𝔤) (OneFormVal 𝔤) V V
  have hD : ContDiff ℝ (⊤ : ℕ∞)
      (fun ab : (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) × (V →L[ℝ] V) => yEndSum ab.1 ab.2) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun ab => P.symm.toContinuousLinearMap.comp
      ((D ab).comp P.toContinuousLinearMap))
    exact contDiff_const.clm_comp (D.contDiff.clm_comp contDiff_const)
  simpa only [IsPositiveGapSmooth, Function.comp_def, yKernel, Prod.fst, Prod.snd] using
    hD.comp_contDiffOn (hq.prodMk hp)

/-- TeX L8441–8459. Package the provider quantifiers around the three raw and cutoff rows. -/
private def mixedAllDerivativesBounds (S : YMHSetting n 𝔤 V) (d : ℕ) : Prop :=
  ∀ᶠ C₀ : ℝ in atTop, ∃ c : ℝ, 0 < c ∧ ∀ k m : ℕ, ∀ χ ∈ dyadicCutoffClass,
    ∀ ρ₀ ∈ mollifierClass, ∃ C : ℝ,
      ∀ {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
        {q : OperatorKernel (OneFormVal 𝔤)} {p : OperatorKernel V} {j : ℕ},
        0 < T → T ≤ 1 / 128 → IsYMFlowOn S (Ioc 0 T) B →
        IsCovHeatKernelCurv S S.bracket T B q →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        lowDyadicScale T ≤ (2 : ℝ) ^ j → 0 < s → s < t → t ≤ T →
        (64 : ℝ)⁻¹ * (((2 : ℝ) ^ j) ^ 2)⁻¹ ≤ t - s →
        t - s ≤ 64 * (((2 : ℝ) ^ j) ^ 2)⁻¹ →
        ∀ (w : List (Option (Fin 2))) (v : List (Fin 2)), parabolicOrder w = k →
          v.length = m → ∀ y x : Torus2,
          let N : ℝ := 2 ^ j
          let K := yKernel q p
          let U := mixedRowLoss S B T C₀ C k m d * mixedRowScale c N s k m d y x
          (‖mixedKernelRow (yAct S) B K T w v d s y t x‖ₑ ≤ U) ∧
          (‖mixedKernelRow (yAct S) B (fun a b r z => dyadicKernel K χ N r z a b)
              T w v d s y t x‖ₑ ≤ U) ∧
          ∀ ρ ∈ mollifierClass, (k ≤ 10 ∧ m ≤ 10 ∨ ρ = ρ₀) → ∀ i : ℕ,
          ‖mixedKernelRow (yAct S) B (fun a b r z =>
            rhoEps ρ ((2 : ℝ) ^ i)⁻¹ (r - a) • dyadicKernel K χ N r z a b)
              T w v d s y t x‖ₑ ≤ U

/-- TeX L8441–8459. Specialize the internal localization lemma to the curved direct sum and
keep the Gaussian rate and the three-way constant from that lemma. -/
private theorem mixedAllDerivatives_of_curvedBareRows (S : YMHSetting n 𝔤 V) (d : ℕ) (hd : d ≤ 1) :
    mixedAllDerivativesBounds S d := by
  let valid := fun T B K =>
    ∃ (q : OperatorKernel (OneFormVal 𝔤)) (p : OperatorKernel V),
      IsCovHeatKernelCurv S S.bracket T B q ∧
      IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p ∧ K = yKernel q p
  have hSmooth : ∀ {T B K}, valid T B K → IsPositiveGapSmooth K T := by
    rintro T B K ⟨q, p, hq, hp, rfl⟩
    exact yKernel_isPositiveGapSmooth hq.1 hp.1
  change ∀ᶠ C₀ in atTop, _
  refine (curvedKernel_mixedBareRows S).mono ?_
  intro C₀ h
  obtain ⟨c, hc, hRaw⟩ := h
  refine ⟨c, hc, ?_⟩
  intro k m χ hχ ρ₀ hρ₀
  obtain ⟨C, _, hBound⟩ := localized_mixedKernelRows_le_of_bareRows S (yAct S) valid
    hSmooth hRaw k m d hd hχ hρ₀
  refine ⟨C, ?_⟩
  intro T s t B q p j hT hT' hB hq hp _ hs hst ht hlo hhi w v hw hv y x
  have hValid : valid T B (yKernel q p) := ⟨q, p, hq, hp, rfl⟩
  have hN : (0 : ℝ) < 2 ^ j := by positivity
  exact hBound hT hT' hB hValid hN hs hst ht hlo hhi w v hw hv y x

/-- TeX L8451–8458. Unfold the row notation and the positive-lag majorant
at the fixed source time order. -/
private theorem mixedKernelRow_withSourceTime_le (S : YMHSetting n 𝔤 V)
    (K : OperatorKernel (NoiseSpace 𝔤 V))
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T C₀ C c N s t : ℝ) (k m : ℕ)
    (w : List (Option (Fin 2))) (v : List (Fin 2)) (y x : Torus2)
    (h : ‖mixedKernelRow (yAct S) B K T w v 1 s y t x‖ₑ ≤
      mixedRowLoss S B T C₀ C k m 1 * mixedRowScale c N s k m 1 y x) :
    ‖spaceTimeDerivativeWord
      (((ContinuousLinearMap.coeLM ℝ).comp
        (ContinuousLinearMap.compL ℝ (NoiseSpace 𝔤 V) (NoiseSpace 𝔤 V)
          (NoiseSpace 𝔤 V)).flip.toLinearMap).comp
        ((LinearMap.toContinuousLinearMap).toLinearMap.comp
          ((yAct S).comp (-LinearMap.id)))) B T
      (fun s' y' => spaceTimeDerivativeWord
        (((ContinuousLinearMap.coeLM ℝ).comp
          (ContinuousLinearMap.compL ℝ (NoiseSpace 𝔤 V) (NoiseSpace 𝔤 V)
            (NoiseSpace 𝔤 V)).toLinearMap).comp
          ((LinearMap.toContinuousLinearMap).toLinearMap.comp (yAct S))) B T
        (K s' y') w t x)
      (none :: v.map some) s y‖ₑ ≤
    ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
      (1 + curvNorm S B (fun r => curvature S (B r)) 0 T (max k (m + 2))) ^
        (k + m + 4) *
      ENNReal.ofReal ((min s (N ^ 2)⁻¹) ^ (-((m : ℝ) + 2) / 2) *
        N ^ (k + 2) *
        Real.exp (-(c * N ^ 2 * dist x y ^ 2))) := by
  exact h

/-- TeX L8451–8458 and L8459. Convert the raw and cutoff rows after fixing
the parameters of the three bounds. -/
private theorem mixedKernelRows_withSourceTime_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (q : OperatorKernel (OneFormVal 𝔤)) (p : OperatorKernel V)
    (T C₀ C c s t : ℝ) (χ ρ₀ : ℝ → ℝ) (k m j : ℕ)
    (w : List (Option (Fin 2))) (v : List (Fin 2)) (y x : Torus2)
    (h :
      let N : ℝ := 2 ^ j
      let K := yKernel q p
      let U := mixedRowLoss S B T C₀ C k m 1 * mixedRowScale c N s k m 1 y x
      (‖mixedKernelRow (yAct S) B K T w v 1 s y t x‖ₑ ≤ U) ∧
      (‖mixedKernelRow (yAct S) B (fun a b r z => dyadicKernel K χ N r z a b)
          T w v 1 s y t x‖ₑ ≤ U) ∧
      ∀ ρ ∈ mollifierClass, (k ≤ 10 ∧ m ≤ 10 ∨ ρ = ρ₀) → ∀ i : ℕ,
      ‖mixedKernelRow (yAct S) B (fun a b r z =>
        rhoEps ρ ((2 : ℝ) ^ i)⁻¹ (r - a) • dyadicKernel K χ N r z a b)
          T w v 1 s y t x‖ₑ ≤ U) :
    (‖spaceTimeDerivativeWord
        (((ContinuousLinearMap.coeLM ℝ).comp
          (ContinuousLinearMap.compL ℝ (NoiseSpace 𝔤 V) (NoiseSpace 𝔤 V)
            (NoiseSpace 𝔤 V)).flip.toLinearMap).comp
          ((LinearMap.toContinuousLinearMap).toLinearMap.comp
            ((yAct S).comp (-LinearMap.id)))) B T
        (fun s' y' => spaceTimeDerivativeWord
          (((ContinuousLinearMap.coeLM ℝ).comp
            (ContinuousLinearMap.compL ℝ (NoiseSpace 𝔤 V) (NoiseSpace 𝔤 V)
              (NoiseSpace 𝔤 V)).toLinearMap).comp
            ((LinearMap.toContinuousLinearMap).toLinearMap.comp (yAct S))) B T
          (yKernel q p s' y') w t x)
        (none :: v.map some) s y‖ₑ ≤
      ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
        (1 + curvNorm S B (fun r => curvature S (B r)) 0 T (max k (m + 2))) ^
          (k + m + 4) *
        ENNReal.ofReal ((min s (((2 : ℝ) ^ j) ^ 2)⁻¹) ^ (-((m : ℝ) + 2) / 2) *
          ((2 : ℝ) ^ j) ^ (k + 2) *
          Real.exp (-(c * ((2 : ℝ) ^ j) ^ 2 * dist x y ^ 2)))) ∧
    (‖spaceTimeDerivativeWord
        (((ContinuousLinearMap.coeLM ℝ).comp
          (ContinuousLinearMap.compL ℝ (NoiseSpace 𝔤 V) (NoiseSpace 𝔤 V)
            (NoiseSpace 𝔤 V)).flip.toLinearMap).comp
          ((LinearMap.toContinuousLinearMap).toLinearMap.comp
            ((yAct S).comp (-LinearMap.id)))) B T
        (fun s' y' => spaceTimeDerivativeWord
          (((ContinuousLinearMap.coeLM ℝ).comp
            (ContinuousLinearMap.compL ℝ (NoiseSpace 𝔤 V) (NoiseSpace 𝔤 V)
              (NoiseSpace 𝔤 V)).toLinearMap).comp
            ((LinearMap.toContinuousLinearMap).toLinearMap.comp (yAct S))) B T
          (fun t' x' => dyadicKernel (yKernel q p) χ ((2 : ℝ) ^ j) t' x' s' y') w t x)
        (none :: v.map some) s y‖ₑ ≤
      ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
        (1 + curvNorm S B (fun r => curvature S (B r)) 0 T (max k (m + 2))) ^
          (k + m + 4) *
        ENNReal.ofReal ((min s (((2 : ℝ) ^ j) ^ 2)⁻¹) ^ (-((m : ℝ) + 2) / 2) *
          ((2 : ℝ) ^ j) ^ (k + 2) *
          Real.exp (-(c * ((2 : ℝ) ^ j) ^ 2 * dist x y ^ 2)))) ∧
    ∀ ρ ∈ mollifierClass, (k ≤ 10 ∧ m ≤ 10 ∨ ρ = ρ₀) → ∀ i : ℕ,
    ‖spaceTimeDerivativeWord
        (((ContinuousLinearMap.coeLM ℝ).comp
          (ContinuousLinearMap.compL ℝ (NoiseSpace 𝔤 V) (NoiseSpace 𝔤 V)
            (NoiseSpace 𝔤 V)).flip.toLinearMap).comp
          ((LinearMap.toContinuousLinearMap).toLinearMap.comp
            ((yAct S).comp (-LinearMap.id)))) B T
        (fun s' y' => spaceTimeDerivativeWord
          (((ContinuousLinearMap.coeLM ℝ).comp
            (ContinuousLinearMap.compL ℝ (NoiseSpace 𝔤 V) (NoiseSpace 𝔤 V)
              (NoiseSpace 𝔤 V)).toLinearMap).comp
            ((LinearMap.toContinuousLinearMap).toLinearMap.comp (yAct S))) B T
          (fun t' x' => rhoEps ρ ((2 : ℝ) ^ i)⁻¹ (t' - s') •
            dyadicKernel (yKernel q p) χ ((2 : ℝ) ^ j) t' x' s' y') w t x)
        (none :: v.map some) s y‖ₑ ≤
      ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
        (1 + curvNorm S B (fun r => curvature S (B r)) 0 T (max k (m + 2))) ^
          (k + m + 4) *
        ENNReal.ofReal ((min s (((2 : ℝ) ^ j) ^ 2)⁻¹) ^ (-((m : ℝ) + 2) / 2) *
          ((2 : ℝ) ^ j) ^ (k + 2) *
          Real.exp (-(c * ((2 : ℝ) ^ j) ^ 2 * dist x y ^ 2))) := by
  obtain ⟨h0, h1, h2⟩ := h
  let N : ℝ := 2 ^ j
  let K := yKernel q p
  refine ⟨?_, ?_, ?_⟩
  · exact mixedKernelRow_withSourceTime_le S K B T C₀ C c N s t k m w v y x h0
  · exact mixedKernelRow_withSourceTime_le S (fun a b r z => dyadicKernel K χ N r z a b)
      B T C₀ C c N s t k m w v y x h1
  · intro ρ hρ hguard i
    exact mixedKernelRow_withSourceTime_le S (fun a b r z =>
      rhoEps ρ ((2 : ℝ) ^ i)⁻¹ (r - a) • dyadicKernel K χ N r z a b)
        B T C₀ C c N s t k m w v y x (h2 ρ hρ hguard i)

/-- TeX L8451–8459. Assemble the raw and two cutoff bounds using the same
positive Gaussian rate and a common constant for this order. -/
theorem qB_mixed_all_derivatives_with_s (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∃ c : ℝ, 0 < c ∧ ∀ k m : ℕ, ∀ χ ∈ dyadicCutoffClass,
      ∀ ρ₀ ∈ mollifierClass, ∃ C : ℝ,
        ∀ {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {j : ℕ},
          0 < T → T ≤ 1 / 128 → IsYMFlowOn S (Ioc 0 T) B →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
          lowDyadicScale T ≤ (2 : ℝ) ^ j →
          0 < s → s < t → t ≤ T →
          (64 : ℝ)⁻¹ * (((2 : ℝ) ^ j) ^ 2)⁻¹ ≤ t - s → t - s ≤ 64 * (((2 : ℝ) ^ j) ^ 2)⁻¹ →
          ∀ (w : List (Option (Fin 2))) (v : List (Fin 2)), parabolicOrder w = k →
            v.length = m → ∀ y x : Torus2,
            (‖spaceTimeDerivativeWord
                (((ContinuousLinearMap.coeLM ℝ).comp
                  (ContinuousLinearMap.compL ℝ (NoiseSpace 𝔤 V) (NoiseSpace 𝔤 V)
                    (NoiseSpace 𝔤 V)).flip.toLinearMap).comp
                  ((LinearMap.toContinuousLinearMap).toLinearMap.comp
                    ((yAct S).comp (-LinearMap.id)))) B T
                (fun s' y' => spaceTimeDerivativeWord
                  (((ContinuousLinearMap.coeLM ℝ).comp
                    (ContinuousLinearMap.compL ℝ (NoiseSpace 𝔤 V) (NoiseSpace 𝔤 V)
                      (NoiseSpace 𝔤 V)).toLinearMap).comp
                    ((LinearMap.toContinuousLinearMap).toLinearMap.comp (yAct S))) B T
                  (yKernel q p s' y') w t x)
                (none :: v.map some) s y‖ₑ ≤
              ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
                (1 + curvNorm S B (fun r => curvature S (B r)) 0 T (max k (m + 2))) ^
                  (k + m + 4) *
                ENNReal.ofReal ((min s (((2 : ℝ) ^ j) ^ 2)⁻¹) ^ (-((m : ℝ) + 2) / 2) *
                  ((2 : ℝ) ^ j) ^ (k + 2) *
                  Real.exp (-(c * ((2 : ℝ) ^ j) ^ 2 * dist x y ^ 2)))) ∧
            (‖spaceTimeDerivativeWord
                (((ContinuousLinearMap.coeLM ℝ).comp
                  (ContinuousLinearMap.compL ℝ (NoiseSpace 𝔤 V) (NoiseSpace 𝔤 V)
                    (NoiseSpace 𝔤 V)).flip.toLinearMap).comp
                  ((LinearMap.toContinuousLinearMap).toLinearMap.comp
                    ((yAct S).comp (-LinearMap.id)))) B T
                (fun s' y' => spaceTimeDerivativeWord
                  (((ContinuousLinearMap.coeLM ℝ).comp
                    (ContinuousLinearMap.compL ℝ (NoiseSpace 𝔤 V) (NoiseSpace 𝔤 V)
                      (NoiseSpace 𝔤 V)).toLinearMap).comp
                    ((LinearMap.toContinuousLinearMap).toLinearMap.comp (yAct S))) B T
                  (fun t' x' => dyadicKernel (yKernel q p) χ ((2 : ℝ) ^ j) t' x' s' y') w t x)
                (none :: v.map some) s y‖ₑ ≤
              ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
                (1 + curvNorm S B (fun r => curvature S (B r)) 0 T (max k (m + 2))) ^
                  (k + m + 4) *
                ENNReal.ofReal ((min s (((2 : ℝ) ^ j) ^ 2)⁻¹) ^ (-((m : ℝ) + 2) / 2) *
                  ((2 : ℝ) ^ j) ^ (k + 2) *
                  Real.exp (-(c * ((2 : ℝ) ^ j) ^ 2 * dist x y ^ 2)))) ∧
            ∀ ρ ∈ mollifierClass, (k ≤ 10 ∧ m ≤ 10 ∨ ρ = ρ₀) → ∀ i : ℕ,
            ‖spaceTimeDerivativeWord
                (((ContinuousLinearMap.coeLM ℝ).comp
                  (ContinuousLinearMap.compL ℝ (NoiseSpace 𝔤 V) (NoiseSpace 𝔤 V)
                    (NoiseSpace 𝔤 V)).flip.toLinearMap).comp
                  ((LinearMap.toContinuousLinearMap).toLinearMap.comp
                    ((yAct S).comp (-LinearMap.id)))) B T
                (fun s' y' => spaceTimeDerivativeWord
                  (((ContinuousLinearMap.coeLM ℝ).comp
                    (ContinuousLinearMap.compL ℝ (NoiseSpace 𝔤 V) (NoiseSpace 𝔤 V)
                      (NoiseSpace 𝔤 V)).toLinearMap).comp
                    ((LinearMap.toContinuousLinearMap).toLinearMap.comp (yAct S))) B T
                  (fun t' x' => rhoEps ρ ((2 : ℝ) ^ i)⁻¹ (t' - s') •
                    dyadicKernel (yKernel q p) χ ((2 : ℝ) ^ j) t' x' s' y') w t x)
                (none :: v.map some) s y‖ₑ ≤
              ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
                (1 + curvNorm S B (fun r => curvature S (B r)) 0 T (max k (m + 2))) ^
                  (k + m + 4) *
                ENNReal.ofReal ((min s (((2 : ℝ) ^ j) ^ 2)⁻¹) ^ (-((m : ℝ) + 2) / 2) *
                  ((2 : ℝ) ^ j) ^ (k + 2) *
                  Real.exp (-(c * ((2 : ℝ) ^ j) ^ 2 * dist x y ^ 2))) := by
  have h := mixedAllDerivatives_of_curvedBareRows S 1 (by decide)
  unfold mixedAllDerivativesBounds at h
  refine h.mono ?_
  intro C₀ hc
  obtain ⟨c, hc, h⟩ := hc
  refine ⟨c, hc, ?_⟩
  intro k m χ hχ ρ₀ hρ₀
  obtain ⟨C, h⟩ := h k m χ hχ ρ₀ hρ₀
  refine ⟨C, ?_⟩
  intro T s t B q p j hT hT' hB hq hp hj hs hst ht hlo hhi w v hw hv y x
  have hData := @h T s t B q p j hT hT' hB
  have hKernels := hData hq hp
  have hLag := hKernels hj hs hst ht hlo hhi
  have hRows := hLag w v hw hv y x
  exact mixedKernelRows_withSourceTime_le S B q p T C₀ C c s t χ ρ₀ k m j w v y x hRows

end YangMillsGlobal.Proofs.Section7

end
